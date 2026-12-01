import MachCSL.Liveness.Idx
import MachCSL.Liveness.Arms
import MachCSL.Liveness.Cycle
import Lantana.ProgramLogic.OwnedActions

/-! # MachCSL's declared fairness assumptions, as actions owned by threads

This file declares MachCSL's five families of fairness assumptions to Lantana
(`instOwnedActions`, an instance of `Lantana.Fairness.OwnedActions Idx Expr GState`).  Each
assumption is named by an index of `MachCSL/Liveness/Idx.lean`, owned by the thread at the
position the index names (`Idx.owner`), and is the action of its family in
`MachCSL/Liveness/Fairness.lean` (`Idx.action`).  Lantana asks two laws of the declaration.
Every grant is a step of the owner: that is each family's `ownGrant`.  A grant from a
configuration where the action is enabled changes the owner's entry of the pool: that is each
family's `changes`, proved in `MachCSL/Liveness/Cycle.lean` 3.6.  Lantana's weakest
precondition takes the instance, and the declared assumptions are the owners' views of the
actions (`Lantana.Fairness.OwnedActions.toAssumptions`).

An arm is named by its position in the list of declared arms (`Spec.declaredArms`,
`MachCSL/Liveness/Arms.lean`).  A position past the list's end names the action that is never
enabled and never granted.

**Map of the file.**

1. The declaration: `Arm.declared`, `Idx.action`, the two laws `Idx.ownGrant` and
   `Idx.grant_changes`, the instance, and `hold_of_strongFair`.
2. The owner's entry where an assumption is enabled (`Tick.entry`, `Arm.declared_entry`,
   `Fresh.entry`, `Hart.entry`, `Dma.entry`), and that every enabling condition is an active
   thread's (`Idx.live`).
3. The moves of the steps, as ToyMach states them (`Lantana/ToyMach/Fairness.lean`).  The
   assumptions a thread attempts are those it owns and that are enabled (`Attempts`), and a
   step grants only those (`grantsOnly_attempts_move`).  The steps that grant nothing
   (`ungranted_of_not_active`, `ungranted_of_crashed`, `ungranted_power`, `ungranted_hart`,
   `ungranted_dev`).  The moves of the boundary on `tick` (`boundaryMoves_move`), a plain load
   on `fresh` (`loadMoves_move`), a store or an exclusive read on `hart` (`accessMoves_move`), a
   root's `choose` on `arm` (`chooseMoves_move`), and a pending DMA write on `dma`
   (`dmaMoves_move`).

This file imports Lantana's lifting lemmas, through `Lantana/ProgramLogic/OwnedActions.lean`.
Nothing in the trusted base imports it. -/

namespace Fairness

open MachCSL Sail Sail.ArchSem LeanRV64D
open Lantana (Cfg ThreadStep Trace)
open Lantana.Fairness (Action)

/-! ## 1. The declaration -/

namespace Arm

variable {i k : Nat} {c c' : Cfg Expr GState}

/-- The action of the `k`-th declared arm, for the thread at `i`.  Past the list's end it is the
action that is never enabled and never granted. -/
def declared (i k : Nat) : Action (Cfg Expr GState) :=
  match Spec.declaredArms[k]? with
  | some a => action i a.d a.node a.m a.b
  | none => ⟨fun _ => False, fun _ _ => False⟩

/-- The declared arm's action at a position of the list. -/
theorem declared_of_get? {a : Spec.ArmDecl} (h : Spec.declaredArms[k]? = some a) :
    declared i k = action i a.d a.node a.m a.b := by
  unfold declared
  rw [h]

/-- Past the list's end, the declared arm is never enabled. -/
theorem not_enabled_declared_of_get? (h : Spec.declaredArms[k]? = none) :
    ¬ (declared i k).enabled c := by
  unfold declared
  rw [h]
  exact id

/-- Every grant of a declared arm is a step of the root. -/
theorem declared_ownGrant : (declared i k).OwnGrant i := by
  unfold declared
  split
  · exact ownGrant
  · exact fun h => h.elim

/-- A grant of a declared arm changes the root's entry. -/
theorem declared_changes (hg : (declared i k).grant c c') : c.1[i]? ≠ c'.1[i]? := by
  unfold declared at hg
  split at hg
  · exact changes hg
  · exact hg.elim

end Arm

namespace Idx

/-- The action of a declared assumption.  `tick i` is `Tick.action i`; `arm i k` is the `k`-th
declared arm for the thread at `i`; `fresh i t a` is `Fresh.action i t a`; `hart i` is
`Hart.action i`; `dma i tid` is the DMA write of the disk's task `tid`, `Dma.action i .virtio
tid`. -/
def action : Idx → Action (Cfg Expr GState)
  | .tick i => Tick.action i
  | .arm i k => Arm.declared i k
  | .fresh i t a => Fresh.action i t a
  | .hart i => Hart.action i
  | .dma i tid => Dma.action i .virtio tid

/-- The first law: every grant is a step of the owner. -/
theorem ownGrant : ∀ f : Idx, f.action.OwnGrant f.owner
  | .tick _ => Tick.ownGrant
  | .arm _ _ => Arm.declared_ownGrant
  | .fresh _ _ _ => Fresh.ownGrant
  | .hart _ => Hart.ownGrant
  | .dma _ _ => Dma.ownGrant

/-- The second law: a grant from a configuration where the action is enabled changes the owner's
entry.  `Tick` and `Arm` change it at every grant; `Fresh`, `Hart` and `Dma` where they are
enabled. -/
theorem grant_changes : ∀ (f : Idx) (c c' : Cfg Expr GState), f.action.enabled c →
    f.action.grant c c' → c.1[f.owner]? ≠ c'.1[f.owner]?
  | .tick _, _, _, _, hg => Tick.changes hg
  | .arm _ _, _, _, _, hg => Arm.declared_changes hg
  | .fresh _ _ _, _, _, hen, hg => Fresh.changes hen hg
  | .hart _, _, _, hen, hg => Hart.changes hen hg
  | .dma _ _, _, _, hen, hg => Dma.changes hen hg

end Idx

/-- MachCSL's declaration: the five families, each action owned by the thread its index
names. -/
instance instOwnedActions : Lantana.Fairness.OwnedActions Idx Expr GState where
  owner := Idx.owner
  action := Idx.action
  ownGrant := Idx.ownGrant
  grant_changes := Idx.grant_changes

/-- The declaration's owner is `Idx.owner`, by definition. -/
theorem owner_eq :
    Lantana.Fairness.OwnedActions.owner (Expr := Expr) (State := GState) = Idx.owner := rfl

/-- The declaration's action is `Idx.action`, by definition. -/
theorem action_eq :
    Lantana.Fairness.OwnedActions.action (Expr := Expr) (State := GState) = Idx.action := rfl

/-- Where every action of the five families is strongly fair, the declared assumptions hold. -/
theorem hold_of_strongFair {τ : Trace (Cfg Expr GState)}
    (ht : ∀ i, (Tick.action i).strongFair τ) (ha : ∀ i k, (Arm.declared i k).strongFair τ)
    (hf : ∀ i t a, (Fresh.action i t a).strongFair τ) (hh : ∀ i, (Hart.action i).strongFair τ)
    (hd : ∀ i tid, (Dma.action i .virtio tid).strongFair τ) :
    Lantana.Fairness.Assumptions.hold (Idx := Idx) τ :=
  Lantana.Fairness.OwnedActions.hold_of_strongFair fun
    | .tick i => ht i
    | .arm i k => ha i k
    | .fresh i t a => hf i t a
    | .hart i => hh i
    | .dma i tid => hd i tid

/-! ## 2. The thread's entry where an assumption is enabled

Each enabling condition fixes the shape of its owner's entry: a hart at its boundary (`Tick`), the
root of a device at a declared arm's node (`Arm`), a hart at a plain load (`Fresh`), a hart at a
RAM store or an exclusive RAM read (`Hart`), the disk's task at a DMA write (`Dma`).  The moves of
section 3 read off from these which assumptions a step can attempt. -/

section Entry

variable {i k : Nat} {c : Cfg Expr GState}

/-- Where `Tick` is enabled, the thread is a hart at its cycle boundary. -/
theorem Tick.entry (h : Tick.enabled i c) : ∃ e x, c.1[i]? = some (.hart e x (.pure ())) :=
  let ⟨x, e, he, _⟩ := h; ⟨e, x, he⟩

/-- Where a declared arm is enabled, the thread is the root of the arm's device at the arm's
node. -/
theorem Arm.declared_entry (h : (Arm.declared i k).enabled c) :
    ∃ a e, Spec.declaredArms[k]? = some a ∧ c.1[i]? = some (.dev e a.d rootTask a.node) := by
  unfold Arm.declared at h
  split at h
  · rename_i a ha
    obtain ⟨e, he, -⟩ := h
    exact ⟨a, e, ha, he⟩
  · exact h.elim

/-- A declared arm is enabled only where its root is active. -/
theorem Arm.declared_live (h : (Arm.declared i k).enabled c) : c.Active i := by
  unfold Arm.declared at h
  split at h
  · exact Arm.live h
  · exact h.elim

/-- Where `Fresh` is enabled, the thread is a hart at a plain load whose footprint covers the
byte. -/
theorem Fresh.entry {t : Nat} {a : PAddr} (h : Fresh.enabled i t a c) :
    ∃ e x req k, c.1[i]? = some (.hart e x (.impure (.inl (.ok (.memRead req))) k)) ∧
      akPlain req.accessKind = true := by
  obtain ⟨⟨x, req, k, ⟨e, he, -⟩, hp, -⟩, -⟩ := h
  exact ⟨e, x, req, k, he, hp⟩

/-- Where `Hart` is enabled, the thread is a hart at a RAM store or an exclusive RAM read. -/
theorem Hart.entry (h : Hart.enabled i c) :
    ∃ e x o k, c.1[i]? = some (.hart e x (.impure (.inl (.ok o)) k)) ∧ Hart.ramAccess o := by
  obtain ⟨x, pa, n, o, k, ⟨e, he, -⟩, hr, hm⟩ := h
  refine ⟨e, x, o, k, he, ?_⟩
  cases o with
  | memRead req => obtain ⟨hx, rfl, rfl⟩ := hm; exact ⟨hx, hr⟩
  | memWrite req w a => obtain ⟨rfl, rfl⟩ := hm; exact hr
  | _ => exact hm.elim

/-- Where `Dma` is enabled, the thread is the task at a DMA write. -/
theorem Dma.entry {d : DevId} {tid : TaskId} (h : Dma.enabled i d tid c) :
    ∃ e g pa n w k, c.1[i]? = some (.dev e d tid (.op (.dmaWrite g pa n w) k)) := by
  obtain ⟨pa, n, g, w, ⟨k, e, he, -⟩, -⟩ := h
  exact ⟨e, g, pa, n, w, k, he⟩

/-- A task has at most one pending DMA write: the footprint is its head primitive's. -/
theorem Dma.pending_unique {d : DevId} {tid : TaskId} {pa pa' : PAddr} {n n' : Nat}
    (h : Dma.pending i d tid c pa n) (h' : Dma.pending i d tid c pa' n') : pa = pa' ∧ n = n' := by
  obtain ⟨g, w, ⟨k, e, he, -⟩, -⟩ := h
  obtain ⟨g', w', ⟨k', e', he', -⟩, -⟩ := h'
  rw [he] at he'
  cases he'
  exact ⟨rfl, rfl⟩

end Entry

/-- A declared assumption is enabled only where its owner is active. -/
theorem Idx.live : ∀ {f : Idx} {c : Cfg Expr GState}, f.action.enabled c → c.Active f.owner
  | .tick _, _, h => Tick.live h
  | .arm _ _, _, h => Arm.declared_live h
  | .fresh _ _ _, _, h => Fresh.live h
  | .hart _, _, h => Hart.live h
  | .dma _ _, _, h => Dma.live h

/-! ## 3. The assumptions a thread attempts, and the moves of its steps

The assumptions that a thread attempts at its next step are those it owns and that are enabled
(`Attempts`), and a step grants only those (`grantsOnly_attempts_move`, from Lantana's
`grantsOnly_move`).  For each kind of step, the move of every assumption follows: a thread that
is not active, the power thread, a hart at an event that is no memory access and no boundary, and
a device task at a primitive that is no `choose` of the root and no DMA write grant nothing; the
boundary attempts `tick` alone (`boundaryMoves_move`); a plain load attempts `fresh` for the
bytes of its footprint and the stores that exist (`loadMoves_move`); a store or an exclusive read
of RAM attempts `hart` alone (`accessMoves_move`); the root at a `choose` node attempts the
declared arms at that node (`chooseMoves_move`); the disk's task at a pending DMA write attempts
`dma` alone (`dmaMoves_move`).  The moves are stated as Lantana's lifting lemmas see a step:
from `(tp, σ₁)` to `(tp.set i e₂ ++ efs, σ₂)`, for a primitive step of the thread's expression.
-/

section Moves

open Lantana.Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff
  counterMove_eq_drop_iff counterMove_eq_stay_iff)
open Lantana.Fairness.Assumptions (move Ungranted)

variable {tp : Lantana.ThreadPool Expr} {i : Nat} {σ₁ σ₂ : GState} {e₁ e₂ : Expr}
  {es : List Obs} {efs : List Expr} {gen : Nat} {x : CPU}

/-- The assumptions that the thread at `i` attempts at its next step from `c`: those it owns and
that are enabled at `c`. -/
def Attempts (i : Nat) (c : Cfg Expr GState) (f : Idx) : Prop := f.owner = i ∧ f.action.enabled c

/-- A step of the thread at `i` grants only assumptions that it attempts. -/
theorem grantsOnly_attempts_move (σ₂ : GState) (e₂ : Expr) (efs : List Expr) :
    GrantsOnly (Attempts i (tp, σ₁)) (move (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) :=
  Lantana.Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i e₂ efs

/-- A step of a thread that attempts nothing grants nothing. -/
theorem ungranted_of_not_attempts (h : ∀ f, ¬ Attempts i (tp, σ₁) f) (σ₂ : GState) (e₂ : Expr)
    (efs : List Expr) : Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
  fun f hf => h f (grantsOnly_attempts_move σ₂ e₂ efs f hf)

/-- A step of a thread that is not active grants nothing: every enabling condition is an active
thread's. -/
theorem ungranted_of_not_active (h : ¬ Cfg.Active i (tp, σ₁)) (σ₂ : GState) (e₂ : Expr)
    (efs : List Expr) : Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
  ungranted_of_not_attempts (fun _ ⟨hown, hen⟩ => h (hown ▸ Idx.live hen)) σ₂ e₂ efs

/-- A step of a crashed thread grants nothing. -/
theorem ungranted_of_crashed (hi : tp[i]? = some e₁) (hc : Lantana.Crash.crashed e₁ σ₁)
    (σ₂ : GState) (e₂ : Expr) (efs : List Expr) :
    Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := by
  refine ungranted_of_not_active (fun ⟨e, he, _, hc'⟩ => ?_) σ₂ e₂ efs
  rw [hi] at he
  cases he
  exact hc' hc

/-- A step of the power thread grants nothing. -/
theorem ungranted_power (hi : tp[i]? = some .power) (σ₂ : GState) (e₂ : Expr) (efs : List Expr) :
    Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
  ungranted_of_not_active (Sched.not_active_power (c := (tp, σ₁)) hi) σ₂ e₂ efs

/-- A step of a hart at an event that is no memory access, at a choice, or at a failure node
grants nothing: it is not at its boundary, and only a memory access can be a plain load, a store
or an exclusive read. -/
theorem ungranted_hart {m : SailM Unit} (hi : tp[i]? = some (.hart gen x m)) (hb : m ≠ .pure ())
    (hr : ∀ req k, m ≠ .impure (.inl (.ok (.memRead req))) k)
    (hw : ∀ req w a k, m ≠ .impure (.inl (.ok (.memWrite req w a))) k) (σ₂ : GState) (e₂ : Expr)
    (efs : List Expr) : Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := by
  refine ungranted_of_not_attempts (fun f ⟨hown, hen⟩ => ?_) σ₂ e₂ efs
  rcases f with j | ⟨j, k⟩ | ⟨j, t, a⟩ | j | ⟨j, tid⟩ <;> simp only [Idx.owner] at hown <;>
    subst hown
  · obtain ⟨e, x', he⟩ := Tick.entry hen
    rw [hi] at he
    cases he
    exact hb rfl
  · obtain ⟨⟨d, node, m', b⟩, e, -, he⟩ := Arm.declared_entry hen
    rw [hi] at he
    cases he
  · obtain ⟨e, x', req, k, he, -⟩ := Fresh.entry hen
    rw [hi] at he
    cases he
    exact hr req k rfl
  · obtain ⟨e, x', o, k, he, ho⟩ := Hart.entry hen
    rw [hi] at he
    cases he
    cases o with
    | memRead req => exact hr req k rfl
    | memWrite req w a => exact hw req w a k rfl
    | _ => exact ho.elim
  · obtain ⟨e, g, pa, n, w, k, he⟩ := Dma.entry hen
    rw [hi] at he
    cases he

/-- A step of a device task at a primitive that is no DMA write, and no `choose` if the task is
the root, grants nothing: every declared arm's node is a `choose` node
(`Spec.declaredArms_classes`). -/
theorem ungranted_dev {d : DevId} {tid : TaskId} {m : DevProg d}
    (hi : tp[i]? = some (.dev gen d tid m)) (hc : tid = rootTask → ∀ k, m ≠ .op .choose k)
    (hd : ∀ g pa n w k, m ≠ .op (.dmaWrite g pa n w) k) (σ₂ : GState) (e₂ : Expr)
    (efs : List Expr) : Ungranted (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) := by
  refine ungranted_of_not_attempts (fun f ⟨hown, hen⟩ => ?_) σ₂ e₂ efs
  rcases f with j | ⟨j, k⟩ | ⟨j, t, a⟩ | j | ⟨j, tid'⟩ <;> simp only [Idx.owner] at hown <;>
    subst hown
  · obtain ⟨e, x', he⟩ := Tick.entry hen
    rw [hi] at he
    cases he
  · obtain ⟨⟨d', node, m', b⟩, e, ha, he⟩ := Arm.declared_entry hen
    rw [hi] at he
    cases he
    obtain ⟨⟨k', hk'⟩, -⟩ := Spec.declaredArms_classes _ (List.mem_of_getElem? ha)
    exact hc rfl k' hk'
  · obtain ⟨e, x', req, k, he, -⟩ := Fresh.entry hen
    rw [hi] at he
    cases he
  · obtain ⟨e, x', o, k, he, -⟩ := Hart.entry hen
    rw [hi] at he
    cases he
  · obtain ⟨e, g, pa, n, w, k, he⟩ := Dma.entry hen
    rw [hi] at he
    cases he
    exact hd g pa n w k rfl

/-- The moves at a step that attempts the assumption `f` alone and grants it when `p`: `f` is
granted when `p` and refused otherwise, and nothing else is granted. -/
structure SoleMoves (f : Idx) (p : Prop) (mv : Idx → CounterMove) : Prop where
  eq_reset : p → mv f = .reset
  eq_drop : ¬ p → mv f = .drop
  grantsOnly : GrantsOnly (· = f) mv

/-- The moves of a step of a live hart from its cycle boundary: the restart attempts `tick`
alone, and grants it when it ticks.  A tickless restart refuses it, since the two restarts differ
(`Cycle.riscvStep_false_ne_true`, `MachCSL/Liveness/TickRestart.lean`). -/
theorem boundaryMoves_move (hi : tp[i]? = some (.hart gen x (.pure ())))
    (hl : threadLive σ₁ gen)
    (hs : Iris.ProgramLogic.PrimStep.primStep (Expr.hart gen x (.pure ()), σ₁) es (e₂, σ₂, efs)) :
    SoleMoves (.tick i) (∃ ew, e₂ = .hart gen x (riscvStep true ew))
      (move (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : Lantana.ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
    ⟨es, .inl (.step hi hs)⟩
  have hen : (Idx.action (.tick i)).enabled (tp, σ₁) := ⟨x, gen, hi, hl⟩
  have hset : (tp.set i e₂ ++ efs)[i]? = some e₂ := Cycle.getElem?_set_append hi
  refine ⟨fun ⟨ew, he⟩ => counterMove_eq_reset_iff.2
      ⟨⟨hstep, hen⟩, ⟨es, .step hi hs⟩, gen, x, ew, hi, by rw [hset, he]⟩,
    fun hp => counterMove_eq_drop_iff.2 ⟨⟨hstep, hen⟩, ?_⟩, ?_⟩
  · rintro ⟨-, e, x', ew, h₁, h₂⟩
    rw [hi] at h₁
    cases h₁
    rw [hset] at h₂
    exact hp ⟨ew, Option.some.inj h₂⟩
  · refine (grantsOnly_attempts_move σ₂ e₂ efs).mono fun f ⟨hown, hen'⟩ => ?_
    rcases f with j | ⟨j, k⟩ | ⟨j, t, a⟩ | j | ⟨j, tid⟩ <;> simp only [Idx.owner] at hown <;>
      subst hown
    · rfl
    · obtain ⟨⟨d, node, m', b⟩, e, -, he⟩ := Arm.declared_entry hen'
      rw [hi] at he
      cases he
    · obtain ⟨e, x', req, k, he, -⟩ := Fresh.entry hen'
      rw [hi] at he
      cases he
    · obtain ⟨e, x', o, k, he, -⟩ := Hart.entry hen'
      rw [hi] at he
      cases he
    · obtain ⟨e, g, pa, n, w, k, he⟩ := Dma.entry hen'
      rw [hi] at he
      cases he

/-- The moves at a plain load of the footprint `(pa, n)` by the hart at `i`, with the top of the
store order at `top`, that reads at the view `tv`.  For a byte `a` of the footprint and a store
`t ≤ top`, `fresh i t a` is granted when `t ≤ tv` and refused when `tv < t`.  It is not
attempted for another byte or a later store, and nothing else is granted. -/
structure LoadMoves (i : Nat) (pa : PAddr) (n top tv : Nat) (mv : Idx → CounterMove) : Prop where
  fresh_eq_reset : ∀ t a, (∃ j, j < n ∧ a = pa + BitVec.ofNat 64 j) → t ≤ top → t ≤ tv →
    mv (.fresh i t a) = .reset
  fresh_eq_drop : ∀ t a, (∃ j, j < n ∧ a = pa + BitVec.ofNat 64 j) → t ≤ top → tv < t →
    mv (.fresh i t a) = .drop
  fresh_eq_stay : ∀ t a, ¬ ((∃ j, j < n ∧ a = pa + BitVec.ofNat 64 j) ∧ t ≤ top) →
    mv (.fresh i t a) = .stay
  grantsOnly : GrantsOnly (fun f => ∃ t a, f = .fresh i t a) mv

/-- What a live hart's step at a plain RAM load is: the load's answer, read at a view `tv` at or
below the top, after which the footprint's coherence floors are `tv` (`HRead.afterLoad`).  A
plain load is never blocked, never MMIO (the footprint is RAM), never a fetch. -/
theorem plainLoad_step {req : MemRequest} {k : InstructionEffect.ret (.memRead req) → SailM Unit}
    (hl : threadLive σ₁ gen) (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    (hs : Iris.ProgramLogic.PrimStep.primStep
      (Expr.hart gen x (.impure (.inl (.ok (.memRead req))) k), σ₁) es (e₂, σ₂, efs)) :
    ∃ tv v, tv ≤ σ₁.m.top ∧ e₂ = .hart gen x (k v) ∧ efs = [] ∧
      σ₂ = { σ₁ with m := σ₁.m.afterLoad x req.pa req.size tv } := by
  have hp' : akIfetch req.accessKind = false ∧ akExcl req.accessKind = false := by
    simpa [akPlain] using hp
  obtain ⟨rfl, ⟨-, -, m', σ', rfl, hst, rfl⟩ | ⟨hd, -⟩⟩ := primStep_hart_inv hs
  · rcases hst with ⟨v, rfl, hev⟩ | ⟨hb, -⟩
    · rcases hev with ⟨hd, w, ds', hrd, -⟩ | ⟨-, hf, -⟩ | ⟨-, -, tvn, w, -, htop, -, -, -, rfl⟩ |
        ⟨-, hx, -⟩
      · exact absurd hd (Mem.not_devBytes_of_ramBytes hr (Mem.devRead_pos hrd))
      · rw [hp'.1] at hf
        exact absurd hf (by decide)
      · exact ⟨tvn, v, htop, rfl, rfl, rfl⟩
      · rw [hp'.2] at hx
        exact absurd hx (by decide)
    · have hx : akExcl req.accessKind = true := hb.1
      rw [hp'.2] at hx
      exact absurd hx (by decide)
  · exact absurd hl hd

/-- The moves of a plain RAM load by a live hart: the view it reads at grants `fresh` for every
byte of the footprint and every store up to that view, and refuses it for the later stores that
exist. -/
theorem loadMoves_move {req : MemRequest} {k : InstructionEffect.ret (.memRead req) → SailM Unit}
    (hi : tp[i]? = some (.hart gen x (.impure (.inl (.ok (.memRead req))) k)))
    (hl : threadLive σ₁ gen) (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    (hs : Iris.ProgramLogic.PrimStep.primStep
      (Expr.hart gen x (.impure (.inl (.ok (.memRead req))) k), σ₁) es (e₂, σ₂, efs)) :
    ∃ tv, tv ≤ σ₁.m.top ∧ σ₂.m = σ₁.m.afterLoad x req.pa req.size tv ∧
      LoadMoves i req.pa req.size σ₁.m.top tv
        (move (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : Lantana.ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
    ⟨es, .inl (.step hi hs)⟩
  have hreal : ∃ es, ThreadStep i (tp, σ₁) es (tp.set i e₂ ++ efs, σ₂) := ⟨es, .step hi hs⟩
  obtain ⟨tv, v, htv, -, -, rfl⟩ := plainLoad_step hl hp hr hs
  have hen {t : Nat} {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j)
      (ht : t ≤ σ₁.m.top) : (Idx.action (.fresh i t a)).enabled (tp, σ₁) :=
    ⟨⟨x, req, k, ⟨gen, hi, hl⟩, hp, hr, ha⟩, ht⟩
  have hcoh {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j) :
      ((σ₁.m.afterLoad x req.pa req.size tv).hr x).coh a = tv := by
    show (updCpu σ₁.m.hr x ((σ₁.m.hr x).afterLoad req.pa req.size tv) x).coh a = tv
    simp only [updCpu, ite_true, HRead.afterLoad]
    rw [ite_eq_left ha]
  have hown {x' : CPU} {m : SailM Unit} (h : hartAt i (tp, σ₁) x' m) : x' = x := by
    obtain ⟨e, he, -⟩ := h
    rw [hi] at he
    cases he
    rfl
  refine ⟨tv, htv, rfl, ⟨fun t a ha ht htv' => ?_, fun t a ha ht htv' => ?_, fun t a hn => ?_, ?_⟩⟩
  · refine counterMove_eq_reset_iff.2 ⟨⟨hstep, hen ha ht⟩, hreal, fun x' m h => ?_⟩
    obtain rfl := hown h
    show t ≤ ((σ₁.m.afterLoad x' req.pa req.size tv).hr x').coh a
    rw [hcoh ha]
    exact htv'
  · refine counterMove_eq_drop_iff.2 ⟨⟨hstep, hen ha ht⟩, fun ⟨_, hg⟩ => ?_⟩
    have h := hg x _ ⟨gen, hi, hl⟩
    change t ≤ ((σ₁.m.afterLoad x req.pa req.size tv).hr x).coh a at h
    rw [hcoh ha] at h
    exact absurd h (Nat.not_le.mpr htv')
  · refine counterMove_eq_stay_iff.2 fun ⟨_, ⟨x', req', k', ⟨e, he, _⟩, _, _, ha'⟩, ht⟩ => ?_
    rw [hi] at he
    cases he
    exact hn ⟨ha', ht⟩
  · refine (grantsOnly_attempts_move _ e₂ efs).mono fun f ⟨hown', hen'⟩ => ?_
    rcases f with j | ⟨j, k'⟩ | ⟨j, t, a⟩ | j | ⟨j, tid⟩ <;> simp only [Idx.owner] at hown' <;>
      subst hown'
    · obtain ⟨e, x', he⟩ := Tick.entry hen'
      rw [hi] at he
      cases he
    · obtain ⟨⟨d, node, m', b⟩, e, -, he⟩ := Arm.declared_entry hen'
      rw [hi] at he
      cases he
    · exact ⟨t, a, rfl⟩
    · obtain ⟨e, x', o, k', he, ho⟩ := Hart.entry hen'
      rw [hi] at he
      cases he
      rw [Hart.not_plain_of_excl ho.1] at hp
      exact absurd hp (by decide)
    · obtain ⟨e, g, pa, n, w, k', he⟩ := Dma.entry hen'
      rw [hi] at he
      cases he

/-- The moves of a step of a live hart at a pending access, a RAM store or an exclusive RAM read:
the step attempts `hart` alone, and grants it when the access is not blocked. -/
theorem accessMoves_move {pa : PAddr} {n : Nat} (hi : tp[i]? = some e₁)
    (hp : Hart.pending i (tp, σ₁) x pa n)
    (hs : Iris.ProgramLogic.PrimStep.primStep (e₁, σ₁) es (e₂, σ₂, efs)) :
    SoleMoves (.hart i) (¬ Hart.blocked σ₁.m x pa n)
      (move (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : Lantana.ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
    ⟨es, .inl (.step hi hs)⟩
  have hen : (Idx.action (.hart i)).enabled (tp, σ₁) := ⟨x, pa, n, hp⟩
  refine ⟨fun hnb => counterMove_eq_reset_iff.2 ⟨⟨hstep, hen⟩, ⟨es, .step hi hs⟩,
      fun x' pa' n' hp' => ?_⟩,
    fun hb => counterMove_eq_drop_iff.2 ⟨⟨hstep, hen⟩,
      fun hg => hg.2 x pa n hp (Classical.not_not.mp hb)⟩, ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Hart.pending_unique hp hp'
    exact hnb
  · obtain ⟨o, k, ⟨e, he, -⟩, -, hm⟩ := hp
    refine (grantsOnly_attempts_move σ₂ e₂ efs).mono fun f ⟨hown, hen'⟩ => ?_
    rcases f with j | ⟨j, kk⟩ | ⟨j, t, a⟩ | j | ⟨j, tid⟩ <;> simp only [Idx.owner] at hown <;>
      subst hown
    · obtain ⟨e', x', he'⟩ := Tick.entry hen'
      rw [he] at he'
      cases he'
    · obtain ⟨⟨d, node, m', b⟩, e', -, he'⟩ := Arm.declared_entry hen'
      rw [he] at he'
      cases he'
    · obtain ⟨e', x', req, k', he', hpl⟩ := Fresh.entry hen'
      rw [he] at he'
      cases he'
      rw [Hart.not_plain_of_excl hm.1] at hpl
      exact absurd hpl (by decide)
    · rfl
    · obtain ⟨e', g, pa', n', w, k', he'⟩ := Dma.entry hen'
      rw [he] at he'
      cases he'

/-- The moves of a step of the disk's task at a pending DMA write: the step attempts `dma`
alone, and grants it when the write is not blocked. -/
theorem dmaMoves_move {tid : TaskId} {pa : PAddr} {n : Nat} (hi : tp[i]? = some e₁)
    (hp : Dma.pending i .virtio tid (tp, σ₁) pa n)
    (hs : Iris.ProgramLogic.PrimStep.primStep (e₁, σ₁) es (e₂, σ₂, efs)) :
    SoleMoves (.dma i tid) (¬ Dma.blocked σ₁.m pa n)
      (move (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : Lantana.ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
    ⟨es, .inl (.step hi hs)⟩
  have hen : (Idx.action (.dma i tid)).enabled (tp, σ₁) := ⟨pa, n, hp⟩
  refine ⟨fun hnb => counterMove_eq_reset_iff.2 ⟨⟨hstep, hen⟩, ⟨es, .step hi hs⟩,
      fun pa' n' hp' => ?_⟩,
    fun hb => counterMove_eq_drop_iff.2 ⟨⟨hstep, hen⟩,
      fun hg => hg.2 pa n hp (Classical.not_not.mp hb)⟩, ?_⟩
  · obtain ⟨rfl, rfl⟩ := Dma.pending_unique hp hp'
    exact hnb
  · obtain ⟨g, w, ⟨k, e, he, -⟩, -⟩ := hp
    refine (grantsOnly_attempts_move σ₂ e₂ efs).mono fun f ⟨hown, hen'⟩ => ?_
    rcases f with j | ⟨j, kk⟩ | ⟨j, t, a⟩ | j | ⟨j, tid'⟩ <;> simp only [Idx.owner] at hown <;>
      subst hown
    · obtain ⟨e', x', he'⟩ := Tick.entry hen'
      rw [he] at he'
      cases he'
    · obtain ⟨⟨d, node, m', b⟩, e', ha, he'⟩ := Arm.declared_entry hen'
      rw [he] at he'
      cases he'
      obtain ⟨⟨k', hk'⟩, -⟩ := Spec.declaredArms_classes _ (List.mem_of_getElem? ha)
      cases hk'
    · obtain ⟨e', x', req, k', he', -⟩ := Fresh.entry hen'
      rw [he] at he'
      cases he'
    · obtain ⟨e', x', o, k', he', -⟩ := Hart.entry hen'
      rw [he] at he'
      cases he'
    · obtain ⟨e', g', pa', n', w', k', he'⟩ := Dma.entry hen'
      rw [he] at he'
      cases he'
      rfl

/-- The moves at a step of the root of device `d` at the `choose` node with continuation `k`
that answers `v`.  For each declared arm at that node, with modulus `m` and class `b`, `arm i kk`
is granted when the continuation is that of an answer of class `b`, and refused otherwise.  An
arm at another node is not attempted, and nothing else is granted. -/
structure ChooseMoves (i : Nat) (d : DevId) (k : Nat → DevProg d) (v : Nat)
    (mv : Idx → CounterMove) : Prop where
  arm_eq_reset : ∀ kk m b, Spec.declaredArms[kk]? = some ⟨d, .op .choose k, m, b⟩ →
    (∃ v', v' % m = b ∧ k v' = k v) → mv (.arm i kk) = .reset
  arm_eq_drop : ∀ kk m b, Spec.declaredArms[kk]? = some ⟨d, .op .choose k, m, b⟩ →
    ¬ (∃ v', v' % m = b ∧ k v' = k v) → mv (.arm i kk) = .drop
  arm_eq_stay : ∀ kk, (∀ m b, Spec.declaredArms[kk]? ≠ some ⟨d, .op .choose k, m, b⟩) →
    mv (.arm i kk) = .stay
  grantsOnly : GrantsOnly (fun f => ∃ kk, f = .arm i kk) mv

/-- The moves of a step of a live device root at a `choose` node: the root continues at some
answer `v`, and the step attempts the declared arms at that node, each granted when the
continuation is that of an answer of the arm's class. -/
theorem chooseMoves_move {d : DevId} {k : Nat → DevProg d}
    (hi : tp[i]? = some (.dev gen d rootTask (.op .choose k))) (hl : threadLive σ₁ gen)
    (hs : Iris.ProgramLogic.PrimStep.primStep (Expr.dev gen d rootTask (.op .choose k), σ₁) es
      (e₂, σ₂, efs)) :
    ∃ v, e₂ = .dev gen d rootTask (k v) ∧
      ChooseMoves i d k v (move (Idx := Idx) (tp, σ₁) (tp.set i e₂ ++ efs, σ₂)) := by
  have hstep : Lantana.ThreadSystem.step i (tp, σ₁) (tp.set i e₂ ++ efs, σ₂) :=
    ⟨es, .inl (.step hi hs)⟩
  have hreal : ∃ es, ThreadStep i (tp, σ₁) es (tp.set i e₂ ++ efs, σ₂) := ⟨es, .step hi hs⟩
  have hset : (tp.set i e₂ ++ efs)[i]? = some e₂ := Cycle.getElem?_set_append hi
  obtain ⟨v, rfl⟩ : ∃ v, e₂ = .dev gen d rootTask (k v) := by
    rcases primStep_dev_inv hs with ⟨-, m', σ', rfl, hd, -⟩ | ⟨hd, -⟩
    · simp only [devStep] at hd
      rcases hd with ⟨v, rfl, -⟩ | ⟨hb, -⟩
      · exact ⟨v, rfl⟩
      · exact hb.elim
    · exact absurd hl hd
  have hen {kk m b : Nat} (ha : Spec.declaredArms[kk]? = some ⟨d, .op .choose k, m, b⟩) :
      (Idx.action (.arm i kk)).enabled (tp, σ₁) := by
    show (Arm.declared i kk).enabled (tp, σ₁)
    rw [Arm.declared_of_get? ha]
    exact ⟨gen, hi, hl⟩
  refine ⟨v, rfl, ⟨fun kk m b ha ⟨v', hv', hkv⟩ => ?_, fun kk m b ha hno => ?_,
    fun kk hno => ?_, ?_⟩⟩
  · refine counterMove_eq_reset_iff.2 ⟨⟨hstep, hen ha⟩, ?_⟩
    show (Arm.declared i kk).grant _ _
    rw [Arm.declared_of_get? ha]
    exact ⟨v', hv', hreal, gen, hi, by rw [hset, ← hkv]; rfl⟩
  · refine counterMove_eq_drop_iff.2 ⟨⟨hstep, hen ha⟩, fun hg => ?_⟩
    change (Arm.declared i kk).grant _ _ at hg
    rw [Arm.declared_of_get? ha] at hg
    obtain ⟨v', hv', -, e, he, he'⟩ := hg
    rw [hi] at he
    cases he
    rw [hset] at he'
    simp only [Arm.at?, Option.map_some, Option.some.injEq, Expr.dev.injEq, heq_eq_eq,
      true_and] at he'
    exact hno ⟨v', hv', he'.symm⟩
  · refine counterMove_eq_stay_iff.2 fun ⟨_, hen'⟩ => ?_
    obtain ⟨⟨d', node, m, b⟩, e, ha, he⟩ := Arm.declared_entry hen'
    rw [hi] at he
    injection he with he
    injection he with hg hd ht hn
    dsimp only at hd hn
    subst hd
    obtain rfl := eq_of_heq hn
    exact hno m b ha
  · refine (grantsOnly_attempts_move σ₂ _ efs).mono fun f ⟨hown, hen'⟩ => ?_
    rcases f with j | ⟨j, kk⟩ | ⟨j, t, a⟩ | j | ⟨j, tid⟩ <;> simp only [Idx.owner] at hown <;>
      subst hown
    · obtain ⟨e', x', he'⟩ := Tick.entry hen'
      rw [hi] at he'
      cases he'
    · exact ⟨kk, rfl⟩
    · obtain ⟨e', x', req, k', he', -⟩ := Fresh.entry hen'
      rw [hi] at he'
      cases he'
    · obtain ⟨e', x', o, k', he', -⟩ := Hart.entry hen'
      rw [hi] at he'
      cases he'
    · obtain ⟨e', g, pa, n, w, k', he'⟩ := Dma.entry hen'
      rw [hi] at he'
      cases he'

end Moves

end Fairness
