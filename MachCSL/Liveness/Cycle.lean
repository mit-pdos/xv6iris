import MachCSL.Liveness.Fairness

/-! # A hart's cycle, what each grant does to its thread, and harts progress in response form

This file proves what MachCSL's steps do to the thread that takes them, on Lantana's runs.  A
hart's cycle is finite: on a behaviour where the hart steps infinitely often, it reaches its
cycle boundary, dies, retries a blocked access or is stuck.  Every grant of the five families of
declared assumptions changes its thread's own entry of the pool (the `X.changes` lemmas), which
is the law `grant_changes` of Lantana's actions owned by threads
(`MachCSL/Liveness/Owned.lean`).  Each enabling condition admits a step for every outcome its
action distinguishes.  Harts progress in response form is the strong fairness of `Hart` up to
the power cut.

The vocabulary is that of `MachCSL/Liveness/Fairness.lean`.  A configuration is a
`Lantana.Cfg Expr GState`, a thread's real step is `Lantana.ThreadStep`, and a run is a
behaviour (`Lantana.isBehavior`) of trace steps, read from its position `τ.pos` on.  In Lantana
a stuck thread stutters: its trace step leaves the configuration as it is.  A hart is stuck at a
Sail error, at a choice among no answers, and at an event that has no answer and is not blocked.
Each fact about a run below holds across such a stutter; where a stutter of the hart itself
breaks the old statement, the statement gains a stutter case.

**Map of the file.**

1. `Cycle`, finite cycles.  The one-step subterm relation `Below` on lean-sail's free monad is
   well founded, so no sequence of computations descends along it for ever (`not_descends`).
   Device programs get the same relation, `DevM.Below`, which is irreflexive too.  A hart's real
   step restarts its cycle at the boundary, descends at an event or a choice, or is a blocked
   retry that keeps its expression (`hartStep_cases`, `step_descends`, `retry`).  On a behaviour
   where the hart steps infinitely often, it reaches its live boundary, dies, retries, or
   stutters stuck (`boundary_or_dead_or_retry`), and the plan's form follows
   (`boundary_of_live`).
2. `Hart`, what the hart's step at a pending access is: an event step when the access is not
   blocked (`moves_of_unblocked`), the served arm of `evStep` when it is in RAM besides
   (`served_of_unblocked`), and a blocked retry that leaves the access pending and blocked when
   it is blocked and not wholly on devices (`pending_of_blocked`).  The action's hit is the hart's step
   at an unblocked access (`hit_iff`); the hart's miss is its step at a blocked one, or its
   stutter when stuck (`miss_iff`).
3. The machine closure of the choice instances.  At each enabling condition the thread has a
   step for the outcomes named here, and each grant is such a step: both restarts at a live
   boundary (`Tick.exists_grant`, `Tick.exists_not_grant`), every answer at a `choose` node
   (`Arm.exists_answer`), a load at the top (`Fresh.exists_grant`), a served access
   (`Hart.exists_served`).  Subsection 3.5 does for a DMA write what section 2 does for a hart's
   access.  Subsection 3.6 shows that every grant changes the thread's own entry, under the
   enabling condition for `Fresh`, `Hart`, `Dev` and `Dma` (`X.changes`).
4. `ramHist`, every RAM byte has a nonempty history, the fact the memory reads of section 3
   need.  It holds of a booted memory and every step keeps it (`ramHist_step`, `ramHist_run`).
   `resvRam`, every reservation lies in RAM, the same way (`resvRam_step`, `resvRam_run`): a
   footprint wholly on devices is then never blocked (`not_devBytes_of_blocked`).
5. Harts progress in response form: strong fairness is the Progress Axiom relativised to the era
   (`Hart.strongFair_iff_progressOrCut`), and the Progress Axiom itself on a behaviour where the
   hart, once active, stays active (`Hart.strongFair_iff_response`).

**What this file does not prove.**  That the two restarts of a cycle differ,
`riscvStep false ew ≠ riscvStep true ew'`, is proved by a walk of the user tier's runner
(`MachCSL/UWait.lean`), which imports Iris-Lean's weakest precondition and so cannot be imported
here: Lantana and Iris-Lean both declare `Iris.Stuckness.MaybeReducible`.  The proof is in
`MachCSL/Liveness/TickRestart.lean`, which does not import Lantana, and `Tick.exists_not_grant`
takes the fact as a hypothesis until the base is on Lantana.  For the same reason the five facts
of the memory model that section 2 and section 4 need from `MachCSL/Resources.lean` are proved
again in `Mem` below, and `Fresh.exists_grant` takes the two parts of the step invariant `mmOk`
that it uses.

**History.**  Milestones B4 and B5 of lane `xv6-liveness-now`.  On 2026-12-01 (lane `mach-toy`,
task L2) the file moved onto Lantana's theory, and its six sole-owner lemmas were dropped for
Lantana's law `grant_changes`.  Nothing in the trusted base imports it. -/

namespace Fairness

open MachCSL Sail Sail.ArchSem LeanRV64D
open Lantana (Cfg ThreadStep TraceStep Trace TrProp isBehavior stepOfInfOften)
open Lantana.Fairness (Action)
open scoped Lantana.TrProp

/-! ## 1. Finite cycles (`Cycle`) -/

namespace Cycle

universe u v w

/-- One step down a free-monad computation: the continuation `k r` of a node `.impure o k`, at
any answer `r`, is below the node. -/
inductive Below {Eff : Type v} [Effect.{u, v} Eff] {α : Type w} :
    FreeM Eff α → FreeM Eff α → Prop
  | cont (o : Eff) (k : Effect.ret o → FreeM Eff α) (r : Effect.ret o) : Below (k r) (.impure o k)

section Below

variable {Eff : Type v} [Effect.{u, v} Eff] {α : Type w}

/-- Every computation is accessible: it has no infinite descent below it. -/
theorem acc_below (m : FreeM Eff α) : Acc Below m := by
  induction m with
  | pure a => exact ⟨_, fun y h => by cases h⟩
  | impure o k ih => exact ⟨_, fun y h => by cases h; exact ih _⟩

/-- `Below` is well founded. -/
theorem below_wf : WellFounded (@Below Eff _ α) := ⟨acc_below⟩

/-- No sequence of computations descends along `Below` at every position. -/
theorem not_descends (f : Nat → FreeM Eff α) : ¬ ∀ n, Below (f (n + 1)) (f n) := by
  intro h
  have key : ∀ m, Acc Below m → ∀ n, f n = m → False := by
    intro m hm
    induction hm with
    | intro m _ ih =>
      intro n hn
      exact ih (f (n + 1)) (hn ▸ h n) (n + 1) rfl
  exact key _ (acc_below _) 0 rfl

/-- Nothing is below itself. -/
theorem below_irrefl (m : FreeM Eff α) : ¬ Below m m := by
  intro h
  exact not_descends (fun _ => m) (fun _ => h)

end Below

/-! ### Device programs

A device program is `DevM` (`MachCSL/Dev/DevLang.lean`), an inductive of its own, so `Below` does
not apply to it and it gets its own one-step relation.  Only irreflexivity is used: a device
task's step that answers its primitive changes the task's program (subsection 3.6). -/

/-- One step down a device program: the continuation `k r` of a node `.op o k`, at any answer
`r`, is below the node. -/
inductive DevM.Below {S T α : Type} : DevM S T α → DevM S T α → Prop
  | cont (o : DevOp S T) (k : o.ret → DevM S T α) (r : o.ret) : DevM.Below (k r) (.op o k)

/-- Every device program is accessible: it has no infinite descent below it. -/
theorem DevM.acc_below {S T α : Type} (m : DevM S T α) : Acc DevM.Below m := by
  induction m with
  | pure a => exact ⟨_, fun y h => by cases h⟩
  | op o k ih => exact ⟨_, fun y h => by cases h; exact ih _⟩

/-- No device program is below itself. -/
theorem DevM.below_irrefl {S T α : Type} (m : DevM S T α) : ¬ DevM.Below m m := by
  intro h
  induction DevM.acc_below m with
  | intro m _ ih => exact ih m h h

/-! ### One step of a hart -/

/-- What one step of a hart's cycle does to its expression: at the boundary `.pure ()` the cycle
restarts (and the reservation is released unless it is an LR's); an event step or a choice
descends; a blocked retry keeps the expression.  A failure node has no step. -/
theorem hartStep_cases {cpu : CPU} {m m' : SailM Unit} {σ σ' : MState}
    (h : hartStep cpu m σ m' σ') :
    (m = .pure () ∧ (∃ tick ew : Bool, m' = riscvStep tick ew) ∧ σ' = σ.dropWindow cpu) ∨
    Below m' m ∨
    (∃ o k, m = .impure (.inl (.ok o)) k ∧ blockedStep cpu o σ σ' ∧ m' = m) := by
  cases m with
  | pure u =>
    obtain ⟨tick, ew, rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, ⟨tick, ew, rfl⟩, rfl⟩
  | impure call k =>
    cases call with
    | inl e =>
      cases e with
      | error _ => exact h.elim
      | ok o =>
        rcases h with ⟨r, rfl, -⟩ | ⟨hb, rfl⟩
        · exact Or.inr (Or.inl (Below.cont _ k r))
        · exact Or.inr (Or.inr ⟨o, k, rfl, hb, rfl⟩)
    | inr n =>
      obtain ⟨r, rfl, -⟩ := h
      exact Or.inr (Or.inl (Below.cont _ k r))

variable {i j n : Nat} {c c' : Cfg Expr GState} {es : List Obs} {τ : Trace (Cfg Expr GState)}
  {e : Nat} {x : CPU} {m : SailM Unit}

/-- The position a thread's step writes holds the thread's new expression. -/
theorem getElem?_set_append {p : List Expr} {ex e' : Expr} {efs : List Expr}
    (he : p[i]? = some ex) : (p.set i e' ++ efs)[i]? = some e' := by
  have hi : i < p.length := (List.getElem?_eq_some_iff.1 he).1
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_self hi]

/-- A primitive step of the thread at `i` is a real step of the thread. -/
theorem step_of_primStep {ex e' : Expr} {obs : List Obs} {g' : GState} {efs : List Expr}
    (he : c.1[i]? = some ex)
    (hp : Iris.ProgramLogic.PrimStep.primStep (ex, c.2) obs (e', g', efs)) :
    ThreadStep i c obs (c.1.set i e' ++ efs, g') :=
  ThreadStep.step he hp

/-- No thread of MachCSL is a value, so a trace step is a real step or the stutter of a stuck
thread. -/
theorem traceStep_cases (hs : TraceStep i c es c') :
    ThreadStep i c es c' ∨ Lantana.ThreadStuck i c c' := by
  rcases hs with hs | ⟨-, ⟨ex, -, hv, -⟩ | hst⟩
  · exact Or.inl hs
  · simp [Iris.ProgramLogic.toVal] at hv
  · exact Or.inr hst

/-- A real step of the thread at `i`, a hart: the thread after it is the same hart, either live
and having taken a `hartStep`, or dead and unchanged (the corpse's self-loop). -/
theorem step_hart (hs : ThreadStep i c es c') (he : c.1[i]? = some (.hart e x m)) :
    ∃ m', c'.1[i]? = some (.hart e x m') ∧
      ((threadLive c.2 e ∧ hartStep x m c.2.m m' c'.2.m ∧ c'.2 = { c.2 with m := c'.2.m }) ∨
       (¬ threadLive c.2 e ∧ m' = m ∧ c'.2 = c.2)) := by
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he' hp =>
    dsimp only at he ⊢
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    obtain ⟨-, ⟨hl, -, m', σ', rfl, hst, rfl⟩ | ⟨hl, -, rfl, rfl⟩⟩ := primStep_hart_inv hp
    · exact ⟨m', getElem?_set_append he, Or.inl ⟨hl, hst, rfl⟩⟩
    · exact ⟨m, getElem?_set_append he, Or.inr ⟨hl, rfl, rfl⟩⟩

/-- For a hart, activity of its thread is liveness of its generation. -/
theorem active_hart_iff (he : c.1[i]? = some (.hart e x m)) : c.Active i ↔ threadLive c.2 e := by
  constructor
  · intro h
    obtain ⟨e', ⟨x', m', h'⟩ | ⟨d, tid, m', h'⟩, hl⟩ := Era.active_iff.mp h
    · rw [he] at h'
      cases h'
      exact hl
    · rw [he] at h'
      cases h'
  · intro hl
    exact Era.active_iff.mpr ⟨e, Or.inl ⟨x, m, he⟩, hl⟩

/-- The thread at `i` takes a blocked retry from `c` to `c'`: it takes a real step as a live hart
at a model event, the event is blocked (`blockedStep`), and the hart's expression stays. -/
def retry (i : Nat) (c c' : Cfg Expr GState) : Prop := (∃ es, ThreadStep i c es c') ∧ ∃ e x o k,
  c.1[i]? = some (.hart e x (.impure (.inl (.ok o)) k)) ∧ threadLive c.2 e ∧
  blockedStep x o c.2.m c'.2.m ∧ c'.1[i]? = c.1[i]?

/-- A live hart's step from an event node is a blocked retry exactly when it keeps the
expression: an event step descends, so it never does. -/
theorem retry_iff {o : InstructionEffect} {k : InstructionEffect.ret o → SailM Unit}
    (hs : ThreadStep i c es c') (he : c.1[i]? = some (.hart e x (.impure (.inl (.ok o)) k)))
    (hl : threadLive c.2 e) : retry i c c' ↔ c'.1[i]? = c.1[i]? := by
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, h⟩
    exact h
  · intro heq
    obtain ⟨m', he', ⟨-, hst, -⟩ | ⟨hd, -⟩⟩ := step_hart hs he
    · rcases hartStep_cases hst with ⟨h, -⟩ | hb | ⟨o', k', h, hbl, rfl⟩
      · cases h
      · rw [heq, he] at he'
        cases he'
        exact absurd hb (below_irrefl _)
      · exact ⟨⟨es, hs⟩, e, x, o', k', h ▸ he, hl, hbl, heq⟩
    · exact absurd hl hd

/-- A live hart's step from inside its cycle (not at the boundary) that is not a blocked retry
makes its expression descend: it was an event step or a choice. -/
theorem step_descends (hs : ThreadStep i c es c') (he : c.1[i]? = some (.hart e x m))
    (hl : threadLive c.2 e) (hm : m ≠ .pure ()) (hnr : ¬ retry i c c') :
    ∃ m', c'.1[i]? = some (.hart e x m') ∧ Below m' m := by
  obtain ⟨m', he', ⟨-, hst, -⟩ | ⟨hd, -⟩⟩ := step_hart hs he
  · rcases hartStep_cases hst with ⟨h, -⟩ | hb | ⟨o, k, rfl, hbl, rfl⟩
    · exact absurd h hm
    · exact ⟨m', he', hb⟩
    · exact absurd ⟨⟨es, hs⟩, e, x, o, k, he, hl, hbl, by rw [he', he]⟩ hnr
  · exact absurd hl hd

/-- Until its own next trace step, the thread at `i` keeps its expression: it steps infinitely
often, and every trace step before its next one is another thread's
(`Lantana.TraceStep.get?_ne`). -/
theorem next_own (hrun : isBehavior τ) (hsched : stepOfInfOften i τ) (hpos : τ.pos ≤ n)
    {ex : Expr} (he : (τ.seq n).1[i]? = some ex) :
    ∃ s, n ≤ s ∧ (∃ es, TraceStep i (τ.seq s) es (τ.seq (s + 1))) ∧ (τ.seq s).1[i]? = some ex := by
  obtain ⟨s0, hs0, hst0⟩ := Lantana.stepOfInfOften_iff.mp hsched n hpos
  obtain ⟨s, ⟨hns, hst⟩, hmin⟩ :=
    Lantana.Nat.exists_min
      (p := fun s => n ≤ s ∧ ∃ es, TraceStep i (τ.seq s) es (τ.seq (s + 1))) s0 ⟨hs0, hst0⟩
  refine ⟨s, hns, hst, ?_⟩
  have key : ∀ q, n ≤ q → q ≤ s → (τ.seq q).1[i]? = some ex := by
    intro q hnq hqs
    induction q with
    | zero =>
      have h0 : n = 0 := Nat.le_zero.1 hnq
      subst h0
      exact he
    | succ q ih =>
      rcases Nat.lt_or_eq_of_le hnq with hlt | heq
      · have hq := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hqs)
        obtain ⟨j, es, hj⟩ :=
          Lantana.isBehavior_iff.mp hrun q (Nat.le_trans hpos (Nat.le_of_lt_succ hlt))
        have hji : j ≠ i := by
          rintro rfl
          exact hmin q (Nat.lt_of_lt_of_le (Nat.lt_succ_self q) hqs)
            ⟨Nat.le_of_lt_succ hlt, es, hj⟩
        exact Lantana.TraceStep.get?_ne hj hji hq
      · subst heq
        exact he
  exact key s hns (Nat.le_refl s)

/-- Finite cycles.  On a behaviour where the thread at `i` steps infinitely often, a hart at `i`
eventually reaches its cycle boundary live (`Tick.enabled`), or is not active, or takes a blocked
retry, or stutters stuck.  No hypothesis beyond the behaviour and fair scheduling: a cycle's
events and choices descend in the well-founded `Below`.  The stutter case is new with Lantana: a
live hart at a failure node, or at an event with no answer, is stuck, and its trace step is a
stutter. -/
theorem boundary_or_dead_or_retry (hrun : isBehavior τ) (hsched : stepOfInfOften i τ)
    (hpos : τ.pos ≤ n) (he : (τ.seq n).1[i]? = some (.hart e x m)) :
    ∃ k, n ≤ k ∧ (Tick.enabled i (τ.seq k) ∨ ¬ (τ.seq k).Active i ∨
      retry i (τ.seq k) (τ.seq (k + 1)) ∨ Lantana.ThreadStuck i (τ.seq k) (τ.seq (k + 1))) := by
  have hacc := acc_below m
  induction hacc generalizing n with
  | intro m _ ih =>
    obtain ⟨s, hns, ⟨es, hs⟩, hes⟩ := next_own hrun hsched hpos he
    rcases traceStep_cases hs with hs | hst
    · obtain ⟨m', he', ⟨hl, hst, -⟩ | ⟨hd, -, -⟩⟩ := step_hart hs hes
      · rcases hartStep_cases hst with ⟨rfl, -, -⟩ | hb | ⟨o, k, rfl, hbl, rfl⟩
        · exact ⟨s, hns, Or.inl ⟨x, e, hes, hl⟩⟩
        · obtain ⟨k, hk, hP⟩ := ih m' hb (Nat.le_trans hpos (Nat.le_trans hns (Nat.le_succ s))) he'
          exact ⟨k, Nat.le_trans hns (Nat.le_trans (Nat.le_succ s) hk), hP⟩
        · exact ⟨s, hns, Or.inr (Or.inr (Or.inl
            ⟨⟨es, hs⟩, e, x, o, k, hes, hl, hbl, by rw [he', hes]⟩))⟩
      · exact ⟨s, hns, Or.inr (Or.inl fun h => hd ((active_hart_iff hes).1 h))⟩
    · exact ⟨s, hns, Or.inr (Or.inr (Or.inr hst))⟩

/-- Finite cycles, the "boundary or no longer active" form: if from `n` on no step of the hart
is a blocked retry or a stuck stutter, it eventually reaches its boundary live or is not
active. -/
theorem boundary_or_dead (hrun : isBehavior τ) (hsched : stepOfInfOften i τ) (hpos : τ.pos ≤ n)
    (he : (τ.seq n).1[i]? = some (.hart e x m))
    (hnr : ∀ k, n ≤ k → ¬ retry i (τ.seq k) (τ.seq (k + 1)))
    (hns : ∀ k, n ≤ k → ¬ Lantana.ThreadStuck i (τ.seq k) (τ.seq (k + 1))) :
    ∃ k, n ≤ k ∧ (Tick.enabled i (τ.seq k) ∨ ¬ (τ.seq k).Active i) := by
  obtain ⟨k, hk, h | h | h | h⟩ := boundary_or_dead_or_retry hrun hsched hpos he
  · exact ⟨k, hk, Or.inl h⟩
  · exact ⟨k, hk, Or.inr h⟩
  · exact absurd h (hnr k hk)
  · exact absurd h (hns k hk)

/-- Finite cycles, the plan's form.  On a behaviour where the thread at `i` steps infinitely
often, a hart at `i` that stays active from `n` on, and takes no blocked retry and no stuck
stutter from `n` on, reaches its cycle boundary. -/
theorem boundary_of_live (hrun : isBehavior τ) (hsched : stepOfInfOften i τ) (hpos : τ.pos ≤ n)
    (he : (τ.seq n).1[i]? = some (.hart e x m)) (hlive : ∀ k, n ≤ k → (τ.seq k).Active i)
    (hnr : ∀ k, n ≤ k → ¬ retry i (τ.seq k) (τ.seq (k + 1)))
    (hns : ∀ k, n ≤ k → ¬ Lantana.ThreadStuck i (τ.seq k) (τ.seq (k + 1))) :
    ∃ k, n ≤ k ∧ Tick.enabled i (τ.seq k) := by
  obtain ⟨k, hk, h | h⟩ := boundary_or_dead hrun hsched hpos he hnr hns
  · exact ⟨k, hk, h⟩
  · exact absurd (hlive k hk) h

end Cycle

/-! ## 2. Harts progress: what a pending access's step is

The hart's step at a pending access is decided by `evStep`'s memory arms.  Five facts about the
memory model that this section and section 4 need are proved in `MachCSL/Resources.lean`, which
a file on Lantana cannot import (the file's header says why).  `Mem` proves them again. -/

namespace Mem

/-- A DRAM address is not a device address: the DRAM bank starts exactly where the device fabric
ends.  The same as `MachCSL.devAddr_false_of_inRam`. -/
theorem devAddr_false_of_inRam {pa : PAddr} {n : Nat} (h : inRam pa n) : devAddr pa = false := by
  have h1 := h.1
  simp only [ramBase] at h1
  simp only [devAddr, devBound]
  exact decide_eq_false (by omega)

/-- DRAM and MMIO footprints are exclusive at a positive width.  The same as
`MachCSL.not_devBytes_of_ramBytes`. -/
theorem not_devBytes_of_ramBytes {pa : PAddr} {n : Nat} (h : ramBytes pa n) (hn : 0 < n) :
    ¬ devBytes pa n := by
  intro hd
  have h1 := hd 0 hn
  simp only [BitVec.add_zero] at h1
  rw [devAddr_false_of_inRam (ramBytes_head h hn)] at h1
  exact absurd h1 (by decide)

/-- No device answers a read of zero bytes.  The same as `MachCSL.devRead_pos`. -/
theorem devRead_pos {ds : DevStates} {pa : PAddr} {n : Nat} {r : BitVec (8 * n) × DevStates}
    (h : devRead ds pa n = some r) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    unfold devRead at h
    revert h
    cases hd : devDecode pa with
    | none => simp
    | some p =>
      obtain ⟨d, off⟩ := p
      cases d <;> simp [devSig, Uart.sig, Uart.readN, Plic.sig, Plic.readN,
        Virtio.sig, Virtio.readN]
  · exact hn

/-- No device answers a write of zero bytes.  The same as `MachCSL.devWrite_pos`. -/
theorem devWrite_pos {ds ds' : DevStates} {pa : PAddr} {n : Nat} {w : BitVec (8 * n)}
    (h : devWrite ds pa n w = some ds') : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    unfold devWrite at h
    revert h
    cases hd : devDecode pa with
    | none => simp
    | some p =>
      obtain ⟨d, off⟩ := p
      cases d <;> simp [Uart.writeN, Plic.writeN, Virtio.writeN, Option.map]
  · exact hn

/-- Releasing a hart's reservation keeps the memory.  The same as
`MachCSL.MState.dropWindow_mem`. -/
theorem dropWindow_mem (σ : MState) (cpu : CPU) : (σ.dropWindow cpu).mem = σ.mem := by
  unfold MState.dropWindow
  split
  · split <;> rfl
  · rfl

end Mem

namespace Hart

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState} {es : List Obs}

/-- The served arm of `evStep` at a pending RAM access: the RAM write, or the exclusive read at
the top, each when no other hart's blocking reservation covers the footprint. -/
abbrev served (cpu : CPU) (o : InstructionEffect) (σ : MState) :
    InstructionEffect.ret o → MState → Prop :=
  match o with
  | .memRead req => fun v σ' =>
      ramBytes req.pa req.size ∧ akExcl req.accessKind = true ∧
        ¬ othersReserve σ.resv cpu req.pa req.size ∧
        ∃ w : BitVec (8 * req.size), σ.mem.topBytes req.pa req.size w ∧ v = .ok (w, 0#req.numTag) ∧
          σ' = σ.afterExcl cpu req.pa req.size w (akAcq req.accessKind) (kindOf req.accessKind)
  | .memWrite req w _ => fun v σ' =>
      ramBytes req.pa req.size ∧ ¬ othersReserve σ.resv cpu req.pa req.size ∧
        v = .ok () ∧ σ' = σ.store cpu req.pa req.size w (akExcl req.accessKind)
  | _ => fun _ _ => False

/-- The served arm is an arm of `evStep`. -/
theorem evStep_of_served {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    {v : InstructionEffect.ret o} (h : served cpu o σ v σ') : evStep cpu o σ v σ' := by
  cases o with
  | memRead req => exact Or.inr (Or.inr (Or.inr h))
  | memWrite req w a => exact Or.inr h
  | _ => exact h.elim

/-- An exclusive read is neither a fetch nor a plain read. -/
theorem not_ifetch_of_excl {k : AK} (h : akExcl k = true) : akIfetch k = false := by
  cases hf : akIfetch k
  · rfl
  · rw [akExcl_of_ifetch k hf] at h
    exact absurd h (by decide)

theorem not_plain_of_excl {k : AK} (h : akExcl k = true) : akPlain k = false := by
  simp [akPlain, h]

/-- The head event is a store or an exclusive read: the events `enabled` names, wherever the
footprint lies. -/
def access : InstructionEffect → Prop
  | .memRead req => akExcl req.accessKind = true
  | .memWrite _ _ _ => True
  | _ => False

/-- The head event is a RAM store or an exclusive RAM read: the events whose every event step is
the served arm (`served_of_evStep`). -/
def ramAccess : InstructionEffect → Prop
  | .memRead req => akExcl req.accessKind = true ∧ ramBytes req.pa req.size
  | .memWrite req _ _ => ramBytes req.pa req.size
  | _ => False

/-- At a RAM store or an exclusive RAM read, every event step of the hart is the served arm:
never MMIO (the footprint is RAM and an MMIO access is never empty), never a fetch or a plain
read (the read is exclusive). -/
theorem served_of_evStep {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    {v : InstructionEffect.ret o} (hm : ramAccess o)
    (h : evStep cpu o σ v σ') : served cpu o σ v σ' := by
  cases o with
  | memRead req =>
    obtain ⟨hx, hr⟩ := hm
    rcases h with ⟨hd, w, ds', hrd, -⟩ | ⟨-, hf, -⟩ | ⟨-, hp, -⟩ | h
    · exact absurd hd (Mem.not_devBytes_of_ramBytes hr (Mem.devRead_pos hrd))
    · rw [not_ifetch_of_excl hx] at hf
      exact absurd hf (by decide)
    · rw [not_plain_of_excl hx] at hp
      exact absurd hp (by decide)
    · exact h
  | memWrite req w a =>
    rcases h with ⟨hd, ds', hwr, -⟩ | h
    · exact absurd hd (Mem.not_devBytes_of_ramBytes hm (Mem.devWrite_pos hwr))
    · exact h
  | _ => exact hm.elim

variable {x : CPU} {pa : PAddr} {n : Nat}

/-- Harts progress, the step at an unblocked access.  At a pending access that is not blocked,
every real step of the thread at `i` is an event step: the hart moves on to the continuation at
the step's answer.  The step is the served arm when the footprint is in RAM
(`served_of_unblocked`), and the device arm when it is on devices. -/
theorem moves_of_unblocked (hp : pending i c x pa n) (hnb : ¬ blocked c.2.m x pa n)
    (hs : ThreadStep i c es c') : ∃ e o k v, c.1[i]? = some (.hart e x (.impure (.inl (.ok o)) k)) ∧
      c'.1[i]? = some (.hart e x (k v)) ∧ c'.2 = { c.2 with m := c'.2.m } ∧
      evStep x o c.2.m v c'.2.m := by
  obtain ⟨o, k, ⟨e, he, hl⟩, hm⟩ := hp
  obtain ⟨m', he', ⟨-, hst, hg⟩ | ⟨hd, -⟩⟩ := step_hart hs he
  · rcases hst with ⟨v, rfl, hev⟩ | ⟨hb, -⟩
    · exact ⟨e, o, k, v, he, he', hg, hev⟩
    · refine absurd ?_ hnb
      cases o with
      | memRead req => obtain ⟨-, rfl, rfl⟩ := hm; exact hb.2.1
      | memWrite req w a => obtain ⟨rfl, rfl⟩ := hm; exact hb.1
      | _ => exact hb.elim
  · exact absurd hl hd

/-- Harts progress, the served step.  At a pending access in RAM that is not blocked, every real
step of the thread at `i` is the served arm of `evStep` (the RAM write or the exclusive read at
the top): the hart moves on to the continuation at the served answer. -/
theorem served_of_unblocked (hp : pending i c x pa n) (hr : ramBytes pa n)
    (hnb : ¬ blocked c.2.m x pa n)
    (hs : ThreadStep i c es c') : ∃ e o k v, c.1[i]? = some (.hart e x (.impure (.inl (.ok o)) k)) ∧
      c'.1[i]? = some (.hart e x (k v)) ∧ c'.2 = { c.2 with m := c'.2.m } ∧
      served x o c.2.m v c'.2.m := by
  obtain ⟨o, k, ⟨e, he, hl⟩, hm⟩ := hp
  obtain ⟨m', he', ⟨-, hst, hg⟩ | ⟨hd, -⟩⟩ := step_hart hs he
  · rcases hst with ⟨v, rfl, hev⟩ | ⟨hb, -⟩
    · have hra : ramAccess o := by
        cases o with
        | memRead req => obtain ⟨hx, rfl, rfl⟩ := hm; exact ⟨hx, hr⟩
        | memWrite req w a => obtain ⟨rfl, rfl⟩ := hm; exact hr
        | _ => exact hm.elim
      exact ⟨e, o, k, v, he, he', hg, served_of_evStep hra hev⟩
    · refine absurd ?_ hnb
      cases o with
      | memRead req => obtain ⟨-, rfl, rfl⟩ := hm; exact hb.2.1
      | memWrite req w a => obtain ⟨rfl, rfl⟩ := hm; exact hb.1
      | _ => exact hb.elim
  · exact absurd hl hd

/-- Another hart's reservations are untouched by a hart's own reservation update. -/
theorem othersReserve_updCpu {resv : CPU → Option Resv} {cpu : CPU} {r : Option Resv}
    {pa : PAddr} {n : Nat} :
    othersReserve (updCpu resv cpu r) cpu pa n ↔ othersReserve resv cpu pa n := by
  unfold othersReserve
  constructor
  · rintro ⟨c, hc, r', h, hr⟩
    exact ⟨c, hc, r', by simpa [updCpu, hc] using h, hr⟩
  · rintro ⟨c, hc, r', h, hr⟩
    exact ⟨c, hc, r', by simpa [updCpu, hc] using h, hr⟩

/-- A blocked retry leaves the other harts' reservations, so whether the access is blocked. -/
theorem othersReserve_blockedStep {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    (hb : blockedStep cpu o σ σ') {pa : PAddr} {n : Nat} :
    othersReserve σ'.resv cpu pa n ↔ othersReserve σ.resv cpu pa n := by
  cases o with
  | memRead req =>
    obtain ⟨-, -, rfl⟩ := hb
    exact othersReserve_updCpu
  | memWrite req w a =>
    obtain ⟨-, rfl⟩ := hb
    split
    · exact Iff.rfl
    · unfold MState.dropWindow
      split
      · split
        · exact Iff.rfl
        · exact othersReserve_updCpu
      · exact Iff.rfl
  | _ => exact hb.elim

/-- Harts progress, the pending step.  At a blocked access whose footprint is not wholly on
devices, every real step of the thread at `i` is a blocked retry: it keeps the hart's expression,
the generation and the power bit (so the hart stays live), and the access stays pending and
blocked.  The last is exact, not a case: a retry changes only the hart's own reservation (dropped
at an exclusive read, released unless an LR's at a plain store), and the block is another
hart's, so the hart's own steps never unblock it; only another thread's step can.  A footprint
wholly on devices could take the device arm, which does not look at reservations; it is never
blocked where every reservation lies in RAM (`not_devBytes_of_blocked`). -/
theorem pending_of_blocked (hp : pending i c x pa n) (hb : blocked c.2.m x pa n)
    (hdv : ¬ devBytes pa n) (hs : ThreadStep i c es c') :
    retry i c c' ∧ c'.1[i]? = c.1[i]? ∧ c'.2.gen = c.2.gen ∧ c'.2.pow = c.2.pow ∧
      pending i c' x pa n ∧ blocked c'.2.m x pa n := by
  obtain ⟨o, k, ⟨e, he, hl⟩, hm⟩ := hp
  obtain ⟨m', he', ⟨-, hst, hg⟩ | ⟨hd, -⟩⟩ := step_hart hs he
  · have hgp : c'.2.gen = c.2.gen ∧ c'.2.pow = c.2.pow := by rw [hg]; exact ⟨rfl, rfl⟩
    rcases hst with ⟨v, rfl, hev⟩ | ⟨hbl, rfl⟩
    · -- an event step: the device arm needs the footprint on devices, the served arm needs it
      -- free, and an exclusive read is neither a fetch nor a plain read
      cases o with
      | memRead req =>
        obtain ⟨hx, rfl, rfl⟩ := hm
        rcases hev with ⟨hd', -⟩ | ⟨-, hf, -⟩ | ⟨-, hpl, -⟩ | ⟨-, -, hnb, -⟩
        · exact absurd hd' hdv
        · rw [not_ifetch_of_excl hx] at hf
          exact absurd hf (by decide)
        · rw [not_plain_of_excl hx] at hpl
          exact absurd hpl (by decide)
        · exact absurd hb hnb
      | memWrite req w a =>
        obtain ⟨rfl, rfl⟩ := hm
        rcases hev with ⟨hd', -⟩ | ⟨-, hnb, -⟩
        · exact absurd hd' hdv
        · exact absurd hb hnb
      | _ => exact hm.elim
    · have hl' : threadLive c'.2 e := by
        obtain ⟨h1, h2⟩ := hl
        exact ⟨hgp.2 ▸ h1, hgp.1 ▸ h2⟩
      have hsame : c'.1[i]? = c.1[i]? := by rw [he', he]
      exact ⟨⟨⟨es, hs⟩, e, x, o, k, he, hl, hbl, hsame⟩, hsame, hgp.1, hgp.2,
        ⟨o, k, ⟨e, he', hl'⟩, hm⟩, (othersReserve_blockedStep hbl).2 hb⟩
  · exact absurd hl hd

/-- At a blocked access whose footprint is not wholly on devices, the pending access survives
the hart's own real step. -/
theorem enabled_of_blocked_step (hp : pending i c x pa n) (hb : blocked c.2.m x pa n)
    (hdv : ¬ devBytes pa n) (hs : ThreadStep i c es c') : enabled i c' :=
  ⟨x, pa, n, (pending_of_blocked hp hb hdv hs).2.2.2.2.1⟩

variable {τ : Trace (Cfg Expr GState)}

/-- The action's hit, by definition: the hart's real step at a pending access that is not
blocked.  Such a step is served (`served_of_unblocked`). -/
theorem hit_iff :
    ((action i).enabledNow ∧ₜ (action i).granted) τ ↔
      (∃ es, ThreadStep i τ.now es τ.next.now) ∧ enabled i τ.now ∧
        ∀ x pa n', pending i τ.now x pa n' → ¬ blocked τ.now.2.m x pa n' :=
  ⟨fun ⟨hen, hs, hnb⟩ => ⟨hs, hen, hnb⟩, fun ⟨hs, hen, hnb⟩ => ⟨hen, hs, hnb⟩⟩

/-- The hart's miss, a refused attempt of its own: the hart's trace step at a pending access that
is blocked, or its stutter at a pending access where it is stuck.  A blocked step is a blocked
retry (`pending_of_blocked`). -/
theorem miss_iff :
    ((action i).own i).miss τ ↔ (∃ es, TraceStep i τ.now es τ.next.now) ∧
      ((∃ x pa n', pending i τ.now x pa n' ∧ blocked τ.now.2.m x pa n') ∨
        (enabled i τ.now ∧ ¬ ∃ es, ThreadStep i τ.now es τ.next.now)) := by
  constructor
  · rintro ⟨⟨hs, hen⟩, hng⟩
    refine ⟨hs, ?_⟩
    by_cases hr : ∃ es, ThreadStep i τ.now es τ.next.now
    · exact Or.inl (Classical.byContradiction fun h =>
        hng ⟨hr, fun x pa n' hp hb => h ⟨x, pa, n', hp, hb⟩⟩)
    · exact Or.inr ⟨hen, hr⟩
  · rintro ⟨hs, ⟨x, pa, n', hp, hb⟩ | ⟨hen, hr⟩⟩
    · exact ⟨⟨hs, ⟨x, pa, n', hp⟩⟩, fun hg => hg.2 x pa n' hp hb⟩
    · exact ⟨⟨hs, hen⟩, fun hg => hr hg.1⟩

end Hart

/-! ## 3. Machine closure of the choice instances

Each instance's enabling condition admits a step of the thread for every outcome the action
distinguishes.  The memory reads need the footprint's bytes to have histories: `ramHist`, every
RAM byte has a nonempty history.  It is not part of `mmOk`, which says the converse (every
history sits at a RAM byte) and that every history is well formed; it holds of a booted memory
and every step keeps it (`ramHist_step`, section 4).  Subsection 3.6 shows that every grant
changes the thread's own entry. -/

/-- Every RAM byte has a nonempty history. -/
def ramHist (m : FlatMem) : Prop :=
  ∀ a : PAddr, inRam a 1 → ∃ (e : HEnt) (H : Hist), m[a]? = some (e :: H)

section Mem

variable {σ : MState} {pa : PAddr} {n : Nat}

theorem hist_of_ramHist (hh : ramHist σ.mem) (hr : ramBytes pa n) {j : Nat} (hj : j < n) :
    ∃ (e : HEnt) (H : Hist), σ.mem[pa + BitVec.ofNat 64 j]? = some (e :: H) :=
  hh _ (hr j hj)

/-- Where the footprint's bytes have well-formed histories, every agent reads some value at the
top of the order (every entry is visible there, `histOk_top_visible`).  The hypothesis `hok` is
the first part of the step invariant `mmOk`. -/
theorem exists_readBytes_top (hok : ∀ (a : PAddr) (H : Hist), σ.mem[a]? = some H → histOk σ.log H)
    (hh : ramHist σ.mem) (hr : ramBytes pa n) (ag : Agent) :
    ∃ w : BitVec (8 * n), σ.mem.readBytes ag σ.top pa n w := by
  obtain ⟨w, hw⟩ := exists_bv_of_bytes n
    (fun j => (σ.mem.read ag σ.top (pa + BitVec.ofNat 64 j)).getD 0#8)
  refine ⟨w, fun j hj => ?_⟩
  obtain ⟨e, H, hget⟩ := hist_of_ramHist hh hr hj
  have hvis := histOk_top_visible σ.log (e :: H) e (hok _ _ hget) List.mem_cons_self ag
  have hrd : σ.mem.read ag σ.top (pa + BitVec.ofNat 64 j) = some e.v := by
    unfold FlatMem.read
    rw [hget, Option.bind_some, Hist.read_cons_visible _ _ _ _ hvis]
  rw [hw j hj, hrd]
  rfl

/-- Where the footprint's bytes have histories, they are at the top of the order as the bytes of
some value. -/
theorem exists_topBytes (hh : ramHist σ.mem) (hr : ramBytes pa n) :
    ∃ w : BitVec (8 * n), σ.mem.topBytes pa n w := by
  obtain ⟨w, hw⟩ := exists_bv_of_bytes n
    (fun j => ((σ.mem[pa + BitVec.ofNat 64 j]?).bind Hist.top).getD 0#8)
  refine ⟨w, fun j hj => ?_⟩
  obtain ⟨e, H, hget⟩ := hist_of_ramHist hh hr hj
  rw [hw j hj, hget]
  rfl

end Mem

/-! ### 3.0 A restarted cycle is not empty -/

namespace Cycle

/-- `riscvStep` is not `pure`: its first node is a model event, the read of `mip` that opens
`try_step`'s per-cycle refresh `update_mip` (the walk `swp_update_mip` of
`MachCSL/WpStepHooks.lean` starts there too), so a restarted cycle takes at least one step before
its next boundary.  The head is found by reduction, without unfolding the model by hand. -/
theorem riscvStep_impure (tick ew : Bool) :
    ∃ k, riscvStep tick ew = .impure (.inl (.ok (.regRead .mip none))) k :=
  ⟨_, rfl⟩

end Cycle

/-! ### 3.1 The tick: both restarts exist at a live boundary -/

namespace Tick

open Cycle

variable {i : Nat} {c : Cfg Expr GState}

/-- At a live boundary the hart restarts its cycle with any tick and any `exit_wait`. -/
theorem exists_restart (h : enabled i c) (tick ew : Bool) :
    ∃ c', (∃ es, ThreadStep i c es c') ∧ ∃ e x, c.1[i]? = some (.hart e x (.pure ())) ∧
      c'.1[i]? = some (.hart e x (riscvStep tick ew)) := by
  obtain ⟨x, e, he, hl⟩ := h
  exact ⟨_, ⟨_, step_of_primStep he (primStep_hart_live (σ' := c.2.m.dropWindow x) hl
      ⟨tick, ew, rfl, rfl⟩)⟩, e, x, he, getElem?_set_append he⟩

/-- At a live boundary a ticking restart, a grant, exists. -/
theorem exists_grant (h : enabled i c) : ∃ c', (∃ es, ThreadStep i c es c') ∧ grant i c c' := by
  obtain ⟨c', hs, e, x, he, he'⟩ := exists_restart h true false
  exact ⟨c', hs, hs, e, x, false, he, he'⟩

/-- At a live boundary a tickless restart, which is not a grant, exists, provided the two
restarts differ.  That they do is `Cycle.riscvStep_false_ne_true` of
`MachCSL/Liveness/TickRestart.lean`, which this file cannot import (its header says why). -/
theorem exists_not_grant (hne : ∀ ew ew' : Bool, riscvStep false ew ≠ riscvStep true ew')
    (h : enabled i c) : ∃ c', (∃ es, ThreadStep i c es c') ∧ ¬ grant i c c' := by
  obtain ⟨c', hs, e, x, he, he'⟩ := exists_restart h false false
  refine ⟨c', hs, ?_⟩
  rintro ⟨-, e', x', ew', -, he2⟩
  rw [he'] at he2
  exact hne false ew' (Expr.hart.inj (Option.some.inj he2)).2.2

end Tick

/-! ### 3.2 A device's `choose` arm: every answer exists -/

namespace Arm

open Cycle

variable {i : Nat} {c : Cfg Expr GState} {d : DevId}

/-- At a live root at a `choose` node, the root continues with any answer. -/
theorem exists_answer {k : Nat → DevProg d} (h : enabled i d (.op .choose k) c) (v : Nat) :
    ∃ c', answer i d (.op .choose k) v c c' := by
  obtain ⟨e, he, hl⟩ := h
  have hd : devStep e d rootTask (.op .choose k) c.2.m [] (k v) c.2.m [] :=
    Or.inl ⟨v, rfl, rfl, rfl, rfl⟩
  exact ⟨_, ⟨_, step_of_primStep he (primStep_dev_live hl hd)⟩, e, he, getElem?_set_append he⟩

/-- At a live root at a `choose` node, the grant of the class of any answer exists: the class
`b` modulo `m` is granted by the answer `b` when `b < m` (or `m = 0`). -/
theorem exists_grant {k : Nat → DevProg d} (h : enabled i d (.op .choose k) c) (m v : Nat) :
    ∃ c', (∃ es, ThreadStep i c es c') ∧ grant i d (.op .choose k) m (v % m) c c' :=
  let ⟨c', ha⟩ := exists_answer h v; ⟨c', ha.1, v, rfl, ha⟩

end Arm

/-! ### 3.3 The visibility of a store: a load at the top exists -/

namespace Fresh

open Cycle

variable {i : Nat} {c : Cfg Expr GState} {a : PAddr}

/-- At a live hart's plain RAM load whose footprint's bytes have well-formed histories, a step
reading at the top of the order exists.  After it the hart's coherence floor of every byte of the
footprint is the top, so the load has seen every store there is: the grant holds for every store
`t` up to the top.  The hypotheses `hok` and `hv` are the first two parts of the step invariant
`mmOk` (`h.1` and `h.2.1` of `h : mmOk c.2.m`). -/
theorem exists_grant (h : atLoad i a c)
    (hok : ∀ (a : PAddr) (H : Hist), c.2.m.mem[a]? = some H → histOk c.2.m.log H)
    (hv : ∀ x, c.2.m.tv x ≤ c.2.m.top ∧ c.2.m.itv x ≤ c.2.m.top ∧ (c.2.m.hr x).bound c.2.m.top)
    (hh : ramHist c.2.m.mem) :
    ∃ c', (∃ es, ThreadStep i c es c') ∧ ∀ t, t ≤ c.2.m.top → grant i t a c c' := by
  obtain ⟨x, req, k, ⟨e, he, hl⟩, hp, hr, j, hj, rfl⟩ := h
  obtain ⟨w, hw⟩ := exists_readBytes_top hok hh hr (hartAgent x)
  have hev : evStep x (.memRead req) c.2.m (.ok (w, 0#req.numTag))
      (c.2.m.afterLoad x req.pa req.size c.2.m.top) :=
    Or.inr (Or.inr (Or.inl ⟨hr, hp, c.2.m.top, w, (hv x).1, Nat.le_refl _,
      fun j' _ => ((hv x).2.2).2 _, hw, rfl, rfl⟩))
  have hs := step_of_primStep he (primStep_hart_live hl (Or.inl ⟨_, rfl, hev⟩))
  refine ⟨_, ⟨_, hs⟩, fun t ht => ⟨⟨_, hs⟩, fun x' m ⟨e', he', _⟩ => ?_⟩⟩
  rw [he] at he'
  obtain ⟨-, rfl, -⟩ := Expr.hart.inj (Option.some.inj he')
  show t ≤ (updCpu c.2.m.hr x ((c.2.m.hr x).afterLoad req.pa req.size c.2.m.top) x).coh _
  simp only [updCpu, ite_true, HRead.afterLoad]
  rw [ite_eq_left ⟨j, hj, rfl⟩]
  exact ht

end Fresh

/-! ### 3.4 Harts progress: a served step exists at an unblocked access -/

namespace Hart

open Cycle

variable {i : Nat} {c : Cfg Expr GState} {x : CPU} {pa : PAddr} {n : Nat}

/-- At a pending access in RAM that is not blocked, a served step exists, a grant (the exclusive
read needs the footprint's bytes to have histories, for the value at the top).  The step is built
from the served arm of `evStep`; it is a grant because the hart has no other pending access
(`pending_unique`). -/
theorem exists_served (hp : pending i c x pa n) (hr : ramBytes pa n)
    (hnb : ¬ blocked c.2.m x pa n)
    (hh : ramHist c.2.m.mem) : ∃ c', (∃ es, ThreadStep i c es c') ∧ grant i c c' := by
  have hstep : ∃ c' es, ThreadStep i c es c' := by
    obtain ⟨o, k, ⟨e, he, hl⟩, hm⟩ := hp
    cases o with
    | memRead req =>
      obtain ⟨hx, rfl, rfl⟩ := hm
      obtain ⟨w, hw⟩ := exists_topBytes hh hr
      have hev : evStep x (.memRead req) c.2.m (.ok (w, 0#req.numTag))
          (c.2.m.afterExcl x req.pa req.size w (akAcq req.accessKind) (kindOf req.accessKind)) :=
        Or.inr (Or.inr (Or.inr ⟨hr, hx, hnb, w, hw, rfl, rfl⟩))
      exact ⟨_, _, step_of_primStep he (primStep_hart_live hl (Or.inl ⟨_, rfl, hev⟩))⟩
    | memWrite req w a =>
      obtain ⟨rfl, rfl⟩ := hm
      have hev : evStep x (.memWrite req w a) c.2.m (.ok ())
          (c.2.m.store x req.pa req.size w (akExcl req.accessKind)) :=
        Or.inr ⟨hr, hnb, rfl, rfl⟩
      exact ⟨_, _, step_of_primStep he (primStep_hart_live hl (Or.inl ⟨_, rfl, hev⟩))⟩
    | _ => exact hm.elim
  obtain ⟨c', es, hs⟩ := hstep
  refine ⟨c', ⟨es, hs⟩, ⟨es, hs⟩, fun x' pa' n' hp' => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := pending_unique hp hp'
  exact hnb

end Hart

/-! ### 3.5 A device's DMA write: an unblocked write is served

A live device task's step takes one of two arms of `devStep`.  The answer arm moves the task on to
the continuation; the blocked arm (`devBlocked`) keeps its program.  At a pending DMA write, one
whose guard answers a faithful move into RAM, the blocked arm is a blocking reservation over the
footprint (`anyReserve`), and the answer arm takes the write when there is none.  So the task's
step at an unblocked write is served, as for a hart's access in section 2. -/

namespace Dma

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState} {es : List Obs} {d : DevId} {tid : TaskId}

/-- At a pending DMA write that is not blocked, every real step of the thread at `i` serves it:
the task moves on to the continuation, the write goes to memory and the device takes the guard's
new state.  The no-op arm needs the guard to fail or the footprint outside RAM, and the blocked
arm needs a reservation or an unfaithful move. -/
theorem served_of_unblocked {pa : PAddr} {n : Nat} (hp : pending i d tid c pa n)
    (hnb : ¬ blocked c.2.m pa n) (hs : ThreadStep i c es c') :
    ∃ e g w k v s', c.1[i]? = some (.dev e d tid (.op (.dmaWrite g pa n w) k)) ∧
      c'.1[i]? = some (.dev e d tid (k v)) ∧ g (c.2.m.devs.st d) = some s' ∧
      c'.2 = { c.2 with m := (c.2.m.storeDma pa n w).setDev d s' } := by
  obtain ⟨g, w, ⟨k, e, he, hl⟩, ⟨s', hg, hok⟩, hr⟩ := hp
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he1 hp =>
    dsimp only at he hg hok hl hnb ⊢
    rw [he] at he1
    obtain rfl := Option.some.inj he1
    have hc'i : (tp.set i e₂ ++ efs)[i]? = some e₂ := getElem?_set_append he
    rcases primStep_dev_inv hp with ⟨-, m', σ', rfl, hd, hg'⟩ | ⟨hnl, -⟩
    · simp only [devStep] at hd
      rcases hd with ⟨v, rfl, -, -, ⟨s'', hg'', -, -, -, rfl⟩ | ⟨hno, -⟩⟩ | ⟨hb, -⟩
      · exact ⟨e, g, w, k, v, s'', he, hc'i, hg'', hg'⟩
      · rcases hno with hno | hno
        · rw [hg] at hno
          cases hno
        · exact absurd hr hno
      · obtain ⟨-, hany | ⟨-, s'', hg'', hnok⟩⟩ := hb
        · exact absurd hany hnb
        · rw [hg] at hg''
          cases hg''
          exact absurd hok hnok
    · exact absurd hl hnl

variable {τ : Trace (Cfg Expr GState)}

/-- The task's miss, a refused attempt of its own: the task's trace step at a pending DMA write
that is blocked, or its stutter at a pending DMA write where it is stuck. -/
theorem miss_iff :
    ((action i d tid).own i).miss τ ↔ (∃ es, TraceStep i τ.now es τ.next.now) ∧
      ((∃ pa n', pending i d tid τ.now pa n' ∧ blocked τ.now.2.m pa n') ∨
        (enabled i d tid τ.now ∧ ¬ ∃ es, ThreadStep i τ.now es τ.next.now)) := by
  constructor
  · rintro ⟨⟨hs, hen⟩, hng⟩
    refine ⟨hs, ?_⟩
    by_cases hr : ∃ es, ThreadStep i τ.now es τ.next.now
    · exact Or.inl (Classical.byContradiction fun h =>
        hng ⟨hr, fun pa n' hp hb => h ⟨pa, n', hp, hb⟩⟩)
    · exact Or.inr ⟨hen, hr⟩
  · rintro ⟨hs, ⟨pa, n', hp, hb⟩ | ⟨hen, hr⟩⟩
    · exact ⟨⟨hs, ⟨pa, n', hp⟩⟩, fun hg => hg.2 pa n' hp hb⟩
    · exact ⟨⟨hs, hen⟩, fun hg => hr hg.1⟩

/-- The action's hit, by definition: the task's real step at a pending DMA write that is not
blocked.  Such a step is served (`served_of_unblocked`). -/
theorem hit_iff :
    ((action i d tid).enabledNow ∧ₜ (action i d tid).granted) τ ↔
      (∃ es, ThreadStep i τ.now es τ.next.now) ∧ enabled i d tid τ.now ∧
        ∀ pa n', pending i d tid τ.now pa n' → ¬ blocked τ.now.2.m pa n' :=
  ⟨fun ⟨hen, hs, hnb⟩ => ⟨hs, hen, hnb⟩, fun ⟨hs, hen, hnb⟩ => ⟨hen, hs, hnb⟩⟩

end Dma

/-! ### 3.6 Every grant changes the thread's own entry

A grant of each action changes the thread's own entry in the pool.  At a hart's or a task's
node, the program moves on to a continuation, and a continuation is never its node
(`Cycle.below_irrefl`, `Cycle.DevM.below_irrefl`).  At the boundary, the hart restarts with a
cycle that is not empty (`Cycle.riscvStep_impure`).  This is the law `grant_changes` of
Lantana's actions owned by threads (`MachCSL/Liveness/Owned.lean`): with it, another thread's
step, which leaves the entry in place, is never a grant.

The grants of `Tick` and `Arm` name the node, so they change the entry outright.  The other four
grants are the thread's step and a condition on the configuration, and such a step may keep the
entry where the action is not enabled: a corpse's self-loop, or a hart's blocked retry at another
event.  Their grants change the entry under the enabling condition, which is what the law asks. -/

namespace Cycle

variable {e : Nat} {x : CPU} {d : DevId} {tid : TaskId}

/-- A hart's entry changes when its program descends. -/
theorem hart_ne_of_below {m m' : SailM Unit} (hb : Below m' m) :
    (some (.hart e x m) : Option Expr) ≠ some (.hart e x m') := by
  intro heq
  cases heq
  exact below_irrefl _ hb

/-- A device task's entry changes when its program descends. -/
theorem dev_ne_of_below {m m' : DevProg d} (hb : DevM.Below m' m) :
    (some (.dev e d tid m) : Option Expr) ≠ some (.dev e d tid m') := by
  intro heq
  cases heq
  exact DevM.below_irrefl _ hb

end Cycle

namespace Tick

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState}

/-- A ticking restart changes the hart's entry: the restarted cycle is not empty
(`riscvStep_impure`). -/
theorem changes (h : grant i c c') : c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨-, e, x, ew, he, he'⟩ := h
  obtain ⟨k, hk⟩ := riscvStep_impure true ew
  rw [he, he', hk]
  intro heq
  cases heq

end Tick

namespace Arm

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState} {d : DevId} {node : DevProg d} {m b : Nat}

/-- An answer changes the root's entry: at a `choose` node the continuation is below the node
(`DevM.below_irrefl`), and at any other node there is no answer. -/
theorem changes (h : grant i d node m b c c') : c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨v, -, -, e, he, he'⟩ := h
  rw [he, he']
  cases node with
  | pure _ => simp [at?]
  | op o k =>
    cases o
    case choose => exact dev_ne_of_below (DevM.Below.cont .choose k v)
    all_goals simp [at?]

end Arm

namespace Fresh

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState} {t : Nat} {a : PAddr}

/-- At a plain load, the hart's step changes its entry.  The step takes the load, because a
blocked retry needs an exclusive read, and the continuation is below the load
(`Cycle.below_irrefl`). -/
theorem changes (h : enabled i t a c) (hg : grant i t a c c') : c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨⟨x, req, k, ⟨e, he, hl⟩, hp, -⟩, -⟩ := h
  obtain ⟨es, hs⟩ := hg.1
  obtain ⟨m', he', ⟨-, hst, -⟩ | ⟨hd, -⟩⟩ := step_hart hs he
  · rcases hst with ⟨v, rfl, -⟩ | ⟨hb, -⟩
    · rw [he, he']
      exact hart_ne_of_below (Below.cont _ k v)
    · rw [Hart.not_plain_of_excl hb.1] at hp
      exact absurd hp (by decide)
  · exact absurd hl hd

end Fresh

namespace Hart

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState}

/-- At a pending access, the grant changes the hart's entry: the step is an event step
(`moves_of_unblocked`), and the continuation is below the access (`Cycle.below_irrefl`). -/
theorem changes (h : enabled i c) (hg : grant i c c') : c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨x, pa, n, hp⟩ := h
  obtain ⟨es, hs⟩ := hg.1
  obtain ⟨e, o, k, v, he, he', -⟩ := moves_of_unblocked hp (hg.2 x pa n hp) hs
  rw [he, he']
  exact hart_ne_of_below (Below.cont _ k v)

end Hart

namespace Dev

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState} {d : DevId} {tid : TaskId}

/-- At an unblocked primitive, the task's step changes its entry: the step answers the primitive
(`answered`), and the continuation is below it (`Cycle.DevM.below_irrefl`). -/
theorem changes (h : enabled i d tid c) (hg : grant i d tid c c') : c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨es, hs⟩ := hg
  obtain ⟨e, o, k, v, he, he'⟩ := answered h hs
  rw [he, he']
  exact dev_ne_of_below (DevM.Below.cont o k v)

end Dev

namespace Dma

open Cycle

variable {i : Nat} {c c' : Cfg Expr GState} {d : DevId} {tid : TaskId}

/-- At a pending DMA write, the grant changes the task's entry: the step serves the write
(`served_of_unblocked`), and the continuation is below it (`Cycle.DevM.below_irrefl`). -/
theorem changes (h : enabled i d tid c) (hg : grant i d tid c c') : c.1[i]? ≠ c'.1[i]? := by
  obtain ⟨pa, n, hp⟩ := h
  obtain ⟨es, hs⟩ := hg.1
  obtain ⟨e, g, w, k, v, -, he, he', -⟩ := served_of_unblocked hp (hg.2 pa n hp) hs
  rw [he, he']
  exact dev_ne_of_below (DevM.Below.cont _ k v)

end Dma

/-! ## 4. Every RAM byte keeps a history (`ramHist`)

A booted memory has a history at every RAM byte (the boot image covers RAM), and a step either
leaves the histories or pushes a store onto some (a hart's RAM store, a DMA write), so `ramHist`
holds along every behaviour from a booted state, which is what the memory reads of section 3
need.  A stutter changes nothing. -/

section RamHist

variable {j n m : Nat} {c c' : Cfg Expr GState} {es : List Obs} {τ : Trace (Cfg Expr GState)}

/-- A step's effect on the byte histories: none, or a store pushed onto the footprint. -/
def memMove (M M' : FlatMem) : Prop :=
  M' = M ∨ ∃ pa k w t ag, M' = M.writeBytes pa k w t ag

theorem ramHist_push {M : FlatMem} (h : ramHist M) (b : PAddr) (en : HEnt) :
    ramHist (M.push b en) := by
  intro a ha
  by_cases hab : a = b
  · subst hab
    exact ⟨en, _, FlatMem.push_get?_eq M a en⟩
  · rw [FlatMem.push_get?_ne M b a en hab]
    exact h a ha

theorem ramHist_writeBytes {M : FlatMem} (h : ramHist M) (pa : PAddr) (k : Nat)
    (w : BitVec (8 * k)) (t : Nat) (ag : Agent) : ramHist (M.writeBytes pa k w t ag) := by
  unfold FlatMem.writeBytes
  have key : ∀ (l : List Nat) (M : FlatMem), ramHist M →
      ramHist (l.foldl (fun (M : FlatMem) j =>
        M.push (pa + BitVec.ofNat 64 j) ⟨t, ag, nthByte w j⟩) M) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons j l ih => exact fun M h => ih _ (ramHist_push h _ _)
  exact key _ M h

theorem ramHist_of_memMove {M M' : FlatMem} (h : ramHist M) (hm : memMove M M') : ramHist M' := by
  rcases hm with rfl | ⟨pa, k, w, t, ag, rfl⟩
  · exact h
  · exact ramHist_writeBytes h pa k w t ag

/-- The boot image's memory has a history at every RAM byte. -/
theorem ramHist_boot : ramHist (imgFlat bootImage) := by
  intro a ha
  rw [imgFlat_get?, ite_eq_left ha, bootImage_get?, ite_eq_left ha]
  exact ⟨_, [], rfl⟩

theorem evStep_mem {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    {v : InstructionEffect.ret o} (h : evStep cpu o σ v σ') : memMove σ.mem σ'.mem := by
  cases o with
  | memRead req =>
    rcases h with ⟨-, w, ds', -, -, rfl⟩ | ⟨-, -, tvn, w, -, -, -, -, rfl⟩ |
      ⟨-, -, tvn, w, -, -, -, -, -, rfl⟩ | ⟨-, -, -, w, -, -, rfl⟩
    all_goals exact Or.inl rfl
  | memWrite req w a =>
    rcases h with ⟨-, ds', -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, _, _, _, rfl⟩
  | _ =>
    first
    | (obtain rfl := h; exact Or.inl rfl)
    | (obtain ⟨-, rfl⟩ := h; exact Or.inl rfl)

theorem blockedStep_mem {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    (h : blockedStep cpu o σ σ') : memMove σ.mem σ'.mem := by
  cases o with
  | memRead req =>
    obtain ⟨-, -, rfl⟩ := h
    exact Or.inl rfl
  | memWrite req w a =>
    obtain ⟨-, rfl⟩ := h
    split
    · exact Or.inl rfl
    · exact Or.inl (Mem.dropWindow_mem _ _)
  | _ => exact h.elim

theorem hartStep_mem {cpu : CPU} {m m' : SailM Unit} {σ σ' : MState}
    (h : hartStep cpu m σ m' σ') : memMove σ.mem σ'.mem := by
  unfold hartStep at h
  split at h
  · obtain ⟨-, -, -, rfl⟩ := h
    exact Or.inl (Mem.dropWindow_mem _ _)
  · exact h.elim
  · rcases h with ⟨v, -, hev⟩ | ⟨hb, -⟩
    · exact evStep_mem hev
    · exact blockedStep_mem hb
  · obtain ⟨-, -, rfl⟩ := h
    exact Or.inl rfl

theorem devOpStep_mem {gen : Nat} {d : DevId} {o : DevOp (DevSt d) (DevTask d)} {σ σ' : MState}
    {v : o.ret} {obs : List Obs} {efs : List Expr} (h : devOpStep gen d o σ v σ' obs efs) :
    memMove σ.mem σ'.mem := by
  cases o with
  | step g =>
    obtain ⟨s', os, -, -, rfl, -, -⟩ := h
    exact Or.inl rfl
  | get =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Or.inl rfl
  | choose =>
    obtain ⟨rfl, -, -⟩ := h
    exact Or.inl rfl
  | dmaRead pa n =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Or.inl rfl
  | dmaWrite g pa n w =>
    obtain ⟨-, -, ⟨s', -, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := h
    · exact Or.inr ⟨_, _, _, _, _, rfl⟩
    · exact Or.inl rfl
  | sample src =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Or.inl rfl
  | setPin cpu mmode b =>
    obtain ⟨-, -, rfl⟩ := h
    cases mmode <;> exact Or.inl rfl
  | fork t =>
    obtain ⟨-, -, rfl, -⟩ := h
    exact Or.inl rfl
  | join tid =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Or.inl rfl

theorem devStep_mem {gen : Nat} {d : DevId} {tid : TaskId} {m m' : DevProg d} {σ σ' : MState}
    {obs : List Obs} {efs : List Expr} (h : devStep gen d tid m σ obs m' σ' efs) :
    memMove σ.mem σ'.mem := by
  unfold devStep at h
  split at h
  · obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
    · exact Or.inl rfl
    · split <;> exact Or.inl rfl
  · rcases h with ⟨v, -, hop⟩ | ⟨-, -, rfl, -, -⟩
    · exact devOpStep_mem hop
    · exact Or.inl rfl

/-- Every real step keeps a history at every RAM byte: a power-on reloads the boot image, every
other step leaves the histories or pushes onto them. -/
theorem ramHist_step (hs : ThreadStep j c es c') (h : ramHist c.2.m.mem) : ramHist c'.2.m.mem := by
  cases hs with
  | @step tp g e₁ es e₂ g' efs he hp =>
    dsimp only at h ⊢
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, hst, rfl⟩ | ⟨-, -, -, rfl⟩⟩
      · exact ramHist_of_memMove h (hartStep_mem hst)
      · exact h
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, hst, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · exact ramHist_of_memMove h (devStep_mem hst)
      · exact h
    | power =>
      rcases primStep_power_inv hp with ⟨-, ⟨-, -, -, rfl⟩ | ⟨-, -, -, hb⟩⟩
      · exact h
      · rw [hb.2.2.1.1]
        exact ramHist_boot

/-- Along a behaviour, every RAM byte keeps a history.  A stutter changes nothing. -/
theorem ramHist_run (hrun : isBehavior τ) (hpos : τ.pos ≤ n) (h : ramHist (τ.seq n).2.m.mem)
    (hnm : n ≤ m) : ramHist (τ.seq m).2.m.mem := by
  induction hnm with
  | refl => exact h
  | @step m hnm ih =>
    obtain ⟨j, es, hs⟩ := Lantana.isBehavior_iff.mp hrun m (Nat.le_trans hpos hnm)
    rcases Cycle.traceStep_cases hs with hs | ⟨_, _, _, heq⟩
    · exact ramHist_step hs ih
    · rw [heq]
      exact ih

end RamHist

/-! ## 4b. Every reservation lies in RAM (`resvRam`)

The one step that takes a reservation is an exclusive read in RAM (`MState.afterExcl`, the served
arm of `evStep`); every other step keeps the reservations or drops one, and a power-on clears
them (`bootFacts`).  So `resvRam` holds along every behaviour from a booted state.  A blocking
reservation over a footprint then has a byte of it in RAM, so a footprint wholly on devices is
never blocked (`not_devBytes_of_blocked`), which keeps a blocked access pending along a run
(section 5, `Hart.enabled_until_hit`). -/

section ResvRam

variable {j n m : Nat} {c c' : Cfg Expr GState} {es : List Obs} {τ : Trace (Cfg Expr GState)}
  {σ σ' : MState}

/-- Every hart's reservation lies in RAM: every byte of its snapshot is a RAM byte. -/
def resvRam (σ : MState) : Prop :=
  ∀ (c : CPU) (r : Resv), σ.resv c = some r → ∀ a : PAddr, (r.snap[a]?).isSome → inRam a 1

/-- A byte that a written map has is the map's, or one of the footprint's. -/
theorem Mem.writeBytes_isSome {m : MachCSL.Mem} {pa : PAddr} {k : Nat} {w : BitVec (8 * k)}
    {a : PAddr} (h : ((m.writeBytes pa k w)[a]?).isSome) :
    (m[a]?).isSome ∨ ∃ i, i < k ∧ a = pa + BitVec.ofNat 64 i := by
  unfold MachCSL.Mem.writeBytes at h
  have key : ∀ (l : List Nat) (m : MachCSL.Mem),
      ((l.foldl (fun m i => m.insert (pa + BitVec.ofNat 64 i) (nthByte w i)) m)[a]?).isSome →
        (m[a]?).isSome ∨ ∃ i ∈ l, a = pa + BitVec.ofNat 64 i := by
    intro l
    induction l with
    | nil => exact fun _ h => Or.inl h
    | cons i l ih =>
      intro m h
      rcases ih _ h with h | ⟨i', hi', rfl⟩
      · rw [Std.ExtTreeMap.getElem?_insert] at h
        split at h
        · rename_i heq
          exact Or.inr ⟨i, List.mem_cons_self, ((Std.LawfulEqCmp.compare_eq_iff_eq).1 heq).symm⟩
        · exact Or.inl h
      · exact Or.inr ⟨i', List.mem_cons_of_mem _ hi', rfl⟩
  rcases key _ m h with h | ⟨i, hi, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, List.mem_range.1 hi, rfl⟩

/-- A step that keeps or drops reservations keeps `resvRam`. -/
theorem resvRam_of_sub (h : resvRam σ) (hs : ∀ c r, σ'.resv c = some r → σ.resv c = some r) :
    resvRam σ' :=
  fun c r hc => h c r (hs c r hc)

/-- A dropped entry has no reservation. -/
theorem resv_of_updCpu_none {resv : CPU → Option Resv} {cpu c : CPU} {r : Resv}
    (h : updCpu resv cpu none c = some r) : resv c = some r := by
  unfold updCpu at h
  split at h
  · cases h
  · exact h

theorem resvRam_dropResv (h : resvRam σ) (cpu : CPU) : resvRam (σ.dropResv cpu) :=
  resvRam_of_sub h fun _ _ hc => resv_of_updCpu_none hc

theorem resvRam_dropWindow (h : resvRam σ) (cpu : CPU) : resvRam (σ.dropWindow cpu) := by
  unfold MState.dropWindow
  split
  · split
    · exact h
    · exact resvRam_dropResv h cpu
  · exact h

/-- An exclusive read in RAM takes a reservation in RAM. -/
theorem resvRam_afterExcl (h : resvRam σ) {cpu : CPU} {pa : PAddr} {k : Nat}
    {w : BitVec (8 * k)} {acq : Bool} {kind : ResvKind} (hr : ramBytes pa k) :
    resvRam (σ.afterExcl cpu pa k w acq kind) := by
  intro c r hc a ha
  by_cases hcc : c = cpu
  · simp only [updCpu, hcc, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    rcases Mem.writeBytes_isSome (m := ∅) ha with ha | ⟨i, hi, rfl⟩
    · simp at ha
    · exact hr i hi
  · simp only [updCpu, hcc, ↓reduceIte] at hc
    exact h c r hc a ha

theorem evStep_resvRam {cpu : CPU} {o : InstructionEffect} {v : InstructionEffect.ret o}
    (h : evStep cpu o σ v σ') (hr : resvRam σ) : resvRam σ' := by
  cases o with
  | memRead req =>
    rcases h with ⟨-, w, ds', -, -, rfl⟩ | ⟨-, -, tvn, w, -, -, -, -, rfl⟩ |
      ⟨-, -, tvn, w, -, -, -, -, -, rfl⟩ | ⟨hram, -, -, w, -, -, rfl⟩
    · exact hr
    · exact hr
    · exact hr
    · exact resvRam_afterExcl hr hram
  | memWrite req w a =>
    rcases h with ⟨-, ds', -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact hr
    · exact resvRam_of_sub hr fun _ _ hc => resv_of_updCpu_none hc
  | _ =>
    first
    | (obtain rfl := h; exact hr)
    | (obtain ⟨-, rfl⟩ := h; exact hr)

theorem blockedStep_resvRam {cpu : CPU} {o : InstructionEffect} (h : blockedStep cpu o σ σ')
    (hr : resvRam σ) : resvRam σ' := by
  cases o with
  | memRead req =>
    obtain ⟨-, -, rfl⟩ := h
    exact resvRam_dropResv hr cpu
  | memWrite req w a =>
    obtain ⟨-, rfl⟩ := h
    split
    · exact hr
    · exact resvRam_dropWindow hr cpu
  | _ => exact h.elim

theorem hartStep_resvRam {cpu : CPU} {m m' : SailM Unit} (h : hartStep cpu m σ m' σ')
    (hr : resvRam σ) : resvRam σ' := by
  unfold hartStep at h
  split at h
  · obtain ⟨-, -, -, rfl⟩ := h
    exact resvRam_dropWindow hr cpu
  · exact h.elim
  · rcases h with ⟨v, -, hev⟩ | ⟨hb, -⟩
    · exact evStep_resvRam hev hr
    · exact blockedStep_resvRam hb hr
  · obtain ⟨-, -, rfl⟩ := h
    exact hr

theorem devOpStep_resvRam {gen : Nat} {d : DevId} {o : DevOp (DevSt d) (DevTask d)} {v : o.ret}
    {obs : List Obs} {efs : List Expr} (h : devOpStep gen d o σ v σ' obs efs) (hr : resvRam σ) :
    resvRam σ' := by
  cases o with
  | step g =>
    obtain ⟨s', os, -, -, rfl, -, -⟩ := h
    exact hr
  | get =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact hr
  | choose =>
    obtain ⟨rfl, -, -⟩ := h
    exact hr
  | dmaRead pa n =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact hr
  | dmaWrite g pa n w =>
    obtain ⟨-, -, ⟨s', -, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := h
    · exact hr
    · exact hr
  | sample src =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact hr
  | setPin cpu mmode b =>
    obtain ⟨-, -, rfl⟩ := h
    cases mmode <;> exact hr
  | fork t =>
    obtain ⟨-, -, rfl, -⟩ := h
    exact hr
  | join tid =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact hr

theorem devStep_resvRam {gen : Nat} {d : DevId} {tid : TaskId} {m m' : DevProg d}
    {obs : List Obs} {efs : List Expr} (h : devStep gen d tid m σ obs m' σ' efs)
    (hr : resvRam σ) : resvRam σ' := by
  unfold devStep at h
  split at h
  · obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
    · exact hr
    · split <;> exact hr
  · rcases h with ⟨v, -, hop⟩ | ⟨-, -, rfl, -, -⟩
    · exact devOpStep_resvRam hop hr
    · exact hr

/-- A booted machine holds no reservation. -/
theorem resvRam_boot (h : bootFacts σ) : resvRam σ := by
  intro c r hc
  rw [(h.2.2.1 c).2.2.2] at hc
  cases hc

/-- Every real step keeps every reservation in RAM. -/
theorem resvRam_step (hs : ThreadStep j c es c') (h : resvRam c.2.m) : resvRam c'.2.m := by
  cases hs with
  | @step tp g e₁ es e₂ g' efs he hp =>
    dsimp only at h ⊢
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, hst, rfl⟩ | ⟨-, -, -, rfl⟩⟩
      · exact hartStep_resvRam hst h
      · exact h
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, hst, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · exact devStep_resvRam hst h
      · exact h
    | power =>
      rcases primStep_power_inv hp with ⟨-, ⟨-, -, -, rfl⟩ | ⟨-, -, -, hb⟩⟩
      · exact h
      · exact resvRam_boot hb.2.2.1

/-- Along a behaviour, every reservation stays in RAM.  A stutter changes nothing. -/
theorem resvRam_run (hrun : isBehavior τ) (hpos : τ.pos ≤ n) (h : resvRam (τ.seq n).2.m)
    (hnm : n ≤ m) : resvRam (τ.seq m).2.m := by
  induction hnm with
  | refl => exact h
  | @step m hnm ih =>
    obtain ⟨j, es, hs⟩ := Lantana.isBehavior_iff.mp hrun m (Nat.le_trans hpos hnm)
    rcases Cycle.traceStep_cases hs with hs | ⟨_, _, _, heq⟩
    · exact resvRam_step hs ih
    · rw [heq]
      exact ih

/-- Where every reservation lies in RAM, a blocked footprint is not wholly on devices: the block
is a reservation over one of its bytes, a RAM byte. -/
theorem not_devBytes_of_blocked {x : CPU} {pa : PAddr} {k : Nat} (h : resvRam σ)
    (hb : Hart.blocked σ x pa k) : ¬ devBytes pa k := by
  obtain ⟨c, -, r, hr, -, i, hi, hs⟩ := hb
  intro hd
  have h1 := hd i hi
  rw [Mem.devAddr_false_of_inRam (h c r hr _ hs)] at h1
  exact absurd h1 (by decide)

end ResvRam

/-! ## 5. Harts progress in response form

The statements of the plan are per era: every component is `□(T → ◇(B ∨ off))`.  A power cut
while an access is pending ends the hart's generation, and the hart never attempts again, so
the strong fairness of the action holds vacuously from there while "the access is eventually
served" fails.  The exact correspondence is therefore with the response form relativised to
the era (`ProgressOrCut`); the unrelativised Progress Axiom follows on a behaviour where the
thread, once active, stays active.  A stutter of a stuck hart keeps its access pending, like a
blocked retry.  The theorems from strong fairness hold on a behaviour from a state whose
reservations lie in RAM (`resvRam`, true of a booted state, `resvRam_boot`): a pending access may
lie on devices since 2026-12-02 (`Hart.pending`), and a blocked access on devices could leave by
the device arm without a hit; where every reservation lies in RAM no such access is blocked. -/

namespace Era

variable {i j : Nat} {c c' : Cfg Expr GState} {es : List Obs}

/-- A step that keeps the thread at `i` active is not a cut: if it is the power thread's, the
thread at `i` was not active before it. -/
theorem not_power_of_live (hs : ThreadStep j c es c') (hl : c.Active i) (hl' : c'.Active i) :
    c.1[j]? ≠ some .power := by
  intro hpj
  have h1 := power_kills hs hpj hl
  obtain ⟨e, hg, -, hgen⟩ := active_gen hl
  obtain ⟨e', hg', -, hgen'⟩ := active_gen hl'
  rw [genAt_step hs hg] at hg'
  obtain rfl := Option.some.inj hg'
  omega

end Era

namespace Hart

open Cycle

variable {i n : Nat} {τ : Trace (Cfg Expr GState)}

/-- The Progress Axiom relativised to the era (`□(T → ◇(B ∨ off))`): every pending access is
eventually served, or the hart is eventually not active (its generation ended by a power
cut). -/
def ProgressOrCut (i : Nat) : TrProp (Cfg Expr GState) :=
  (action i).enabledNow ⇝ₜ (((action i).enabledNow ∧ₜ (action i).granted) ∨ₜ Lantana.inactive i)

/-- A pending access stays pending until it is served, as long as the hart is active: another
thread's real step is not a cut (the hart stays active) and keeps the access (`stable`); the
hart's own real step that is not a hit is a step at a blocked access, which keeps it pending
(`pending_of_blocked`: the footprint is not on devices, since every reservation lies in RAM along
the run, `resvRam_run`); a stutter changes nothing. -/
theorem enabled_until_hit (hrun : isBehavior τ) (hpos : τ.pos ≤ n)
    (hen : enabled i (τ.seq n)) (hres : resvRam (τ.seq n).2.m) {k : Nat} (hnk : n ≤ k)
    (hno : ∀ m, n ≤ m → m < k →
      ¬ ((action i).enabledNow ∧ₜ (action i).granted) { τ with pos := m })
    (hlive : ∀ m, n ≤ m → m ≤ k → (τ.seq m).Active i) : enabled i (τ.seq k) := by
  induction hnk with
  | refl => exact hen
  | @step k hnk ih =>
    have hk := ih (fun m h1 h2 => hno m h1 (Nat.lt_succ_of_lt h2))
      (fun m h1 h2 => hlive m h1 (Nat.le_succ_of_le h2))
    obtain ⟨j, es, hs⟩ := Lantana.isBehavior_iff.mp hrun k (Nat.le_trans hpos hnk)
    rcases traceStep_cases hs with hs | ⟨_, _, _, heq⟩
    · by_cases hji : j = i
      · subst hji
        obtain ⟨x, pa, n', hp⟩ := hk
        by_cases hb : blocked (τ.seq k).2.m x pa n'
        · exact enabled_of_blocked_step hp hb
            (not_devBytes_of_blocked (resvRam_run hrun hpos hres hnk) hb) hs
        · exact absurd ⟨⟨x, pa, n', hp⟩, ⟨es, hs⟩, fun x' pa' n'' hp' => by
            obtain ⟨rfl, rfl, rfl⟩ := pending_unique hp hp'
            exact hb⟩ (hno k hnk (Nat.lt_succ_self k))
      · have hnp : ∀ e, (τ.seq k).1[j]? = some e → e ≠ .power := by
          rintro e he rfl
          exact Era.not_power_of_live hs (hlive k hnk (Nat.le_succ k))
            (hlive (k + 1) (Nat.le_succ_of_le hnk) (Nat.le_refl _)) he
        exact stable hji hs hnp hk
    · show enabled i (τ.seq (k + 1))
      rw [heq]
      exact hk

/-- Strong fairness gives the era-relativised response, on any behaviour: if a pending access
were never served while the hart stays active, it would stay pending for ever, and strong
fairness would serve it.  No fair-scheduling hypothesis is needed: the hits strong fairness
provides are the thread's own steps, since a grant contains the step (`ownGrant`).  The
behaviour starts from a state whose reservations lie in RAM. -/
theorem progressOrCut_of_strongFair (hrun : isBehavior τ) (hres : resvRam (τ.seq τ.pos).2.m)
    (h : (action i).strongFair τ) : ProgressOrCut i τ := by
  refine TrProp.leadsTo_iff.mpr fun n hn hen => ?_
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ m, n ≤ m →
      ¬ ((action i).enabledNow ∧ₜ (action i).granted) { τ with pos := m } ∧
        (τ.seq m).Active i :=
    fun m hm => ⟨fun hh => hno ⟨m, hm, Or.inl hh⟩,
      Classical.byContradiction fun hd => hno ⟨m, hm, Or.inr hd⟩⟩
  have hall : ∀ k, n ≤ k → enabled i (τ.seq k) := fun k hk =>
    enabled_until_hit hrun hn hen (resvRam_run hrun (Nat.le_refl _) hres hn) hk
      (fun m h1 _ => (hno' m h1).1) (fun m h1 _ => (hno' m h1).2)
  obtain ⟨m, hm, hhit⟩ := TrProp.always_eventually_iff.mp
    (h (TrProp.always_eventually_iff.mpr fun N hN =>
      ⟨max N n, Nat.le_max_left _ _, hall _ (Nat.le_max_right _ _)⟩)) n hn
  exact (hno' m hm).1 hhit

/-- The era-relativised response gives strong fairness back, on any behaviour: a hart that is
pending infinitely often is active infinitely often, so it never stops being active (activity is
convex), and each pending position is followed by a hit. -/
theorem strongFair_of_progressOrCut (hrun : isBehavior τ) (h : ProgressOrCut i τ) :
    (action i).strongFair τ := by
  intro hA
  refine TrProp.always_eventually_iff.mpr fun N hN => ?_
  obtain ⟨n, hn, hen⟩ := TrProp.always_eventually_iff.mp hA N hN
  obtain ⟨m, hm, hhit | hd⟩ := TrProp.leadsTo_iff.mp h n (Nat.le_trans hN hn) hen
  · exact ⟨m, Nat.le_trans hn hm, hhit⟩
  · obtain ⟨n', hn', hen'⟩ := TrProp.always_eventually_iff.mp hA m
      (Nat.le_trans hN (Nat.le_trans hn hm))
    exact absurd (Era.active_between hrun (Nat.le_trans hN hn) (live hen) (live hen') hm hn') hd

/-- Strong fairness of harts progress is the era-relativised Progress Axiom, on every
behaviour from a state whose reservations lie in RAM. -/
theorem strongFair_iff_progressOrCut (hrun : isBehavior τ) (hres : resvRam (τ.seq τ.pos).2.m) :
    (action i).strongFair τ ↔ ProgressOrCut i τ :=
  ⟨progressOrCut_of_strongFair hrun hres, strongFair_of_progressOrCut hrun⟩

/-- The cut, first half: once the hart has stopped being active after being pending, strong
fairness holds vacuously (it is never pending again). -/
theorem strongFair_of_dead {m : Nat} (hrun : isBehavior τ) (hpos : τ.pos ≤ n)
    (hen : enabled i (τ.seq n)) (hnm : n ≤ m) (hd : ¬ (τ.seq m).Active i) :
    (action i).strongFair τ := by
  intro hA
  obtain ⟨k, hk, hAk⟩ := TrProp.always_eventually_iff.mp hA m (Nat.le_trans hpos hnm)
  exact absurd (live hAk) (Era.dead_forever (τ := τ) hrun hpos (live hen) hnm hd hk)

/-- The cut, second half: a pending access cut off by the hart's death before it is served is
never served, so the unrelativised Progress Axiom fails on that behaviour. -/
theorem not_progressAxiom_of_cut {m : Nat} (hrun : isBehavior τ) (hpos : τ.pos ≤ n)
    (hen : enabled i (τ.seq n)) (hnm : n ≤ m)
    (hno : ∀ k, n ≤ k → k < m →
      ¬ ((action i).enabledNow ∧ₜ (action i).granted) { τ with pos := k })
    (hd : ¬ (τ.seq m).Active i) : ¬ ProgressAxiom i τ := by
  intro hp
  obtain ⟨k, hk, hhit⟩ := TrProp.leadsTo_iff.mp hp n hpos hen
  rcases Nat.lt_or_ge k m with hkm | hkm
  · exact hno k hk hkm hhit
  · exact Era.dead_forever (τ := τ) hrun hpos (live hen) hnm hd hkm (live hhit.1)

/-- On a behaviour from a state whose reservations lie in RAM, where the thread at `i`, once
active, stays active (no cut ends its generation), strong fairness gives the Progress Axiom in
response form. -/
theorem response_of_strongFair (hrun : isBehavior τ) (hres : resvRam (τ.seq τ.pos).2.m)
    (hstay : ∀ k, τ.pos ≤ k → (τ.seq k).Active i → (τ.seq (k + 1)).Active i)
    (h : (action i).strongFair τ) : ProgressAxiom i τ := by
  refine TrProp.leadsTo_iff.mpr fun n hn hen => ?_
  obtain ⟨m, hm, hhit | hd⟩ :=
    TrProp.leadsTo_iff.mp (progressOrCut_of_strongFair hrun hres h) n hn hen
  · exact ⟨m, hm, hhit⟩
  · refine absurd ?_ hd
    have key : ∀ d, (τ.seq (n + d)).Active i := by
      intro d
      induction d with
      | zero => exact live hen
      | succ d ih => exact hstay _ (Nat.le_trans hn (Nat.le_add_right n d)) ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact key d

/-- On a behaviour from a state whose reservations lie in RAM, where the thread at `i`, once
active, stays active, strong fairness of harts progress is the Progress Axiom in response form.
Without the second hypothesis the two differ exactly by the power cut
(`strongFair_iff_progressOrCut`). -/
theorem strongFair_iff_response (hrun : isBehavior τ) (hres : resvRam (τ.seq τ.pos).2.m)
    (hstay : ∀ k, τ.pos ≤ k → (τ.seq k).Active i → (τ.seq (k + 1)).Active i) :
    (action i).strongFair τ ↔ ProgressAxiom i τ :=
  ⟨response_of_strongFair hrun hres hstay, Action.strongFair_of_response τ⟩

end Hart

end Fairness
