import MachCSL.Lang
import Lantana.Temporal
import Lantana.ProgramLogic.Configuration
import MachCSL.Liveness.ForLantana

/-! # MachCSL's threads and fairness assumptions, on Lantana's theory

This file states MachCSL's runs and the seven actions of the liveness proof in Lantana's theory
of fairness and trace properties, the one such theory under xv6.  The configurations are
`Lantana.Cfg Expr GState`, a thread's step is `Lantana.ThreadStep`, and a run is a
`Lantana.Trace` of configurations that is a behaviour (`Lantana.isBehavior`).  Each action is a
`Lantana.Fairness.Action`: its strong fairness is `Action.strongFair`, a thread's view of it is
`Action.own`, and the lemmas about both are Lantana's.  What this file adds is MachCSL's own:
which threads are crashed, the facts of its eras and of its memory, the threads' shapes, and the
enabling condition and the grant of each action.  The general lemmas that Lantana lacks are in
`MachCSL/Liveness/ForLantana.lean`.

In Lantana a stuck thread stutters: its trace step leaves the configuration as it is.  A hart can
be stuck, at a Sail error or at a choice among no answers.  So the facts about one step below are
about a thread's real step (`ThreadStep`), and the facts about a run hold across a stutter.

Six of the actions are assumptions, the strong fairness hypotheses of the liveness proof: fair
scheduling, `Tick`, `Arm`, `Fresh`, `Hart` and `Dma`.  The seventh, `Dev`, is derived: its grant
is certain at the task's attempts, and its fairness is a theorem.  Every enabling condition but
scheduling's states the thread's shape through the two relations of section 4; scheduling's is
activity itself.  Every grant is the thread's real step plus the decision the environment makes
at it: a condition on the machine state before the step for an arbitration (`Hart`, `Dma`),
nothing more for a gate (`Dev`), and the value chosen for a choice (`Fresh`: the view, read off
the floor afterwards; `Tick`, `Arm`: the tick or the answer, which the model records only in the
restarted program, so `restart` and `answer` name that program).  What the step does to the
thread is a lemma (`Cycle.lean`), never part of a grant.

**Map of the file.**

1. The crashed threads (`instCrash`): a hart or a device thread whose generation is not live,
   and the power thread always.  A thread is then active (`Lantana.Cfg.Active`) exactly when it
   is a hart or a device thread of a live generation (`Era.active_iff`).
2. `Era`, generations and the power thread.  Persistence of an enabling condition that is an
   active thread's and is stable under every thread's step but the power thread's
   (`persists_of_liveStable`), or under the steps that meet a side condition
   (`persists_of_liveStableUnder`, for a gate another thread can close).  Activity is convex
   along a run, because the era rank never goes down (`active_between`, `dead_forever`).
3. `Mem`, the store order and the coherence floors: no step but a power-on lowers the top of the
   store order (`Mem.top_mono`) or a coherence floor (`Mem.coh_mono`).
4. The thread's shape: a live hart running a program (`hartAt`) and a live device task running
   a program (`taskAt`), each an active thread's and stable under every other thread's step but
   the power thread's.
5. The actions.  `Tick`, `Arm`, `Fresh` and `Hart` each give `enabled`, `grant` and `action`,
   and prove `ownGrant`, `live`, `stable` and `persists`; `Hart` also states the Progress Axiom
   in response form.  Then the device tasks: `Dev`, a task at a gate, which can always step
   (`reducible`) and is answered when it does (`answered`), so its grant is certain at its
   attempts (`certain`); and `Dma`, a DMA write under a reservation, an action like `Hart` whose
   persistence is a protocol property.  Last, fair scheduling, which is Lantana's
   `fairScheduling`: the power thread is never active (`Sched.not_active_power`), and activity
   is stable, persists and is convex (`Sched.stable`, `persists`, `convex`).

**Names.**  Every action but scheduling uses the same names: `enabled`, `grant`, `action`,
`ownGrant`, `live`; the four of section 5.1 to 5.4 add `stable` and `persists`.  The choices name
their transition: `Tick.restart` (the hart's step from its boundary with a tick) and `Arm.answer`
(the root's step to an answer).  The others name the shape their condition is about:
`Fresh.atLoad` (a hart at a plain load), `Hart.pending` (a hart at a pending access),
`Dma.atWrite` and `Dma.pending` (a task at a DMA write, and at a pending one).  The two
arbitrations, `Hart` and `Dma`, name their condition `blocked`.

**History.**  The file was the probe `local-plan/liveness/probes/Fairness.lean` until 2026-11-05
(lane `xv6-liveness-now`).  In November 2026 it was layered on xv6's own copy of a general theory
of fairness, `FairnessTheory.lean` (lanes `fairness-layers`, `fairness-split`, `fairness-ag`,
`fairness-shape`, `fairness-sched`).  On 2026-12-01 (lane `mach-toy`, task L1) it moved onto
Lantana's theory, and xv6's copy was deleted.  Nothing in the trusted base imports this directory
(`MachCSL/Liveness/`); it is built by `lake build MachCSL` and checked by CI like every module of
the library.
-/

namespace Fairness

open MachCSL Sail Sail.ArchSem LeanRV64D
open Lantana (Cfg ThreadStep TraceStep Trace TrProp isBehavior stepOfInfOften)
open Lantana.Fairness (Action)
open scoped Lantana.TrProp

/-! ## 1. The crashed threads

A language tells Lantana which of its threads are crashed (`Lantana.Crash`), and Lantana's
activity is then fixed: a thread is active when it is in the pool, not a value and not crashed
(`Lantana.Cfg.Active`).  MachCSL has no values.  A hart or a device thread is crashed when its
generation is not live, and the power thread always, so that fair scheduling asks nothing of
it. -/

/-- MachCSL's crashed threads: a hart or a device thread whose generation is not live, and the
power thread always. -/
instance instCrash : Lantana.Crash Expr GState Obs Val where
  crashed e g := match e with
    | .hart gen _ _ => ¬ threadLive g gen
    | .dev gen _ _ _ => ¬ threadLive g gen
    | .power => True
  crashed_not_val _ := rfl

namespace Era

/-- The thread at `i` is active exactly when it is a hart or a device thread of a live
generation. -/
theorem active_iff {i : Nat} {c : Cfg Expr GState} :
    c.Active i ↔ ∃ e,
      ((∃ x m, c.1[i]? = some (.hart e x m)) ∨ (∃ d tid m, c.1[i]? = some (.dev e d tid m))) ∧
      threadLive c.2 e := by
  constructor
  · rintro ⟨ex, he, -, hc⟩
    cases ex with
    | hart e x m => exact ⟨e, .inl ⟨x, m, he⟩, Classical.byContradiction fun hl => hc hl⟩
    | dev e d tid m => exact ⟨e, .inr ⟨d, tid, m, he⟩, Classical.byContradiction fun hl => hc hl⟩
    | power => exact absurd trivial hc
  · rintro ⟨e, ⟨x, m, he⟩ | ⟨d, tid, m, he⟩, hl⟩
    · exact ⟨_, he, rfl, fun hc => hc hl⟩
    · exact ⟨_, he, rfl, fun hc => hc hl⟩

end Era

/-! ## 2. Eras and generations (`Era`)

MachCSL has no values: a thread never finishes, and what ends its attempts is the end of its
era.  Every enabling condition of the actions is an active thread's, and is stable under the
steps of every thread but the power thread.  The power thread breaks stability only by a cut,
which bumps the generation and so falsifies the condition for ever.  That gives persistence
(`Lantana.Fairness.Action.persists`), the hypothesis under which a thread's view of an action
gives back its strong fairness.  Activity itself is convex along a run: a thread active at two
positions is active in between (`active_between`), so fair scheduling is weak fairness. -/

namespace Era

variable {i j : Nat} {c c' : Cfg Expr GState} {es : List Obs} {τ : Trace (Cfg Expr GState)}

/-- Stability under the real steps of every thread but the power thread. -/
def StableExceptPower (i : Nat) (A : Cfg Expr GState → Prop) : Prop :=
  ∀ {j : Nat} {c c' : Cfg Expr GState} {es : List Obs}, j ≠ i → ThreadStep j c es c' →
    (∀ e, c.1[j]? = some e → e ≠ .power) → A c → A c'

/-- Stability under the real steps of every thread but the power thread that meet the side
condition `P` on the configurations before and after the step.  The form a gate that another
thread can close takes: `P` excludes the closing transitions (`MachCSL/Liveness/Gates.lean`). -/
def StableExceptPowerUnder (i : Nat) (P : Cfg Expr GState → Cfg Expr GState → Prop)
    (A : Cfg Expr GState → Prop) : Prop :=
  ∀ {j : Nat} {c c' : Cfg Expr GState} {es : List Obs}, j ≠ i → ThreadStep j c es c' →
    (∀ e, c.1[j]? = some e → e ≠ .power) → P c c' → A c → A c'

/-- Stability outright is stability under any side condition. -/
theorem stableExceptPowerUnder_of_stable {A : Cfg Expr GState → Prop}
    (P : Cfg Expr GState → Cfg Expr GState → Prop) (hstab : StableExceptPower i A) :
    StableExceptPowerUnder i P A :=
  fun hji hs hnp _ hA => hstab hji hs hnp hA

/-- A step of a thread that is not the power thread keeps the generation and the power bit. -/
theorem genPow_of_step (hs : ThreadStep j c es c') (hnp : ∀ e, c.1[j]? = some e → e ≠ .power) :
    c'.2.gen = c.2.gen ∧ c'.2.pow = c.2.pow := by
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hp =>
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ <;>
        exact ⟨rfl, rfl⟩
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;>
        exact ⟨rfl, rfl⟩
    | power => exact absurd rfl (hnp _ he)

/-- A step of a thread that is not the power thread keeps every generation's liveness. -/
theorem threadLive_of_step (hs : ThreadStep j c es c')
    (hnp : ∀ e, c.1[j]? = some e → e ≠ .power) (gen : Nat) :
    threadLive c'.2 gen ↔ threadLive c.2 gen := by
  obtain ⟨hg, hp⟩ := genPow_of_step hs hnp
  unfold threadLive
  rw [hg, hp]

/-- The generation never goes down. -/
theorem gen_mono (hs : ThreadStep j c es c') : c.2.gen ≤ c'.2.gen := by
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hp =>
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ <;>
        exact Nat.le_refl _
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;>
        exact Nat.le_refl _
    | power =>
      rcases primStep_power_inv hp with ⟨-, ⟨-, -, -, rfl⟩ | ⟨-, -, -, hb⟩⟩
      · exact Nat.le_succ _
      · exact Nat.le_of_eq hb.1.symm

/-- The generation an expression carries. -/
def Expr.gen? : Expr → Option Nat
  | .hart e _ _ => some e
  | .dev e _ _ _ => some e
  | .power => none

/-- The generation of the thread at `i`. -/
def genAt (i : Nat) (c : Cfg Expr GState) : Option Nat := (c.1[i]?).bind Expr.gen?

/-- A step keeps the generation recorded at every position of the pool. -/
theorem genAt_step {e : Nat} (hs : ThreadStep j c es c') (hg : genAt i c = some e) :
    genAt i c' = some e := by
  by_cases hji : j = i
  · subst hji
    cases hs with
    | @step tp σ e₁ es e₂ σ₂ efs he hp =>
      have hi : j < tp.length := (List.getElem?_eq_some_iff.1 he).1
      have hc' : (tp.set j e₂ ++ efs)[j]? = some e₂ := by
        rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_self hi]
      unfold genAt at hg ⊢
      simp only [he, Option.bind_some] at hg
      simp only [hc', Option.bind_some]
      cases e₁ with
      | hart gen cpu m =>
        rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', rfl, -, -⟩ | ⟨-, -, rfl, -⟩⟩ <;>
          exact hg
      | dev gen d tid m =>
        rcases primStep_dev_inv hp with ⟨-, m', σ', rfl, -, -⟩ | ⟨-, -, -, rfl, -⟩ <;> exact hg
      | power => simp [Expr.gen?] at hg
  · unfold genAt at hg ⊢
    cases hc : c.1[i]? with
    | none => simp [hc] at hg
    | some ex =>
      rw [hc] at hg
      rw [Lantana.ThreadStep.get?_ne hs hji hc]
      exact hg

/-- The generation never goes down along a behaviour. -/
theorem gen_mono_run (hrun : isBehavior τ) {n m : Nat} (hpos : τ.pos ≤ n) (hnm : n ≤ m) :
    (τ.seq n).2.gen ≤ (τ.seq m).2.gen := by
  induction hnm with
  | refl => exact Nat.le_refl _
  | @step m hnm ih =>
    obtain ⟨j, es, hs⟩ := Lantana.isBehavior_iff.mp hrun m (Nat.le_trans hpos hnm)
    have h : (τ.seq m).2.gen ≤ (τ.seq (m + 1)).2.gen := by
      rcases hs with hs | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
      · exact gen_mono hs
      · simp only [h, Nat.le_refl]
      · simp only [h, Nat.le_refl]
    exact Nat.le_trans ih h

/-- The generation recorded at a position of the pool stays along a behaviour. -/
theorem genAt_run (hrun : isBehavior τ) {e n m : Nat} (hpos : τ.pos ≤ n) (hnm : n ≤ m)
    (hg : genAt i (τ.seq n) = some e) : genAt i (τ.seq m) = some e := by
  induction hnm with
  | refl => exact hg
  | @step m hnm ih =>
    obtain ⟨j, es, hs⟩ := Lantana.isBehavior_iff.mp hrun m (Nat.le_trans hpos hnm)
    have h : genAt i (τ.seq (m + 1)) = some e := by
      rcases hs with hs | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
      · exact genAt_step hs ih
      · rw [h]; exact ih
      · rw [h]; exact ih
    exact h

/-- An active thread carries the current generation, and the power is on. -/
theorem active_gen (h : c.Active i) :
    ∃ e, genAt i c = some e ∧ c.2.pow = true ∧ c.2.gen = e := by
  obtain ⟨e, hx | hd, hl⟩ := active_iff.mp h
  · obtain ⟨x, m, hx⟩ := hx
    exact ⟨e, by simp [genAt, hx, Expr.gen?], hl.1, hl.2⟩
  · obtain ⟨d, tid, m, hd⟩ := hd
    exact ⟨e, by simp [genAt, hd, Expr.gen?], hl.1, hl.2⟩

/-- A step of the power thread while the thread at `i` is active is a cut: it bumps the
generation. -/
theorem power_kills (hs : ThreadStep j c es c') (hpj : c.1[j]? = some .power)
    (hl : c.Active i) : c'.2.gen = c.2.gen + 1 := by
  obtain ⟨_, -, hpow, -⟩ := active_gen hl
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hp =>
    have he₁ : e₁ = .power := Option.some.inj (he.symm.trans hpj)
    subst he₁
    rcases primStep_power_inv hp with ⟨-, ⟨-, -, -, rfl⟩ | ⟨hoff, -, -, -⟩⟩
    · rfl
    · exact absurd hpow (by simpa using hoff)

/-- Persistence along a behaviour, for an enabling condition that is an active thread's and is
stable under every real step but the power thread's that meets the side condition `P`, on a
behaviour where every step meets `P`.  Where the condition holds, the thread steps, or another
thread steps or stutters and the condition still holds, or the power thread cuts the era and the
condition never holds again. -/
theorem persists_of_liveStableUnder {a : Action (Cfg Expr GState)}
    {P : Cfg Expr GState → Cfg Expr GState → Prop} (hlive : ∀ c, a.enabled c → c.Active i)
    (hstab : StableExceptPowerUnder i P a.enabled) :
    (isBehavior ∧ₜ □ₜ TrProp.step P) ⊆ a.persists i := by
  rintro τ ⟨hrun, hP⟩ n hn hA
  have hA : a.enabled (τ.seq n) := hA
  obtain ⟨j, hs⟩ := Lantana.isBehavior_iff.mp hrun n hn
  by_cases hji : j = i
  · subst hji
    exact Or.inl hs
  obtain ⟨es, hs⟩ := hs
  rcases hs with hs | ⟨-, ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩⟩
  · by_cases hpw : (τ.seq n).1[j]? = some .power
    · refine Or.inr (Or.inr fun m hnm hAm => ?_)
      change n + 1 ≤ m at hnm
      have hAm : a.enabled (τ.seq m) := hAm
      obtain ⟨e, hg, -, hgen⟩ := active_gen (hlive _ hA)
      obtain ⟨e', hg', -, hgen'⟩ := active_gen (hlive _ hAm)
      have hge : genAt i (τ.seq m) = some e := genAt_run hrun hn (by omega) hg
      rw [hg'] at hge
      obtain rfl := Option.some.inj hge
      have h1 := power_kills hs hpw (hlive _ hA)
      have h2 := gen_mono_run hrun (n := n + 1) (m := m) (by omega) hnm
      omega
    · exact Or.inr (Or.inl (hstab hji hs (fun e he hep => hpw (hep ▸ he)) (hP n hn) hA))
  · refine Or.inr (Or.inl ?_)
    show a.enabled (τ.seq (n + 1))
    rw [heq]
    exact hA
  · refine Or.inr (Or.inl ?_)
    show a.enabled (τ.seq (n + 1))
    rw [heq]
    exact hA

/-- Persistence along a behaviour, for an enabling condition that is an active thread's and is
stable under every thread but the power thread. -/
theorem persists_of_liveStable {a : Action (Cfg Expr GState)}
    (hlive : ∀ c, a.enabled c → c.Active i) (hstab : StableExceptPower i a.enabled) :
    isBehavior ⊆ a.persists i :=
  fun τ hrun => persists_of_liveStableUnder hlive
    (stableExceptPowerUnder_of_stable (fun _ _ => True) hstab) τ ⟨hrun, fun _ _ => trivial⟩

/-! ### Activity is convex along a run

The era rank, twice the generation plus one while the power is on, never goes down, and a
generation is live at one rank only.  So a thread active at two positions is active in between
(`active_between`), and a thread that stops being active stays inactive (`dead_forever`).  A
stutter changes nothing, so the facts hold along every behaviour. -/

variable {n m k : Nat}

/-- The era rank of a global state: twice the generation, plus one while the power is on.  It
never goes down, and a generation `e` is live exactly at rank `2 e + 1`. -/
def rank (g : GState) : Nat := 2 * g.gen + (if g.pow then 1 else 0)

/-- A generation `e` is live exactly at era rank `2 e + 1`. -/
theorem threadLive_iff_rank (g : GState) (e : Nat) : threadLive g e ↔ rank g = 2 * e + 1 := by
  unfold threadLive rank
  cases g.pow <;> simp <;> omega

/-- Every step keeps or raises the era rank: a cut raises it by one (generation up, power off),
a power-on by one (power on), every other step keeps the generation and the power bit. -/
theorem rank_mono (hs : ThreadStep j c es c') : rank c.2 ≤ rank c'.2 := by
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hp =>
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ <;>
        exact Nat.le_refl _
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;>
        exact Nat.le_refl _
    | power =>
      rcases primStep_power_inv hp with ⟨-, ⟨hon, -, -, rfl⟩ | ⟨hoff, -, -, hb⟩⟩
      · show rank σ ≤ rank { σ with gen := σ.gen + 1, pow := false }
        simp only [rank, hon, ite_true, Bool.false_eq_true, ite_false]
        omega
      · show rank σ ≤ rank σ₂
        simp only [rank, hoff, hb.1, hb.2.1, ite_true, Bool.false_eq_true, ite_false]
        omega

/-- The era rank never goes down along a behaviour. -/
theorem rank_mono_run (hrun : isBehavior τ) (hpos : τ.pos ≤ n) (hnm : n ≤ m) :
    rank (τ.seq n).2 ≤ rank (τ.seq m).2 := by
  induction hnm with
  | refl => exact Nat.le_refl _
  | @step m hnm ih =>
    obtain ⟨j, es, hs⟩ := Lantana.isBehavior_iff.mp hrun m (Nat.le_trans hpos hnm)
    have h : rank (τ.seq m).2 ≤ rank (τ.seq (m + 1)).2 := by
      rcases hs with hs | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
      · exact rank_mono hs
      · simp only [h, Nat.le_refl]
      · simp only [h, Nat.le_refl]
    exact Nat.le_trans ih h

/-- A thread whose recorded generation is live is active. -/
theorem active_of_genAt {e : Nat} (hg : genAt i c = some e) (hl : threadLive c.2 e) :
    c.Active i := by
  unfold genAt at hg
  cases hc : c.1[i]? with
  | none => simp [hc] at hg
  | some ex =>
    rw [hc] at hg
    cases ex with
    | hart gen cpu m =>
      simp only [Option.bind_some, Expr.gen?, Option.some.injEq] at hg
      subst hg
      exact active_iff.mpr ⟨gen, Or.inl ⟨cpu, m, hc⟩, hl⟩
    | dev gen d tid m =>
      simp only [Option.bind_some, Expr.gen?, Option.some.injEq] at hg
      subst hg
      exact active_iff.mpr ⟨gen, Or.inr ⟨d, tid, m, hc⟩, hl⟩
    | power => simp [Expr.gen?] at hg

/-- Activity is convex along a behaviour: a thread active at `n` and at `k ≥ n` is active at
every position in between (its era rank cannot leave `2 e + 1` and come back). -/
theorem active_between (hrun : isBehavior τ) (hpos : τ.pos ≤ n) (hn : (τ.seq n).Active i)
    (hk : (τ.seq k).Active i) (hnm : n ≤ m) (hmk : m ≤ k) : (τ.seq m).Active i := by
  obtain ⟨e, hg, hp, hgen⟩ := active_gen hn
  obtain ⟨e', hg', hp', hgen'⟩ := active_gen hk
  have hgk := genAt_run hrun hpos (Nat.le_trans hnm hmk) hg
  rw [hg'] at hgk
  have hee : e' = e := Option.some.inj hgk
  have r1 := (threadLive_iff_rank _ e).1 ⟨hp, hgen⟩
  have r2 := (threadLive_iff_rank _ e').1 ⟨hp', hgen'⟩
  have h1 := rank_mono_run hrun hpos hnm
  have h2 := rank_mono_run hrun (Nat.le_trans hpos hnm) hmk
  exact active_of_genAt (genAt_run hrun hpos hnm hg) ((threadLive_iff_rank _ e).2 (by omega))

/-- A thread active at `n` and inactive at `m ≥ n` is inactive at every position from `m` on. -/
theorem dead_forever (hrun : isBehavior τ) (hpos : τ.pos ≤ n) (hn : (τ.seq n).Active i)
    (hnm : n ≤ m) (hm : ¬ (τ.seq m).Active i) (hmk : m ≤ k) : ¬ (τ.seq k).Active i :=
  fun hk => hm (active_between hrun hpos hn hk hnm hmk)

end Era

/-! ## 3. The store order and the coherence floors never go down, except at a power-on

Two facts about the memory model, each for every real step of a thread that is not the power
thread (a power-on resets the memory).  The top of the store order never goes down
(`top_mono`); that keeps `Fresh`'s enabling condition stable (`Fresh.stable`).  No coherence floor
of any hart goes down, while every floor is at or below the top (`coh_mono`); that is the fact
behind the logic's floor receipts (`MachCSL.floorLbAt`), in which `Fresh`'s grant is consumed. -/

namespace Mem

variable {j : Nat} {c c' : Cfg Expr GState} {es : List Obs}

/-! ### The top of the store order -/

/-- Dropping a hart's store window keeps the store log. -/
theorem dropWindow_log (σ : MState) (cpu : CPU) : (σ.dropWindow cpu).log = σ.log := by
  unfold MState.dropWindow
  split
  · split <;> rfl
  · rfl

/-- An answered event of a hart keeps or raises the top of the store order. -/
theorem evStep_top {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    {v : InstructionEffect.ret o} (h : evStep cpu o σ v σ') : σ.top ≤ σ'.top := by
  cases o with
  | memRead req =>
    rcases h with ⟨-, w, ds', -, -, rfl⟩ | ⟨-, -, tvn, w, -, -, -, -, rfl⟩ |
      ⟨-, -, tvn, w, -, -, -, -, -, rfl⟩ | ⟨-, -, -, w, -, -, rfl⟩
    all_goals exact Nat.le_refl _
  | memWrite req w a =>
    rcases h with ⟨-, ds', -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact Nat.le_refl _
    · simp [MState.top]
  | _ =>
    first
    | (obtain rfl := h; exact Nat.le_refl _)
    | (obtain ⟨-, rfl⟩ := h; exact Nat.le_refl _)

/-- A blocked retry of a hart keeps the top of the store order. -/
theorem blockedStep_top {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    (h : blockedStep cpu o σ σ') : σ.top ≤ σ'.top := by
  cases o with
  | memRead req =>
    obtain ⟨-, -, rfl⟩ := h
    exact Nat.le_refl _
  | memWrite req w a =>
    obtain ⟨-, rfl⟩ := h
    split
    · exact Nat.le_refl _
    · simp only [MState.top, dropWindow_log]
      exact Nat.le_refl _
  | _ => exact h.elim

/-- A hart's step keeps or raises the top of the store order. -/
theorem hartStep_top {cpu : CPU} {m m' : SailM Unit} {σ σ' : MState}
    (h : hartStep cpu m σ m' σ') : σ.top ≤ σ'.top := by
  unfold hartStep at h
  split at h
  · obtain ⟨-, -, -, rfl⟩ := h
    simp only [MState.top, dropWindow_log]
    exact Nat.le_refl _
  · exact h.elim
  · rcases h with ⟨v, -, hev⟩ | ⟨hb, -⟩
    · exact evStep_top hev
    · exact blockedStep_top hb
  · obtain ⟨-, -, rfl⟩ := h
    exact Nat.le_refl _

/-- An answered device primitive keeps or raises the top of the store order. -/
theorem devOpStep_top {gen : Nat} {d : DevId} {o : DevOp (DevSt d) (DevTask d)} {σ σ' : MState}
    {v : o.ret} {obs : List Obs} {efs : List Expr} (h : devOpStep gen d o σ v σ' obs efs) :
    σ.top ≤ σ'.top := by
  cases o with
  | step g =>
    obtain ⟨s', os, -, -, rfl, -, -⟩ := h
    exact Nat.le_refl _
  | get =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Nat.le_refl _
  | choose =>
    obtain ⟨rfl, -, -⟩ := h
    exact Nat.le_refl _
  | dmaRead pa n =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Nat.le_refl _
  | dmaWrite g pa n w =>
    obtain ⟨-, -, ⟨s', -, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := h
    · simp [MState.top]
    · exact Nat.le_refl _
  | sample src =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Nat.le_refl _
  | setPin cpu mmode b =>
    obtain ⟨-, -, rfl⟩ := h
    cases mmode <;> exact Nat.le_refl _
  | fork t =>
    obtain ⟨-, -, rfl, -⟩ := h
    exact Nat.le_refl _
  | join tid =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact Nat.le_refl _

/-- A device task's step keeps or raises the top of the store order. -/
theorem devStep_top {gen : Nat} {d : DevId} {tid : TaskId} {m m' : DevProg d} {σ σ' : MState}
    {obs : List Obs} {efs : List Expr} (h : devStep gen d tid m σ obs m' σ' efs) :
    σ.top ≤ σ'.top := by
  unfold devStep at h
  split at h
  · obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · rcases h with ⟨v, -, hop⟩ | ⟨-, -, rfl, -, -⟩
    · exact devOpStep_top hop
    · exact Nat.le_refl _

/-- Every real step of a thread that is not the power thread keeps or raises the top of the store
order (a power-on resets the memory, hence the exclusion). -/
theorem top_mono (hs : ThreadStep j c es c') (hnp : ∀ e, c.1[j]? = some e → e ≠ .power) :
    c.2.m.top ≤ c'.2.m.top := by
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hp =>
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, hst, rfl⟩ | ⟨-, -, -, rfl⟩⟩
      · exact hartStep_top hst
      · exact Nat.le_refl _
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, hst, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · exact devStep_top hst
      · exact Nat.le_refl _
    | power => exact absurd rfl (hnp _ he)

/-! ### The coherence floors

The floors of the hart that steps move at its loads only: a plain load reads at a view at or
above the footprint's floors (`HRead.cohOk`), an exclusive read at the top of the order, which
is at or above every floor while the step invariant holds (`HRead.bound`, part of `mmOk`).  Every
other step keeps every hart's read side, or only clears its acquire bit. -/

/-- Every coherence floor of every hart in `σ` is at or below the same floor in `σ'`. -/
def cohLe (σ σ' : MState) : Prop := ∀ x a, (σ.hr x).coh a ≤ (σ'.hr x).coh a

/-- Every coherence floor is at or below itself. -/
theorem cohLe_refl (σ : MState) : cohLe σ σ := fun _ _ => Nat.le_refl _

/-- Dropping a hart's store window keeps every hart's read side. -/
theorem dropWindow_hr (σ : MState) (cpu : CPU) : (σ.dropWindow cpu).hr = σ.hr := by
  unfold MState.dropWindow
  split
  · split <;> rfl
  · rfl

/-- A step that keeps every hart's read side keeps every coherence floor. -/
theorem cohLe_of_hr {σ σ' : MState} (h : σ'.hr = σ.hr) : cohLe σ σ' := fun x a => by
  rw [h]
  exact Nat.le_refl _

/-- A step that replaces one hart's read side by one whose floors are at or above the old ones. -/
theorem cohLe_updCpu {σ σ' : MState} {cpu : CPU} {hr' : HRead}
    (hσ : σ'.hr = updCpu σ.hr cpu hr') (h : ∀ a, (σ.hr cpu).coh a ≤ hr'.coh a) : cohLe σ σ' := by
  intro x a
  rw [hσ]
  simp only [updCpu]
  split
  · rename_i hx
    subst hx
    exact h a
  · exact Nat.le_refl _

/-- An answered event of a hart keeps or raises every coherence floor, provided every floor is at
or below the top of the order before the step. -/
theorem evStep_coh {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    {v : InstructionEffect.ret o} (h : evStep cpu o σ v σ') (hb : ∀ x, (σ.hr x).bound σ.top) :
    cohLe σ σ' := by
  cases o with
  | memRead req =>
    rcases h with ⟨-, w, ds', -, -, rfl⟩ | ⟨-, -, tvn, w, -, -, -, -, rfl⟩ |
      ⟨-, -, tvn, w, -, -, hcoh, -, -, rfl⟩ | ⟨-, -, -, w, -, -, rfl⟩
    · exact cohLe_refl _
    · exact cohLe_refl _
    · refine cohLe_updCpu rfl fun a => ?_
      simp only [HRead.afterLoad]
      split
      · rename_i ha
        obtain ⟨j, hj, rfl⟩ := ha
        exact hcoh j hj
      · exact Nat.le_refl _
    · refine cohLe_updCpu rfl fun a => ?_
      simp only [HRead.afterExcl]
      split
      · exact (hb cpu).2 a
      · exact Nat.le_refl _
  | memWrite req w a =>
    rcases h with ⟨-, ds', -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact cohLe_refl _
    · exact cohLe_updCpu rfl fun _ => Nat.le_refl _
  | _ =>
    first
    | (obtain rfl := h; exact cohLe_refl _)
    | (obtain ⟨-, rfl⟩ := h; exact cohLe_refl _)

/-- A blocked retry of a hart keeps every coherence floor. -/
theorem blockedStep_coh {cpu : CPU} {o : InstructionEffect} {σ σ' : MState}
    (h : blockedStep cpu o σ σ') : cohLe σ σ' := by
  cases o with
  | memRead req =>
    obtain ⟨-, -, rfl⟩ := h
    exact cohLe_refl _
  | memWrite req w a =>
    obtain ⟨-, rfl⟩ := h
    split
    · exact cohLe_refl _
    · exact cohLe_of_hr (dropWindow_hr _ _)
  | _ => exact h.elim

/-- A hart's step keeps or raises every coherence floor, provided every floor is at or below the
top of the order before the step. -/
theorem hartStep_coh {cpu : CPU} {m m' : SailM Unit} {σ σ' : MState}
    (h : hartStep cpu m σ m' σ') (hb : ∀ x, (σ.hr x).bound σ.top) : cohLe σ σ' := by
  unfold hartStep at h
  split at h
  · obtain ⟨-, -, -, rfl⟩ := h
    exact cohLe_of_hr (dropWindow_hr _ _)
  · exact h.elim
  · rcases h with ⟨v, -, hev⟩ | ⟨hbl, -⟩
    · exact evStep_coh hev hb
    · exact blockedStep_coh hbl
  · obtain ⟨-, -, rfl⟩ := h
    exact cohLe_refl _

/-- An answered device primitive keeps every coherence floor. -/
theorem devOpStep_coh {gen : Nat} {d : DevId} {o : DevOp (DevSt d) (DevTask d)} {σ σ' : MState}
    {v : o.ret} {obs : List Obs} {efs : List Expr} (h : devOpStep gen d o σ v σ' obs efs) :
    cohLe σ σ' := by
  cases o with
  | step g =>
    obtain ⟨s', os, -, -, rfl, -, -⟩ := h
    exact cohLe_refl _
  | get =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact cohLe_refl _
  | choose =>
    obtain ⟨rfl, -, -⟩ := h
    exact cohLe_refl _
  | dmaRead pa n =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact cohLe_refl _
  | dmaWrite g pa n w =>
    obtain ⟨-, -, ⟨s', -, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := h
    · exact cohLe_refl _
    · exact cohLe_refl _
  | sample src =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact cohLe_refl _
  | setPin cpu mmode b =>
    obtain ⟨-, -, rfl⟩ := h
    cases mmode <;> exact cohLe_refl _
  | fork t =>
    obtain ⟨-, -, rfl, -⟩ := h
    exact cohLe_refl _
  | join tid =>
    obtain ⟨-, rfl, -, -⟩ := h
    exact cohLe_refl _

/-- A device task's step keeps every coherence floor. -/
theorem devStep_coh {gen : Nat} {d : DevId} {tid : TaskId} {m m' : DevProg d} {σ σ' : MState}
    {obs : List Obs} {efs : List Expr} (h : devStep gen d tid m σ obs m' σ' efs) :
    cohLe σ σ' := by
  unfold devStep at h
  split at h
  · obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
    · exact cohLe_refl _
    · split <;> exact cohLe_refl _
  · rcases h with ⟨v, -, hop⟩ | ⟨-, -, rfl, -, -⟩
    · exact devOpStep_coh hop
    · exact cohLe_refl _

/-- Every real step of a thread that is not the power thread keeps or raises the coherence floor
of every byte of every hart, provided every floor is at or below the top of the order before the
step: the step invariant's `HRead.bound` (from `h : mmOk c.2.m`, it is
`fun x => (h.2.1 x).2.2`).  A power-on resets every read side, hence the exclusion. -/
theorem coh_mono (hs : ThreadStep j c es c') (hnp : ∀ e, c.1[j]? = some e → e ≠ .power)
    (hb : ∀ x, (c.2.m.hr x).bound c.2.m.top) : cohLe c.2.m c'.2.m := by
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hp =>
    cases e₁ with
    | hart gen cpu m =>
      rcases primStep_hart_inv hp with ⟨-, ⟨-, -, m', σ', -, hst, rfl⟩ | ⟨-, -, -, rfl⟩⟩
      · exact hartStep_coh hst hb
      · exact cohLe_refl _
    | dev gen d tid m =>
      rcases primStep_dev_inv hp with ⟨-, m', σ', -, hst, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · exact devStep_coh hst
      · exact cohLe_refl _
    | power => exact absurd rfl (hnp _ he)

end Mem

/-! ## 4. The thread's shape: a live hart or task running a program

Every enabling condition is about the thread at a position: a live hart running a program, or a
live task of a device running a program.  The two relations below state that shape once.  Each is
an active thread's and survives every other thread's real step but the power thread's, so every
action's `live` and `stable` is one line. -/

open Era (StableExceptPower)

section Shape

variable {i j : Nat} {c c' : Cfg Expr GState} {es : List Obs} {x : CPU} {d : DevId}
  {tid : TaskId}

/-- The thread at `i` is a live hart `x` running the program `m`. -/
def hartAt (i : Nat) (c : Cfg Expr GState) (x : CPU) (m : SailM Unit) : Prop :=
  ∃ e, c.1[i]? = some (.hart e x m) ∧ threadLive c.2 e

/-- The thread at `i` is a live task `tid` of device `d` running the program `m`. -/
def taskAt (i : Nat) (d : DevId) (tid : TaskId) (m : DevProg d) (c : Cfg Expr GState) : Prop :=
  ∃ e, c.1[i]? = some (.dev e d tid m) ∧ threadLive c.2 e

/-- A hart running a program is an active thread. -/
theorem hartAt_live {m : SailM Unit} (h : hartAt i c x m) : c.Active i :=
  let ⟨e, he, hl⟩ := h; Era.active_iff.mpr ⟨e, Or.inl ⟨x, m, he⟩, hl⟩

/-- A task running a program is an active thread. -/
theorem taskAt_live {m : DevProg d} (h : taskAt i d tid m c) : c.Active i :=
  let ⟨e, he, hl⟩ := h; Era.active_iff.mpr ⟨e, Or.inr ⟨d, tid, m, he⟩, hl⟩

/-- A hart's program and liveness survive every other thread's real step but the power
thread's. -/
theorem hartAt_stable {m : SailM Unit} (h : hartAt i c x m) (hs : ThreadStep j c es c')
    (hji : j ≠ i) (hnp : ∀ e, c.1[j]? = some e → e ≠ .power) : hartAt i c' x m :=
  let ⟨e, he, hl⟩ := h
  ⟨e, Lantana.ThreadStep.get?_ne hs hji he, (Era.threadLive_of_step hs hnp e).2 hl⟩

/-- A task's program and liveness survive every other thread's real step but the power
thread's. -/
theorem taskAt_stable {m : DevProg d} (h : taskAt i d tid m c) (hs : ThreadStep j c es c')
    (hji : j ≠ i) (hnp : ∀ e, c.1[j]? = some e → e ≠ .power) : taskAt i d tid m c' :=
  let ⟨e, he, hl⟩ := h
  ⟨e, Lantana.ThreadStep.get?_ne hs hji he, (Era.threadLive_of_step hs hnp e).2 hl⟩

end Shape

/-! ## 5. The seven actions

Each of the first six families gives its enabling condition `enabled`, its grant relation
`grant` and the action `action`, a `Lantana.Fairness.Action`.  Every `enabled` is a line on
section 4's relations.  Every `grant` is the thread's real step, `∃ es, ThreadStep i c es c'`,
and the condition that decides it, so each action's grant is the thread's own (`ownGrant`).  The
action's strong fairness is `Lantana.Fairness.Action.strongFair`, the thread's view of it
`Action.own`.  Under own grant the view is sound (`Action.own_holds_of_strongFair`), and it is
complete where the thread steps infinitely often and the enabling condition persists
(`Action.strongFair_iff_own_holds`).  The first four families prove: `ownGrant`; `live`, the
condition is an active thread's; `stable`, it survives every thread's real step but the power
thread's; `persists`, from the two, along every behaviour.  The two device tasks (5.5, 5.6)
prove what their persistence allows.  The seventh action, fair scheduling (5.7), is Lantana's. -/

/-! ### 5.1 The tick: a live hart at its cycle boundary; the restart carries the tick -/

namespace Tick

variable {i : Nat} {c : Cfg Expr GState}

/-- The enabling condition: the thread at `i` is a live hart at its cycle boundary. -/
def enabled (i : Nat) (c : Cfg Expr GState) : Prop := ∃ x, hartAt i c x (.pure ())

/-- The hart's real step from its boundary that restarts its cycle with `tick`. -/
def restart (i : Nat) (tick : Bool) (c c' : Cfg Expr GState) : Prop :=
  (∃ es, ThreadStep i c es c') ∧ ∃ e x ew, c.1[i]? = some (.hart e x (.pure ())) ∧
    c'.1[i]? = some (.hart e x (riscvStep tick ew))

/-- The grant: the restart carries the tick. -/
abbrev grant (i : Nat) : Cfg Expr GState → Cfg Expr GState → Prop := restart i true

/-- The action.  Its strong fairness says that a hart at its boundary infinitely often restarts
with the tick infinitely often. -/
def action (i : Nat) : Action (Cfg Expr GState) := ⟨enabled i, grant i⟩

/-- The grant is one of the hart's transitions. -/
theorem ownGrant : (action i).OwnGrant i := fun ⟨⟨es, hs⟩, _⟩ => ⟨es, Or.inl hs⟩

/-- The enabling condition is an active thread's. -/
theorem live (h : enabled i c) : c.Active i := let ⟨_, h⟩ := h; hartAt_live h

/-- The enabling condition survives every other thread's real step but the power thread's. -/
theorem stable : StableExceptPower i (enabled i) :=
  fun hji hs hnp ⟨x, h⟩ => ⟨x, hartAt_stable h hs hji hnp⟩

/-- The enabling condition persists along every behaviour. -/
theorem persists : isBehavior ⊆ (action i).persists i :=
  Era.persists_of_liveStable (fun _ => live) stable

end Tick

/-! ### 5.2 A device's `choose` arm: the live root at the node; class `b` chosen -/

namespace Arm

variable {i : Nat} {c : Cfg Expr GState}

/-- The continuation of a `choose` node at the answer `v`. -/
def at? {S T α : Type} : DevM S T α → Nat → Option (DevM S T α)
  | .op .choose k, v => some (k v)
  | _, _ => none

/-- The enabling condition: the thread at `i` is the live root of device `d` at the node. -/
def enabled (i : Nat) (d : DevId) (node : DevProg d) (c : Cfg Expr GState) : Prop :=
  taskAt i d rootTask node c

/-- The root's real step from the node to its continuation at the answer `v`. -/
def answer (i : Nat) (d : DevId) (node : DevProg d) (v : Nat) (c c' : Cfg Expr GState) : Prop :=
  (∃ es, ThreadStep i c es c') ∧ ∃ e, c.1[i]? = some (.dev e d rootTask node) ∧
    c'.1[i]? = (at? node v).map (.dev e d rootTask)

/-- The grant: an answer of class `b` modulo `m`. -/
def grant (i : Nat) (d : DevId) (node : DevProg d) (m b : Nat) (c c' : Cfg Expr GState) :
    Prop :=
  ∃ v, v % m = b ∧ answer i d node v c c'

/-- The action.  Its strong fairness says that a root at the node infinitely often takes class
`b` infinitely often. -/
def action (i : Nat) (d : DevId) (node : DevProg d) (m b : Nat) : Action (Cfg Expr GState) :=
  ⟨enabled i d node, grant i d node m b⟩

variable {d : DevId} {node : DevProg d} {m b : Nat}

/-- The grant is one of the root's transitions. -/
theorem ownGrant : (action i d node m b).OwnGrant i :=
  fun ⟨_, _, ⟨es, hs⟩, _⟩ => ⟨es, Or.inl hs⟩

/-- The enabling condition is an active thread's. -/
theorem live (h : enabled i d node c) : c.Active i := taskAt_live h

/-- The enabling condition survives every other thread's real step but the power thread's. -/
theorem stable : StableExceptPower i (enabled i d node) :=
  fun hji hs hnp h => taskAt_stable h hs hji hnp

/-- The enabling condition persists along every behaviour. -/
theorem persists : isBehavior ⊆ (action i d node m b).persists i :=
  Era.persists_of_liveStable (fun _ => live) stable

end Arm

/-! ### 5.3 The visibility of a store: a live hart at a plain load of `a` once store `t` exists;
the load sees `t` -/

namespace Fresh

variable {i : Nat} {c : Cfg Expr GState}

/-- The thread at `i` is a live hart whose head event is a plain RAM load covering `a`. -/
def atLoad (i : Nat) (a : PAddr) (c : Cfg Expr GState) : Prop := ∃ x req k,
  hartAt i c x (.impure (.inl (.ok (.memRead req))) k) ∧ akPlain req.accessKind = true ∧
  ramBytes req.pa req.size ∧ ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j

/-- The enabling condition: the load covers `a` and the store `t` has happened. -/
def enabled (i : Nat) (t : Nat) (a : PAddr) (c : Cfg Expr GState) : Prop :=
  atLoad i a c ∧ t ≤ c.2.m.top

/-- The grant: the hart's own real step, after which its view of `a`, its coherence floor, is at
or past `t`: the load read at a view that includes store `t`. -/
def grant (i t : Nat) (a : PAddr) (c c' : Cfg Expr GState) : Prop :=
  (∃ es, ThreadStep i c es c') ∧ ∀ x m, hartAt i c x m → t ≤ (c'.2.m.hr x).coh a

/-- The action.  Its strong fairness, memory fairness, says that a hart at a load of `a` after
store `t` infinitely often sees `t` infinitely often. -/
def action (i t : Nat) (a : PAddr) : Action (Cfg Expr GState) := ⟨enabled i t a, grant i t a⟩

variable {t : Nat} {a : PAddr}

/-- The grant is one of the hart's transitions. -/
theorem ownGrant : (action i t a).OwnGrant i := fun ⟨⟨es, hs⟩, _⟩ => ⟨es, Or.inl hs⟩

/-- The enabling condition is an active thread's. -/
theorem live (h : enabled i t a c) : c.Active i :=
  let ⟨⟨_, _, _, h, _⟩, _⟩ := h; hartAt_live h

/-- The enabling condition survives every other thread's real step but the power thread's: the
load stays, and the top of the store order does not go down. -/
theorem stable : StableExceptPower i (enabled i t a) :=
  fun hji hs hnp ⟨⟨x, req, k, h, hr⟩, ht⟩ =>
    ⟨⟨x, req, k, hartAt_stable h hs hji hnp, hr⟩, Nat.le_trans ht (Mem.top_mono hs hnp)⟩

/-- The enabling condition persists along every behaviour. -/
theorem persists : isBehavior ⊆ (action i t a).persists i :=
  Era.persists_of_liveStable (fun _ => live) stable

end Fresh

/-! ### 5.4 Harts progress: a live hart at a pending access; the access is not blocked

A pending access is a store or an exclusive read, wherever its footprint lies: the machine blocks
every such access under another hart's blocking reservation (`MachCSL.blockedStep`), in RAM or
not, so every blocked retry is an attempt of the action.  Until 2026-12-02 the footprint had to be
in RAM (`ramBytes`); a store that straddles the end of RAM could then be blocked and retried
without an attempt (lane `mach-toy`, `decision-blocked-retries.md`). -/

namespace Hart

variable {i : Nat} {c : Cfg Expr GState} {x x' : CPU} {pa pa' : PAddr} {n n' : Nat}

/-- The thread at `i` is a live hart `x` whose head event is a store or an exclusive read with
footprint `(pa, n)`, wherever the footprint lies: a pending access. -/
def pending (i : Nat) (c : Cfg Expr GState) (x : CPU) (pa : PAddr) (n : Nat) : Prop := ∃ o k,
  hartAt i c x (.impure (.inl (.ok o)) k) ∧
  match o with
  | .memRead req => akExcl req.accessKind = true ∧ pa = req.pa ∧ n = req.size
  | .memWrite req _ _ => pa = req.pa ∧ n = req.size
  | _ => False

/-- The enabling condition: the hart has a pending access, blocked or not. -/
def enabled (i : Nat) (c : Cfg Expr GState) : Prop := ∃ x pa n, pending i c x pa n

/-- The arbitration condition: another hart's blocking reservation covers the footprint
(`othersReserve`; an LR's reservation blocks nobody since lane `lr-nonblock`, 2026-11-04). -/
def blocked (m : MState) (x : CPU) (pa : PAddr) (n : Nat) : Prop := othersReserve m.resv x pa n

/-- The grant: the hart's own real step, at which its pending access is not blocked. -/
def grant (i : Nat) (c c' : Cfg Expr GState) : Prop :=
  (∃ es, ThreadStep i c es c') ∧ ∀ x pa n, pending i c x pa n → ¬ blocked c.2.m x pa n

/-- The action.  Its strong fairness, RVWMO's Progress Axiom in the model's terms, says that a
hart with a pending access infinitely often steps with it unblocked infinitely often. -/
def action (i : Nat) : Action (Cfg Expr GState) := ⟨enabled i, grant i⟩

/-- The grant is one of the hart's transitions. -/
theorem ownGrant : (action i).OwnGrant i := fun ⟨⟨es, hs⟩, _⟩ => ⟨es, Or.inl hs⟩

/-- The Progress Axiom in response form: every pending access eventually steps unblocked. -/
abbrev ProgressAxiom (i : Nat) : TrProp (Cfg Expr GState) := (action i).response

/-- A hart has at most one pending access: the hart and the footprint are its head event's. -/
theorem pending_unique (h : pending i c x pa n) (h' : pending i c x' pa' n') :
    x = x' ∧ pa = pa' ∧ n = n' := by
  obtain ⟨o, k, ⟨e, he, -⟩, hm⟩ := h
  obtain ⟨o', k', ⟨e', he', -⟩, hm'⟩ := h'
  rw [he] at he'
  obtain ⟨-, rfl, hmk⟩ := Expr.hart.inj (Option.some.inj he')
  injection hmk with ho
  injection ho with ho
  injection ho with ho
  subst ho
  refine ⟨rfl, ?_⟩
  cases o with
  | memRead req => exact ⟨hm.2.1.trans hm'.2.1.symm, hm.2.2.trans hm'.2.2.symm⟩
  | memWrite req w a => exact ⟨hm.1.trans hm'.1.symm, hm.2.trans hm'.2.symm⟩
  | _ => exact hm.elim

/-- The enabling condition is an active thread's. -/
theorem live (h : enabled i c) : c.Active i := let ⟨_, _, _, _, _, h, _⟩ := h; hartAt_live h

/-- The enabling condition survives every other thread's real step but the power thread's. -/
theorem stable : StableExceptPower i (enabled i) :=
  fun hji hs hnp ⟨x, pa, n, o, k, h, hr⟩ => ⟨x, pa, n, o, k, hartAt_stable h hs hji hnp, hr⟩

/-- The enabling condition persists along every behaviour. -/
theorem persists : isBehavior ⊆ (action i).persists i :=
  Era.persists_of_liveStable (fun _ => live) stable

end Hart

/-! ### 5.5 A device task at a gate: the grant is certain, no fairness assumption

A device task's head primitive is blocked (`devBlocked`) in three cases: a guard that does not
answer (or answers an unfaithful move), a join on an unfinished task, and a DMA write whose
footprint is under a blocking reservation (5.6, excluded here by `isDma`).  The first two are
*gates*.  What opens a gate is a change of shared state by another thread: the device state the
guard reads, or the joined task's end.  A task at an open gate is never stuck (`reducible`), and
its step through the gate answers the primitive (`answered`).  The grant is the task's real step,
so it is certain at the task's attempts (`certain`, in the sense of the thread's view): the
action has no misses, and its weak fairness follows from fair scheduling
(`weakFair_of_stepOfInfOften`).  What the task waits on is the opener's obligation.  Whether an
open gate stays open until the task's step (persistence) is a property of the protocol, proved
gate by gate in `MachCSL/Liveness/Gates.lean`; with it the action's strong fairness follows too
(`strongFair_of_persists`). -/

namespace Dev

variable {i : Nat} {c c' : Cfg Expr GState} {es : List Obs}

/-- A DMA write, the one primitive a hart's reservation can block; handled by `Dma` (5.6). -/
def isDma {S T : Type} : DevOp S T → Prop
  | .dmaWrite _ _ _ _ => True
  | _ => False

/-- The enabling condition: the thread at `i` is a live task of device `d` at a primitive other
than a DMA write that is not blocked, that is, at an open gate (a guard that answers faithfully,
or a join on a finished task) or at a primitive that never blocks. -/
def enabled (i : Nat) (d : DevId) (tid : TaskId) (c : Cfg Expr GState) : Prop :=
  ∃ o k, taskAt i d tid (.op o k) c ∧ ¬ isDma o ∧ ¬ devBlocked d o c.2.m

/-- The grant: the task's own real step.  At an open gate the step answers the primitive
(`answered`). -/
def grant (i : Nat) (_d : DevId) (_tid : TaskId) (c c' : Cfg Expr GState) : Prop :=
  ∃ es, ThreadStep i c es c'

/-- The action.  Its strong fairness says that a task at an unblocked primitive infinitely often
steps infinitely often. -/
def action (i : Nat) (d : DevId) (tid : TaskId) : Action (Cfg Expr GState) :=
  ⟨enabled i d tid, grant i d tid⟩

variable {d : DevId} {tid : TaskId} {τ : Trace (Cfg Expr GState)}

/-- The grant is one of the task's transitions. -/
theorem ownGrant : (action i d tid).OwnGrant i := fun ⟨es, hs⟩ => ⟨es, Or.inl hs⟩

/-- The enabling condition is an active thread's. -/
theorem live (h : enabled i d tid c) : c.Active i := let ⟨_, _, h, _⟩ := h; taskAt_live h

/-- A primitive that is not blocked has an answer. -/
theorem exists_devOpStep {gen : Nat} {o : DevOp (DevSt d) (DevTask d)} {σ : MState}
    (hnb : ¬ devBlocked d o σ) : ∃ v σ' obs efs, devOpStep gen d o σ v σ' obs efs := by
  cases o with
  | step g =>
    obtain ⟨s', os, hg, hok⟩ : ∃ s' os, g (σ.devs.st d) = some (s', os) ∧
        devObsOk d (σ.devs.st d) s' os := by
      simpa [devBlocked] using hnb
    exact ⟨(), _, _, _, s', os, hg, hok, rfl, rfl, rfl⟩
  | get => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  | choose => exact ⟨(0 : Nat), _, _, _, rfl, rfl, rfl⟩
  | dmaRead pa n =>
    obtain ⟨w, hw⟩ := exists_bv_of_bytes n
      fun j => ((σ.mem[pa + BitVec.ofNat 64 j]?).bind Hist.top).getD 0#8
    refine ⟨w, _, _, _, fun j hj b hb => ?_, rfl, rfl, rfl⟩
    rw [hw j hj, hb]
    rfl
  | dmaWrite g pa n w =>
    by_cases hg : ∃ s', g (σ.devs.st d) = some s' ∧ ramBytes pa n
    · obtain ⟨s', hs', hr⟩ := hg
      have hnb' : ¬ (anyReserve σ.resv pa n ∨
          ramBytes pa n ∧ ∃ s', g (σ.devs.st d) = some s' ∧ ¬ devObsOk d (σ.devs.st d) s' []) :=
        fun h => hnb ⟨by simp [hs'], h⟩
      refine ⟨(), _, _, _, rfl, rfl, Or.inl ⟨s', hs', ?_, hr, fun ha => hnb' (.inl ha), rfl⟩⟩
      exact Classical.byContradiction fun hok => hnb' (.inr ⟨hr, s', hs', hok⟩)
    · refine ⟨(), _, _, _, rfl, rfl, Or.inr ⟨?_, rfl⟩⟩
      cases hgs : g (σ.devs.st d) with
      | none => exact .inl rfl
      | some s' => exact .inr fun hr => hg ⟨s', hgs, hr⟩
  | sample src => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  | setPin cpu mmode b => exact ⟨(), _, _, _, rfl, rfl, rfl⟩
  | fork t => exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  | join tid' =>
    exact ⟨(), _, _, _, Classical.byContradiction fun h => hnb h, rfl, rfl, rfl⟩

/-- A live task at an unblocked primitive is not stuck: it can step. -/
theorem reducible (h : enabled i d tid c) :
    ∃ e, c.1[i]? = some e ∧ Iris.ProgramLogic.PrimStep.Reducible (e, c.2) := by
  obtain ⟨o, k, ⟨e, he, hl⟩, -, hnb⟩ := h
  obtain ⟨v, σ', obs, efs, hop⟩ := exists_devOpStep (gen := e) hnb
  exact ⟨_, he, obs, _, _, _, primStep_dev_live hl (Or.inl ⟨v, rfl, hop⟩)⟩

/-- A live task at an unblocked primitive is answered when it steps: it moves on to the
continuation at some answer. -/
theorem answered (h : enabled i d tid c) (hs : ThreadStep i c es c') :
    ∃ e o k v, c.1[i]? = some (.dev e d tid (.op o k)) ∧
      c'.1[i]? = some (.dev e d tid (k v)) := by
  obtain ⟨o, k, ⟨e, he, hl⟩, -, hnb⟩ := h
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he' hp =>
    have he₁ : e₁ = .dev e d tid (.op o k) := Option.some.inj (he'.symm.trans he)
    subst he₁
    have hi : i < tp.length := (List.getElem?_eq_some_iff.1 he').1
    have hc'i : (tp.set i e₂ ++ efs)[i]? = some e₂ := by
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_self hi]
    rcases primStep_dev_inv hp with ⟨-, m', σ', rfl, hd, -⟩ | ⟨hnl, -⟩
    · simp only [devStep] at hd
      rcases hd with ⟨v, rfl, -⟩ | ⟨hb, -⟩
      · exact ⟨e, o, k, v, he, hc'i⟩
      · exact absurd hb hnb
    · exact absurd hl hnl

/-- The grant is certain at the task's attempts: an attempt is a trace step of the task where it
is enabled, so not a stutter, since MachCSL has no values and an enabled task is not stuck
(`reducible`). -/
theorem certain (τ : Trace (Cfg Expr GState)) : ((action i d tid).own i).certain τ := by
  rintro m - ⟨⟨es, hs⟩, hA⟩
  rcases hs with hs | ⟨-, ⟨e, -, hv, -⟩ | ⟨e, he, ⟨-, hirr⟩, -⟩⟩
  · exact ⟨es, hs⟩
  · simp [Iris.ProgramLogic.toVal] at hv
  · obtain ⟨e', he', obs, e₂, σ₂, efs, hp⟩ := reducible hA
    have hee : e' = e := Option.some.inj (he'.symm.trans he)
    subst hee
    exact absurd hp (hirr obs e₂ σ₂ efs)

/-- Weak fairness of a device task at a gate needs no assumption: fair scheduling gives it. -/
theorem weakFair_of_stepOfInfOften (hsched : stepOfInfOften i τ) :
    (action i d tid).weakFair τ :=
  Action.weakFair_of_own_certain τ ⟨hsched, certain τ⟩

/-- With the stable-gate property (persistence), strong fairness follows as well. -/
theorem strongFair_of_persists (hsched : stepOfInfOften i τ)
    (hper : (action i d tid).persists i τ) : (action i d tid).strongFair τ :=
  Action.strongFair_of_own_holds τ
    ⟨hsched, hper, Lantana.Fairness.FairnessAssumption.holds_of_certain τ (certain τ)⟩

end Dev

/-! ### 5.6 A device's DMA write under a reservation: memory arbitration, as for harts

The third way a device primitive blocks is a DMA write whose footprint is under a blocking
reservation.  That is memory arbitration, the same situation as a hart's blocked access, and it
fits the model the same way.  The attempt is a live task's step at a pending DMA write, one whose
guard answers a faithful move into RAM; the grant is the task's real step at which the write is
not blocked; the miss is a step at which it is.  Its strong fairness is the Progress Axiom for the
DMA agent.  Its persistence is a protocol property (the guard's device state is shared), proved in
`MachCSL/Liveness/Gates.lean`.  xv6 may not need the assumption: if no reservation ever covers a
DMA buffer, a safety fact, the miss never happens. -/

namespace Dma

variable {i : Nat} {c : Cfg Expr GState}

/-- The thread at `i` is a live task `tid` of `d` at the DMA write with guard `g`, footprint
`(pa, n)` and word `w`. -/
def atWrite (i : Nat) (d : DevId) (tid : TaskId) (g : DevSt d → Option (DevSt d)) (pa : PAddr)
    (n : Nat) (w : BitVec (8 * n)) (c : Cfg Expr GState) : Prop :=
  ∃ k, taskAt i d tid (.op (.dmaWrite g pa n w) k) c

/-- A pending DMA write: at a DMA write whose guard answers a faithful move, into RAM. -/
def pending (i : Nat) (d : DevId) (tid : TaskId) (c : Cfg Expr GState) (pa : PAddr) (n : Nat) :
    Prop :=
  ∃ g w, atWrite i d tid g pa n w c ∧
    (∃ s', g (c.2.m.devs.st d) = some s' ∧ devObsOk d (c.2.m.devs.st d) s' []) ∧ ramBytes pa n

/-- The enabling condition: the task has a pending DMA write, blocked or not. -/
def enabled (i : Nat) (d : DevId) (tid : TaskId) (c : Cfg Expr GState) : Prop :=
  ∃ pa n, pending i d tid c pa n

/-- The arbitration condition: some hart's blocking reservation covers the footprint. -/
def blocked (m : MState) (pa : PAddr) (n : Nat) : Prop := anyReserve m.resv pa n

/-- The grant: the task's own real step, at which its pending DMA write is not blocked. -/
def grant (i : Nat) (d : DevId) (tid : TaskId) (c c' : Cfg Expr GState) : Prop :=
  (∃ es, ThreadStep i c es c') ∧ ∀ pa n, pending i d tid c pa n → ¬ blocked c.2.m pa n

/-- The action.  Its strong fairness says that a task with a pending DMA write infinitely often
steps with it unblocked infinitely often. -/
def action (i : Nat) (d : DevId) (tid : TaskId) : Action (Cfg Expr GState) :=
  ⟨enabled i d tid, grant i d tid⟩

variable {d : DevId} {tid : TaskId}

/-- The grant is one of the task's transitions. -/
theorem ownGrant : (action i d tid).OwnGrant i := fun ⟨⟨es, hs⟩, _⟩ => ⟨es, Or.inl hs⟩

/-- The enabling condition is an active thread's. -/
theorem live (h : enabled i d tid c) : c.Active i :=
  let ⟨_, _, _, _, ⟨_, h⟩, _⟩ := h; taskAt_live h

end Dma

/-! ### 5.7 Fair scheduling: an active thread steps

Fair scheduling is Lantana's: the scheduling action of a thread (`Lantana.Fairness.Sched.action`)
is enabled where the thread is active and granted at its trace step, and fair scheduling
(`Lantana.fairScheduling`) is the strong fairness of every thread's.  This subsection adds what
MachCSL's activity makes true.  The power thread is never active, so fair scheduling asks no step
of it (`not_active_power`); a thread of a dead generation is not active either, although it takes
self-loop steps in the pool.  Activity survives every other thread's real step but the power
thread's (`stable`), so it persists (`persists`), and it is convex along a behaviour (`convex`).
For a convex activity strong and weak fairness coincide
(`Lantana.Fairness.Action.strongFair_iff_weakFair_of_convex`), so fair scheduling is the usual
justice requirement. -/

namespace Sched

variable {i : Nat} {c : Cfg Expr GState}

/-- The power thread is never active, so fair scheduling asks no step of it. -/
theorem not_active_power (h : c.1[i]? = some .power) : ¬ c.Active i := by
  rintro ⟨e, he, -, hc⟩
  rw [h] at he
  cases he
  exact hc trivial

/-- Activity survives every other thread's real step but the power thread's. -/
theorem stable : StableExceptPower i (fun c => c.Active i) := by
  intro j c c' es hji hs hnp h
  obtain ⟨e, ⟨x, m, hx⟩ | ⟨d, tid, m, hd⟩, hl⟩ := Era.active_iff.mp h
  · exact Era.active_iff.mpr
      ⟨e, .inl ⟨x, m, Lantana.ThreadStep.get?_ne hs hji hx⟩, (Era.threadLive_of_step hs hnp e).2 hl⟩
  · exact Era.active_iff.mpr ⟨e, .inr ⟨d, tid, m, Lantana.ThreadStep.get?_ne hs hji hd⟩,
      (Era.threadLive_of_step hs hnp e).2 hl⟩

/-- Activity persists along every behaviour. -/
theorem persists :
    isBehavior ⊆ (Lantana.Fairness.Sched.action (C := Cfg Expr GState) i).persists i :=
  Era.persists_of_liveStable (fun _ h => h) stable

/-- Activity is convex along every behaviour: active at `m` and at `k' ≥ m` means active in
between. -/
theorem convex :
    isBehavior ⊆ (Lantana.Fairness.Sched.action (C := Cfg Expr GState) i).convex := by
  intro τ hrun m hm hA k hmk hev
  obtain ⟨k', hkk', hA'⟩ := TrProp.eventually_iff.mp hev
  exact Era.active_between (τ := τ) hrun hm hA hA' hmk hkk'

end Sched

end Fairness
