import MachCSL.Liveness.Owned
import Lantana.Trace.StateAtom

/-! # The hypotheses of MachCSL's liveness theorems

This file states the bundle of hypotheses under which MachCSL's liveness theorems hold (`Hyps`).
It is stated on a run with events: a `Lantana.Trace` of `Lantana.EventCfg Expr GState Obs`, where
each position holds a configuration and the events of the step into it.  The bundle has four
fields.  The run is a behaviour; it starts from the power thread alone, with the power off; it
is fairly scheduled; and every action that MachCSL declares is strongly fair on the run's
configurations.  The declared actions are the five families of `MachCSL/Liveness/Owned.lean`
(`Idx.action`).

The bundle gives the two hypotheses of Lantana's adequacy theorems (`Hyps.adequacy`): the run is
fairly scheduled, and the declared assumptions hold on its configurations.  The first is a field.
The second follows from the strong fairness of the declared actions, by Lantana's
`OwnedActions.hold_of_strongFair`.

**Map of the file.**

1. The initial configuration (`Initial`), the bundle (`Hyps`), and what Lantana's adequacy asks
   (`Hyps.adequacy`, `Hyps.init_cfg`).  Fair scheduling holds on the run's configurations too
   (`Hyps.sched_cfg`).
2. The facts of such a run.  The step that leaves the start is the power-on
   (`Hyps.first_step`).  Once the run has left its start, every RAM byte has a history
   (`Hyps.ramHist`, `Hyps.ramHist_of_active`).
3. A generation ends only by a cut (`Era.eventually_powerOff_of_eventually_gen_lt`).  This turns
   a goal "or generation `g` is over" into the era form "or the power is off"
   (`Era.leadsTo_or_powerOff_of_leadsTo_or_gen_lt`, and per generation
   `Era.leadsTo_or_powerOff_of_forall_gen`).

**The stutter at the start.**  In Lantana's runs a stuck thread stutters.  The power thread is
not stuck at the start: its power-on can always step, because the boot program always completes
(`bootShape_bootWitness`, `MachCSL/BootReset.lean`).  That file imports the weakest
precondition, which this directory may not import.  So the facts of section 2 allow the run to
stutter at its start, and say what holds once it leaves it.

**What is not here.**  Nothing of xv6 is in the bundle: neither the disk image nor the kernel's
MMIO discipline.  xv6's theorem adds them as an extension.  Nothing in the trusted base imports
this file. -/

namespace Fairness

open MachCSL
open Lantana (Cfg EventCfg ThreadStep Trace TrProp isBehavior fairScheduling)
open scoped Lantana.TrProp

/-! ## 1. The bundle -/

/-- The initial configuration of MachCSL's runs: the pool is the power thread alone, the
generation is 0 and the power is off.  Nothing else is assumed of the state.  In particular its
memory before the first power-on is arbitrary.  These are the hypotheses of MachCSL's adequacy
theorem (`MachCSL.riscvPowerAdequacy`, `MachCSL/Adequacy.lean`). -/
def Initial (c : Cfg Expr GState) : Prop := c.1 = [Expr.power] ∧ c.2.gen = 0 ∧ c.2.pow = false

/-- The hypotheses of MachCSL's liveness theorems, on the run with events `τ`. -/
structure Hyps (τ : Trace (EventCfg Expr GState Obs)) : Prop where
  /-- The run is a behaviour: at every position some thread takes a trace step. -/
  run : isBehavior τ
  /-- The run is read from position 0, which holds the initial configuration. -/
  init : τ.pos = 0 ∧ Initial (τ.seq 0).cfg
  /-- Every thread is fairly scheduled: a thread active infinitely often steps infinitely often
  while active. -/
  sched : fairScheduling τ
  /-- Every declared action is strongly fair on the run's configurations: enabled infinitely
  often, it is granted infinitely often while enabled. -/
  fair : ∀ f : Idx, f.action.strongFair (τ.map EventCfg.cfg)

namespace Hyps

variable {τ : Trace (EventCfg Expr GState Obs)} (h : Hyps τ)
include h

/-- The bundle gives the two hypotheses of Lantana's adequacy theorems
(`Lantana.lwp_adequacy_temporal`, `Lantana/Trace/Adequacy/Temporal.lean`): the run is fairly
scheduled, and the declared assumptions hold on its configurations. -/
theorem adequacy :
    fairScheduling τ ∧ Lantana.Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg) :=
  ⟨h.sched, Lantana.Fairness.OwnedActions.hold_of_strongFair h.fair⟩

/-- The initial configuration in the form Lantana's adequacy theorems take it: the power thread
alone, and the run's first state. -/
theorem init_cfg : (τ.seq 0).cfg = ([Expr.power], (τ.seq 0).cfg.2) :=
  Prod.ext h.init.2.1 rfl

/-- Fair scheduling holds on the run's configurations too: a thread's step on the run is its
trace step on the configurations, with the events of the next position. -/
theorem sched_cfg : fairScheduling (τ.map EventCfg.cfg) :=
  Lantana.fairScheduling_map (f := EventCfg.cfg) (fun _ _ => Iff.rfl)
    (fun _ _ _ => Lantana.EventCfg.step_cfg) h.sched

end Hyps

/-! ## 2. The power-on and the RAM's histories -/

section Start

variable {j : Nat} {c c' : Cfg Expr GState} {es : List Obs}

/-- From the initial configuration the only real step is the power-on: the power thread forks
the first era's harts and device roots and boots the machine. -/
theorem step_of_initial (hc : Initial c) (hs : ThreadStep j c es c') :
    c'.1 = Expr.power :: powerFork 0 ∧ c'.2.gen = 0 ∧ c'.2.pow = true ∧ bootFacts c'.2.m ∧
      es = [.powerOn] := by
  obtain ⟨hp, hgen, hpow⟩ := hc
  cases hs with
  | @step tp σ e₁ es e₂ σ₂ efs he hpr =>
    dsimp only at hp hgen hpow ⊢
    subst hp
    obtain rfl : j = 0 := by
      cases j with
      | zero => rfl
      | succ j => simp at he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    obtain ⟨rfl, ⟨hon, -⟩ | ⟨-, rfl, rfl, hb⟩⟩ := primStep_power_inv hpr
    · rw [hpow] at hon
      cases hon
    · refine ⟨?_, hb.1.trans hgen, hb.2.1, hb.2.2.1, rfl⟩
      rw [hgen]
      rfl

end Start

namespace Hyps

variable {τ : Trace (EventCfg Expr GState Obs)} (h : Hyps τ) {n i : Nat}
include h

/-- The step that leaves the start is the power-on: the pool becomes the power thread and the
first era's threads, the generation is still 0, the power is on, the machine is booted, and the
step emits the power-on. -/
theorem first_step (hn : (τ.seq n).cfg = (τ.seq 0).cfg)
    (hne : (τ.seq (n + 1)).cfg ≠ (τ.seq 0).cfg) :
    (τ.seq (n + 1)).cfg.1 = Expr.power :: powerFork 0 ∧ (τ.seq (n + 1)).cfg.2.gen = 0 ∧
      (τ.seq (n + 1)).cfg.2.pow = true ∧ bootFacts (τ.seq (n + 1)).cfg.2.m ∧
      (τ.seq (n + 1)).events = [.powerOn] := by
  obtain ⟨j, hs⟩ := Lantana.isBehavior_iff.mp h.run n (h.init.1 ▸ Nat.zero_le n)
  rcases Cycle.traceStep_cases hs with hs | ⟨_, _, _, heq⟩
  · rw [hn] at hs
    exact step_of_initial h.init.2 hs
  · exact absurd (heq.trans hn) hne

/-- At every position the run is still at its start, or every RAM byte has a history. -/
theorem start_or_ramHist (n : Nat) :
    (τ.seq n).cfg = (τ.seq 0).cfg ∨ Fairness.ramHist (τ.seq n).cfg.2.m.mem := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    obtain ⟨j, hs⟩ := Lantana.isBehavior_iff.mp h.run n (h.init.1 ▸ Nat.zero_le n)
    rcases Cycle.traceStep_cases hs with hs | ⟨_, _, _, heq⟩
    · rcases ih with hn | hr
      · rw [hn] at hs
        refine .inr ?_
        rw [(step_of_initial h.init.2 hs).2.2.2.1.1]
        exact ramHist_boot
      · exact .inr (ramHist_step hs hr)
    · rw [heq]
      exact ih

/-- Once the run has left its start, every RAM byte has a history.  At the start the memory is
the initial state's, of which nothing is assumed. -/
theorem ramHist (hn : (τ.seq n).cfg ≠ (τ.seq 0).cfg) : Fairness.ramHist (τ.seq n).cfg.2.m.mem :=
  (h.start_or_ramHist n).resolve_left hn

/-- Where a thread is active, every RAM byte has a history: at the start the power is off, and
no thread is active. -/
theorem ramHist_of_active (hl : (τ.seq n).cfg.Active i) :
    Fairness.ramHist (τ.seq n).cfg.2.m.mem := by
  refine h.ramHist fun hn => ?_
  obtain ⟨_, -, hpow, -⟩ := Era.active_gen hl
  rw [hn, h.init.2.2.2] at hpow
  cases hpow

end Hyps

/-! ## 3. A generation ends only by a cut

A step from a state where era `g` is live keeps it live, or it is the power thread's cut, which
turns the power off.  So along a behaviour, from a position where era `g` is live, generation `g`
is over only after a position where the power is off.  Leads-to with the exception "generation
`g` is over" then gives the era form, with the exception "the power is off".  These are ToyMach's
facts of the same names (`Lantana/ToyMach/Runs.lean`). -/

namespace Era

variable {j g : Nat} {c c' : Cfg Expr GState} {es : List Obs}

/-- A real step from a state where era `g` is live keeps it live, or turns the power off. -/
theorem live_or_off_of_step (hs : ThreadStep j c es c') (hl : threadLive c.2 g) :
    threadLive c'.2 g ∨ c'.2.pow = false := by
  by_cases hpw : c.1[j]? = some .power
  · cases hs with
    | @step tp σ e₁ es e₂ σ₂ efs he hp =>
      dsimp only at hpw hl ⊢
      rw [hpw] at he
      cases he
      rcases primStep_power_inv hp with ⟨-, ⟨-, -, -, rfl⟩ | ⟨hoff, -⟩⟩
      · exact .inr rfl
      · rw [hl.1] at hoff
        cases hoff
  · exact .inl ((threadLive_of_step hs (fun e he hep => hpw (hep ▸ he)) g).2 hl)

variable {τ : Trace (EventCfg Expr GState Obs)}

/-- Along a behaviour, from a position `n` where era `g` is live: at every later position the era
is still live, or the power was off at some position in between. -/
theorem live_or_off_of_isBehavior (hbeh : isBehavior τ) {n k : Nat} (hpos : τ.pos ≤ n)
    (hl : threadLive (τ.seq n).cfg.2 g) (hnk : n ≤ k) :
    threadLive (τ.seq k).cfg.2 g ∨ ∃ m, n ≤ m ∧ m ≤ k ∧ (τ.seq m).cfg.2.pow = false := by
  induction hnk with
  | refl => exact .inl hl
  | @step k hnk ih =>
    rcases ih with hlk | ⟨m, hm, hmk, hp⟩
    · obtain ⟨i, hs⟩ := Lantana.isBehavior_iff.mp hbeh k (Nat.le_trans hpos hnk)
      rcases Cycle.traceStep_cases hs with hs | ⟨_, _, _, heq⟩
      · rcases live_or_off_of_step hs hlk with hl' | hp
        · exact .inl hl'
        · exact .inr ⟨k + 1, Nat.le_succ_of_le hnk, Nat.le_refl _, hp⟩
      · rw [show (τ.seq (k + 1)).cfg = (τ.seq k).cfg from heq]
        exact .inl hlk
    · exact .inr ⟨m, hm, Nat.le_succ_of_le hmk, hp⟩

/-- **A generation ends only by a cut.**  On a behaviour, where era `g` is live and generation
`g` is eventually over, the power is eventually off. -/
theorem eventually_powerOff_of_eventually_gen_lt (hbeh : isBehavior τ) (g : Nat) :
    ((TrProp.state fun σ _ => threadLive σ g) ∧ₜ ◇ₜ TrProp.state fun σ _ => g < σ.gen) τ →
      (◇ₜ TrProp.state fun σ _ => σ.pow = false) τ := by
  rintro ⟨hl, hev⟩
  obtain ⟨k, hk, hg⟩ := TrProp.eventually_iff.mp hev
  rcases live_or_off_of_isBehavior hbeh (Nat.le_refl _) hl hk with hl' | ⟨m, hm, -, hp⟩
  · exact absurd hl'.2 (Nat.ne_of_gt hg)
  · exact TrProp.eventually_iff.mpr ⟨m, hm, hp⟩

/-- A generation ends only by a cut, on leads-to: on a behaviour, where the trigger says that era
`g` is live, the exception "generation `g` is over" becomes "the power is off". -/
theorem leadsTo_or_powerOff_of_leadsTo_or_gen_lt (hbeh : isBehavior τ)
    {P Q : TrProp (EventCfg Expr GState Obs)}
    (hP : P ⊆ TrProp.state fun σ _ => threadLive σ g) :
    (P ⇝ₜ (Q ∨ₜ TrProp.state fun σ _ => g < σ.gen)) τ →
      (P ⇝ₜ (Q ∨ₜ TrProp.state fun σ _ => σ.pow = false)) τ := by
  intro h
  refine TrProp.leadsTo_iff.mpr fun n hn hPn => ?_
  obtain ⟨m, hnm, hQ | hg⟩ := TrProp.leadsTo_iff.mp h n hn hPn
  · exact ⟨m, hnm, .inl hQ⟩
  · obtain ⟨k, hk, hp⟩ := TrProp.eventually_iff.mp
      (eventually_powerOff_of_eventually_gen_lt (hbeh.always n hn) g
        ⟨hP _ hPn, TrProp.eventually_iff.mpr ⟨m, hnm, hg⟩⟩)
    exact ⟨k, hk, .inr hp⟩

/-- The era form from its form per generation: on a behaviour, where the trigger holds only
while the power is on, and for every `g` the trigger in generation `g` leads to the goal or to
the end of generation `g`, the trigger leads to the goal or to the power off. -/
theorem leadsTo_or_powerOff_of_forall_gen (hbeh : isBehavior τ)
    {P Q : TrProp (EventCfg Expr GState Obs)} (hP : P ⊆ TrProp.state fun σ _ => σ.pow = true)
    (h : ∀ g, ((P ∧ₜ TrProp.state fun σ _ => σ.gen = g) ⇝ₜ
      (Q ∨ₜ TrProp.state fun σ _ => g < σ.gen)) τ) :
    (P ⇝ₜ (Q ∨ₜ TrProp.state fun σ _ => σ.pow = false)) τ := by
  refine TrProp.leadsTo_iff.mpr fun n hn hPn => ?_
  have hg : TrProp.state (fun σ _ => σ.gen = (τ.seq n).cfg.2.gen) { τ with pos := n } := rfl
  exact TrProp.leadsTo_iff.mp
    (leadsTo_or_powerOff_of_leadsTo_or_gen_lt hbeh (fun _ ⟨hP', hg'⟩ => ⟨hP _ hP', hg'⟩)
      (h (τ.seq n).cfg.2.gen)) n hn ⟨hPn, hg⟩

end Era

end Fairness
