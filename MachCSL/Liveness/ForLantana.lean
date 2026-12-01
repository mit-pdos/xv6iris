import Lantana.Temporal

/-! # What Lantana lacks

The general definitions and lemmas that `MachCSL/Liveness/Fairness.lean` needs and Lantana does
not have.  Nothing here is specific to MachCSL: each declaration is stated over Lantana's own
notions, in Lantana's namespace and with Lantana's names, and its docstring says which file of
Lantana it belongs in.  The file goes away when Lantana has them.

1. The response form of an action (`Fairness.Action.response`): wherever the action is enabled,
   it is enabled and granted then or later.  xv6 states RVWMO's Progress Axiom in this form.  The
   response form gives strong fairness (`Fairness.Action.strongFair_of_response`).
2. Weak fairness from a certain grant (`Fairness.Action.weakFair_of_own_certain`): where every
   attempt of a thread's view of an action is granted, a thread that steps infinitely often
   makes the action weakly fair.  A device task at an open gate is the case.
-/

namespace Lantana

open scoped Lantana.TrProp

namespace Fairness.Action

variable {C : Type}

/-- The response form of the action: wherever it is enabled, it is enabled and granted then or
later.  Belongs in `Lantana/Temporal/Fairness/Action.lean`, which would then import
`Lantana/Temporal/LeadsTo.lean`. -/
def response (a : Action C) : TrProp C := a.enabledNow ⇝ₜ (a.enabledNow ∧ₜ a.granted)

/-- The response form gives strong fairness: where the action is enabled infinitely often, each
of those positions is followed by a grant while the action is enabled.  Belongs in
`Lantana/Temporal/Fairness/Action.lean`, beside `response`. -/
theorem strongFair_of_response {a : Action C} : a.response ⊆ a.strongFair := by
  intro τ h hA
  refine TrProp.always_eventually_iff.mpr fun n hn => ?_
  obtain ⟨m, hm, hen⟩ := TrProp.always_eventually_iff.mp hA n hn
  obtain ⟨k, hk, hg⟩ := TrProp.leadsTo_iff.mp h m (Nat.le_trans hn hm) hen
  exact ⟨k, Nat.le_trans hm hk, hg⟩

variable [ThreadSystem C] {i : ThreadId} {a : Action C}

/-- Where every attempt of the thread's view is granted, a thread that steps infinitely often
makes the action weakly fair: from some position on the action is enabled, so each of the
thread's later steps is an attempt, and a grant.  Belongs in
`Lantana/Temporal/Fairness/OwnView.lean`. -/
theorem weakFair_of_own_certain : (stepOfInfOften i ∧ₜ (a.own i).certain) ⊆ a.weakFair := by
  rintro τ ⟨hsched, hc⟩ hev
  obtain ⟨N, hN, hen⟩ := TrProp.eventually_always_iff.mp hev
  refine TrProp.always_eventually_iff.mpr fun n hn => ?_
  obtain ⟨m, hm, hs⟩ :=
    TrProp.always_eventually_iff.mp hsched (max n N) (Nat.le_trans hn (Nat.le_max_left _ _))
  have hA := hen m (Nat.le_trans (Nat.le_max_right _ _) hm)
  exact ⟨m, Nat.le_trans (Nat.le_max_left _ _) hm, hA,
    hc m (Nat.le_trans hN (Nat.le_trans (Nat.le_max_right _ _) hm)) ⟨hs, hA⟩⟩

end Fairness.Action

end Lantana

/-! ## Fair scheduling along a map of runs

3. Fair scheduling carries along a map of runs that keeps every thread's activity and takes every
   step to a step (`Lantana.fairScheduling_map`).  The map from a run with events to its
   configurations is the case (`Lantana.EventCfg.cfg`): Lantana's `EventCfg.active_cfg` and
   `EventCfg.step_cfg` are the two premises, and `Fairness.Hyps.sched_cfg`
   (`MachCSL/Liveness/Hyps.lean`) applies it.
-/

namespace Lantana

open scoped Lantana.TrProp

variable {C D : Type} [ThreadSystem C] [ThreadSystem D]

/-- Fair scheduling carries along a map of runs that keeps every thread's activity and takes
every step to a step.  Belongs in `Lantana/Temporal/Fairness/Scheduling.lean`.  Its case for a
run with events and its configurations belongs in `Lantana/ProgramLogic/Configuration.lean`,
beside `EventCfg.isBehavior_map`. -/
theorem fairScheduling_map {f : C → D}
    (hact : ∀ i c, ThreadSystem.active i (f c) ↔ ThreadSystem.active i c)
    (hstep : ∀ i c c', ThreadSystem.step i c c' → ThreadSystem.step i (f c) (f c'))
    {τ : Trace C} (h : fairScheduling τ) : fairScheduling (τ.map f) := by
  intro i hinf
  have hinf' : (□ₜ ◇ₜ (Fairness.Sched.action (C := C) i).enabledNow) τ :=
    TrProp.always_eventually_iff.mpr fun n hn =>
      let ⟨m, hm, hA⟩ := TrProp.always_eventually_iff.mp hinf n hn
      ⟨m, hm, (hact i _).mp hA⟩
  refine TrProp.always_eventually_iff.mpr fun n hn => ?_
  obtain ⟨m, hm, hA, hs⟩ := TrProp.always_eventually_iff.mp (h i hinf') n hn
  exact ⟨m, hm, (hact i _).mpr hA, hstep i _ _ hs⟩

end Lantana
