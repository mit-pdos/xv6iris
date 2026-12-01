import MachCSL.UWait

/-! # The two restarts of a hart's cycle differ

A tickless restart is not a ticking one, at any `exit_wait`: `riscvStep false ew ≠ riscvStep
true ew'` (`Cycle.riscvStep_false_ne_true`).  The witness is a walk of the user tier's runner
(`MachCSL.runRW`) that a parked hart's whole cycle completes (`MachCSL.uw_tryStep`) and that
refuses the clock tick, whose last event writes `mtime` outside the walk's footprint.

The fact is what makes the tick a real choice: at a live boundary a restart that is not a grant
exists (`Tick.exists_not_grant`, `MachCSL/Liveness/Cycle.lean`).  It is apart from `Cycle.lean`
because the walk's file `MachCSL/UWait.lean` imports Iris-Lean's weakest precondition, while
`Cycle.lean` is stated on Lantana, and Lantana and Iris-Lean both declare
`Iris.Stuckness.MaybeReducible`: no module can import both.  This file therefore does not import
Lantana, and `Tick.exists_not_grant` takes the fact as a hypothesis.  When the base is on
Lantana's weakest precondition, the proof can move back into `Cycle.lean` and the hypothesis can
go.

**History.**  Subsection 3.0 of `MachCSL/Liveness/Cycle.lean` until 2026-12-01 (lane `mach-toy`,
task L2), which moved it here unchanged. -/

namespace Fairness

open MachCSL Sail Sail.ArchSem LeanRV64D

namespace Cycle

/-- A footprint that reads every register but the two PLIC wires (the oracle answers those) and
writes every register but `cur_privilege` and `mtime`. -/
def tickFoot : UFoot where
  Dr r := decide (r ≠ .sig_meip ∧ r ≠ .sig_seip)
  Dw r := decide (r ≠ .cur_privilege ∧ r ≠ .mtime)
  Dany _ := true
  noPriv := rfl

theorem runRW_bind_none_of {X Y : Type} (D : UFoot) (m : SailM X) (f : X → SailM Y)
    (h : ∀ orc s y, runRW D orc s (f y) = none) (orc : UOrc) (s : UWSt) :
    runRW D orc s (m >>= f) = none := by
  rw [runRW_bind]
  cases runRW D orc s m with
  | none => rfl
  | some r => exact h _ _ _

/-- The walk refuses the clock tick: it ends by writing `mtime`. -/
theorem runRW_tick_clock (orc : UOrc) (s : UWSt) :
    runRW tickFoot orc s (Functions.tick_clock ()) = none := by
  have hjp : ∀ orc s, runRW tickFoot orc s (do
      let t ← readReg Register.mtime
      writeReg Register.mtime (BitVec.addInt t 1)) = none := by
    intro orc s
    refine runRW_bind_none_of _ _ _ (fun orc s y => ?_) orc s
    rfl
  unfold Functions.tick_clock Functions.clint_tick_clock
  refine runRW_bind_none_of _ _ _ (fun orc s p => ?_) orc s
  refine runRW_bind_none_of _ _ _ (fun orc s b => ?_) orc s
  cases b
  · exact hjp orc s
  · exact runRW_bind_none_of _ _ _ (fun orc s v =>
      runRW_bind_none_of _ _ _ (fun orc s u => hjp orc s) orc s) orc s

/-- The two restarts differ: a tickless restart is not a ticking one, at any `exit_wait`.  The
parked cycle's walk rests on one `bv_decide` certificate of the user tier (`ucIp_mask`), an axiom
of the family the audit allows. -/
theorem riscvStep_false_ne_true (ew ew' : Bool) : riscvStep false ew ≠ riscvStep true ew' := by
  intro heq
  obtain ⟨f0⟩ : Nonempty RegFile := ⟨fun r => by cases r <;> exact default⟩
  let rs : RegFile :=
    ((((f0.set .misa 0x800000000014112D#64).set .cur_privilege .User).set .mstatus 0#64).set
      .hart_state (.HART_WAITING (.WAIT_WRS_STO, default))).set .written_trigger_index none
  let s : UWSt := ⟨fun _ => none, rs, fun _ => none, false⟩
  have hD : UcFoot tickFoot := by constructor <;> rfl
  have hW : UwFoot tickFoot := by constructor <;> rfl
  have hm : UcMisa tickFoot s := ⟨rfl, rfl⟩
  have htw : Functions._get_Mstatus_TW (s.file .mstatus) = 0#1 := by
    show Functions._get_Mstatus_TW 0#64 = 0#1
    decide
  obtain ⟨meip, seip, orc', h⟩ := uw_tryStep hD hW (UOrc.dflt f0) s .WAIT_WRS_STO default ew hm
    rfl htw (fun h => by cases h) rfl rfl
  have h1 : runRW tickFoot (UOrc.dflt f0) s (riscvStep false ew) =
      some ((), (uwLand ew .WAIT_WRS_STO s meip seip).2, orc') := by
    unfold riscvStep
    rw [runRW_bind_some _ _ _ _ _ _ _ _ h]
    rfl
  have h2 : runRW tickFoot (UOrc.dflt f0) s (riscvStep true ew') = none := by
    unfold riscvStep
    exact runRW_bind_none_of _ _ _ (fun orc s _ => runRW_tick_clock orc s) _ _
  rw [heq, h2] at h1
  exact absurd h1 (by simp)

end Cycle

end Fairness
