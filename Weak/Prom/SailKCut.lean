/-
Weak/Prom: **THE CUT OF A CYCLE AT EVERY PLATFORM `P`** (decisions Rev 3 delta 2; plan of record rev 2 §5 Q3; spike
U0.2c, change `tltprollpwvr`, `SpikeU2Cut.lean`).

The model's cycle at platform `P` (the LR/SC reservation predicate's value at each physical address) is
`riscvStepP P = riscvStep._rp P` (SailExec.lean `subst_cone%`: 10 definitions of the predicate's cone copied as
functions of `P`; `riscvStepP_opaque`: at the model's own opaque predicate it IS `riscvStep`, by `rfl`).  The kit cuts
it as SailCyc cuts `riscvStep`: `riscvStepP P tick = cyHeadP P >>= cyTail · tick` (`riscvStepP_split`), with the
tail `cyTail` OUTSIDE the cone (shared, `kTail`) and the head `cyHeadP P` over the `_rp` copies.  The head's program
equations `uc_runHartActive_eqP`, `uc_tryStep_eqP` are MachCSL's `uc_runHartActive_eq`, `uc_tryStep_eq` (UCycleDefs)
transcribed onto the copies, with the same proofs; `cyHeadP_opaque` checks the head at the opaque predicate.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailCyc
import Weak.Prom.SailExec
import MachCSL.UCycleDefs

namespace Weak.Prom.SailS0

open MachCSL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Register HartState Step ExecutionResult FetchResult ExceptionType

/-- `uxaExecAs` (MachCSL UExecAluGpr) over `execute._rp P`. -/
noncomputable def uxaExecAsP (P : BitVec 64 → Bool) (ast : instruction) : SailM ExecutionResult := do
  match ← execute._rp P ast with
  | .ExecuteAs i => execute._rp P i
  | r => pure r

/-- `ucAfterFetch` (MachCSL UCycleDefs) over `execute._rp P`. -/
noncomputable def ucAfterFetchP (P : BitVec 64 → Bool) (fr : FetchResult) : SailM Step := do
  match (ext_fetch_hook fr) with
  | .F_Ext_Error e => (pure (Step_Ext_Fetch_Failure e))
  | .F_Error (e, addr) => (pure (Step_Fetch_Failure ((virtaddr.Virtaddr addr), e)))
  | .F_RVC h =>
    (do
      (instr_announce h)
      let instbits : instbits := (zero_extend (m := 32) h)
      let instruction ← do (ext_decode_compressed h)
      if ((← (is_landing_pad_expected ())) : Bool)
      then
        (do
          let r ← do (trap (make_landing_pad_exception ()))
          (pure (Step_Execute (r, instbits))))
      else
        (do
          if ((← (currentlyEnabled extension.Ext_Zca)) : Bool)
          then
            (do
              writeReg nextPC (BitVec.addInt (← readReg PC) 2)
              let result ← uxaExecAsP P instruction
              (pure (Step_Execute (result, instbits))))
          else (pure (Step_Execute ((Illegal_Instruction ()), instbits)))))
  | .F_Base w =>
    (do
      (instr_announce w)
      let instbits : instbits := (zero_extend (m := 32) w)
      let instruction ← do (ext_decode w)
      if (((← (is_landing_pad_expected ())) && (Functions.not (is_lpad_instruction instruction))) : Bool)
      then
        (do
          let r ← do (trap (make_landing_pad_exception ()))
          (pure (Step_Execute (r, instbits))))
      else
        (do
          writeReg nextPC (BitVec.addInt (← readReg PC) 4)
          let result ← uxaExecAsP P instruction
          (pure (Step_Execute (result, instbits)))))

set_option linter.unusedSimpArgs false in
/-- **`run_hart_active`, cut at the fetch, at platform `P`** (MachCSL `uc_runHartActive_eq` over the copy, the same
proof). -/
theorem uc_runHartActive_eqP (P : BitVec 64 → Bool) : run_hart_active._rp P 0 =
    ucDispatch >>= fun o => match o with
      | some ip => pure (Step_Pending_Interrupt ip)
      | none => fetch () >>= ucAfterFetchP P := by
  simp only [run_hart_active._rp, ucDispatch, bind_assoc, SailME.run, PreSail.PreSailME.run,
    ExceptT.run_bind, run_liftM, pure_bind]
  congr 1; funext p; congr 1; funext o
  cases o with
  | some ip =>
    obtain ⟨i, q⟩ := ip
    simp only [ExceptT.run_bind, run_SailME_throw, pure_bind]
  | none =>
    simp only [ExceptT.run_bind, pure_bind, bindCont_ok, run_liftM, bind_assoc]
    congr 1; funext fr
    cases fr <;> simp only [ucAfterFetchP, uxaExecAsP, ext_fetch_hook, get_config_print_instr,
      ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc, Bool.false_eq_true, ite_false]
    all_goals try rfl
    all_goals (congr 1; funext ann; congr 1; funext i; congr 1; funext lp)
    · by_cases hlp : (lp && Functions.not (is_lpad_instruction i)) = true
      · rw [if_pos hlp, if_pos hlp]
        simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc]
      · rw [if_neg hlp, if_neg hlp]
        simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc, bindCont_ok]
        congr 1; funext pc; congr 1; funext u; congr 1; funext r
        split <;> simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc,
          bindCont_ok]
    · by_cases hlp : lp = true
      · rw [if_pos hlp, if_pos hlp]
        simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc]
      · rw [if_neg hlp, if_neg hlp]
        simp only [ExceptT.run_bind, pure_bind, run_liftM, bind_assoc, bindCont_ok]
        congr 1; funext z
        by_cases hz : z = true
        · rw [if_pos hz, if_pos hz]
          simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc, bindCont_ok]
          congr 1; funext pc; congr 1; funext u; congr 1; funext r
          split <;> simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind, run_liftM, bind_assoc,
            bindCont_ok]
        · rw [if_neg hz, if_neg hz]
          simp only [ExceptT.run_pure, pure_bind]

/-- `ucBody` over the copy (`run_hart_waiting` does not reach the predicate: not copied). -/
noncomputable def ucBodyP (P : BitVec 64 → Bool) (hs : HartState) : SailM Step :=
  match hs with
  | .HART_WAITING (wr, instbits) => run_hart_waiting 0 wr instbits false
  | .HART_ACTIVE () => run_hart_active._rp P 0

/-- `uc_tryStep_eq` over the copy (the same proof). -/
theorem uc_tryStep_eqP (P : BitVec 64 → Bool) :
    try_step._rp P 0 false = ucPrelude >>= fun hs => ucBodyP P hs >>= ucFinish := by
  simp only [try_step._rp, ucPrelude, ucBodyP, bind_assoc]
  congr 1; funext p; congr 1; funext b; congr 1; funext u; congr 1; funext hs
  congr 1; funext st
  cases st with
  | Step_Execute p =>
    obtain ⟨r, ib⟩ := p
    cases r <;> simp only [ucFinish, ucArm, ucRetired, ucEpilogue, bind_assoc, pure_bind] <;> rfl
  | _ => simp only [ucFinish, ucArm, ucRetired, ucEpilogue, bind_assoc, pure_bind] <;> rfl

/-- **THE HEAD OF A CYCLE AT PLATFORM `P`**. -/
noncomputable def cyHeadP (P : BitVec 64 → Bool) : SailM Bool :=
  ucPrelude >>= fun hs => ucBodyP P hs >>= fun st => ucArm st >>= fun _ => pure (ucRetired st)

/-- **THE CUT AT PLATFORM `P`**: head, then the shared tail. -/
theorem riscvStepP_split (P : BitVec 64 → Bool) (tick : Bool) :
    riscvStepP P tick = cyHeadP P >>= fun ret => cyTail ret tick := by
  simp only [riscvStepP, MachCSL.riscvStep._rp, uc_tryStep_eqP, cyHeadP, cyTail, ucFinish, bind_assoc, pure_bind]

/-- At the opaque predicate the head is `cyHead`. -/
theorem cyHeadP_opaque : cyHeadP xv6_resv_matches = cyHead := by
  unfold cyHeadP cyHead ucBodyP ucBody; rfl

end Weak.Prom.SailS0
