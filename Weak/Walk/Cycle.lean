/-
**The Sail cycle, its boundary pins, and the cut of a cycle at every platform `P`**, for every program (no litmus
binary is imported; the cut is the last section).
* The pins: `mipv`, `cfgPin` (every register a cycle of the kit's instructions reads, other than `PC`, `mip`, the
  GPRs and the counters, at its power-on value), the file operations `pf`/`agree` (`pf_eq`, `agree_pf`), and
  `mPin mt` (Instr/Side.lean), the M-mode boundary pins.
* The tail of a cycle, `cyTail`, the closed representative `rep`, `RegPin.set_same'`/`RegPin.set_ne`.
* The cycle's fixed templates: the tick's `tickTm`, the fetch's `fetchTm`.
* The cut.  The model's cycle at platform `P` (the LR/SC reservation predicate's value at each physical address) is
  `riscvStepP P = riscvStep._rp P` (Emit/Model.lean `subst_cone%`; `riscvStepP_opaque`: at the model's own opaque
  predicate it IS `riscvStep`, by `rfl`).  The kit cuts it: `riscvStepP P tick = cyHeadP P >>= cyTail · tick`
  (`riscvStepP_split`), with the tail `cyTail` OUTSIDE the cone (shared) and the head `cyHeadP P` over the `_rp`
  copies.  The head's program equations `uc_runHartActive_eqP`, `uc_tryStep_eqP` are MachCSL's `uc_runHartActive_eq`,
  `uc_tryStep_eq` (UCycleDefs) transcribed onto the copies, with the same proofs.  The P-copies (`uxaExecAsP`,
  `ucAfterFetchP`, `uc_runHartActive_eqP`, `ucBodyP`, `uc_tryStep_eqP`) copy MachCSL helpers, which run at the
  opaque predicate.
A program's start file agrees with the M-mode pins for all eight CPUs (`Program.file_agree`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Walk.Templates
import MachCSL.UCycleDefs
import MachCSL.BootRun
import MachCSL.ArchReset
import MachCSL.Platform
import Vtest.XState
import Weak.Emit.Model

namespace Weak.Walk

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open PromiseMach.PLabel

/-! ## 1. The pins and the power-on file -/

/-- `mip.MTIP` set (after the first tick: `mtimecmp = 0`) or not. -/
def mipv (mt : Bool) : BitVec 64 := if mt then 0x80#64 else 0#64

/-- THE CONFIGURATION PINS: every register a cycle of these instructions reads, other than `PC`, `mip`, the GPRs
and the counters, at its power-on value. -/
def cfgPin : RegPin
  | .cur_privilege => some .Machine
  | .mcountinhibit => some 0#32
  | .minstretcfg => some 0#64
  | .mcyclecfg => some 0#64
  | .hart_state => some (.HART_ACTIVE ())
  | .misa => some 0x8000000000141105#64
  | .mideleg => some 0#64
  | .sig_meip => some 0#1
  | .sig_seip => some 0#1
  | .mie => some 0#64
  | .mstatus => some 0x0000000a00000000#64
  | .pma_regions => some bootPMA
  | .pmpcfg_n => some (Vector.replicate 64 0#8)
  | .pmpaddr_n => some (Vector.replicate 64 0#64)
  | .htif_tohost_base => some none
  | .elp => some 0#1
  | .mseccfg => some 0#64
  | .mtimecmp => some 0#64
  | .menvcfg => some 0#64
  | _ => none

/-- A file with the pins written over it. -/
def pf (P : RegPin) (f : RegFile) : RegFile := fun r => (P r).getD (f r)

/-- A file agrees with the pins. -/
def agree (P : RegPin) (f : RegFile) : Prop := ∀ r v, P r = some v → f r = v

theorem pf_eq {P : RegPin} {f : RegFile} (h : agree P f) : pf P f = f := by
  funext r; unfold pf
  cases e : P r with
  | none => rfl
  | some v => exact (h r v e).symm

theorem agree_pf (P : RegPin) (f : RegFile) : agree P (pf P f) := fun r v e => by simp only [pf, e, Option.getD_some]

/-! ## 2. Cutting a cycle -/

/-- The tail: `tick_pc`, the `minstret` bump, the optional clock tick. -/
def cyTail (ret tick : Bool) : SailM Unit := ucEpilogue ret >>= fun _ => if tick then tick_clock () else pure ()

/-- The closed representative of the pins. -/
def rep (P : RegPin) : RegFile := pf P Vtest.zeroRegs

theorem RegPin.set_same' (P : RegPin) (r : Register) (v : RegisterType r) : P.set r v r = some v := by
  simp [RegPin.set]

theorem RegPin.set_ne (P : RegPin) {r q : Register} (v : RegisterType r) (h : q ≠ r) : P.set r v q = P q := by
  simp [RegPin.set, h]

/-! ## 3. The cycle's fixed templates -/

/-- The tick's templates (`mtime`, `mip`: tracked CSRs 49, 41; `mcycle` is untracked). -/
def tickTm (tick : Bool) : List Tm := if tick then [.lab (LRegW 49 []), .lab (LRegW 41 [])] else []

/-- The fetch template at `pc` of the word `w`. -/
def fetchTm (pc : Int) (w : BitVec 32) : Tm := .rd 4 w (fun tvs => LIFetch pc tvs)

end Weak.Walk

namespace Weak.Walk

open MachCSL
open LeanRV64D

/-- The boundary pins at M-mode: the power-on configuration (`cfgPin`) and `mip`. -/
def mPin (mt : Bool) : RegPin := cfgPin.set .mip (mipv mt)

end Weak.Walk

/-! ## Weak/Walk: **THE CUT OF A CYCLE AT EVERY PLATFORM `P`**.

The model's cycle at platform `P` (the LR/SC reservation predicate's value at each physical address) is
`riscvStepP P = riscvStep._rp P` (Emit/Model.lean `subst_cone%`: 10 definitions of the predicate's cone copied as
functions of `P`; `riscvStepP_opaque`: at the model's own opaque predicate it IS `riscvStep`, by `rfl`).  The kit cuts
it: `riscvStepP P tick = cyHeadP P >>= cyTail · tick` (`riscvStepP_split`), with the tail `cyTail` (Walk/Cycle.lean)
OUTSIDE the cone (shared, `kTail`) and the head `cyHeadP P` over the `_rp` copies.  The head's program equations
`uc_runHartActive_eqP`, `uc_tryStep_eqP` are MachCSL's `uc_runHartActive_eq`, `uc_tryStep_eq` (UCycleDefs)
transcribed onto the copies, with the same proofs.  This file's P-copies (`uxaExecAsP`, `ucAfterFetchP`,
`uc_runHartActive_eqP`, `ucBodyP`, `uc_tryStep_eqP`) copy MachCSL helpers, which run at the opaque predicate.
No `sorry`, no axiom, no `native_decide`. -/
namespace Weak.Walk

open Weak.Emit

open MachCSL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open LeanRV64D.Register LeanRV64D.HartState LeanRV64D.Step LeanRV64D.ExecutionResult LeanRV64D.FetchResult LeanRV64D.ExceptionType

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

end Weak.Walk
