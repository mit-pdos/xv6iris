/-
MachToy: the machine-mode rules of task R1 at the toy kernel's instructions.

Each theorem here instantiates one rule of `MachCSL/WpMmodeBranch.lean` or
`MachCSL/WpMmodeDev.lean` at an instruction of the toy kernel.  The instruction fact comes
from the kernel's text (`text_instr`), the register and address premises close by `decide`,
and the next pc is the kernel's named address.  So the rules' premises fit the decode facts
of `MachToy/Kernel.lean`.  The theorems are checks: the kernel's proof applies the rules
themselves.
-/
import MachToy.Kernel
import MachCSL.WpMmodeBranch
import MachCSL.WpMmodeDev
import MachCSL.MConfBoot

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The branches -/

/-- `beqz t0, primary` at `80000008`: the primary, whose `t0` is zero, goes to `primary`; a
secondary falls through to `spin`. -/
theorem check_split [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSplit ∗ ctxTok cpu curCtx ∗
    gpr cpu 5#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (if v = 0#64 then pcPrimary else pcSpin) -∗
        ctxTok cpu curCtx -∗ gpr cpu 5#5 (DFrac.own 1) v -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_beqz (GF := GF) cpu dq c hok pcSplit false 0x14#13 5#5 (by decide) v
  rw [show pcSplit + BitVec.signExtend 64 0x14#13 = pcPrimary by decide,
    show pcSplit + instrLen false = pcSpin by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcSplit _ (by rfl)) $$ Ht

/-- `beqz t2, spin` at `80000010`: back to `spin` while the flag read is zero, else on to
`80000014`. -/
theorem check_spinBr [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSpinBr ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (if v = 0#64 then pcSpin else pcPastSpin) -∗
        ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_beqz (GF := GF) cpu dq c hok pcSpinBr false 0x1FFC#13 7#5 (by decide) v
  rw [show pcSpinBr + BitVec.signExtend 64 0x1FFC#13 = pcSpin by decide,
    show pcSpinBr + instrLen false = pcPastSpin by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcSpinBr _ (by rfl)) $$ Ht

/-! ## The jumps -/

/-- `j sechalt` at `80000014`. -/
theorem check_pastSpin [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcPastSpin ∗ ctxTok cpu curCtx ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSecHalt -∗ ctxTok cpu curCtx -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_j (GF := GF) cpu dq c hok pcPastSpin false 4#21
  rw [show pcPastSpin + BitVec.signExtend 64 4#21 = pcSecHalt by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcPastSpin _ (by rfl)) $$ Ht

/-- `j .` at `80000018`, the secondaries' halt. -/
theorem check_secHalt [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSecHalt ∗ ctxTok cpu curCtx ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSecHalt -∗ ctxTok cpu curCtx -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_j (GF := GF) cpu dq c hok pcSecHalt false 0#21
  rw [show pcSecHalt + BitVec.signExtend 64 0#21 = pcSecHalt by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcSecHalt _ (by rfl)) $$ Ht

/-- `j .` at `80000038`, the primary's halt. -/
theorem check_halt [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcHalt ∗ ctxTok cpu curCtx ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcHalt -∗ ctxTok cpu curCtx -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_j (GF := GF) cpu dq c hok pcHalt false 0#21
  rw [show pcHalt + BitVec.signExtend 64 0#21 = pcHalt by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcHalt _ (by rfl)) $$ Ht

/-! ## The stores to the UART

The toy runs in a booted hart's configuration, whose PMP entries are all off, so the PMP
premise of `wp_m_sb_dev` comes from `bootConfOf_pmpOkAt`. -/

/-- The first UART's transmit register is the device byte at `uartAddr`. -/
theorem uartAddr_decode : devDecode uartAddr = some (.uart .uart0, 0) := by decide

theorem uartAddr_byteOk : devByteOk uartAddr := by decide

/-- `sb t2, 0(t3)` at `80000024`: the accessor of the first UART's transmit register takes
the low byte of `t2`. -/
theorem check_sbA [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :
    toyText (GF := GF) ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗ pcIs cpu pcSbA ∗
    ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗ gpr cpu 7#5 (DFrac.own 1) v ∗
    devWriteAU (.uart .uart0) 0 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu pcLiB -∗ ctxTok cpu curCtx -∗
        gpr cpu 28#5 (DFrac.own 1) uartAddr -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_sb_dev (GF := GF) cpu dq (bootConfOf z) (bootConfOf_ok z) pcSbA false 0#12 28#5 7#5
    (by decide) (by decide) uartAddr v (.uart .uart0) 0 uartAddr (by decide) uartAddr_decode
    uartAddr_byteOk (bootConfOf_pmpOkAt z uartAddr 1) Ψ
  rw [show pcSbA + instrLen false = pcLiB by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcSbA _ (by rfl)) $$ Ht

/-- `sb t2, 0(t3)` at `8000002c`, the second byte. -/
theorem check_sbB [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :
    toyText (GF := GF) ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗ pcIs cpu pcSbB ∗
    ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗ gpr cpu 7#5 (DFrac.own 1) v ∗
    devWriteAU (.uart .uart0) 0 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu pcLiOne -∗ ctxTok cpu curCtx -∗
        gpr cpu 28#5 (DFrac.own 1) uartAddr -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_sb_dev (GF := GF) cpu dq (bootConfOf z) (bootConfOf_ok z) pcSbB false 0#12 28#5 7#5
    (by decide) (by decide) uartAddr v (.uart .uart0) 0 uartAddr (by decide) uartAddr_decode
    uartAddr_byteOk (bootConfOf_pmpOkAt z uartAddr 1) Ψ
  rw [show pcSbB + instrLen false = pcLiOne by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcSbB _ (by rfl)) $$ Ht

end MachToy
