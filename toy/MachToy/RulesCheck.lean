/-
MachToy: the machine-mode rules at the toy kernel's instructions.

Each theorem here instantiates one rule of `MachCSL/WpMmodeBranch.lean`,
`MachCSL/WpMmodeDev.lean`, `MachCSL/WpMmode.lean`, `MachCSL/WpMmodeAlu.lean`,
`toy/MachCSL/WpMmodeDev4.lean` or `toy/MachCSL/WpMmodeShared2.lean` at an instruction of the toy
kernel.  The instruction fact comes from the kernel's text (`text_instr`), the register and
address premises close by `decide`, and the next pc is the kernel's named address.  So the
rules' premises fit the decode facts of `MachToy/Kernel.lean`.  The driver's proof
(`MachToy/Driver.lean`) applies these instances.

The first sections check the branches, jumps and byte stores of task R1 (the kernel of stages
M0 to M4).  The section on the driver checks the instructions of stage M5 with the rules of
`MachCSL/WpMmode.lean` and its neighbours.  The last section checks the six word stores to
the disk's registers and the poll's load of the used index with the two rules of task R3
(`check_sw`, `check_poll`), and gives the registers the stores reach and the configuration
they leave.
-/
import MachToy.Kernel
import MachCSL.WpMmode
import MachCSL.WpMmodeAlu
import MachCSL.WpMmodeBranch
import MachCSL.WpMmodeDev
import MachCSL.WpMmodeDev4
import MachCSL.WpMmodeShared2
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

/-- `j .` at `80000074`, the primary's halt.  Until stage M5 the halt was at `80000038`. -/
theorem check_done [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcDone ∗ ctxTok cpu curCtx ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcDone -∗ ctxTok cpu curCtx -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_j (GF := GF) cpu dq c hok pcDone false 0#21
  rw [show pcDone + BitVec.signExtend 64 0#21 = pcDone by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcDone _ (by rfl)) $$ Ht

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

/-! ## The driver (stage M5)

Nine of the driver's 16 instructions have a rule: the `lui`, the three `addi`, the two `li`,
the poll's branch, the third byte's `sb` and the halt.  `t1` holds the flag's address from
`pcEntry` on, and `t3` the first UART's from `pcPrimary` on. -/

/-- `lui t4, 0x10001` at `80000038`: `t4` is the disk's registers. -/
theorem check_disk [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcDisk ∗ ctxTok cpu curCtx ∗
    gpr cpu 29#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcDescA -∗ ctxTok cpu curCtx -∗
        gpr cpu 29#5 (DFrac.own 1) diskAddr -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_lui (GF := GF) cpu dq c hok pcDisk false 0x10001#20 29#5 (by decide) v
  rw [show BitVec.signExtend 64 (0x10001#20 ++ 0#12) = diskAddr by decide,
    show pcDisk + instrLen false = pcDescA by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcDisk _ (by rfl)) $$ Ht

/-- `addi t5, t1, -0x800` at `8000003c`: `t5` is the descriptor table. -/
theorem check_descA [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcDescA ∗ ctxTok cpu curCtx ∗
    gpr cpu 30#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcDescW -∗ ctxTok cpu curCtx -∗
        gpr cpu 30#5 (DFrac.own 1) reqDesc -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_addi (GF := GF) cpu dq c hok pcDescA false 0x800#12 30#5 6#5 (by decide)
    (by decide) v flagAddr
  rw [show flagAddr + BitVec.signExtend 64 0x800#12 = reqDesc by decide,
    show pcDescA + instrLen false = pcDescW by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcDescA _ (by rfl)) $$ Ht

/-- `addi t5, t1, -0x7c0` at `80000044`: `t5` is the available ring. -/
theorem check_availA [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcAvailA ∗ ctxTok cpu curCtx ∗
    gpr cpu 30#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcAvailW -∗ ctxTok cpu curCtx -∗
        gpr cpu 30#5 (DFrac.own 1) reqAvail -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_addi (GF := GF) cpu dq c hok pcAvailA false 0x840#12 30#5 6#5 (by decide)
    (by decide) v flagAddr
  rw [show flagAddr + BitVec.signExtend 64 0x840#12 = reqAvail by decide,
    show pcAvailA + instrLen false = pcAvailW by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcAvailA _ (by rfl)) $$ Ht

/-- `addi t5, t1, 0x100` at `8000004c`: `t5` is the used ring. -/
theorem check_usedA [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcUsedA ∗ ctxTok cpu curCtx ∗
    gpr cpu 30#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcUsedW -∗ ctxTok cpu curCtx -∗
        gpr cpu 30#5 (DFrac.own 1) reqUsed -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_addi (GF := GF) cpu dq c hok pcUsedA false 0x100#12 30#5 6#5 (by decide)
    (by decide) v flagAddr
  rw [show flagAddr + BitVec.signExtend 64 0x100#12 = reqUsed by decide,
    show pcUsedA + instrLen false = pcUsedW by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcUsedA _ (by rfl)) $$ Ht

/-- `li t6, 4` at `80000054`. -/
theorem check_liFour [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcLiFour ∗ ctxTok cpu curCtx ∗
    gpr cpu 31#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcNumW -∗ ctxTok cpu curCtx -∗
        gpr cpu 31#5 (DFrac.own 1) 4#64 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_li (GF := GF) cpu dq c hok pcLiFour false 4#12 31#5 (by decide) v
  rw [show BitVec.signExtend 64 4#12 = 4#64 by decide,
    show pcLiFour + instrLen false = pcNumW by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcLiFour _ (by rfl)) $$ Ht

/-- `beqz t2, poll` at `80000068`: back to the poll while the used index read is zero, else on
to the third byte. -/
theorem check_pollBr [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcPollBr ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (if v = 0#64 then pcPoll else pcLiC) -∗
        ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_beqz (GF := GF) cpu dq c hok pcPollBr false 0x1FFC#13 7#5 (by decide) v
  rw [show pcPollBr + BitVec.signExtend 64 0x1FFC#13 = pcPoll by decide,
    show pcPollBr + instrLen false = pcLiC by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcPollBr _ (by rfl)) $$ Ht

/-- `li t2, 0x43` at `8000006c`. -/
theorem check_liC [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcLiC ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSbC -∗ ctxTok cpu curCtx -∗
        gpr cpu 7#5 (DFrac.own 1) 0x43#64 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_li (GF := GF) cpu dq c hok pcLiC false 0x43#12 7#5 (by decide) v
  rw [show BitVec.signExtend 64 0x43#12 = 0x43#64 by decide,
    show pcLiC + instrLen false = pcSbC by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcLiC _ (by rfl)) $$ Ht

/-- `sb t2, 0(t3)` at `80000070`, the third byte.  The rule is the one of the first two bytes;
what changes is the accessor the caller supplies, which must hold the fact that the disk write
has completed (the design note, `briefs/D5-design.md`). -/
theorem check_sbC [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :
    toyText (GF := GF) ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗ pcIs cpu pcSbC ∗
    ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗ gpr cpu 7#5 (DFrac.own 1) v ∗
    devWriteAU (.uart .uart0) 0 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu pcDone -∗ ctxTok cpu curCtx -∗
        gpr cpu 28#5 (DFrac.own 1) uartAddr -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_sb_dev (GF := GF) cpu dq (bootConfOf z) (bootConfOf_ok z) pcSbC false 0#12 28#5 7#5
    (by decide) (by decide) uartAddr v (.uart .uart0) 0 uartAddr (by decide) uartAddr_decode
    uartAddr_byteOk (bootConfOf_pmpOkAt z uartAddr 1) Ψ
  rw [show pcSbC + instrLen false = pcDone by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcSbC _ (by rfl)) $$ Ht

/-! ## The word stores and the poll (task R3, done in H2)

The six word stores to the disk's registers go through `wp_m_sw_dev`
(`toy/MachCSL/WpMmodeDev4.lean`), `wp_m_sb_dev` at width 4; the poll goes through
`wp_m_lhu_auv` (`toy/MachCSL/WpMmodeShared2.lean`), `wp_m_ld_auv` at width 2.  A store's
accessor is the device store's, `devWriteAU .virtio off 4 w Ψ`, and the poll's the shared
load's, `readAUv cpu va 2 K ts Ψ`: the forms of the disk's accessors `drvStore_au` and
`poll_au` (`MachToy/DiskReq.lean`). -/

/-- **A word store of the driver**, `sw rs2, imm(t4)` at `pc` with `t4` at the disk's
registers: the accessor of the disk's register at `off` takes the low word of `rs2`. -/
theorem check_sw [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (pc npc : BitVec 64)
    (imm : BitVec 12) (rs2 : BitVec 5) (hrs2 : rs2 ≠ 0#5) (v : BitVec 64) (off : Nat)
    (hins : (textAt pc).map KInstr.ins =
      some (.STORE (imm, regidx.Regidx rs2, regidx.Regidx 29#5, 4)))
    (hnpc : pc + instrLen false = npc)
    (hdec : devDecode (diskAddr + BitVec.signExtend 64 imm) = some (.virtio, off))
    (hio : devWordOk (diskAddr + BitVec.signExtend 64 imm)) (Ψ : IProp GF) :
    toyText (GF := GF) ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗ pcIs cpu pc ∗
    ctxTok cpu curCtx ∗ gpr cpu 29#5 (DFrac.own 1) diskAddr ∗ gpr cpu rs2 (DFrac.own 1) v ∗
    devWriteAU .virtio off 4 (BitVec.extractLsb' 0 32 v) Ψ ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu npc -∗ ctxTok cpu curCtx -∗
        gpr cpu 29#5 (DFrac.own 1) diskAddr -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_sw_dev (GF := GF) cpu dq (bootConfOf z) (bootConfOf_ok z) pc false imm 29#5 rs2
    (by decide) hrs2 diskAddr v .virtio off _ rfl hdec hio (bootConfOf_pmpOkAt z _ 4) Ψ
  rw [hnpc] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pc _ hins) $$ Ht

/-! The six stores at their instructions, from `sw t5, 0x80(t4)` at `80000040` to
`sw t6, 0x70(t4)` at `80000060`: each premise of `check_sw` closes. -/
example [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :=
  check_sw (GF := GF) cpu dq z pcDescW pcAvailA 0x80#12 30#5 (by decide) v Virtio.offQueueDescLow
    rfl (by decide) (by decide) (by decide) Ψ
example [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :=
  check_sw (GF := GF) cpu dq z pcAvailW pcUsedA 0x90#12 30#5 (by decide) v Virtio.offDriverDescLow
    rfl (by decide) (by decide) (by decide) Ψ
example [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :=
  check_sw (GF := GF) cpu dq z pcUsedW pcLiFour 0xA0#12 30#5 (by decide) v Virtio.offDeviceDescLow
    rfl (by decide) (by decide) (by decide) Ψ
example [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :=
  check_sw (GF := GF) cpu dq z pcNumW pcReadyW 0x38#12 31#5 (by decide) v Virtio.offQueueNum
    rfl (by decide) (by decide) (by decide) Ψ
example [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :=
  check_sw (GF := GF) cpu dq z pcReadyW pcStatusW 0x44#12 7#5 (by decide) v Virtio.offQueueReady
    rfl (by decide) (by decide) (by decide) Ψ
example [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) (Ψ : IProp GF) :=
  check_sw (GF := GF) cpu dq z pcStatusW pcPoll 0x70#12 31#5 (by decide) v Virtio.offStatus
    rfl (by decide) (by decide) (by decide) Ψ

/-- **The poll**, `lhu t2, 2(t5)` at `80000064` with `t5` at the used ring: a plain load of the
used index through the accessor `readAUv`, zero-extended into `t2`. -/
theorem check_poll [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 2) → Nat → IProp GF) :
    toyText (GF := GF) ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcPoll ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ gpr cpu 30#5 (DFrac.own 1) reqUsed ∗ viewLb cpu K ∗
    readAUv cpu (reqUsed + 2#64) 2 K ts Ψ ∗
    ▷ (∀ (w : BitVec (8 * 2)) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu pcPollBr -∗ ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) (BitVec.setWidth 64 w) -∗
        gpr cpu 30#5 (DFrac.own 1) reqUsed -∗ Ψ w tvn -∗ floorLbs cpu (reqUsed + 2#64) 2 tvn -∗
        wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_lhu_auv (GF := GF) cpu dq c hok pcPoll false 2#12 7#5 30#5 (by decide) (by decide)
    v reqUsed (reqUsed + 2#64) (by decide) (by unfold inRam ramBase ramEnd; decide) (by decide)
    K ts Ψ
  rw [show pcPoll + instrLen false = pcPollBr by decide] at e
  iintro ⟨#Ht, H⟩
  iapply e
  iframe H
  iapply (text_instr (GF := GF) pcPoll _ (by rfl)) $$ Ht

/-- The registers the six stores reach, in the driver's order: the offset from `t4`, the
register's offset in the disk's window, and the source register's value. -/
def drvStores : List (BitVec 12 × Nat × BitVec 64) :=
  [(0x80#12, Virtio.offQueueDescLow, reqDesc), (0x90#12, Virtio.offDriverDescLow, reqAvail),
   (0xA0#12, Virtio.offDeviceDescLow, reqUsed), (0x38#12, Virtio.offQueueNum, 4#64),
   (0x44#12, Virtio.offQueueReady, 1#64), (0x70#12, Virtio.offStatus, 4#64)]

/-- Each store reaches its register of the disk, at a word-aligned device address that
`devWordOk` accepts (spelt out: a device address, 4-aligned, inside the window the S-mode
rule checks). -/
theorem drvStores_decode : ∀ s ∈ drvStores,
    devDecode (diskAddr + BitVec.signExtend 64 s.1) = some (.virtio, s.2.1) ∧
      devAddr (diskAddr + BitVec.signExtend 64 s.1) = true ∧
      (diskAddr + BitVec.signExtend 64 s.1).toNat % 4 = 0 ∧
      0x20C0000 < (diskAddr + BitVec.signExtend 64 s.1).toNat ∧
      (diskAddr + BitVec.signExtend 64 s.1).toNat + 4 ≤ 0x12000000 := by
  decide

/-- The six stores, in order, take a reset disk to the driver's configuration: each register
write is defined, and the last one leaves `toyCfg`.  A store writes the low word of its source
register. -/
theorem drvStores_cfg (v : VirtioState) (hv : v.cfg = Virtio.cfg0) :
    (drvStores.foldlM (fun v s => Virtio.write v s.2.1 (BitVec.extractLsb' 0 32 s.2.2)) v).map
      VirtioState.cfg = some toyCfg := by
  obtain ⟨cfg, isr, seen, inflight, usedIdx, disk, cache, taken, cap⟩ := v
  simp only at hv
  subst hv
  simp [drvStores, List.foldlM, Virtio.write, Virtio.offStatus, Virtio.offDeviceFeaturesSel,
    Virtio.offDriverFeaturesSel, Virtio.offDriverFeatures, Virtio.offQueueSel, Virtio.offShmSel,
    Virtio.offQueueNum, Virtio.offQueueReady, Virtio.offQueueNotify, Virtio.offInterruptAck,
    Virtio.offQueueDescLow, Virtio.offQueueDescHigh, Virtio.offDriverDescLow,
    Virtio.offDriverDescHigh, Virtio.offDeviceDescLow, Virtio.offDeviceDescHigh, Virtio.cfg0,
    toyCfg, Virtio.qsizeOk, Virtio.setLo, reqDesc, reqAvail, reqUsed, Virtio.queueNumMax]

end MachToy
