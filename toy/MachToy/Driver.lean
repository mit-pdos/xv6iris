/-
MachToy: the primary's driver code is safe, from `pcDisk` to the halt (stage M5, task H2).

After the store of the flag the primary runs the disk's driver: six word stores to the disk's
registers, a loop that polls the used index, the third byte to the first UART, and the halt.
The proof applies one rule per instruction, through the checks of `MachToy/RulesCheck.lean`:
`lui`, three `addi`, `li` and the six word stores (`check_sw`, `wp_m_sw_dev`), then the poll
(`check_poll`, `wp_m_lhu_auv`) and its branch, `li` and the byte store (`check_sbC`), and the
halt.

The disk is reached through its two accessors only (`MachToy/DiskReq.lean`).  Each word store's
accessor moves the stage token one stage (`drvStore_au` and its instances); the poll's says the
load read 0 or the durable fact holds (`poll_au`).  The poll is a loop: a read of 0 goes round
again, by Löb induction, and a read of anything else falls through with `sectorDone`.

The store of the third byte takes its accessor as a premise, given the durable fact
(`thirdAU`).  Today's first UART gives it for any byte (`uart0_thr_au`); the pinned UART of stage
M3 will ask for `sectorDone`.

The driver runs at the empty bill: the primary's promise is discharged at the flag's store, so
the code from `pcDisk` on uses the rules as they are, and `driver_safe` ends in the uniform form
`wpLoop cpu`.  A proof of the primary under a bill ends at `pcDisk` with that premise.
-/
import MachToy.HartBase
import MachToy.Flag
import MachToy.DiskReq

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **The third byte's accessor**, with the durable fact at hand: the store of `0x43` to the
first UART's transmit register, in the form `wp_m_sb_dev` takes it, returning `Ψ`. -/
def thirdAU (Ψ : IProp GF) : IProp GF :=
  iprop(sectorDone -∗ devWriteAU (.uart .uart0) 0 1 (BitVec.extractLsb' 0 8 (0x43#64 : BitVec 64)) Ψ)

/-- The primary's halt at `80000074` loops there for ever. -/
theorem done_safe [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ⊢
      mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcDone -∗ ctxTok cpu curCtx -∗ wpLoop cpu :=
  halt_safe cpu dq c hok pcDone (by rfl)

/-- **The third byte and the halt**: at `8000006c`, with the durable fact, `li t2, 0x43`, the
store of the byte through its accessor, and the halt. -/
theorem third_safe [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (Ψ : IProp GF)
    (v7 : BitVec 64) :
    toyText (GF := GF) ∗ thirdAU Ψ ∗ sectorDone ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗
      pcIs cpu pcLiC ∗ ctxTok cpu curCtx ∗ gpr cpu 7#5 (DFrac.own 1) v7 ∗
      gpr cpu 28#5 (DFrac.own 1) uartAddr ⊢
      wpLoop cpu := by
  iintro ⟨#Ht, HAU, #Hd, HmConf, Hclock, Hpc, Htok, Hx7, Hx28⟩
  have hok := bootConfOf_ok (GF := GF) z
  -- 8000006c: li t2, 0x43
  iapply check_liC cpu dq (bootConfOf z) hok v7
  iframe Ht HmConf Hclock Hpc Htok Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  -- 80000070: sb t2, 0(t3)
  iapply check_sbC cpu dq z (0x43#64) Ψ
  iframe Ht HmConf Hclock Hpc Htok Hx28 Hx7
  isplitl [HAU]
  · unfold thirdAU
    iapply HAU
    iexact Hd
  inext
  iintro HmConf Hclock Hpc Htok _ _ _
  -- 80000074: j .
  iapply done_safe cpu dq (bootConfOf z) hok $$ Ht HmConf Hclock Hpc Htok

/-- **The poll's loop**, from `80000064` with `t5` at the used ring: the load of the used index
through the disk's accessor, then the branch.  A read of 0 goes round again; any other read
holds the durable fact and falls through to the third byte. -/
theorem poll_safe [CurCtx] (γ : DiskNames) (cpu : CPU) (dq : DFrac) (z : BootGarb)
    (Ψ : IProp GF) :
    toyText (GF := GF) ∗ diskReqInv γ ⊢
      ∀ v7 : BitVec 64, thirdAU Ψ -∗ mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗
        pcIs cpu pcPoll -∗ ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) v7 -∗
        gpr cpu 30#5 (DFrac.own 1) reqUsed -∗ gpr cpu 28#5 (DFrac.own 1) uartAddr -∗
        wpLoop cpu := by
  have hok := bootConfOf_ok (GF := GF) z
  iintro ⟨#Ht, #Hinv⟩
  iloeb as IH
  iintro %v7 HAU HmConf Hclock Hpc Htok Hx7 Hx30 Hx28
  icases ctxTok_viewLb cpu curCtx $$ Htok with ⟨Htok, %K, #HK⟩
  -- 80000064: lhu t2, 2(t5)
  iapply check_poll cpu dq (bootConfOf z) hok v7 K [] _
  iframe Ht HmConf Hclock Hpc Htok Hx7 Hx30 HK
  isplitl []
  · iapply poll_au γ cpu K
    iexact Hinv
  inext
  iintro %w %tvn HmConf Hclock Hpc Htok Hx7 Hx30 HΨ _
  -- 80000068: beqz t2, poll
  iapply check_pollBr cpu dq (bootConfOf z) hok (BitVec.setWidth 64 w)
  iframe Ht HmConf Hclock Hpc Htok Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  by_cases hw : BitVec.setWidth 64 w = 0#64
  · -- read 0: round again
    ihave Hpc := pcIs_pos cpu _ _ _ hw $$ Hpc
    iapply IH $$ %(BitVec.setWidth 64 w) HAU HmConf Hclock Hpc Htok Hx7 Hx30 Hx28
  · -- read anything else: the durable fact holds
    ihave Hpc := pcIs_neg cpu _ _ _ hw $$ Hpc
    icases HΨ with (%hw0 | #Hd)
    · exact absurd (by rw [hw0]; rfl) hw
    iapply third_safe cpu dq z Ψ (BitVec.setWidth 64 w)
    iframe Ht HAU Hd HmConf Hclock Hpc Htok Hx7 Hx28

/-- **The primary's driver code is safe**, from `pcDisk` (`80000038`) to the halt, at the
empty bill.  The hart holds what the flag's store leaves it (`t1` at the flag, `t2` at 1, `t3`
at the first UART), its registers `t4`, `t5`, `t6` at any values, the disk's invariant and the
stage token at 0, and the third byte's accessor given the durable fact. -/
theorem driver_safe [CurCtx] (γ : DiskNames) (cpu : CPU) (dq : DFrac) (z : BootGarb)
    (Ψ : IProp GF) (v29 v30 v31 : BitVec 64) :
    toyText (GF := GF) ∗ diskReqInv γ ∗ stageTok γ 0 ∗ thirdAU Ψ ∗
      mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗ pcIs cpu pcDisk ∗ ctxTok cpu curCtx ∗
      gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ gpr cpu 7#5 (DFrac.own 1) flagSet ∗
      gpr cpu 28#5 (DFrac.own 1) uartAddr ∗ gpr cpu 29#5 (DFrac.own 1) v29 ∗
      gpr cpu 30#5 (DFrac.own 1) v30 ∗ gpr cpu 31#5 (DFrac.own 1) v31 ⊢
      wpLoop cpu := by
  iintro ⟨#Ht, #Hinv, Hst, HAU, HmConf, Hclock, Hpc, Htok, Hx6, Hx7, Hx28, Hx29, Hx30, Hx31⟩
  have hok := bootConfOf_ok (GF := GF) z
  -- 80000038: lui t4, 0x10001
  iapply check_disk cpu dq (bootConfOf z) hok v29
  iframe Ht HmConf Hclock Hpc Htok Hx29
  inext
  iintro HmConf Hclock Hpc Htok Hx29
  -- 8000003c: addi t5, t1, -0x800
  iapply check_descA cpu dq (bootConfOf z) hok v30
  iframe Ht HmConf Hclock Hpc Htok Hx30 Hx6
  inext
  iintro HmConf Hclock Hpc Htok Hx30 Hx6
  -- 80000040: sw t5, 0x80(t4)
  iapply check_sw cpu dq z pcDescW pcAvailA 0x80#12 30#5 (by decide) reqDesc
    Virtio.offQueueDescLow rfl (by decide) (by decide) (by decide) (stageTok γ 1)
  iframe Ht HmConf Hclock Hpc Htok Hx29 Hx30
  isplitl [Hst]
  · iapply drv_descW_au γ
    iframe Hinv Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx30 Hst
  -- 80000044: addi t5, t1, -0x7c0
  iapply check_availA cpu dq (bootConfOf z) hok reqDesc
  iframe Ht HmConf Hclock Hpc Htok Hx30 Hx6
  inext
  iintro HmConf Hclock Hpc Htok Hx30 Hx6
  -- 80000048: sw t5, 0x90(t4)
  iapply check_sw cpu dq z pcAvailW pcUsedA 0x90#12 30#5 (by decide) reqAvail
    Virtio.offDriverDescLow rfl (by decide) (by decide) (by decide) (stageTok γ 2)
  iframe Ht HmConf Hclock Hpc Htok Hx29 Hx30
  isplitl [Hst]
  · iapply drv_availW_au γ
    iframe Hinv Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx30 Hst
  -- 8000004c: addi t5, t1, 0x100
  iapply check_usedA cpu dq (bootConfOf z) hok reqAvail
  iframe Ht HmConf Hclock Hpc Htok Hx30 Hx6
  inext
  iintro HmConf Hclock Hpc Htok Hx30 Hx6
  -- 80000050: sw t5, 0xa0(t4)
  iapply check_sw cpu dq z pcUsedW pcLiFour 0xA0#12 30#5 (by decide) reqUsed
    Virtio.offDeviceDescLow rfl (by decide) (by decide) (by decide) (stageTok γ 3)
  iframe Ht HmConf Hclock Hpc Htok Hx29 Hx30
  isplitl [Hst]
  · iapply drv_usedW_au γ
    iframe Hinv Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx30 Hst
  -- 80000054: li t6, 4
  iapply check_liFour cpu dq (bootConfOf z) hok v31
  iframe Ht HmConf Hclock Hpc Htok Hx31
  inext
  iintro HmConf Hclock Hpc Htok Hx31
  -- 80000058: sw t6, 0x38(t4)
  iapply check_sw cpu dq z pcNumW pcReadyW 0x38#12 31#5 (by decide) (4#64)
    Virtio.offQueueNum rfl (by decide) (by decide) (by decide) (stageTok γ 4)
  iframe Ht HmConf Hclock Hpc Htok Hx29 Hx31
  isplitl [Hst]
  · iapply drv_numW_au γ
    iframe Hinv Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx31 Hst
  -- 8000005c: sw t2, 0x44(t4)
  rw [show flagSet = (1#64 : BitVec 64) from rfl]
  iapply check_sw cpu dq z pcReadyW pcStatusW 0x44#12 7#5 (by decide) (1#64)
    Virtio.offQueueReady rfl (by decide) (by decide) (by decide) (stageTok γ 5)
  iframe Ht HmConf Hclock Hpc Htok Hx29 Hx7
  isplitl [Hst]
  · iapply drv_readyW_au γ
    iframe Hinv Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx7 Hst
  -- 80000060: sw t6, 0x70(t4)
  iapply check_sw cpu dq z pcStatusW pcPoll 0x70#12 31#5 (by decide) (4#64)
    Virtio.offStatus rfl (by decide) (by decide) (by decide) (stageTok γ 6)
  iframe Ht HmConf Hclock Hpc Htok Hx29 Hx31
  isplitl [Hst]
  · iapply drv_statusW_au γ
    iframe Hinv Hst
  inext
  iintro HmConf Hclock Hpc Htok _ _ _
  -- 80000064: the poll
  iapply poll_safe γ cpu dq z Ψ $$ [] %(1#64 : BitVec 64) HAU HmConf Hclock Hpc Htok Hx7 Hx30 Hx28
  iframe Ht Hinv

end MachToy
