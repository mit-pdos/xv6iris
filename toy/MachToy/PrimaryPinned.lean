/-
MachToy: the primary's program with the pinned first UART (task U3).

The same code as `primary_safe` (`MachToy/Harts.lean`), with the pinned UART of
`MachToy/UartPinned.lean` in place of the trivial one: the pinned invariant and the counter's half
at 0 replace `uartInv .uart0`.  The two byte stores go through `check_sbA` and `check_sbB` with
the pinned accessors of the first two bytes, which move the count to 1 and 2.  The driver runs
as in `primary_safe`, and its third byte's accessor (`thirdAU`) is the pinned one, which moves
the count to 3 with the durable fact that the driver's poll hands it.  The proof is at the
empty bill, as `primary_safe` is.
-/
import MachToy.Harts
import MachToy.UartPinned

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **The primary's program is safe with the pinned first UART.**  Hart 0, at `pcEntry` in a
boot configuration, runs `auipc`, `csrr`, the branch taken, `lui`, the two bytes to the first
UART through the pinned accessors, and the store of the flag, and then the disk's driver to its
halt (`driver_safe`), with the pinned accessor of the third byte. -/
theorem primary_safe_pinned [CurCtx] (γ γu : GName) (γd : DiskNames) (dq : DFrac)
    (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
    mBoot (GF := GF) flagPrimary dq ∗ clockCells flagPrimary ∗ ctxTok flagPrimary curCtx ∗
      toyText ∗ flagInv γ ∗ flagPrim γ ∗ uartPinInv γu ∗ uartCnt γu 0 ∗ diskReqInv γd ∗
      stageTok γd 0 ∗ pcIs flagPrimary pcEntry ∗
      Register.x5 ↦ᵣ[flagPrimary] v5 ∗ Register.x6 ↦ᵣ[flagPrimary] v6 ∗
      Register.x7 ↦ᵣ[flagPrimary] v7 ∗ Register.x28 ↦ᵣ[flagPrimary] v28 ∗
      Register.x29 ↦ᵣ[flagPrimary] v29 ∗ Register.x30 ↦ᵣ[flagPrimary] v30 ∗
      Register.x31 ↦ᵣ[flagPrimary] v31 ⊢
      wpLoop flagPrimary := by
  rw [← gpr_x5, ← gpr_x6, ← gpr_x7, ← gpr_x28, ← gpr_x29, ← gpr_x30, ← gpr_x31]
  iintro ⟨⟨%z, HmConf⟩, Hclock, Htok, #Ht, #Hinv, Hprim, #Hu, Hc, #Hd, Hst, Hpc, Hx5, Hx6, Hx7,
    Hx28, Hx29, Hx30, Hx31⟩
  have hok := bootConfOf_ok (GF := GF) z
  -- 80000000: auipc t1, 0x1
  have e1 := wp_m_auipc (GF := GF) flagPrimary dq (bootConfOf z) hok pcEntry false 0x1#20 6#5
    (by decide) v6
  rw [entry_flagAddr, show pcEntry + instrLen false = pcHartid by decide] at e1
  iapply e1
  iframe HmConf Hclock Hpc Htok Hx6
  isplitl []
  · iapply (text_instr (GF := GF) pcEntry _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx6
  -- 80000004: csrr t0, mhartid
  have e2 := wp_m_csrr_mhartid_hw (GF := GF) flagPrimary dq (bootConfOf z) hok pcHartid false 5#5
    (by decide) v5
  rw [show pcHartid + instrLen false = pcSplit by decide,
    show bootHid flagPrimary = 0#64 by decide] at e2
  iapply e2
  iframe HmConf Hclock Hpc Htok Hx5
  isplitl []
  · iapply (text_instr (GF := GF) pcHartid _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx5
  -- 80000008: beqz t0, primary, taken
  have e3 := wp_m_beqz (GF := GF) flagPrimary dq (bootConfOf z) hok pcSplit false 0x14#13 5#5
    (by decide) 0#64
  rw [ite_eq_left rfl, show pcSplit + BitVec.signExtend 64 0x14#13 = pcPrimary by decide] at e3
  iapply e3
  iframe HmConf Hclock Hpc Htok Hx5
  isplitl []
  · iapply (text_instr (GF := GF) pcSplit _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok _
  -- 8000001c: lui t3, 0x10000
  have e4 := wp_m_lui (GF := GF) flagPrimary dq (bootConfOf z) hok pcPrimary false 0x10000#20 28#5
    (by decide) v28
  rw [primary_uartAddr, show pcPrimary + instrLen false = pcLiA by decide] at e4
  iapply e4
  iframe HmConf Hclock Hpc Htok Hx28
  isplitl []
  · iapply (text_instr (GF := GF) pcPrimary _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx28
  -- 80000020: li t2, 0x41
  have e5 := wp_m_li (GF := GF) flagPrimary dq (bootConfOf z) hok pcLiA false 0x41#12 7#5
    (by decide) v7
  rw [show pcLiA + instrLen false = pcSbA by decide] at e5
  iapply e5
  iframe HmConf Hclock Hpc Htok Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcLiA _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  -- 80000024: sb t2, 0(t3), the first byte, through the pinned accessor
  iapply check_sbA flagPrimary dq z (BitVec.signExtend 64 0x41#12) (uartCnt γu 1)
  iframe Ht HmConf Hclock Hpc Htok Hx28 Hx7
  isplitl [Hc]
  · iapply uart0_first_au γu
    iframe Hu Hc
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7 Hc
  -- 80000028: li t2, 0x42
  have e7 := wp_m_li (GF := GF) flagPrimary dq (bootConfOf z) hok pcLiB false 0x42#12 7#5
    (by decide) (BitVec.signExtend 64 0x41#12)
  rw [show pcLiB + instrLen false = pcSbB by decide] at e7
  iapply e7
  iframe HmConf Hclock Hpc Htok Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcLiB _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  -- 8000002c: sb t2, 0(t3), the second byte, through the pinned accessor
  iapply check_sbB flagPrimary dq z (BitVec.signExtend 64 0x42#12) (uartCnt γu 2)
  iframe Ht HmConf Hclock Hpc Htok Hx28 Hx7
  isplitl [Hc]
  · iapply uart0_second_au γu
    iframe Hu Hc
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7 Hc
  -- 80000030: li t2, 1
  have e9 := wp_m_li (GF := GF) flagPrimary dq (bootConfOf z) hok pcLiOne false 1#12 7#5
    (by decide) (BitVec.signExtend 64 0x42#12)
  rw [show pcLiOne + instrLen false = pcStore by decide,
    show BitVec.signExtend 64 1#12 = flagSet by decide] at e9
  iapply e9
  iframe HmConf Hclock Hpc Htok Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcLiOne _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  -- 80000034: sd t2, 0(t1)
  iapply flag_store γ dq (bootConfOf z) hok
  iframe Ht Hinv Hprim HmConf Hclock Hpc Htok Hx6 Hx7
  inext
  iintro %t HmConf Hclock Hpc Htok Hx6 Hx7 _
  -- 80000038 to the halt: the driver, with the pinned accessor of the third byte
  iapply driver_safe γd flagPrimary dq z (uartCnt γu 3) v29 v30 v31
  iframe Ht Hd Hst HmConf Hclock Hpc Htok Hx6 Hx7 Hx28 Hx29 Hx30 Hx31
  iapply uart0_third_au γu
  iframe Hu Hc

end MachToy
