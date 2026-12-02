/-
MachToy: the toy kernel's two hart programs are safe from a hart's boot state.

Every hart starts at `pcEntry` in machine mode, in a boot configuration.  Hart 0, the
primary, runs eleven instructions to the store of the flag, then the disk's driver from
`pcDisk` (`driver_safe`, `MachToy/Driver.lean`), and loops at `pcDone` for ever
(`primary_safe`).
Every other hart, a secondary, spins on the flag, leaves the spin once it reads a value
that is not 0, and loops at `pcSecHalt` for ever (`secondary_safe`).

The proofs apply one rule per instruction.  The rules come from `MachCSL/WpMmode.lean`
(`auipc`, `lui`, `csrr mhartid`), `MachCSL/WpMmodeAlu.lean` (`li`) and
`MachCSL/WpMmodeBranch.lean` (`j`, `beqz`).  The two byte stores to the UART are `step_sbA`
and `step_sbB` (`MachToy/Devices.lean`); the flag's load and store are `flag_spin` and
`flag_store` (`MachToy/Flag.lean`).  Each instruction fact comes from the kernel's text
through `text_instr`.  A halt and the spin are loops, and Löb induction closes each.

Both theorems are closed safety statements: their conclusion is `wpLoop cpu`.  Each
program ends in a halt that never leaves, so no continuation has anything to take, and
the boot client needs exactly `wpLoop cpu` for every hart.

The resources each theorem takes, in the order a boot client supplies them:

| resource | `primary_safe` | `secondary_safe` |
|---|---|---|
| `mBoot cpu dq`, the boot configuration | yes | yes |
| `clockCells cpu` | yes | yes |
| `ctxTok cpu curCtx`, the running token | yes | yes |
| `toyText`, persistent | yes | yes |
| `flagInv γ`, persistent | yes | yes |
| `flagPrim γ`, the primary's token | yes | no |
| `uartInv .uart0`, persistent | yes | no |
| `diskReqInv γd`, the disk's invariant, persistent | yes | no |
| `stageTok γd 0`, the stage token | yes | no |
| `pcIs cpu pcEntry` | yes | yes |
| `t0`, `t1`, `t2` at any values | yes | yes |
| `t3`, `t4`, `t5`, `t6` at any values | yes | no |

The primary is `flagPrimary`, hart 0.  A secondary is any hart `cpu` with
`cpu ≠ flagPrimary`; its `mhartid` is then not 0.  Both read `mhartid` off the hardware
configuration inside `mBoot`, so neither takes a cell of `mhartid`.
-/
import MachToy.Devices
import MachToy.Flag
import MachToy.Driver
import MachCSL.WpMmode
import MachCSL.WpMmodeAlu
import MachCSL.GprLit

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The secondaries' spin -/

/-- A secondary at `pcSpin`, with `t1` at the flag's address, is safe.  A load that reads 0
goes round again; a load that reads anything else falls through to `j sechalt` and the halt. -/
theorem spin_safe [CurCtx] (γ : GName) (cpu : CPU) (hcpu : cpu ≠ flagPrimary) (dq : DFrac)
    (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ flagInv γ ⊢
      ∀ v : BitVec 64, mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗
        ctxTok cpu curCtx -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
        gpr cpu 7#5 (DFrac.own 1) v -∗
        wpLoop cpu := by
  have ej := wp_m_j (GF := GF) cpu dq c hok pcPastSpin false 4#21
  rw [show pcPastSpin + BitVec.signExtend 64 4#21 = pcSecHalt by decide] at ej
  iintro ⟨#Ht, #Hinv⟩
  iloeb as IH
  iintro %v HmConf Hclock Hpc Htok Hx6 Hx7
  icases ctxTok_viewLb cpu curCtx $$ Htok with ⟨Htok, %K, #HK⟩
  -- 8000000c: ld t2, 0(t1)
  iapply flag_spin γ cpu hcpu dq c hok v K none
  iframe Ht Hinv HmConf Hclock Hpc Htok Hx7 Hx6 HK
  isplitl []
  · unfold flagKnown; iempintro
  inext
  iintro %w %tvn HmConf Hclock Hpc Htok Hx7 Hx6 _ _
  -- 80000010: beqz t2, spin
  have eb := wp_m_beqz (GF := GF) cpu dq c hok pcSpinBr false 0x1FFC#13 7#5 (by decide) w
  rw [show pcSpinBr + BitVec.signExtend 64 0x1FFC#13 = pcSpin by decide,
    show pcSpinBr + instrLen false = pcPastSpin by decide] at eb
  iapply eb
  iframe HmConf Hclock Hpc Htok Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcSpinBr _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  by_cases hw : w = 0#64
  · -- read 0: round again
    ihave Hpc := pcIs_pos cpu _ _ _ hw $$ Hpc
    iapply IH $$ %w HmConf Hclock Hpc Htok Hx6 Hx7
  · -- 80000014: j sechalt
    ihave Hpc := pcIs_neg cpu _ _ _ hw $$ Hpc
    iapply ej
    iframe HmConf Hclock Hpc Htok
    isplitl []
    · iapply (text_instr (GF := GF) pcPastSpin _ (by rfl)) $$ Ht
    inext
    iintro HmConf Hclock Hpc Htok
    -- 80000018: j .
    iapply halt_safe cpu dq c hok pcSecHalt (by rfl) $$ Ht HmConf Hclock Hpc Htok

/-! ## The two programs -/

/-- The flag's address is what `auipc t1, 0x1` at `pcEntry` computes. -/
theorem entry_flagAddr : pcEntry + BitVec.signExtend 64 (0x1#20 ++ 0#12) = flagAddr := by decide

/-- The first UART's address is what `lui t3, 0x10000` computes. -/
theorem primary_uartAddr : BitVec.signExtend 64 (0x10000#20 ++ 0#12) = uartAddr := by decide

/-- A secondary's `mhartid` is not 0. -/
theorem bootHid_secondary (cpu : CPU) (hcpu : cpu ≠ flagPrimary) : bootHid cpu ≠ 0#64 := by
  revert cpu; decide

/-- **The secondaries' program is safe.**  A hart other than hart 0, at `pcEntry` in a boot
configuration, runs `auipc`, `csrr` and the branch not taken, spins on the flag, jumps to
`pcSecHalt` once it reads a value that is not 0, and loops there for ever. -/
theorem secondary_safe [CurCtx] (γ : GName) (cpu : CPU) (hcpu : cpu ≠ flagPrimary) (dq : DFrac)
    (v5 v6 v7 : BitVec 64) :
    mBoot (GF := GF) cpu dq ∗ clockCells cpu ∗ ctxTok cpu curCtx ∗ toyText ∗ flagInv γ ∗
      pcIs cpu pcEntry ∗
      Register.x5 ↦ᵣ[cpu] v5 ∗ Register.x6 ↦ᵣ[cpu] v6 ∗ Register.x7 ↦ᵣ[cpu] v7 ⊢
      wpLoop cpu := by
  rw [← gpr_x5, ← gpr_x6, ← gpr_x7]
  iintro ⟨⟨%z, HmConf⟩, Hclock, Htok, #Ht, #Hinv, Hpc, Hx5, Hx6, Hx7⟩
  have hok := bootConfOf_ok (GF := GF) z
  -- 80000000: auipc t1, 0x1
  have e1 := wp_m_auipc (GF := GF) cpu dq (bootConfOf z) hok pcEntry false 0x1#20 6#5 (by decide) v6
  rw [entry_flagAddr, show pcEntry + instrLen false = pcHartid by decide] at e1
  iapply e1
  iframe HmConf Hclock Hpc Htok Hx6
  isplitl []
  · iapply (text_instr (GF := GF) pcEntry _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx6
  -- 80000004: csrr t0, mhartid
  have e2 := wp_m_csrr_mhartid_hw (GF := GF) cpu dq (bootConfOf z) hok pcHartid false 5#5
    (by decide) v5
  rw [show pcHartid + instrLen false = pcSplit by decide] at e2
  iapply e2
  iframe HmConf Hclock Hpc Htok Hx5
  isplitl []
  · iapply (text_instr (GF := GF) pcHartid _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx5
  -- 80000008: beqz t0, primary, not taken
  have e3 := wp_m_beqz (GF := GF) cpu dq (bootConfOf z) hok pcSplit false 0x14#13 5#5 (by decide)
    (bootHid cpu)
  rw [ite_eq_right (bootHid_secondary cpu hcpu),
    show pcSplit + instrLen false = pcSpin by decide] at e3
  iapply e3
  iframe HmConf Hclock Hpc Htok Hx5
  isplitl []
  · iapply (text_instr (GF := GF) pcSplit _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok _
  -- 8000000c: the spin
  iapply spin_safe γ cpu hcpu dq (bootConfOf z) hok $$ [] %v7 HmConf Hclock Hpc Htok Hx6 Hx7
  iframe Ht Hinv

/-- **The primary's program is safe.**  Hart 0, at `pcEntry` in a boot configuration, runs
`auipc`, `csrr`, the branch taken, `lui`, the two bytes to the first UART and the store of the
flag, and then the disk's driver to its halt (`driver_safe`), with today's accessor of the first
UART for the third byte (`uart0_thr_au`). -/
theorem primary_safe [CurCtx] (γ : GName) (γd : DiskNames) (dq : DFrac)
    (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
    mBoot (GF := GF) flagPrimary dq ∗ clockCells flagPrimary ∗ ctxTok flagPrimary curCtx ∗
      toyText ∗ flagInv γ ∗ flagPrim γ ∗ uartInv .uart0 ∗ diskReqInv γd ∗ stageTok γd 0 ∗
      pcIs flagPrimary pcEntry ∗
      Register.x5 ↦ᵣ[flagPrimary] v5 ∗ Register.x6 ↦ᵣ[flagPrimary] v6 ∗
      Register.x7 ↦ᵣ[flagPrimary] v7 ∗ Register.x28 ↦ᵣ[flagPrimary] v28 ∗
      Register.x29 ↦ᵣ[flagPrimary] v29 ∗ Register.x30 ↦ᵣ[flagPrimary] v30 ∗
      Register.x31 ↦ᵣ[flagPrimary] v31 ⊢
      wpLoop flagPrimary := by
  rw [← gpr_x5, ← gpr_x6, ← gpr_x7, ← gpr_x28, ← gpr_x29, ← gpr_x30, ← gpr_x31]
  iintro ⟨⟨%z, HmConf⟩, Hclock, Htok, #Ht, #Hinv, Hprim, #Hu, #Hd, Hst, Hpc, Hx5, Hx6, Hx7, Hx28,
    Hx29, Hx30, Hx31⟩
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
  -- 80000024: sb t2, 0(t3)
  iapply step_sbA flagPrimary dq z
  iframe Ht Hu HmConf Hclock Hpc Htok Hx28 Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7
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
  -- 8000002c: sb t2, 0(t3)
  iapply step_sbB flagPrimary dq z
  iframe Ht Hu HmConf Hclock Hpc Htok Hx28 Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7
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
  -- 80000038 to the halt: the driver, with today's accessor of the first UART for the third
  -- byte, which does not need the durable fact
  iapply driver_safe γd flagPrimary dq z iprop(emp) v29 v30 v31
  iframe Ht Hd Hst HmConf Hclock Hpc Htok Hx6 Hx7 Hx28 Hx29 Hx30 Hx31
  unfold thirdAU
  iintro _
  iapply uart0_thr_au
  iframe Hu

end MachToy
