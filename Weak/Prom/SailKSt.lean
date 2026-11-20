/-
Weak/Prom: **S-1 class C2, STORES `sw`/`sd` over the Sail model** (plan `S1_plan.md` rev 3, §2 C2, §3 (d)).
From an M-mode boundary (`KPre`: pins, PC 4-aligned in RAM, the encoding at PC) with the address `x[rs1] + sext imm`
aligned and in RAM (`KAddr`), one Sail cycle emits the fetch, `LCtrl []` and
`LStore false false (paZ a) (stBytes n (x rs2)) (dsrcOfNum rs1) (dsrcOfNum rs2)`, then the tick's labels; next PC
`PC + 4`; nothing else changes off `cycW` (`fC = f`).  PC, `rs1`, `rs2`, `imm` and both register values SYMBOLIC.
Proof: ONE head walk (`cyHead`, symbolic `mt`) + the shared tail (SailKKit `kStep_of`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- The S-type encoding `imm[11:5] rs2 rs1 f3 imm[4:0] 0100011` (rv32i "Load and Store"). -/
def sEnc (f3 : BitVec 3) (imm : BitVec 12) (rs2 rs1 : BitVec 5) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ rs2 ++ rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ 35#7

/-- The access address `x[rs1] + sext(imm)`. -/
abbrev memA (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) : BitVec 64 := uxaXget f rs1 + BitVec.signExtend 64 imm

/-- **C2's templates** (plan §3 (d)). -/
def stTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (v : BitVec 64) (rs2 rs1 : BitVec 5) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .lab (LStore false false (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat))]

theorem s_roles (f3 : BitVec 3) (imm : BitVec 12) (rs2 rs1 : BitVec 5) :
    v2Roles (some (sEnc f3 imm rs2 rs1)) = .ORstore rs1.toNat rs2.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, sEnc,
    rG_0_2, rG_0_7, rG_15_5, rG_20_5]
  rfl

theorem s_isSC (f3 : BitVec 3) (imm : BitVec 12) (rs2 rs1 : BitVec 5) : isSC (some (sEnc f3 imm rs2 rs1)) = false := by
  simp [isSC, opc, ibits_ext, sEnc, rG_0_7]

theorem s_cap (f3 : BitVec 3) (imm : BitVec 12) (rs2 rs1 : BitVec 5) : capFree (sEnc f3 imm rs2 rs1) = true := by
  simp [capFree, s_roles]

theorem s_clean (f3 : BitVec 3) (imm : BitVec 12) (rs2 rs1 : BitVec 5) : bndClean (ixL (sEnc f3 imm rs2 rs1)) :=
  kClean (by simp [opc, ibits_ext, sEnc, rG_0_7])

theorem s_tick (f3 : BitVec 3) (imm : BitVec 12) (rs2 rs1 : BitVec 5) :
    wrLab (ixL (sEnc f3 imm rs2 rs1)) .mtime = .LRegW 49 [] ∧ wrLab (ixL (sEnc f3 imm rs2 rs1)) .mip = .LRegW 41 [] :=
  kTickLab (s_roles f3 imm rs2 rs1) (s_isSC f3 imm rs2 rs1) (by intro p h; simp [Weak.depsRd] at h)
    (by simp [v2Rd2, s_roles, Weak.depsRd2])

/-- A store request of the instruction's own width is never a decomposable piece. -/
theorem sw_split (imm : BitVec 12) (rs2 rs1 : BitVec 5) : splittable (some (sEnc 2#3 imm rs2 rs1)) 4 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, sEnc, rG_0_2, rG_0_7, rG_12_3]

theorem sd_split (imm : BitVec 12) (rs2 rs1 : BitVec 5) : splittable (some (sEnc 3#3 imm rs2 rs1)) 8 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, sEnc, rG_0_2, rG_0_7, rG_12_3]

theorem sImm (imm : BitVec 12) : (imm.extractLsb' 5 7 ++ imm.extractLsb' 0 5 : BitVec 12) = imm := by bv_decide

/-- The head walk of a store (lemma lists of the walk). -/
macro "st_walk " sp:term:max h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam1, pmaRam2, pmaRam8, clintRam, kRdLab, kRdIx, kxRX, kxWX, kxStore,
      uc_runHartActive_eq, $sp, SailS0b.pageIn, pageIn1, pageIn2, pageIn8]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, sEnc, rF_6_0, rF_11_7, rF_14_12, rF_19_15, rF_24_20, rF_31_25,
      rF_31_20, rF_31_12, rF_31_31, rF_25_20, rF_31_26, rF_7_7, rF_30_25, rF_30_21, rF_20_20, rF_19_12, rF_14_0,
      rF_11_8, rF_11_0, rF_13_12, rF_14_14, sImm, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin, uxaGprs, pm_transform_PA,
      width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length, Sail.BitVec.subInt,
      ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The proof of a store lemma. -/
macro "st_proof " f3:term:max sp:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := s_cap $f3 imm rs2 rs1
  have e := pf_eq (agree_cfg hf)
  simp only [memA] at haal halo hahi ⊢
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  st_walk $sp h : wkX F la (pf cfgPin f) ixNone [] cyHead
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (s_tick _ _ _ _).1 (s_tick _ _ _ _).2 ?_ ?_
    (s_clean _ _ _ _) ?_
  · simp only [stTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, ← sEnc.eq_1]
    simp [ex63, wbytes_ext, stBytes, wrLab, s_roles, Weak.depsCtrl, Weak.depsAddr, Weak.depsVsrc, akStrong, akRel]
  · simp [RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C2 `sw rs2, imm(rs1)`** (plan §3 shape). -/
theorem sw_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs2 rs1 : BitVec 5)
    (hp : KPre F mt f (sEnc 2#3 imm rs2 rs1)) (ha : KAddr (memA f imm rs1) 4) :
    KStep F mt tick la f (sEnc 2#3 imm rs2 rs1)
      (stTm (f .PC) (memA f imm rs1) (sEnc 2#3 imm rs2 rs1) 4 (uxaXget f rs2) rs2 rs1) (f .PC + 4) f := by
  st_proof 2#3 sw_split

#print axioms sw_class

end Weak.Prom.SailK
