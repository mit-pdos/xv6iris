/-
Weak/Prom: **S-1 classes C1/C2, the narrow widths** (plan `S1_plan.md` rev 3, §2 C1/C2 "LAST, only if F keeps them"):
loads `lb`, `lh`, `lbu`, `lhu`, `lwu` and stores `sb`, `sh`, in the §3 shape of `ld_class`/`sw_class` (SailKLd,
SailKSt), with the 1- and 2-byte memory path (`pmaRam1/2`, `pageIn1/2`) and the model's data assembly at 8/16 bits.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKLd
import Weak.Prom.SailKSt

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

theorem updFull8 (y : BitVec 8) : Sail.BitVec.updateSubrange (0#8) 7 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
theorem updFull16 (y : BitVec 16) : Sail.BitVec.updateSubrange (0#16) 15 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide

theorem lb_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lEnc 0#3 imm rs1 rd)) 1 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, lEnc, iG_0_2, iG_0_7, iG_12_3]
theorem lh_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lEnc 1#3 imm rs1 rd)) 2 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, lEnc, iG_0_2, iG_0_7, iG_12_3]
theorem lbu_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lEnc 4#3 imm rs1 rd)) 1 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, lEnc, iG_0_2, iG_0_7, iG_12_3]
theorem lhu_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lEnc 5#3 imm rs1 rd)) 2 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, lEnc, iG_0_2, iG_0_7, iG_12_3]
theorem lwu_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lEnc 6#3 imm rs1 rd)) 4 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, lEnc, iG_0_2, iG_0_7, iG_12_3]
theorem sb_split (imm : BitVec 12) (rs2 rs1 : BitVec 5) : splittable (some (sEnc 0#3 imm rs2 rs1)) 1 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, sEnc, rG_0_2, rG_0_7, rG_12_3]
theorem sh_split (imm : BitVec 12) (rs2 rs1 : BitVec 5) : splittable (some (sEnc 1#3 imm rs2 rs1)) 2 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, sEnc, rG_0_2, rG_0_7, rG_12_3]

/-- The head walk of a narrow load (the split lemma `sp` as an argument: no near-miss lemmas, PROGRESS-S1). -/
local macro "lw_walk' " sp:term:max h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam1, pmaRam2, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq,
      $sp, SailS0b.pageIn, pageIn1, pageIn2]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, lEnc, iF_6_0, iF_11_7, iF_14_12, iF_19_15, iF_24_20, iF_31_25,
      iF_31_20, iF_31_12, iF_31_31, iF_25_20, iF_31_26, iF_7_7, iF_30_25, iF_30_21, iF_20_20, iF_19_12, iF_14_0,
      iF_11_8, iF_11_0, iF_13_12, iF_14_14, iF_19_0, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The proof of a narrow load (`f3`, the split lemma). -/
local macro "lw_proof' " f3:term:max sp:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := l_cap $f3 imm rs1 rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  lw_walk' $sp h : wkX F la (pf cfgPin f) ixNone [] cyHead
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (l_tick _ _ _ _).1 (l_tick _ _ _ _).2 ?_ ?_ (l_clean _ _ _ _) ?_
  · simp only [ldTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, ← lEnc.eq_1, kWrTm]
    by_cases h0 : rd = 0
    · simp [ex63, wrLab, l_roles, Weak.depsCtrl, Weak.depsAddr, akAcq, akStrong, h0]
    · simp [ex63, wrLab, l_roles, Weak.depsCtrl, Weak.depsAddr, akAcq, akStrong, h0, l_srcs _ _ _ _ h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp [ldVal, extend_value, sign_extend, Sail.BitVec.signExtend, zero_extend, Sail.BitVec.zeroExtend, updFull8,
      updFull16, updFull]))

/-- The statement of a load lemma. -/
abbrev KLoad (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (f3 : BitVec 3) (n : Nat) (sgn : Bool)
    (imm : BitVec 12) (rs1 rd : BitVec 5) : Prop :=
  KPre F mt f (lEnc f3 imm rs1 rd) → KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) n →
    KStep F mt tick la f (lEnc f3 imm rs1 rd)
      (ldTm (f .PC) (uxaXget f rs1 + BitVec.signExtend 64 imm) (lEnc f3 imm rs1 rd) n rs1 rd la) (f .PC + 4)
      (wrX f rd (ldVal sgn n (la 0)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lb`**. -/
theorem lb_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KLoad F mt tick la f 0#3 1 true imm rs1 rd := by intro hp ha; lw_proof' 0#3 lb_split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lh`**. -/
theorem lh_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KLoad F mt tick la f 1#3 2 true imm rs1 rd := by intro hp ha; lw_proof' 1#3 lh_split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lbu`**. -/
theorem lbu_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KLoad F mt tick la f 4#3 1 false imm rs1 rd := by intro hp ha; lw_proof' 4#3 lbu_split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lhu`**. -/
theorem lhu_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KLoad F mt tick la f 5#3 2 false imm rs1 rd := by intro hp ha; lw_proof' 5#3 lhu_split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lwu`**. -/
theorem lwu_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KLoad F mt tick la f 6#3 4 false imm rs1 rd := by intro hp ha; lw_proof' 6#3 lwu_split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C2 `sb rs2, imm(rs1)`**. -/
theorem sb_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs2 rs1 : BitVec 5)
    (hp : KPre F mt f (sEnc 0#3 imm rs2 rs1)) (ha : KAddr (memA f imm rs1) 1) :
    KStep F mt tick la f (sEnc 0#3 imm rs2 rs1)
      (stTm (f .PC) (memA f imm rs1) (sEnc 0#3 imm rs2 rs1) 1 (uxaXget f rs2) rs2 rs1) (f .PC + 4) f := by
  st_proof 0#3 sb_split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C2 `sh rs2, imm(rs1)`**. -/
theorem sh_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs2 rs1 : BitVec 5)
    (hp : KPre F mt f (sEnc 1#3 imm rs2 rs1)) (ha : KAddr (memA f imm rs1) 2) :
    KStep F mt tick la f (sEnc 1#3 imm rs2 rs1)
      (stTm (f .PC) (memA f imm rs1) (sEnc 1#3 imm rs2 rs1) 2 (uxaXget f rs2) rs2 rs1) (f .PC + 4) f := by
  st_proof 1#3 sh_split

#print axioms lb_class
#print axioms lh_class
#print axioms lbu_class
#print axioms lhu_class
#print axioms lwu_class
#print axioms sb_class
#print axioms sh_class

end Weak.Prom.SailK
