/-
Weak/Prom: **S-1 class C3, `ori` over the Sail model** (plan `S1_plan.md` rev 3, §2 C3).  `ori x0, rs1, imm` with
`imm[4:0] ∈ {0,1,3}` IS Zicbop's `prefetch.{i,r,w}` in the pinned configuration (`Zicbop.supported = true`,
InstsEnd.lean:240–257): its execution (`execute_ZICBOP`, :17600) reads `rs1`, translates the 64-byte block address at
M-mode (Bare) and runs `phys_access_check` on it; every outcome is `pure ()` — no label, no write — so `ori`'s §3
conclusion (`LRegW` none for `x0`, `fC = wrX f 0 _ = f`) holds for these words too, with NO extra premise.  The proof
splits on `rd`, on the hint field, and (prefetch) on the block's PMA region (`pmaIdx`: the three boot regions or
none, `pmaB0/1/2`, `pmaN`): 2 + 3 × 4 walks.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

theorem addSubC (x y : BitVec 64) : x + (y - x) = y := by rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- The PMA region of a 64-byte block. -/
def pmaIdx (y : BitVec 64) : Nat :=
  if 0x1000 ≤ y.toNat ∧ y.toNat + 64 ≤ 0x2000 then 0
  else if 0x2000000 ≤ y.toNat ∧ y.toNat + 64 ≤ 0x12000000 then 1
  else if 0x80000000 ≤ y.toNat ∧ y.toNat + 64 ≤ 0x88000000 then 2 else 3

theorem pmaIdx_cases (y : BitVec 64) : pmaIdx y = 0 ∨ pmaIdx y = 1 ∨ pmaIdx y = 2 ∨ pmaIdx y = 3 := by
  unfold pmaIdx; split <;> (try split) <;> (try split) <;> simp

set_option maxHeartbeats 4000000 in
theorem pmaB (x : BitVec 64) (k : Nat) (hk : pmaIdx x = k) (hk3 : k < 3) :
    matching_pma_region bootPMA (.Physaddr x) 64 = bootPMA[k]? := by
  have hz : zero_extend (m := 64) (bits_of_physaddr (.Physaddr x)) = x := by
    simp [zero_extend, bits_of_physaddr, Sail.BitVec.zeroExtend]
  unfold matching_pma_region
  rw [hz]; clear hz
  have e : to_bits (l := 64) (64 : Nat) = 64#64 := by decide
  rw [e]
  unfold pmaIdx at hk
  simp only [bootPMA, matching_pma_region_bits_range]
  split at hk
  · subst hk; rw [if_pos]; · rfl
    simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.ofNat_le]
    bv_omega
  split at hk
  · subst hk; rw [if_neg, if_pos]; · rfl
    all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.ofNat_le]
    all_goals bv_omega
  split at hk
  · subst hk; rw [if_neg, if_neg, if_pos]; · rfl
    all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.ofNat_le]
    all_goals bv_omega
  · omega

set_option maxHeartbeats 4000000 in
theorem pmaN (x : BitVec 64) (hk : pmaIdx x = 3) : matching_pma_region bootPMA (.Physaddr x) 64 = none := by
  have hz : zero_extend (m := 64) (bits_of_physaddr (.Physaddr x)) = x := by
    simp [zero_extend, bits_of_physaddr, Sail.BitVec.zeroExtend]
  unfold matching_pma_region
  rw [hz]; clear hz
  have e : to_bits (l := 64) (64 : Nat) = 64#64 := by decide
  rw [e]
  unfold pmaIdx at hk
  simp only [bootPMA, matching_pma_region_bits_range]
  split at hk; · cases hk
  split at hk; · cases hk
  split at hk; · cases hk
  rw [if_neg, if_neg, if_neg]
  all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.ofNat_le]
  all_goals bv_omega

theorem maskAl (a : BitVec 64) : (a &&& 0xFFFFFFFFFFFFFFC0#64).toNat % 64 = 0 := by
  have : (a &&& 0xFFFFFFFFFFFFFFC0#64) % 64#64 = 0#64 := by bv_decide
  have h2 := congrArg BitVec.toNat this
  simpa [BitVec.toNat_umod] using h2

theorem pmaB0 (x : BitVec 64) (hk : pmaIdx x = 0) : matching_pma_region bootPMA (.Physaddr x) 64 = bootPMA[0]? :=
  pmaB x 0 hk (by decide)
theorem pmaB1 (x : BitVec 64) (hk : pmaIdx x = 1) : matching_pma_region bootPMA (.Physaddr x) 64 = bootPMA[1]? :=
  pmaB x 1 hk (by decide)
theorem pmaB2 (x : BitVec 64) (hk : pmaIdx x = 2) : matching_pma_region bootPMA (.Physaddr x) 64 = bootPMA[2]? :=
  pmaB x 2 hk (by decide)


/-- The head walk of `ori`, prefetch path included (PMA regions of a block, block alignment). -/
local macro "or_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, SailS0b.pageIn, pmaB0,
      pmaB1, pmaB2, pmaN, addSubC, maskAl]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, aEnc, iF_6_0, iF_11_7, iF_14_12, iF_19_15, iF_24_20, iF_31_25,
      iF_31_20, iF_31_12, iF_31_31, iF_25_20, iF_31_26, iF_7_7, iF_30_25, iF_30_21, iF_20_20, iF_19_12, iF_14_0,
      iF_11_8, iF_11_0, iF_13_12, iF_14_14, iF_19_0, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of an `ori x0` case (no write-back, or the write-back to `x0`). -/
local macro "or_zfin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW]) (by simp [wrX_zero, wrX_zero0, RegFile.set_other])
    (alu_tick (a_roles _ _ _ _) (a_isSC _ _ _ _)).1 (alu_tick (a_roles _ _ _ _) (a_isSC _ _ _ _)).2 ?_ ?_
    (a_clean _ _ _ _) ?_
  · simp (config := { failIfUnchanged := false }) only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order,
      sys_misaligned_order_decreasing, bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend,
      BitVec.setWidth_eq, pm_transform_PA, ← aEnc.eq_1, kWrTm]
    simp [wrLab, a_roles, Weak.depsCtrl]
  · simp [wrX_zero, wrX_zero0, RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp (config := { failIfUnchanged := false }) only [wrX_zero, wrX_zero0]
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `ori rd, rs1, imm`** (incl. the Zicbop prefetch words `ori x0, rs1, imm` with `imm[4:0] ∈ {0,1,3}`). -/
theorem ori_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 6#3 imm rs1 rd .or (BitVec.signExtend 64 imm) := by
  intro hp
  by_cases h0 : rd = 0
  · subst h0
    obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
    have hcf := a_cap 6#3 imm rs1 0
    have e := pf_eq (agree_cfg hf)
    have hb0 := accAl _ 0 (by omega) hal
    have hb1 := accAl _ 1 (by omega) hal
    by_cases hc : encdec_cbop_zicbop_backwards_matches (imm.extractLsb' 0 5) = true
    · have hl : imm.extractLsb' 0 5 = 0#5 ∨ imm.extractLsb' 0 5 = 1#5 ∨ imm.extractLsb' 0 5 = 3#5 := by
        revert hc; generalize imm.extractLsb' 0 5 = x; revert x; decide
      rcases pmaIdx_cases ((uxaXget f rs1 + BitVec.signExtend 64 (imm.extractLsb' 5 7 ++ 0#5)) &&&
          0xFFFFFFFFFFFFFFC0#64) with hA | hA | hA | hA <;>
        rcases hl with hl | hl | hl
      all_goals
        or_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
        or_zfin
    · have hn : encdec_cbop_zicbop_backwards_matches (imm.extractLsb' 0 5) = false := by simpa using hc
      or_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
      or_zfin
  · ai_proof 6#3 imm

#print axioms ori_class

end Weak.Prom.SailK
