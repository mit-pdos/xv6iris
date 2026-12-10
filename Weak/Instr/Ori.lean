/-
Weak/Instr: **`ori` over the Sail model**.  `ori x0, rs1, imm` with `imm[4:0] ∈ {0,1,3}` IS Zicbop's `prefetch.{i,r,w}`
in the pinned configuration (`Zicbop.supported = true`, InstsEnd.lean:240–257): its execution (`execute_ZICBOP`, :17600)
reads `rs1`, translates the 64-byte block address at M-mode (Bare) and runs `phys_access_check` on it; every outcome is
`pure ()` — no label, no write — so `ori`'s class conclusion (`LRegW` none for `x0`, `fC = wrX f 0 _ = f`) holds for
these words too, with NO extra premise.  The proof splits on `rd`, on the hint field, and (prefetch) on the block's PMA
region (`pmaIdx`: the three boot regions or none, `pmaB0/1/2`, `pmaN`): 2 + 3 × 4 walks.
Stated over the model's own `ITYPE … ORI` through the encoder, the written value
`execute_ITYPE`'s `x[rs1] | sext imm` (a value parameter, `KAluIP`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Instr.Alu

namespace Weak.Instr

open Weak.Emit

open MachCSL Weak.Walk Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image dsrcOfNum dsrcsOfNums)
open Weak.Emit (paZ ibOfBvn)
open PromiseMach.PLabel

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

set_option hygiene false in
/-- The head walk of `ori`, prefetch path included (PMA regions of a block, block alignment; `he`, the word's field
equation). -/
local macro "or_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [Weak.Instr.alV, Weak.Instr.alP, Weak.Instr.pmaRam, Weak.Instr.clintRam, Weak.Instr.kRdLab, Weak.Instr.kRdIx, Weak.Instr.kxRX, Weak.Instr.kxWX, Weak.Walk.uc_runHartActive_eqP, Weak.Instr.pageIn, Weak.Instr.pmaB0,
      Weak.Instr.pmaB1, Weak.Instr.pmaB2, Weak.Instr.pmaN, Weak.Instr.addSubC, Weak.Instr.maskAl]
    simp [Weak.Instr.regM, Weak.Instr.ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, Weak.Program.iW_6_0 he, Weak.Program.iW_11_7 he, Weak.Program.iW_14_12 he, Weak.Program.iW_19_15 he, Weak.Program.iW_24_20 he,
      Weak.Program.iW_31_25 he, Weak.Program.iW_31_20 he, Weak.Program.iW_31_12 he, Weak.Program.iW_31_31 he, Weak.Program.iW_25_20 he, Weak.Program.iW_31_26 he, Weak.Program.iW_7_7 he, Weak.Program.iW_30_25 he,
      Weak.Program.iW_30_21 he, Weak.Program.iW_20_20 he, Weak.Program.iW_19_12 he, Weak.Program.iW_14_0 he, Weak.Program.iW_11_8 he, Weak.Program.iW_11_0 he, Weak.Program.iW_13_12 he, Weak.Program.iW_14_14 he,
      Weak.Program.iW_19_0 he, Weak.Emit.ibOfBvn, BitVec.ofNat_toNat, Weak.Instr.uxaXget_set, Weak.Instr.uxaXget_mPin, uxaGprs, pm_transform_PA, sign_extend,
      Sail.BitVec.signExtend, Weak.Instr.ex63, Weak.Instr.ex4, Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones,
      Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of an `ori x0` case (no write-back, or the write-back to `x0`). -/
local macro "or_zfin" : tactic => `(tactic| (
  rw [e] at h
  refine Weak.Instr.kStep_of tick hf hcf h (by simp [Weak.Instr.gprR_okW, Weak.Instr.okW]) (by simp [Weak.Instr.wrX_zero, Weak.Instr.wrX_zero0, RegFile.set_other])
    (Weak.Instr.alu_tick (Weak.Instr.a_roles he) (Weak.Instr.a_isSC he)).1 (Weak.Instr.alu_tick (Weak.Instr.a_roles he) (Weak.Instr.a_isSC he)).2 ?_ ?_ ?_
  · simp (config := { failIfUnchanged := false }) only [Weak.Instr.aluTm, Weak.Walk.fetchTm, Sail.BitVec.addInt, misaligned_order,
      sys_misaligned_order_decreasing, bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend,
      BitVec.setWidth_eq, pm_transform_PA, Weak.Instr.kWrTm]
    simp [Weak.Emit.wrLab, Weak.Instr.a_roles he, Weak.PromiseMach.depsCtrl]
  · simp [Weak.Instr.wrX_zero, Weak.Instr.wrX_zero0, RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [Weak.Instr.cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp (config := { failIfUnchanged := false }) only [Weak.Instr.wrX_zero, Weak.Instr.wrX_zero0]
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`ori rd, rs1, imm`** (incl. the Zicbop prefetch words `ori x0, rs1, imm` with `imm[4:0] ∈ {0,1,3}`). -/
theorem ori_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ORI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (uxaXget f rs1 ||| sign_extend (m := 64) imm) := by
  rw [enc_itypeU rs1 rd imm .ORI 6#3 rfl, Option.some.injEq] at he
  by_cases h0 : rd = 0
  · subst h0
    obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
    have hcf := a_cap he
    have e := pf_eq (agree_cfg hf)
    have hb0 := accAl _ 0 (by omega) hal
    have hb1 := accAl _ 1 (by omega) hal
    refine ⟨fun sc => ?_, a_clean he⟩
    by_cases hc : encdec_cbop_zicbop_backwards_matches (imm.extractLsb' 0 5) = true
    · have hl : imm.extractLsb' 0 5 = 0#5 ∨ imm.extractLsb' 0 5 = 1#5 ∨ imm.extractLsb' 0 5 = 3#5 := by
        revert hc; generalize imm.extractLsb' 0 5 = x; revert x; decide
      rcases pmaIdx_cases ((uxaXget f rs1 + BitVec.signExtend 64 (imm.extractLsb' 5 7 ++ 0#5)) &&&
          0xFFFFFFFFFFFFFFC0#64) with hA | hA | hA | hA <;>
        rcases hl with hl | hl | hl
      all_goals
        or_walk h : walk F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
        or_zfin
    · have hn : encdec_cbop_zicbop_backwards_matches (imm.extractLsb' 0 5) = false := by simpa using hc
      or_walk h : walk F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
      or_zfin
  · ai_proof

end Weak.Instr
