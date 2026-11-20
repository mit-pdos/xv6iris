/-
Weak/Prom: **S-1 class C4, ALU-REGISTER over the Sail model** (plan `S1_plan.md` rev 3, §2 C4): `add`, `sub`, `sll`,
`slt`, `sltu`, `xor`, `srl`, `sra`, `or`, `and`.  Each: the fetch, `LCtrl []`, `LRegW rd (dsrcsOfNums [rs1, rs2])`
unless `rd = x0`, the tick; next PC `PC + 4`; `fC = wrX f rd (aluVal op x[rs1] x[rs2])`.
`add x0, x0, rs2` with `rs2 ∈ {x2..x5}` is Zihintntl's `ntl.*` (supported in the pinned configuration): the lemma
covers it (no write, no label: the same conclusion), walked as its own case.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

/-- The OP encoding `f7 rs2 rs1 f3 rd 0110011`. -/
def rEnc (f7 : BitVec 7) (f3 : BitVec 3) (rs2 rs1 rd : BitVec 5) : BitVec 32 := f7 ++ rs2 ++ rs1 ++ f3 ++ rd ++ 51#7

theorem r_roles (f7 : BitVec 7) (f3 : BitVec 3) (rs2 rs1 rd : BitVec 5) :
    v2Roles (some (rEnc f7 f3 rs2 rs1 rd)) = .ORalu rd.toNat [rs1.toNat, rs2.toNat] := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, rEnc,
    rG_0_2, rG_0_7, rG_7_5, rG_15_5, rG_20_5]
  rfl

theorem r_isSC (f7 : BitVec 7) (f3 : BitVec 3) (rs2 rs1 rd : BitVec 5) : isSC (some (rEnc f7 f3 rs2 rs1 rd)) = false := by
  simp [isSC, opc, ibits_ext, rEnc, rG_0_7]

theorem r_cap (f7 : BitVec 7) (f3 : BitVec 3) (rs2 rs1 rd : BitVec 5) : capFree (rEnc f7 f3 rs2 rs1 rd) = true := by
  simp [capFree, r_roles]

theorem r_clean (f7 : BitVec 7) (f3 : BitVec 3) (rs2 rs1 rd : BitVec 5) : bndClean (ixL (rEnc f7 f3 rs2 rs1 rd)) :=
  kClean (by simp [opc, ibits_ext, rEnc, rG_0_7])

theorem wrLab_nextPC (w : BitVec 32) : wrLab (ixL w) .nextPC = .LCtrl (Weak.depsCtrl (v2Roles (some w))) := by
  simp [wrLab]

theorem tieR_sll (a b : BitVec 64) : shift_bits_left a (Sail.BitVec.extractLsb b 5 0) = aluVal .sll a b := by
  simp [shift_bits_left, Sail.BitVec.extractLsb, aluVal, BitVec.shiftLeft_eq', BitVec.extractLsb_toNat]

theorem tieR_srl (a b : BitVec 64) : shift_bits_right a (Sail.BitVec.extractLsb b 5 0) = aluVal .srl a b := by
  simp [shift_bits_right, Sail.BitVec.extractLsb, aluVal, BitVec.ushiftRight_eq', BitVec.extractLsb_toNat]

theorem tieR_sra (a b : BitVec 64) : shift_bits_right_arith a (Sail.BitVec.extractLsb b 5 0) = aluVal .sra a b := by
  simp [shift_bits_right_arith, Sail.BitVec.extractLsb, aluVal, Sail.BitVec.toNatInt, BitVec.extractLsb_toNat]
  rw [show ((b.toNat : Int) % 64).toNat = b.toNat % 64 by omega]

/-- The head walk of an OP instruction. -/
macro "ar_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, SailS0b.pageIn]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, rEnc, rF_6_0, rF_11_7, rF_14_12, rF_19_15, rF_24_20, rF_31_25,
      rF_31_20, rF_31_12, rF_31_31, rF_25_20, rF_31_26, rF_7_7, rF_30_25, rF_30_21, rF_20_20, rF_19_12, rF_14_0,
      rF_11_8, rF_11_0, rF_13_12, rF_14_14, rF_19_0, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of an OP lemma (generic case: the write-back happens). -/
macro "ar_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (alu_tick (r_roles _ _ _ _ _) (r_isSC _ _ _ _ _)).1 (alu_tick (r_roles _ _ _ _ _) (r_isSC _ _ _ _ _)).2 ?_ ?_
    (r_clean _ _ _ _ _) ?_
  · simp only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      ← rEnc.eq_1, kWrTm]
    by_cases h0 : rd = 0
    · simp [wrLab, r_roles, Weak.depsCtrl, h0]
    · simp [wrLab, r_roles, Weak.depsCtrl, h0, alu_srcs (r_roles _ _ _ _ _) (r_isSC _ _ _ _ _) h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp (config := { failIfUnchanged := false }) only [tie_slt, tie_sltu, tieR_sll, tieR_srl, tieR_sra]
    try simp [aluVal]
    try rfl))

set_option hygiene false in
/-- The proof of an OP lemma without hint encodings. -/
macro "ar_proof " f7:term:max f3:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := r_cap $f7 $f3 rs2 rs1 rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  ar_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  ar_fin))

/-- The statement of an OP lemma. -/
abbrev KAluR (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (f7 : BitVec 7) (f3 : BitVec 3)
    (rs2 rs1 rd : BitVec 5) (op : Ref.Alu) : Prop :=
  KPre F mt f (rEnc f7 f3 rs2 rs1 rd) →
    KStep F mt tick la f (rEnc f7 f3 rs2 rs1 rd)
      (aluTm (f .PC) (rEnc f7 f3 rs2 rs1 rd) rd (dsrcsOfNums [rs1.toNat, rs2.toNat])) (f .PC + 4)
      (wrX f rd (aluVal op (uxaXget f rs1) (uxaXget f rs2)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sub rd, rs1, rs2`**. -/
theorem sub_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 32#7 0#3 rs2 rs1 rd .sub := by intro hp; ar_proof 32#7 0#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sll rd, rs1, rs2`**. -/
theorem sll_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 1#3 rs2 rs1 rd .sll := by intro hp; ar_proof 0#7 1#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `slt rd, rs1, rs2`**. -/
theorem slt_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 2#3 rs2 rs1 rd .slt := by intro hp; ar_proof 0#7 2#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sltu rd, rs1, rs2`**. -/
theorem sltu_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 3#3 rs2 rs1 rd .sltu := by intro hp; ar_proof 0#7 3#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `xor rd, rs1, rs2`**. -/
theorem xor_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 4#3 rs2 rs1 rd .xor := by intro hp; ar_proof 0#7 4#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `srl rd, rs1, rs2`**. -/
theorem srl_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 5#3 rs2 rs1 rd .srl := by intro hp; ar_proof 0#7 5#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sra rd, rs1, rs2`**. -/
theorem sra_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 32#7 5#3 rs2 rs1 rd .sra := by intro hp; ar_proof 32#7 5#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `or rd, rs1, rs2`**. -/
theorem or_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 6#3 rs2 rs1 rd .or := by intro hp; ar_proof 0#7 6#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `and rd, rs1, rs2`**. -/
theorem and_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 7#3 rs2 rs1 rd .and := by intro hp; ar_proof 0#7 7#3

set_option hygiene false in
/-- The end of an `add x0, x0, rs2` case (`rd = x0` substituted: an `ntl.*` hint, or an `add` to `x0`). -/
macro "z_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW]) (by simp [wrX_zero, wrX_zero0, RegFile.set_other])
    (alu_tick (r_roles _ _ _ _ _) (r_isSC _ _ _ _ _)).1 (alu_tick (r_roles _ _ _ _ _) (r_isSC _ _ _ _ _)).2 ?_ ?_
    (r_clean _ _ _ _ _) ?_
  · simp (config := { failIfUnchanged := false }) only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order,
      sys_misaligned_order_decreasing, bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend,
      BitVec.setWidth_eq, pm_transform_PA, ← rEnc.eq_1, kWrTm, wrLab_nextPC, r_roles, Weak.depsCtrl]
    try simp [rEnc]
    try rfl
  · simp [wrX_zero, wrX_zero0, RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp (config := { failIfUnchanged := false }) only [wrX_zero, wrX_zero0]
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `add rd, rs1, rs2`** (incl. the `ntl.*` hints `add x0, x0, x2..x5`). -/
theorem add_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (rs2 rs1 rd : BitVec 5) :
    KAluR F mt tick la f 0#7 0#3 rs2 rs1 rd .add := by
  intro hp
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := r_cap 0#7 0#3 rs2 rs1 rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  by_cases hz : rs1 = 0 ∧ rd = 0
  · obtain ⟨rfl, rfl⟩ := hz
    by_cases hn : encdec_ntl_backwards_matches rs2 = true
    · have : rs2 = 2 ∨ rs2 = 3 ∨ rs2 = 4 ∨ rs2 = 5 := by
        revert hn; generalize rs2 = x; revert x; decide
      rcases this with rfl | rfl | rfl | rfl
      all_goals
        ar_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
        z_fin
    · have hn' : encdec_ntl_backwards_matches rs2 = false := by simpa using hn
      ar_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
      z_fin
  · ar_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
    ar_fin

#print axioms add_class
#print axioms sub_class
#print axioms sll_class
#print axioms slt_class
#print axioms sltu_class
#print axioms xor_class
#print axioms srl_class
#print axioms sra_class
#print axioms or_class
#print axioms and_class

end Weak.Prom.SailK
