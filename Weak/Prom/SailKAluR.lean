/-
Weak/Prom: **S-1 class C4, ALU-REGISTER over the Sail model** (plan `S1_plan.md` rev 3, §2 C4; plan of record rev 2
§1.2, the ALU re-key): `add`, `sub`, `sll`, `slt`, `sltu`, `xor`, `srl`, `sra`, `or`, `and`, stated over the model's
own `RTYPE` through the encoder.  Each: the fetch, `LCtrl []`, `LRegW rd (dsrcsOfNums [rs1, rs2])` unless `rd = x0`,
the tick; next PC `PC + 4`; `fC = wrX f rd v` with `v` THE MODEL'S OWN VALUE, `execute_RTYPE`'s arm
(InstsEnd.lean:18059-18083) at `x[rs1]`, `x[rs2]` (`KAluR`, a value parameter).
`add x0, x0, rs2` with `rs2 ∈ {x2..x5}` is Zihintntl's `ntl.*` (supported in the pinned configuration): the lemma
covers it (no write, no label: the same conclusion), walked as its own case.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

section r
variable {f7 : BitVec 7} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {rd : BitVec 5} {w : BitVec 32}
  (he : @Eq (BitVec 32) (f7 +++ rs2 +++ rs1 +++ f3 +++ rd +++ 51#7) w)
include he

theorem r_roles : v2Roles (some w) = .ORalu rd.toNat [rs1.toNat, rs2.toNat] := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    rWG_0_2 he, rWG_0_7 he, rWG_7_5 he, rWG_15_5 he, rWG_20_5 he]
  rfl

theorem r_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, rWG_0_7 he]

theorem r_cap : capFree w = true := by simp [capFree, r_roles he]

theorem r_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, rWG_0_7 he])

end r

theorem wrLab_nextPC (w : BitVec 32) : wrLab (ixL w) .nextPC = .LCtrl (Weak.depsCtrl (v2Roles (some w))) := by
  simp [wrLab]

/-- The head walk of an OP instruction (`fs`: the word's field lemmas). -/
macro "ar_walk " " [" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eqP, SailS0b.pageIn]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The head walk of an OP lemma at the word's field lemmas (`he`). -/
macro "ar_walkH" : tactic => `(tactic| (
  ar_walk [rW_6_0 he, rW_11_7 he, rW_14_12 he, rW_19_15 he, rW_24_20 he, rW_31_25 he, rW_31_20 he, rW_31_12 he,
      rW_31_31 he, rW_25_20 he, rW_31_26 he, rW_7_7 he, rW_30_25 he, rW_30_21 he, rW_20_20 he, rW_19_12 he,
      rW_14_0 he, rW_11_8 he, rW_11_0 he, rW_13_12 he, rW_14_14 he, rW_19_0 he]
    h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)))

set_option hygiene false in
/-- The end of an OP lemma (generic case: the write-back happens). -/
macro "ar_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (alu_tick (r_roles he) (r_isSC he)).1 (alu_tick (r_roles he) (r_isSC he)).2 ?_ ?_ ?_
  · simp only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      kWrTm]
    by_cases h0 : rd = 0
    · simp [wrLab, r_roles he, Weak.depsCtrl, h0]
    · simp [wrLab, r_roles he, Weak.depsCtrl, h0, alu_srcs (r_roles he) (r_isSC he) h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    try simp [zero_extend, Sail.BitVec.zeroExtend]
    try rfl))

set_option hygiene false in
/-- The proof of an OP lemma without hint encodings. -/
macro "ar_proof" : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := r_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, r_clean he⟩
  ar_walkH
  ar_fin))

/-- **THE STATEMENT OF AN OP LEMMA**: the class conclusion with the written value `v` (computed by the model). -/
abbrev KAluR (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (rs2 rs1 rd : BitVec 5)
    (v : BitVec 64) : Prop :=
  KStep F mt tick la f w (aluTm (f .PC) w rd (dsrcsOfNums [rs1.toNat, rs2.toNat])) (f .PC + 4) (wrX f rd v)
/-- `KAluR` at platform `P`. -/
abbrev KAluRP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (rs2 rs1 rd : BitVec 5)
    (v : BitVec 64) : Prop :=
  KStepP P F mt tick la f w (aluTm (f .PC) w rd (dsrcsOfNums [rs1.toNat, rs2.toNat])) (f .PC + 4) (wrX f rd v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sub rd, rs1, rs2`**. -/
theorem sub_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (uxaXget f rs1 - uxaXget f rs2) := by
  rw [enc_rtypeU rs1 rs2 rd .SUB 32#7 0#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% sub_classP sub_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sll rd, rs1, rs2`**. -/
theorem sll_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLL)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (shift_bits_left (uxaXget f rs1) (Sail.BitVec.extractLsb (uxaXget f rs2) 5 0)) := by
  rw [enc_rtypeU rs1 rs2 rd .SLL 0#7 1#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% sll_classP sll_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `slt rd, rs1, rs2`**. -/
theorem slt_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLT)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (zero_extend (m := 64) (bool_to_bit (zopz0zI_s (uxaXget f rs1) (uxaXget f rs2)))) := by
  rw [enc_rtypeU rs1 rs2 rd .SLT 0#7 2#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% slt_classP slt_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sltu rd, rs1, rs2`**. -/
theorem sltu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (zero_extend (m := 64) (bool_to_bit (zopz0zI_u (uxaXget f rs1) (uxaXget f rs2)))) := by
  rw [enc_rtypeU rs1 rs2 rd .SLTU 0#7 3#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% sltu_classP sltu_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `xor rd, rs1, rs2`**. -/
theorem xor_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .XOR)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (uxaXget f rs1 ^^^ uxaXget f rs2) := by
  rw [enc_rtypeU rs1 rs2 rd .XOR 0#7 4#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% xor_classP xor_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `srl rd, rs1, rs2`**. -/
theorem srl_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SRL)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (shift_bits_right (uxaXget f rs1) (Sail.BitVec.extractLsb (uxaXget f rs2) 5 0)) := by
  rw [enc_rtypeU rs1 rs2 rd .SRL 0#7 5#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% srl_classP srl_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `sra rd, rs1, rs2`**. -/
theorem sra_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SRA)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (shift_bits_right_arith (uxaXget f rs1) (Sail.BitVec.extractLsb (uxaXget f rs2) 5 0)) := by
  rw [enc_rtypeU rs1 rs2 rd .SRA 32#7 5#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% sra_classP sra_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `or rd, rs1, rs2`**. -/
theorem or_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (uxaXget f rs1 ||| uxaXget f rs2) := by
  rw [enc_rtypeU rs1 rs2 rd .OR 0#7 6#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% or_classP or_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C4 `and rd, rs1, rs2`**. -/
theorem and_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .AND)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd
      (uxaXget f rs1 &&& uxaXget f rs2) := by
  rw [enc_rtypeU rs1 rs2 rd .AND 0#7 7#3 rfl rfl, Option.some.injEq] at he
  ar_proof
kfix% and_classP and_class

set_option hygiene false in
/-- The end of an `add x0, x0, rs2` case (`rd = x0` substituted: an `ntl.*` hint, or an `add` to `x0`). -/
macro "z_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW]) (by simp [wrX_zero, wrX_zero0, RegFile.set_other])
    (alu_tick (r_roles he) (r_isSC he)).1 (alu_tick (r_roles he) (r_isSC he)).2 ?_ ?_ ?_
  · simp (config := { failIfUnchanged := false }) only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order,
      sys_misaligned_order_decreasing, bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend,
      BitVec.setWidth_eq, pm_transform_PA, kWrTm, wrLab_nextPC, r_roles he, Weak.depsCtrl]
    try simp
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
theorem add_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd (uxaXget f rs1 + uxaXget f rs2) := by
  rw [enc_rtypeU rs1 rs2 rd .ADD 0#7 0#3 rfl rfl, Option.some.injEq] at he
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := r_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, r_clean he⟩
  by_cases hz : rs1 = 0 ∧ rd = 0
  · obtain ⟨rfl, rfl⟩ := hz
    by_cases hn : encdec_ntl_backwards_matches rs2 = true
    · have : rs2 = 2 ∨ rs2 = 3 ∨ rs2 = 4 ∨ rs2 = 5 := by
        revert hn; generalize rs2 = x; revert x; decide
      rcases this with rfl | rfl | rfl | rfl
      all_goals
        ar_walkH
        z_fin
    · have hn' : encdec_ntl_backwards_matches rs2 = false := by simpa using hn
      ar_walkH
      z_fin
  · ar_walkH
    ar_fin
kfix% add_classP add_class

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
