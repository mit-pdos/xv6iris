/-
Weak/Prom: **S-1 class C6, BRANCHES over the Sail model** (plan `S1_plan.md` rev 3, §2 C6, §3 (b); plan of record rev 2
§1.2, the branch re-key): `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu`, ONE lemma per operation, stated over the model's
own `BTYPE` through the encoder, any target.  The branch is taken iff THE MODEL'S OWN CONDITION holds:
`execute_BTYPE`'s comparison (InstsEnd.lean:18649-18658) at `x[rs1]`, `x[rs2]` (`KBr`, a condition parameter).
TAKEN: the fetch and TWO `LCtrl (dsrcsOfNums [rs1, rs2])` (Emit FC-4: Sail's `nextPC := PC + 4`, then `jump_to`'s),
next PC `PC + sext (off ++ 0)`; NOT TAKEN: the fetch and ONE `LCtrl`, next PC `PC + 4`; `fC = f`.  No target premise
(`jump_to`'s bit-1 test split inside the proof; Zca enabled).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

/-- The branch target `PC + sext(off ++ 0)`. -/
abbrev bTgt (pc : BitVec 64) (off : BitVec 12) : BitVec 64 := pc + BitVec.signExtend 64 (off ++ 0#1)

/-- **C6's templates**: the fetch, one `LCtrl` with both sources, a second one when taken. -/
def brTm (pc : BitVec 64) (w : BitVec 32) (rs1 rs2 : BitVec 5) (taken : Bool) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat]))] ++
    (if taken then [.lab (LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat]))] else [])

/-- The decoder's immediate is `off`. -/
theorem bImm (off : BitVec 12) :
    ((off.extractLsb' 11 1 ++ off.extractLsb' 4 6).extractLsb' 6 1 ++
        (off.extractLsb' 0 4 ++ off.extractLsb' 10 1).extractLsb' 0 1 ++
        (off.extractLsb' 11 1 ++ off.extractLsb' 4 6).extractLsb' 0 6 ++
        (off.extractLsb' 0 4 ++ off.extractLsb' 10 1).extractLsb' 1 4 : BitVec 12) = off := by
  bv_decide

section b
variable {off : BitVec 12} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) ((off.extractLsb' 11 1 ++ off.extractLsb' 4 6) +++ rs2 +++ rs1 +++ f3 +++
    (off.extractLsb' 0 4 ++ off.extractLsb' 10 1) +++ 99#7) w)
include he

theorem b_roles : v2Roles (some w) = .ORbranch rs1.toNat rs2.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    rWG_0_2 he, rWG_0_7 he, rWG_15_5 he, rWG_20_5 he]
  rfl

theorem b_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, rWG_0_7 he]

theorem b_cap : capFree w = true := by simp [capFree, b_roles he]

theorem b_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, rWG_0_7 he])

theorem b_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] :=
  kTickLab (b_roles he) (b_isSC he) (by intro p h; simp [Weak.depsRd] at h)
    (by simp [v2Rd2, b_roles he, Weak.depsRd2])

theorem b_ctrl : wrLab (ixL w) .nextPC = .LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat]) := by
  simp [wrLab, b_roles he, Weak.depsCtrl]

end b

/-- The branch target's bit 0 (PC 4-aligned, the offset even). -/
theorem bTgt_b0 (pc : BitVec 64) (off : BitVec 12) (h : pc.toNat % 4 = 0) :
    Sail.BitVec.access (pc + BitVec.signExtend 64 (off ++ 0#1)) 0 = 0#1 := by
  have hp : pc % 4#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have : (pc + BitVec.signExtend 64 (off ++ 0#1)).getLsbD 0 = false := by bv_decide
  simp only [Sail.BitVec.access]
  rw [getElem!_pos _ 0 (by omega), ← BitVec.getLsbD_eq_getElem, this]; rfl

set_option hygiene false in
/-- The head walk of a branch (lemma lists of the walk; `he`, the word's field equation). -/
macro "br_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eqP, SailS0b.pageIn,
      bTgt_b0]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, rW_6_0 he, rW_11_7 he, rW_14_12 he, rW_19_15 he, rW_24_20 he,
      rW_31_25 he, rW_31_20 he, rW_31_12 he, rW_31_31 he, rW_25_20 he, rW_31_26 he, rW_7_7 he, rW_30_25 he,
      rW_30_21 he, rW_20_20 he, rW_19_12 he, rW_14_0 he, rW_11_8 he, rW_11_0 he, rW_13_12 he, rW_14_14 he,
      rW_19_0 he, bImm, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set,
      uxaXget_mPin, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of a branch case. -/
macro "br_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (b_tick he).1 (b_tick he).2 ?_ ?_ ?_
  · simp only [brTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA]
    simp [labTm, isSil]
    (repeat' constructor) <;> first | rfl | exact b_ctrl he
  · simp [RegFile.set_other, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option hygiene false in
/-- A taken branch (two walks: `jump_to` reads bit 1 of the target). -/
macro "br_taken" : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := b_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, b_clean he⟩
  rcases bit_cases' (Sail.BitVec.access (f .PC + BitVec.signExtend 64 (off ++ 0#1)) 1) with hb | hb
  · br_walk h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
    br_fin
  · br_walk h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
    br_fin))

set_option hygiene false in
/-- A branch not taken. -/
macro "br_not" : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := b_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, b_clean he⟩
  br_walk h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  br_fin))

/-- A bit is `0` or `1`. -/
theorem bit_cases' (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_omega

/-- **THE STATEMENT OF A BRANCH LEMMA**: the class conclusion when the branch is `taken` or not. -/
abbrev KBr (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (rs2 rs1 : BitVec 5)
    (off : BitVec 12) (taken : Bool) : Prop :=
  KStep F mt tick la f w (brTm (f .PC) w rs1 rs2 taken) (if taken then bTgt (f .PC) off else f .PC + 4) f
/-- `KBr` at platform `P`. -/
abbrev KBrP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (rs2 rs1 : BitVec 5)
    (off : BitVec 12) (taken : Bool) : Prop :=
  KStepP P F mt tick la f w (brTm (f .PC) w rs1 rs2 taken) (if taken then bTgt (f .PC) off else f .PC + 4) f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `beq rs1, rs2, off`**: taken iff the model's condition holds. -/
theorem beq_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, .BEQ)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (uxaXget f rs1 == uxaXget f rs2) := by
  rw [enc_btypeU rs1 rs2 off .BEQ 0#3 rfl, Option.some.injEq] at he
  cases hc : (uxaXget f rs1 == uxaXget f rs2)
  · br_not
  · br_taken
kfix% beq_classP beq_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bne rs1, rs2, off`**: taken iff the model's condition holds. -/
theorem bne_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, .BNE)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (uxaXget f rs1 != uxaXget f rs2) := by
  rw [enc_btypeU rs1 rs2 off .BNE 1#3 rfl, Option.some.injEq] at he
  cases hc : (uxaXget f rs1 != uxaXget f rs2)
  · br_not
  · br_taken
kfix% bne_classP bne_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `blt rs1, rs2, off`**: taken iff the model's condition holds. -/
theorem blt_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, .BLT)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (zopz0zI_s (uxaXget f rs1) (uxaXget f rs2)) := by
  rw [enc_btypeU rs1 rs2 off .BLT 4#3 rfl, Option.some.injEq] at he
  cases hc : (zopz0zI_s (uxaXget f rs1) (uxaXget f rs2))
  · br_not
  · br_taken
kfix% blt_classP blt_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bge rs1, rs2, off`**: taken iff the model's condition holds. -/
theorem bge_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, .BGE)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (zopz0zKzJ_s (uxaXget f rs1) (uxaXget f rs2)) := by
  rw [enc_btypeU rs1 rs2 off .BGE 5#3 rfl, Option.some.injEq] at he
  cases hc : (zopz0zKzJ_s (uxaXget f rs1) (uxaXget f rs2))
  · br_not
  · br_taken
kfix% bge_classP bge_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bltu rs1, rs2, off`**: taken iff the model's condition holds. -/
theorem bltu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, .BLTU)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (zopz0zI_u (uxaXget f rs1) (uxaXget f rs2)) := by
  rw [enc_btypeU rs1 rs2 off .BLTU 6#3 rfl, Option.some.injEq] at he
  cases hc : (zopz0zI_u (uxaXget f rs1) (uxaXget f rs2))
  · br_not
  · br_taken
kfix% bltu_classP bltu_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bgeu rs1, rs2, off`**: taken iff the model's condition holds. -/
theorem bgeu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, .BGEU)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (zopz0zKzJ_u (uxaXget f rs1) (uxaXget f rs2)) := by
  rw [enc_btypeU rs1 rs2 off .BGEU 7#3 rfl, Option.some.injEq] at he
  cases hc : (zopz0zKzJ_u (uxaXget f rs1) (uxaXget f rs2))
  · br_not
  · br_taken
kfix% bgeu_classP bgeu_class

#print axioms beq_class
#print axioms bne_class
#print axioms blt_class
#print axioms bge_class
#print axioms bltu_class
#print axioms bgeu_class

end Weak.Prom.SailK
