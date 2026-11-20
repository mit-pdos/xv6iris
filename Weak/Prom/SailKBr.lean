/-
Weak/Prom: **S-1 class C6, BRANCHES over the Sail model** (plan `S1_plan.md` rev 3, §2 C6, §3 (b)): `beq`, `bne`,
`blt`, `bge`, `bltu`, `bgeu`, TWO lemmas per condition (`brCond c x[rs1] x[rs2] = true` / `= false`), any target.
TAKEN: the fetch and TWO `LCtrl (dsrcsOfNums [rs1, rs2])` (Emit FC-4: Sail's `nextPC := PC + 4`, then `jump_to`'s),
next PC `PC + sext (off ++ 0)`; NOT TAKEN: the fetch and ONE `LCtrl`, next PC `PC + 4`; `fC = f`.  No target
premise (`jump_to`'s bit-1 test split inside the proof; Zca enabled).  `brCond` mirrors RefProg's `brEval`
(`brCond_ref`, Sail-free).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

/-- **The branch condition** (plan §3 (a)): RefProg's `BrC` on 64-bit words. -/
def brCond (c : Ref.BrC) (a b : BitVec 64) : Bool :=
  match c with
  | .eq => a == b
  | .ne => a != b
  | .lt => decide (a.toInt < b.toInt)
  | .ge => !decide (a.toInt < b.toInt)
  | .ltu => decide (a.toNat < b.toNat)
  | .geu => !decide (a.toNat < b.toNat)

/-- `brCond` is RefProg's `brEval` on the values (Sail-free). -/
theorem brCond_ref (c : Ref.BrC) (a b : BitVec 64) : brCond c a b = Ref.brEval c a.toNat b.toNat := by
  have e : ∀ x : BitVec 64, (x ^^^ 0x8000000000000000#64).toNat = x.toNat ^^^ 2 ^ (64 - 1) := by
    intro x; simp [BitVec.toNat_xor]
  have hs : decide (a.toInt < b.toInt) = Ref.sltN 64 a.toNat b.toNat := by
    simp only [Ref.sltN, ← e, decide_eq_decide]; exact slt_flip a b
  cases c
  · simp only [brCond, Ref.brEval]
    by_cases h : a = b
    · subst h; simp
    · have h' : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
      rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 h']
  · simp only [brCond, Ref.brEval]
    by_cases h : a = b
    · subst h; simp
    · have h' : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
      rw [bne_iff_ne.2 h, bne_iff_ne.2 h']
  · simp only [brCond, Ref.brEval]; exact hs
  · simp only [brCond, Ref.brEval]; rw [hs]
  · rfl
  · rfl

/-- The B-type encoding of a 12-bit offset `off = imm[12:1]`: `off[11] off[9:4] rs2 rs1 f3 off[3:0] off[10] 1100011`. -/
def bEnc (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) : BitVec 32 :=
  (off.extractLsb' 11 1 ++ off.extractLsb' 4 6) ++ rs2 ++ rs1 ++ f3 ++ (off.extractLsb' 0 4 ++ off.extractLsb' 10 1) ++
    99#7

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

theorem b_roles (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) :
    v2Roles (some (bEnc f3 off rs2 rs1)) = .ORbranch rs1.toNat rs2.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, bEnc,
    rG_0_2, rG_0_7, rG_15_5, rG_20_5]
  rfl

theorem b_isSC (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) : isSC (some (bEnc f3 off rs2 rs1)) = false := by
  simp [isSC, opc, ibits_ext, bEnc, rG_0_7]

theorem b_cap (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) : capFree (bEnc f3 off rs2 rs1) = true := by
  simp [capFree, b_roles]

theorem b_clean (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) : bndClean (ixL (bEnc f3 off rs2 rs1)) :=
  kClean (by simp [opc, ibits_ext, bEnc, rG_0_7])

theorem b_tick (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) :
    wrLab (ixL (bEnc f3 off rs2 rs1)) .mtime = .LRegW 49 [] ∧ wrLab (ixL (bEnc f3 off rs2 rs1)) .mip = .LRegW 41 [] :=
  kTickLab (b_roles f3 off rs2 rs1) (b_isSC f3 off rs2 rs1) (by intro p h; simp [Weak.depsRd] at h)
    (by simp [v2Rd2, b_roles, Weak.depsRd2])

theorem b_ctrl (f3 : BitVec 3) (off : BitVec 12) (rs2 rs1 : BitVec 5) :
    wrLab (ixL (bEnc f3 off rs2 rs1)) .nextPC = .LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat]) := by
  simp [wrLab, b_roles, Weak.depsCtrl]

/-- The branch target's bit 0 (PC 4-aligned, the offset even). -/
theorem bTgt_b0 (pc : BitVec 64) (off : BitVec 12) (h : pc.toNat % 4 = 0) :
    Sail.BitVec.access (pc + BitVec.signExtend 64 (off ++ 0#1)) 0 = 0#1 := by
  have hp : pc % 4#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have : (pc + BitVec.signExtend 64 (off ++ 0#1)).getLsbD 0 = false := by bv_decide
  simp only [Sail.BitVec.access]
  rw [getElem!_pos _ 0 (by omega), ← BitVec.getLsbD_eq_getElem, this]; rfl

/-- The head walk of a branch (lemma lists of the walk). -/
macro "br_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, SailS0b.pageIn,
      bTgt_b0]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, bEnc, rF_6_0, rF_11_7, rF_14_12, rF_19_15, rF_24_20, rF_31_25,
      rF_31_20, rF_31_12, rF_31_31, rF_25_20, rF_31_26, rF_7_7, rF_30_25, rF_30_21, rF_20_20, rF_19_12, rF_14_0,
      rF_11_8, rF_11_0, rF_13_12, rF_14_14, rF_19_0, bImm, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set,
      uxaXget_mPin, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of a branch case. -/
macro "br_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (b_tick _ _ _ _).1 (b_tick _ _ _ _).2 ?_ ?_
    (b_clean _ _ _ _) ?_
  · simp only [brTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA]
    simp [labTm, isSil]
    (repeat' constructor) <;> first | rfl | exact b_ctrl _ _ _ _
  · simp [RegFile.set_other, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option hygiene false in
/-- A taken branch (two walks: `jump_to` reads bit 1 of the target). -/
macro "br_taken " f3:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := b_cap $f3 off rs2 rs1
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  rcases bit_cases' (Sail.BitVec.access (f .PC + BitVec.signExtend 64 (off ++ 0#1)) 1) with hb | hb
  · br_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
    br_fin
  · br_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
    br_fin))

set_option hygiene false in
/-- A branch not taken. -/
macro "br_not " f3:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := b_cap $f3 off rs2 rs1
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  br_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  br_fin))

/-- A bit is `0` or `1`. -/
theorem bit_cases' (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_omega

/-- The statement of a branch lemma. -/
abbrev KBr (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (f3 : BitVec 3) (off : BitVec 12)
    (rs2 rs1 : BitVec 5) (taken : Bool) : Prop :=
  KPre F mt f (bEnc f3 off rs2 rs1) →
    KStep F mt tick la f (bEnc f3 off rs2 rs1) (brTm (f .PC) (bEnc f3 off rs2 rs1) rs1 rs2 taken)
      (if taken then bTgt (f .PC) off else f .PC + 4) f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `beq`, taken**. -/
theorem beq_t (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .eq (uxaXget f rs1) (uxaXget f rs2) = true) : KBr F mt tick la f 0#3 off rs2 rs1 true := by
  have hc' : (uxaXget f rs1 == uxaXget f rs2) = true := hc
  intro hp; br_taken 0#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `beq`, not taken**. -/
theorem beq_n (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .eq (uxaXget f rs1) (uxaXget f rs2) = false) : KBr F mt tick la f 0#3 off rs2 rs1 false := by
  have hc' : (uxaXget f rs1 == uxaXget f rs2) = false := hc
  intro hp; br_not 0#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bne`, taken**. -/
theorem bne_t (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .ne (uxaXget f rs1) (uxaXget f rs2) = true) : KBr F mt tick la f 1#3 off rs2 rs1 true := by
  have hc' : (uxaXget f rs1 != uxaXget f rs2) = true := hc
  intro hp; br_taken 1#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bne`, not taken**. -/
theorem bne_n (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .ne (uxaXget f rs1) (uxaXget f rs2) = false) : KBr F mt tick la f 1#3 off rs2 rs1 false := by
  have hc' : (uxaXget f rs1 != uxaXget f rs2) = false := hc
  intro hp; br_not 1#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `blt`, taken**. -/
theorem blt_t (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .lt (uxaXget f rs1) (uxaXget f rs2) = true) : KBr F mt tick la f 4#3 off rs2 rs1 true := by
  have hc' : zopz0zI_s (uxaXget f rs1) (uxaXget f rs2) = true := by simpa [brCond, zopz0zI_s] using hc
  intro hp; br_taken 4#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `blt`, not taken**. -/
theorem blt_n (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .lt (uxaXget f rs1) (uxaXget f rs2) = false) : KBr F mt tick la f 4#3 off rs2 rs1 false := by
  have hc' : zopz0zI_s (uxaXget f rs1) (uxaXget f rs2) = false := by simpa [brCond, zopz0zI_s] using hc
  intro hp; br_not 4#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bge`, taken**. -/
theorem bge_t (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .ge (uxaXget f rs1) (uxaXget f rs2) = true) : KBr F mt tick la f 5#3 off rs2 rs1 true := by
  have hc' : zopz0zKzJ_s (uxaXget f rs1) (uxaXget f rs2) = true := by
    simp only [brCond, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt] at hc
    simpa [zopz0zKzJ_s] using hc
  intro hp; br_taken 5#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bge`, not taken**. -/
theorem bge_n (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .ge (uxaXget f rs1) (uxaXget f rs2) = false) : KBr F mt tick la f 5#3 off rs2 rs1 false := by
  have hc' : zopz0zKzJ_s (uxaXget f rs1) (uxaXget f rs2) = false := by
    simp only [brCond, Bool.not_eq_false', decide_eq_true_eq] at hc
    simpa [zopz0zKzJ_s] using hc
  intro hp; br_not 5#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bltu`, taken**. -/
theorem bltu_t (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .ltu (uxaXget f rs1) (uxaXget f rs2) = true) : KBr F mt tick la f 6#3 off rs2 rs1 true := by
  have hc' : zopz0zI_u (uxaXget f rs1) (uxaXget f rs2) = true := by
    simpa [brCond, zopz0zI_u, Sail.BitVec.toNatInt] using hc
  intro hp; br_taken 6#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bltu`, not taken**. -/
theorem bltu_n (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .ltu (uxaXget f rs1) (uxaXget f rs2) = false) : KBr F mt tick la f 6#3 off rs2 rs1 false := by
  have hc' : zopz0zI_u (uxaXget f rs1) (uxaXget f rs2) = false := by
    simpa [brCond, zopz0zI_u, Sail.BitVec.toNatInt] using hc
  intro hp; br_not 6#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bgeu`, taken**. -/
theorem bgeu_t (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .geu (uxaXget f rs1) (uxaXget f rs2) = true) : KBr F mt tick la f 7#3 off rs2 rs1 true := by
  have hc' : zopz0zKzJ_u (uxaXget f rs1) (uxaXget f rs2) = true := by
    simp only [brCond, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc
    simpa [zopz0zKzJ_u, Sail.BitVec.toNatInt] using hc
  intro hp; br_taken 7#3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C6 `bgeu`, not taken**. -/
theorem bgeu_n (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 12) (rs2 rs1 : BitVec 5)
    (hc : brCond .geu (uxaXget f rs1) (uxaXget f rs2) = false) : KBr F mt tick la f 7#3 off rs2 rs1 false := by
  have hc' : zopz0zKzJ_u (uxaXget f rs1) (uxaXget f rs2) = false := by
    simp only [brCond, Bool.not_eq_false', decide_eq_true_eq] at hc
    simpa [zopz0zKzJ_u, Sail.BitVec.toNatInt] using hc
  intro hp; br_not 7#3

#print axioms beq_t
#print axioms beq_n
#print axioms bne_t
#print axioms bne_n
#print axioms blt_t
#print axioms blt_n
#print axioms bge_t
#print axioms bge_n
#print axioms bltu_t
#print axioms bltu_n
#print axioms bgeu_t
#print axioms bgeu_n

end Weak.Prom.SailK
