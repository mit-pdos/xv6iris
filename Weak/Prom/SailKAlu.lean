/-
Weak/Prom: **S-1 class C3, ALU-IMMEDIATE over the Sail model** (plan `S1_plan.md` rev 3, §2 C3, §3 (a)): `addi`
(incl. `nop`, `li r,v` for 12-bit `v`), `slti`, `sltiu`, `xori`, `andi`, `slli`, `srli`, `srai`, and the shared ALU
value function `aluVal` (RefProg's `Alu`, Sail-free ties `aluVal_ref_*` to `Ref.aluOp`).  Each lemma: from a `KPre`
boundary, one Sail cycle emits the fetch, `LCtrl []`, `LRegW rd (dsrcsOfNums [rs1])` unless `rd = x0`, then the tick;
next PC `PC + 4`; `fC = wrX f rd (aluVal op x[rs1] B)` with `B = sext imm` (`B = shamt` for the shifts).
`ori` is NOT here: with `rd = x0` and `imm[4:0] ∈ {0,1,3}` the word is Zicbop's `prefetch.{i,r,w}` in the pinned
configuration (Zicbop supported), whose Sail execution checks the PMA of a symbolic block address (see PROGRESS).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit
import Weak.Prom.RefOps

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

/-! ## 1. The ALU value (plan §3 (a)) and its Sail-free ties to RefProg -/

/-- **The ALU value**: RefProg's `Alu` operations (`Ref.aluOp`) on 64-bit words; shift amounts mod 64. -/
def aluVal (op : Ref.Alu) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .xor => a ^^^ b
  | .or => a ||| b
  | .and => a &&& b
  | .sll => a <<< (b.toNat % 64)
  | .srl => a >>> (b.toNat % 64)
  | .sra => a.sshiftRight (b.toNat % 64)
  | .slt => if a.toInt < b.toInt then 1#64 else 0#64
  | .sltu => if a.toNat < b.toNat then 1#64 else 0#64
  | .mul => a * b

theorem aluVal_ref_add (a b : BitVec 64) : (aluVal .add a b).toNat = Ref.aluOp .add a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp, Ref.two64, BitVec.toNat_add]

theorem aluVal_ref_sub (a b : BitVec 64) : (aluVal .sub a b).toNat = Ref.aluOp .sub a.toNat b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [aluVal, Ref.aluOp, Ref.two64, BitVec.toNat_sub, Nat.mod_eq_of_lt hb]
  omega

theorem aluVal_ref_xor (a b : BitVec 64) : (aluVal .xor a b).toNat = Ref.aluOp .xor a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp]

theorem aluVal_ref_or (a b : BitVec 64) : (aluVal .or a b).toNat = Ref.aluOp .or a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp]

theorem aluVal_ref_and (a b : BitVec 64) : (aluVal .and a b).toNat = Ref.aluOp .and a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp]

theorem aluVal_ref_sll (a b : BitVec 64) : (aluVal .sll a b).toNat = Ref.aluOp .sll a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp, Ref.two64, BitVec.toNat_shiftLeft]

theorem aluVal_ref_srl (a b : BitVec 64) : (aluVal .srl a b).toNat = Ref.aluOp .srl a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp, BitVec.toNat_ushiftRight]

theorem aluVal_ref_sltu (a b : BitVec 64) : (aluVal .sltu a b).toNat = Ref.aluOp .sltu a.toNat b.toNat := by
  simp only [aluVal, Ref.aluOp]; split <;> rfl

theorem aluVal_ref_mul (a b : BitVec 64) : (aluVal .mul a b).toNat = Ref.aluOp .mul a.toNat b.toNat := by
  simp [aluVal, Ref.aluOp, Ref.two64, BitVec.toNat_mul]

/-- Signed comparison is unsigned comparison with the sign bits flipped (RefProg's `sltN`). -/
theorem slt_flip (a b : BitVec 64) :
    (a.toInt < b.toInt) ↔ (a ^^^ 0x8000000000000000#64).toNat < (b ^^^ 0x8000000000000000#64).toNat := by
  rw [← BitVec.slt_iff_toInt_lt, ← BitVec.lt_def]
  have : a.slt b = (a ^^^ 0x8000000000000000#64).ult (b ^^^ 0x8000000000000000#64) := by bv_decide
  rw [this, BitVec.ult_iff_lt]

theorem aluVal_ref_slt (a b : BitVec 64) : (aluVal .slt a b).toNat = Ref.aluOp .slt a.toNat b.toNat := by
  simp only [aluVal, Ref.aluOp, Ref.sltN]
  have e : ∀ x : BitVec 64, (x ^^^ 0x8000000000000000#64).toNat = x.toNat ^^^ 2 ^ (64 - 1) := by
    intro x; simp [BitVec.toNat_xor]
  by_cases h : a.toInt < b.toInt
  · have h' := (slt_flip a b).1 h
    rw [e, e] at h'
    simp [h, h']
  · have h' : ¬ (a ^^^ 0x8000000000000000#64).toNat < (b ^^^ 0x8000000000000000#64).toNat :=
      fun hh => h ((slt_flip a b).2 hh)
    rw [e, e] at h'
    simp [h, h']

/-! ## 2. The OP-IMM encoding and its facts -/

/-- The OP-IMM encoding `imm[11:0] rs1 f3 rd 0010011`; the shifts put `f6 ++ shamt` in the immediate. -/
def aEnc (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : BitVec 32 := imm ++ rs1 ++ f3 ++ rd ++ 19#7

/-- **C3/C4's templates**: the fetch, `LCtrl []`, `LRegW rd srcs` unless `rd = x0`. -/
def aluTm (pc : BitVec 64) (w : BitVec 32) (rd : BitVec 5) (srcs : List Weak.Dsrc) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl [])] ++ (if rd = 0 then [] else [.lab (LRegW rd.toNat srcs)])

theorem a_roles (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    v2Roles (some (aEnc f3 imm rs1 rd)) = .ORalu rd.toNat [rs1.toNat] := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, aEnc,
    iG_0_2, iG_0_7, iG_7_5, iG_15_5]
  rfl

theorem a_isSC (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : isSC (some (aEnc f3 imm rs1 rd)) = false := by
  simp [isSC, opc, ibits_ext, aEnc, iG_0_7]

theorem a_cap (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : capFree (aEnc f3 imm rs1 rd) = true := by
  simp [capFree, a_roles]

theorem a_clean (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : bndClean (ixL (aEnc f3 imm rs1 rd)) :=
  kClean (by simp [opc, ibits_ext, aEnc, iG_0_7])

/-- The tick's labels at any channel whose roles are an ALU destination. -/
theorem alu_tick {w : BitVec 32} {rd : BitVec 5} {srcs : List Int} (hR : v2Roles (some w) = .ORalu rd.toNat srcs)
    (hsc : isSC (some w) = false) :
    wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLab hR hsc ?_ (by simp [v2Rd2, hR, Weak.depsRd2])
  intro p h
  simp only [Weak.depsRd, Weak.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

/-- The write-back's sources at an ALU destination. -/
theorem alu_srcs {w : BitVec 32} {rd : BitVec 5} {srcs : List Int} (hR : v2Roles (some w) = .ORalu rd.toNat srcs)
    (hsc : isSC (some w) = false) (h : rd ≠ 0) : regSrcs (some w) false rd.toNat = dsrcsOfNums srcs := by
  have h0n : rd.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have h0 : (rd.toNat : Int) ≠ 0 := by omega
  simp [regSrcs, hsc, hR, Weak.depsRd, Weak.wregOfNum, h0, h0n]

/-! ## 3. The Sail values of the cycle, tied to `aluVal` -/

theorem tie_slt (a b : BitVec 64) : zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b)) = aluVal .slt a b := by
  simp only [zopz0zI_s, bool_to_bit, aluVal, zero_extend, Sail.BitVec.zeroExtend]
  by_cases h : a.toInt < b.toInt <;> simp [h, bool_bit_forwards] <;> rfl

theorem tie_sltu (a b : BitVec 64) : zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b)) = aluVal .sltu a b := by
  simp only [zopz0zI_u, bool_to_bit, aluVal, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.toNatInt]
  by_cases h : a.toNat < b.toNat <;> simp [h, bool_bit_forwards] <;> rfl

theorem tie_sll (a : BitVec 64) (sh : BitVec 6) : a <<< sh = aluVal .sll a (sh.setWidth 64) := by
  have h := sh.isLt
  simp only [aluVal, BitVec.shiftLeft_eq', BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by simpa using h)]

theorem tie_srl (a : BitVec 64) (sh : BitVec 6) : a >>> sh = aluVal .srl a (sh.setWidth 64) := by
  have h := sh.isLt
  simp only [aluVal, BitVec.ushiftRight_eq', BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by simpa using h)]

theorem tie_sra (a : BitVec 64) (sh : BitVec 6) :
    shift_bits_right_arith a sh = aluVal .sra a (sh.setWidth 64) := by
  have h := sh.isLt
  simp only [shift_bits_right_arith, aluVal, BitVec.toNat_setWidth, Sail.BitVec.toNatInt, Int.ofNat_eq_coe, Int.toNat_natCast]
  rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by simpa using h)]

theorem ex5 (x : BitVec 6) : (x.extractLsb 5 0 : BitVec 6) = x := by bv_decide

theorem tie_sll' (a : BitVec 64) (sh : BitVec 6) :
    shift_bits_left a (Sail.BitVec.extractLsb sh 5 0) = aluVal .sll a (sh.setWidth 64) := by
  simp only [shift_bits_left, Sail.BitVec.extractLsb, ex5]; exact tie_sll a sh

theorem tie_srl' (a : BitVec 64) (sh : BitVec 6) :
    shift_bits_right a (Sail.BitVec.extractLsb sh 5 0) = aluVal .srl a (sh.setWidth 64) := by
  simp only [shift_bits_right, Sail.BitVec.extractLsb, ex5]; exact tie_srl a sh

theorem tie_sra' (a : BitVec 64) (sh : BitVec 6) :
    shift_bits_right_arith a (Sail.BitVec.extractLsb sh 5 0) = aluVal .sra a (sh.setWidth 64) := by
  simp only [Sail.BitVec.extractLsb, ex5]; exact tie_sra a sh

/-- A shift's immediate `funct6 ++ shamt` (a definition, so the walk's `simp` keeps it whole). -/
def shImm (f6 sh : BitVec 6) : BitVec 12 := f6 ++ sh

section shfields
variable (f6 sh : BitVec 6)
theorem shF_hi : ((shImm f6 sh).extractLsb' 6 6 : BitVec 6) = (f6 : BitVec 6) := by
  unfold shImm; bv_decide
theorem shF_lo : ((shImm f6 sh).extractLsb' 0 6 : BitVec 6) = (sh : BitVec 6) := by
  unfold shImm; bv_decide
theorem shF_lo5 : ((shImm f6 sh).extractLsb' 0 5 : BitVec 5) = (sh.extractLsb' 0 5 : BitVec 5) := by
  unfold shImm; bv_decide
theorem shF_5_7 : ((shImm f6 sh).extractLsb' 5 7 : BitVec 7) = (f6 ++ sh.extractLsb' 5 1 : BitVec 7) := by
  unfold shImm; bv_decide
theorem shF_11_1 : ((shImm f6 sh).extractLsb' 11 1 : BitVec 1) = (f6.extractLsb' 5 1 : BitVec 1) := by
  unfold shImm; bv_decide
theorem shF_5_6 : ((shImm f6 sh).extractLsb' 5 6 : BitVec 6) = (f6.extractLsb' 0 5 ++ sh.extractLsb' 5 1 : BitVec 6) := by
  unfold shImm; bv_decide
theorem shF_1_10 : ((shImm f6 sh).extractLsb' 1 10 : BitVec 10) = (f6.extractLsb' 0 5 ++ sh.extractLsb' 1 5 : BitVec 10) := by
  unfold shImm; bv_decide
theorem shF_0_1 : ((shImm f6 sh).extractLsb' 0 1 : BitVec 1) = (sh.extractLsb' 0 1 : BitVec 1) := by
  unfold shImm; bv_decide
theorem shF_7_5 : ((shImm f6 sh).extractLsb' 7 5 : BitVec 5) = (f6.extractLsb' 1 5 : BitVec 5) := by
  unfold shImm; bv_decide
end shfields

/-! ## 4. The lemmas -/

/-- The head walk of an ALU instruction (lemma lists of the walk). -/
macro "alu_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, SailS0b.pageIn]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, aEnc, iF_6_0, iF_11_7, iF_14_12, iF_19_15, iF_24_20, iF_31_25,
      iF_31_20, iF_31_12, iF_31_31, iF_25_20, iF_31_26, iF_7_7, iF_30_25, iF_30_21, iF_20_20, iF_19_12, iF_14_0,
      iF_11_8, iF_11_0, iF_13_12, iF_14_14, iF_19_0, shF_hi, shF_lo, shF_lo5, shF_5_7, shF_11_1, shF_5_6, shF_1_10,
      shF_0_1, shF_7_5, ex5, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin, uxaGprs, pm_transform_PA,
      sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones,
      Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The proof of an OP-IMM lemma (`f3`, the immediate `imm'` of the encoding, the value tie `tie`). -/
macro "ai_proof " f3:term:max imm:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := a_cap $f3 $imm rs1 rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  alu_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (alu_tick (a_roles _ _ _ _) (a_isSC _ _ _ _)).1 (alu_tick (a_roles _ _ _ _) (a_isSC _ _ _ _)).2 ?_ ?_
    (a_clean _ _ _ _) ?_
  · simp only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      ← aEnc.eq_1, kWrTm]
    by_cases h0 : rd = 0
    · simp [wrLab, a_roles, Weak.depsCtrl, h0]
    · simp [wrLab, a_roles, Weak.depsCtrl, h0, alu_srcs (a_roles _ _ _ _) (a_isSC _ _ _ _) h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp (config := { failIfUnchanged := false }) only [tie_slt, tie_sltu, tie_sll', tie_srl', tie_sra']
    try simp [aluVal, sign_extend, Sail.BitVec.signExtend]
    try rfl))

/-- The statement of an OP-IMM lemma. -/
abbrev KAluI (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (f3 : BitVec 3) (imm : BitVec 12)
    (rs1 rd : BitVec 5) (op : Ref.Alu) (b : BitVec 64) : Prop :=
  KPre F mt f (aEnc f3 imm rs1 rd) →
    KStep F mt tick la f (aEnc f3 imm rs1 rd) (aluTm (f .PC) (aEnc f3 imm rs1 rd) rd (dsrcsOfNums [rs1.toNat]))
      (f .PC + 4) (wrX f rd (aluVal op (uxaXget f rs1) b))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `addi rd, rs1, imm`** (`nop` = `addi x0,x0,0`; `li rd,v` = `addi rd,x0,v`). -/
theorem addi_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 0#3 imm rs1 rd .add (BitVec.signExtend 64 imm) := by
  intro hp; ai_proof 0#3 imm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `slti rd, rs1, imm`**. -/
theorem slti_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 2#3 imm rs1 rd .slt (BitVec.signExtend 64 imm) := by
  intro hp; ai_proof 2#3 imm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `sltiu rd, rs1, imm`** (the immediate is sign-extended, then compared unsigned). -/
theorem sltiu_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 3#3 imm rs1 rd .sltu (BitVec.signExtend 64 imm) := by
  intro hp; ai_proof 3#3 imm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `xori rd, rs1, imm`**. -/
theorem xori_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 4#3 imm rs1 rd .xor (BitVec.signExtend 64 imm) := by
  intro hp; ai_proof 4#3 imm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `andi rd, rs1, imm`**. -/
theorem andi_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 7#3 imm rs1 rd .and (BitVec.signExtend 64 imm) := by
  intro hp; ai_proof 7#3 imm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `slli rd, rs1, shamt`** (`imm = 000000 ++ shamt`). -/
theorem slli_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (sh : BitVec 6) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 1#3 (shImm 0#6 sh) rs1 rd .sll (sh.setWidth 64) := by
  intro hp; ai_proof 1#3 (shImm 0#6 sh)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `srli rd, rs1, shamt`** (`imm = 000000 ++ shamt`). -/
theorem srli_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (sh : BitVec 6) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 5#3 (shImm 0#6 sh) rs1 rd .srl (sh.setWidth 64) := by
  intro hp; ai_proof 5#3 (shImm 0#6 sh)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `srai rd, rs1, shamt`** (`imm = 010000 ++ shamt`). -/
theorem srai_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (sh : BitVec 6) (rs1 rd : BitVec 5) :
    KAluI F mt tick la f 5#3 (shImm 16#6 sh) rs1 rd .sra (sh.setWidth 64) := by
  intro hp; ai_proof 5#3 (shImm 16#6 sh)

#print axioms addi_class
#print axioms slti_class
#print axioms sltiu_class
#print axioms xori_class
#print axioms andi_class
#print axioms slli_class
#print axioms srli_class
#print axioms srai_class

end Weak.Prom.SailK
