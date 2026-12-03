/-
Weak/Prom: **S-1 class C3, ALU-IMMEDIATE over the Sail model** (plan `S1_plan.md` rev 3, §2 C3, §3 (a); plan of record
rev 2 §1.2, the ALU re-key): `addi` (incl. `nop`, `li r,v` for 12-bit `v`), `slti`, `sltiu`, `xori`, `andi`, `slli`,
`srli`, `srai`, stated over the model's own `ITYPE`/`SHIFTIOP` through the encoder.  Each lemma: from a `KPre`
boundary, one Sail cycle emits the fetch, `LCtrl []`, `LRegW rd (dsrcsOfNums [rs1])` unless `rd = x0`, then the tick;
next PC `PC + 4`; `fC = wrX f rd v` with `v` THE MODEL'S OWN VALUE: the expression of `execute_ITYPE`'s /
`execute_SHIFTIOP`'s arm (InstsEnd.lean:18275-18286, :17991-17999) at `x[rs1]` (`KAluI`, a value parameter; no ALU
table of our own).
`ori` is SailKOri.lean: with `rd = x0` and `imm[4:0] ∈ {0,1,3}` the word is Zicbop's `prefetch.{i,r,w}` in the pinned
configuration (Zicbop supported), whose Sail execution checks the PMA of a symbolic block address.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

/-! ## 1. The templates, the tick and the write-back's sources at an ALU destination -/

/-- **C3/C4's templates**: the fetch, `LCtrl []`, `LRegW rd srcs` unless `rd = x0`. -/
def aluTm (pc : BitVec 64) (w : BitVec 32) (rd : BitVec 5) (srcs : List Weak.Dsrc) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl [])] ++ (if rd = 0 then [] else [.lab (LRegW rd.toNat srcs)])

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

/-! ## 2. The decode facts of an OP-IMM word -/

section ai
variable {imm : BitVec 12} {rs1 rd : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) (imm +++ rs1 +++ f3 +++ rd +++ 19#7) w)
include he

theorem a_roles : v2Roles (some w) = .ORalu rd.toNat [rs1.toNat] := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    iWG_0_2 he, iWG_0_7 he, iWG_7_5 he, iWG_15_5 he]
  rfl

theorem a_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, iWG_0_7 he]

theorem a_cap : capFree w = true := by simp [capFree, a_roles he]

theorem a_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, iWG_0_7 he])

end ai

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

theorem ex5 (x : BitVec 6) : (x.extractLsb 5 0 : BitVec 6) = x := by bv_decide

/-! ## 3. The lemmas -/

/-- The head walk of an ALU instruction (lemma lists of the walk; `fs`: the word's field lemmas). -/
macro "alu_walk " " [" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eqP, SailS0b.pageIn]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, shF_hi, shF_lo, shF_lo5, shF_5_7, shF_11_1, shF_5_6,
      shF_1_10, shF_0_1, shF_7_5, ex5, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin, uxaGprs,
      pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length, Sail.BitVec.subInt, ones,
      sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The end of an OP-IMM lemma (`h`, the head walk; the value closes by unfolding the model's extensions). -/
macro "ai_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (alu_tick (a_roles he) (a_isSC he)).1 (alu_tick (a_roles he) (a_isSC he)).2 ?_ ?_ ?_
  · simp only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      kWrTm]
    by_cases h0 : rd = 0
    · simp [wrLab, a_roles he, Weak.depsCtrl, h0]
    · simp [wrLab, a_roles he, Weak.depsCtrl, h0, alu_srcs (a_roles he) (a_isSC he) h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    try simp [sign_extend, Sail.BitVec.signExtend, zero_extend, Sail.BitVec.zeroExtend]
    try rfl))

set_option hygiene false in
/-- The proof of an OP-IMM lemma (`he` is the word's field equation). -/
macro "ai_proof" : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := a_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, a_clean he⟩
  alu_walk [iW_6_0 he, iW_11_7 he, iW_14_12 he, iW_19_15 he, iW_24_20 he, iW_31_25 he, iW_31_20 he, iW_31_12 he,
      iW_31_31 he, iW_25_20 he, iW_31_26 he, iW_7_7 he, iW_30_25 he, iW_30_21 he, iW_20_20 he, iW_19_12 he,
      iW_14_0 he, iW_11_8 he, iW_11_0 he, iW_13_12 he, iW_14_14 he, iW_19_0 he]
    h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  ai_fin))

/-- **THE STATEMENT OF AN OP-IMM LEMMA**: the class conclusion with the written value `v` (computed by the model). -/
abbrev KAluI (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (rs1 rd : BitVec 5)
    (v : BitVec 64) : Prop :=
  KStep F mt tick la f w (aluTm (f .PC) w rd (dsrcsOfNums [rs1.toNat])) (f .PC + 4) (wrX f rd v)
/-- `KAluI` at platform `P`. -/
abbrev KAluIP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (rs1 rd : BitVec 5)
    (v : BitVec 64) : Prop :=
  KStepP P F mt tick la f w (aluTm (f .PC) w rd (dsrcsOfNums [rs1.toNat])) (f .PC + 4) (wrX f rd v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `addi rd, rs1, imm`** (`nop` = `addi x0,x0,0`; `li rd,v` = `addi rd,x0,v`). -/
theorem addi_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (uxaXget f rs1 + sign_extend (m := 64) imm) := by
  rw [enc_itypeU rs1 rd imm .ADDI 0#3 rfl, Option.some.injEq] at he
  ai_proof
kfix% addi_classP addi_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `slti rd, rs1, imm`**. -/
theorem slti_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .SLTI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd
      (zero_extend (m := 64) (bool_to_bit (zopz0zI_s (uxaXget f rs1) (sign_extend (m := 64) imm)))) := by
  rw [enc_itypeU rs1 rd imm .SLTI 2#3 rfl, Option.some.injEq] at he
  ai_proof
kfix% slti_classP slti_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `sltiu rd, rs1, imm`** (the immediate is sign-extended, then compared unsigned). -/
theorem sltiu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .SLTIU)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd
      (zero_extend (m := 64) (bool_to_bit (zopz0zI_u (uxaXget f rs1) (sign_extend (m := 64) imm)))) := by
  rw [enc_itypeU rs1 rd imm .SLTIU 3#3 rfl, Option.some.injEq] at he
  ai_proof
kfix% sltiu_classP sltiu_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `xori rd, rs1, imm`**. -/
theorem xori_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .XORI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (uxaXget f rs1 ^^^ sign_extend (m := 64) imm) := by
  rw [enc_itypeU rs1 rd imm .XORI 4#3 rfl, Option.some.injEq] at he
  ai_proof
kfix% xori_classP xori_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `andi rd, rs1, imm`**. -/
theorem andi_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (uxaXget f rs1 &&& sign_extend (m := 64) imm) := by
  rw [enc_itypeU rs1 rd imm .ANDI 7#3 rfl, Option.some.injEq] at he
  ai_proof
kfix% andi_classP andi_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `slli rd, rs1, shamt`** (`imm = 000000 ++ shamt`). -/
theorem slli_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {sh : BitVec 6} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SLLI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (shift_bits_left (uxaXget f rs1) (Sail.BitVec.extractLsb sh 5 0)) := by
  rw [enc_shiftU rs1 rd sh .SLLI 0#6 1#3 rfl rfl, Option.some.injEq] at he
  replace he : @Eq (BitVec 32) (shImm 0#6 sh +++ rs1 +++ 1#3 +++ rd +++ 19#7) w := he
  ai_proof
kfix% slli_classP slli_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `srli rd, rs1, shamt`** (`imm = 000000 ++ shamt`). -/
theorem srli_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {sh : BitVec 6} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (shift_bits_right (uxaXget f rs1) (Sail.BitVec.extractLsb sh 5 0)) := by
  rw [enc_shiftU rs1 rd sh .SRLI 0#6 5#3 rfl rfl, Option.some.injEq] at he
  replace he : @Eq (BitVec 32) (shImm 0#6 sh +++ rs1 +++ 5#3 +++ rd +++ 19#7) w := he
  ai_proof
kfix% srli_classP srli_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C3 `srai rd, rs1, shamt`** (`imm = 010000 ++ shamt`). -/
theorem srai_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {sh : BitVec 6} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRAI)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (shift_bits_right_arith (uxaXget f rs1) (Sail.BitVec.extractLsb sh 5 0)) := by
  rw [enc_shiftU rs1 rd sh .SRAI 16#6 5#3 rfl rfl, Option.some.injEq] at he
  replace he : @Eq (BitVec 32) (shImm 16#6 sh +++ rs1 +++ 5#3 +++ rd +++ 19#7) w := he
  ai_proof
kfix% srai_classP srai_class

#print axioms addi_class
#print axioms slti_class
#print axioms sltiu_class
#print axioms xori_class
#print axioms andi_class
#print axioms slli_class
#print axioms srli_class
#print axioms srai_class

end Weak.Prom.SailK
