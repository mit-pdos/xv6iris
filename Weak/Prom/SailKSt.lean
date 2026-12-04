/-
Weak/Prom: **S-1 class C2, STORES `sw` over the Sail model** (plan `S1_plan.md` rev 3, §2 C2, §3 (d); plan of record
rev 2 §1.2: stated over the model's own instruction through the encoder).
From an M-mode boundary (`KPre`: pins, PC 4-aligned in RAM, the word `w` at PC) where `enc (STORE …) = some w`, with
the address `x[rs1] + sext imm` aligned and in RAM (`KAddr`), one Sail cycle emits the fetch, `LCtrl []` and
`LStore false false (paZ a) (stBytes n (x rs2)) (dsrcOfNum rs1) (dsrcOfNum rs2)`, then the tick's labels; next PC
`PC + 4`; nothing else changes off `cycW` (`fC = f`).  PC, `rs1`, `rs2`, `imm` and both register values SYMBOLIC.
Proof: `enc_storeU` (SEnc.lean) names the word's fields; ONE head walk (`cyHeadP P`, the head at reservation predicate
`P`, SailKCut.lean; symbolic `mt`, the word-form field lemmas `rW_* he` handed to the walk as lemma terms) + the
shared tail (SailKKit `kStep_of`).  The decode facts of the
store words (`s_roles` …, any width `f3`) are shared with `sd`/`sb`/`sh` (SailKSd, SailKWid).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- The access address `x[rs1] + sext(imm)`. -/
abbrev memA (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) : BitVec 64 := uxaXget f rs1 + BitVec.signExtend 64 imm

/-- **C2's templates** (plan §3 (d)). -/
def stTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (v : BitVec 64) (rs2 rs1 : BitVec 5) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .lab (LStore false false (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat))]

/-! ## The decode facts of a store word (any width) -/

section st
variable {imm : BitVec 12} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) (imm.extractLsb' 5 7 +++ rs2 +++ rs1 +++ f3 +++ imm.extractLsb' 0 5 +++ 35#7) w)
include he

theorem s_roles : v2Roles (some w) = .ORstore rs1.toNat rs2.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    rWG_0_2 he, rWG_0_7 he, rWG_15_5 he, rWG_20_5 he]
  rfl

theorem s_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, rWG_0_7 he]

theorem s_cap : capFree w = true := by simp [capFree, s_roles he]

theorem s_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, rWG_0_7 he])

theorem s_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] :=
  kTickLab (s_roles he) (s_isSC he) (by intro p h; simp [Weak.depsRd] at h)
    (by simp [v2Rd2, s_roles he, Weak.depsRd2])

/-- A store request of the instruction's own width `n` is never a decomposable piece. -/
theorem s_split (n : Nat) (hn : (f3 = 0#3 ∧ n = 1) ∨ (f3 = 1#3 ∧ n = 2) ∨ (f3 = 2#3 ∧ n = 4) ∨ (f3 = 3#3 ∧ n = 8)) :
    splittable (some w) n = false := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, rWG_0_2 he, rWG_0_7 he, rWG_12_3 he]

end st

theorem sImm (imm : BitVec 12) : (imm.extractLsb' 5 7 ++ imm.extractLsb' 0 5 : BitVec 12) = imm := by bv_decide

/-- The head walk of a store (lemma lists of the walk; `sp`: the split fact, `fs`: the word's field lemmas). -/
macro "st_walk " sp:term:max " [" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam1, pmaRam2, pmaRam8, clintRam, kRdLab, kRdIx, kxRX, kxWX, kxStore,
      uc_runHartActive_eqP, $sp, SailS0b.pageIn, pageIn1, pageIn2, pageIn8]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, sImm, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set,
      uxaXget_mPin, uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The proof of a store lemma of width `n` (`he` is the word's field equation, `enc_storeU`). -/
macro "st_proof " n:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := s_cap he
  have e := pf_eq (agree_cfg hf)
  simp only [memA] at haal halo hahi ⊢
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, s_clean he⟩
  st_walk (s_split he $n (by decide)) [rW_6_0 he, rW_11_7 he, rW_14_12 he, rW_19_15 he, rW_24_20 he,
      rW_31_25 he, rW_31_20 he, rW_31_12 he, rW_31_31 he, rW_25_20 he, rW_31_26 he, rW_7_7 he, rW_30_25 he,
      rW_30_21 he, rW_20_20 he, rW_19_12 he, rW_14_0 he, rW_11_8 he, rW_11_0 he, rW_13_12 he, rW_14_14 he]
    h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (s_tick he).1 (s_tick he).2 ?_ ?_ ?_
  · simp only [stTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend]
    simp [ex63, wbytes_ext, stBytes, wrLab, s_roles he, Weak.depsCtrl, Weak.depsAddr, Weak.depsVsrc, akStrong, akRel]
  · simp [RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

/-- The statement of a store lemma (`n` bytes). -/
abbrev KStore (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (n : Nat) (imm : BitVec 12)
    (rs2 rs1 : BitVec 5) : Prop :=
  KStep F mt tick la f w (stTm (f .PC) (memA f imm rs1) w n (uxaXget f rs2) rs2 rs1) (f .PC + 4) f
/-- `KStore` at platform `P`. -/
abbrev KStoreP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (n : Nat) (imm : BitVec 12)
    (rs2 rs1 : BitVec 5) : Prop :=
  KStepP P F mt tick la f w (stTm (f .PC) (memA f imm rs1) w n (uxaXget f rs2) rs2 rs1) (f .PC + 4) f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C2 `sw rs2, imm(rs1)`** (plan §3 shape). -/
theorem sw_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 4)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 4) : KStoreP P F mt tick la f w 4 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 4 2#3 rfl, Option.some.injEq] at he
  st_proof 4
kfix% sw_classP sw_class

end Weak.Prom.SailK
