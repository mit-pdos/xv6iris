/-
Weak/Instr: **STORES `sw` over the Sail model**, stated over the model's own instruction through the encoder.
From an M-mode boundary (`KPre`: pins, PC 4-aligned in RAM, the word `w` at PC) where `enc (STORE …) = some w`, with
the address `x[rs1] + sext imm` aligned and in RAM (`KAddr`), one Sail cycle emits the fetch, `LCtrl []` and
`LStore false false (Emit.paZ a) (stBytes n (x rs2)) (PromiseMach.dsrcOfNum rs1) (PromiseMach.dsrcOfNum rs2)`, then the tick's labels; next PC
`PC + 4`; nothing else changes off `cycW` (`fC = f`).  PC, `rs1`, `rs2`, `imm` and both register values SYMBOLIC.
Proof: `enc_storeU` (Program/Encode.lean) names the word's fields; ONE head walk (`cyHeadP P`, the head at reservation predicate
`P`, Walk/Cycle.lean; symbolic `mt`, the word-form field lemmas `rW_* he` handed to the walk as lemma terms) + the
shared tail (Instr.Kit `kStep_of`).  The decode facts of the
store words (`s_roles` …, any width `f3`) are shared with `sd`/`sb`/`sh` (Instr.StoreDouble, Instr.Width).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Instr.Kit

namespace Weak.Instr

open MachCSL Weak.Walk Weak.Emit Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image dsrcOfNum)
open Weak.Emit (paZ ibOfBvn)
open PromiseMach.PLabel

/-- The access address `x[rs1] + sext(imm)`. -/
abbrev memA (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) : BitVec 64 := uxaXget f rs1 + BitVec.signExtend 64 imm

/-- **The stores' templates**. -/
def stTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (v : BitVec 64) (rs2 rs1 : BitVec 5) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .lab (LStore false false (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat))]

/-! ## The decode facts of a store word (any width) -/

section st
variable {imm : BitVec 12} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) (imm.extractLsb' 5 7 +++ rs2 +++ rs1 +++ f3 +++ imm.extractLsb' 0 5 +++ 35#7) w)
include he

theorem s_roles : roles (some w) = .ORstore rs1.toNat rs2.toNat := by
  simp only [roles, PromiseMach.depsOfIb, PromiseMach.depsOfBits, PromiseMach.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    rWG_0_2 he, rWG_0_7 he, rWG_15_5 he, rWG_20_5 he]
  rfl

theorem s_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, rWG_0_7 he]

theorem s_cap : capFree w = true := by simp [capFree, s_roles he]

theorem s_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, rWG_0_7 he])

theorem s_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] :=
  kTickLab (s_roles he) (s_isSC he) (by intro p h; simp [PromiseMach.depsRd] at h)
    (by simp [rolesRd2, s_roles he, PromiseMach.depsRd2])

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
      uc_runHartActive_eqP, $sp, Instr.pageIn, pageIn1, pageIn2, pageIn8]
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
  have hcf := Weak.Instr.s_cap he
  have e := Weak.Walk.pf_eq (Weak.Instr.agree_cfg hf)
  simp only [Weak.Instr.memA] at haal halo hahi ⊢
  have hb0 := Weak.Instr.accAl _ 0 (by omega) hal
  have hb1 := Weak.Instr.accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, Weak.Instr.s_clean he⟩
  st_walk (Weak.Instr.s_split he $n (by decide)) [Weak.Program.rW_6_0 he, Weak.Program.rW_11_7 he, Weak.Program.rW_14_12 he, Weak.Program.rW_19_15 he, Weak.Program.rW_24_20 he,
      Weak.Program.rW_31_25 he, Weak.Program.rW_31_20 he, Weak.Program.rW_31_12 he, Weak.Program.rW_31_31 he, Weak.Program.rW_25_20 he, Weak.Program.rW_31_26 he, Weak.Program.rW_7_7 he, Weak.Program.rW_30_25 he,
      Weak.Program.rW_30_21 he, Weak.Program.rW_20_20 he, Weak.Program.rW_19_12 he, Weak.Program.rW_14_0 he, Weak.Program.rW_11_8 he, Weak.Program.rW_11_0 he, Weak.Program.rW_13_12 he, Weak.Program.rW_14_14 he]
    h : Weak.Walk.walk F la sc (Weak.Walk.pf Weak.Walk.cfgPin f) Weak.Emit.ixNone [] (Weak.Walk.cyHeadP P)
  rw [e] at h
  refine Weak.Instr.kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (Weak.Instr.s_tick he).1 (Weak.Instr.s_tick he).2 ?_ ?_ ?_
  · simp only [Weak.Instr.stTm, Weak.Walk.fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend]
    simp [Weak.Instr.ex63, Weak.Instr.wbytes_ext, Weak.Instr.stBytes, Weak.Emit.wrLab, Weak.Instr.s_roles he, Weak.PromiseMach.depsCtrl, Weak.PromiseMach.depsAddr, Weak.PromiseMach.depsVsrc, Weak.Emit.akStrong, akRel]
  · simp [RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [Weak.Instr.cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

/-- The statement of a store lemma (`n` bytes) at platform `P`. -/
abbrev StoreStep (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (n : Nat) (imm : BitVec 12)
    (rs2 rs1 : BitVec 5) : Prop :=
  InstrStep P F mt tick la f w (stTm (f .PC) (memA f imm rs1) w n (uxaXget f rs2) rs2 rs1) (f .PC + 4) f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`sw rs2, imm(rs1)`** (the kit's statement shape). -/
theorem sw_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 4)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 4) : StoreStep P F mt tick la f w 4 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 4 2#3 rfl, Option.some.injEq] at he
  st_proof 4

end Weak.Instr
