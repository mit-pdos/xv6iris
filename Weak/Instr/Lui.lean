/-
Weak/Instr: **`lui` and `addiw` over the Sail model** (`li r,v` for a `v` beyond 12 bits is `lui + addiw`), stated over
the model's own `UTYPE`/`ADDIW` through the encoder, the written value THE MODEL'S OWN, `execute_UTYPE`'s /
`execute_ADDIW`'s expression (InstsEnd.lean:17757-17764, :18765-18768).  `lui rd, imm20`: `LRegW rd []` unless `x0`,
`fC = wrX f rd (sext (imm20 ++ 0x000))`; `addiw rd, rs1, imm`: `LRegW rd (PromiseMach.dsrcsOfNums [rs1])` unless `x0`,
`fC = wrX f rd (sext ((x[rs1] + sext imm)[31:0]))`; next PC `PC + 4` for both.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Instr.Alu

namespace Weak.Instr

open MachCSL Weak.Walk Weak.Emit Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image dsrcOfNum dsrcsOfNums)
open Weak.Emit (paZ ibOfBvn)
open PromiseMach.PLabel

section u
variable {imm : BitVec 20} {rd : BitVec 5} {w : BitVec 32} (he : @Eq (BitVec 32) (imm +++ rd +++ 55#7) w)
include he

theorem u_roles : roles (some w) = .ORalu rd.toNat [] := by
  simp only [roles, PromiseMach.depsOfIb, PromiseMach.depsOfBits, PromiseMach.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    uWG_0_2 he, uWG_0_7 he, uWG_7_5 he]
  rfl

theorem u_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, uWG_0_7 he]

theorem u_cap : capFree w = true := by simp [capFree, u_roles he]

theorem u_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, uWG_0_7 he])

end u

section aw
variable {imm : BitVec 12} {rs1 rd : BitVec 5} {w : BitVec 32}
  (he : @Eq (BitVec 32) (imm +++ rs1 +++ 0#3 +++ rd +++ 27#7) w)
include he

theorem w_roles : roles (some w) = .ORalu rd.toNat [rs1.toNat] := by
  simp only [roles, PromiseMach.depsOfIb, PromiseMach.depsOfBits, PromiseMach.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    iWG_0_2 he, iWG_0_7 he, iWG_7_5 he, iWG_15_5 he]
  rfl

theorem w_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, iWG_0_7 he]

theorem w_cap : capFree w = true := by simp [capFree, w_roles he]

theorem w_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, iWG_0_7 he])

end aw

/-- The head walk of `lui`/`addiw` (`fs`: the word's field lemmas). -/
local macro "lu_walk " " [" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eqP, Instr.pageIn]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set,
      uxaXget_mPin, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of a `lui`/`addiw` lemma (the word's roles `ro`, isSC `sc`, clean `cl`). -/
local macro "lu_fin " ro:term:max sc:term:max : tactic => `(tactic| (
  rw [e] at h
  have hro := $ro
  refine Weak.Instr.kStep_of tick hf hcf h (by simp [Weak.Instr.gprR_okW, Weak.Instr.okW])
    (by simp [Weak.Instr.wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (Weak.Instr.alu_tick $ro $sc).1 (Weak.Instr.alu_tick $ro $sc).2 ?_ ?_ ?_
  · simp only [Weak.Instr.aluTm, Weak.Walk.fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Weak.Instr.kWrTm]
    by_cases h0 : rd = 0
    · simp [Weak.Emit.wrLab, hro, Weak.PromiseMach.depsCtrl, h0]
    · simp [Weak.Emit.wrLab, hro, Weak.PromiseMach.depsCtrl, h0, Weak.Instr.alu_srcs $ro $sc h0]
  · simp [RegFile.set_other, Weak.Walk.wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [Weak.Instr.cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [Weak.Instr.wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    try simp [sign_extend, Sail.BitVec.signExtend, Sail.BitVec.extractLsb]
    try rfl))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lui rd, imm20`**. -/
theorem lui_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 20} {rd : BitVec 5}
    {w : BitVec 32} (he : enc (.UTYPE (imm, .Regidx rd, .LUI)) = some w) (hp : KPre F mt f w) :
    InstrStep P F mt tick la f w (aluTm (f .PC) w rd (dsrcsOfNums [])) (f .PC + 4)
      (wrX f rd (sign_extend (m := 64) (imm ++ 0x000#12))) := by
  rw [enc_luiU rd imm, Option.some.injEq] at he
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := u_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, u_clean he⟩
  lu_walk [uW_6_0 he, uW_11_7 he, uW_31_12 he, uW_14_12 he, uW_19_15 he, uW_24_20 he, uW_31_25 he, uW_31_20 he,
      uW_14_0 he, uW_19_0 he, uW_11_0 he] h : walk F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  lu_fin (u_roles he) (u_isSC he)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`addiw rd, rs1, imm`**. -/
theorem addiw_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.ADDIW (imm, .Regidx rs1, .Regidx rd)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd
      (sign_extend (m := 64) (Sail.BitVec.extractLsb (uxaXget f rs1 + sign_extend (m := 64) imm) 31 0)) := by
  rw [enc_addiwU rs1 rd imm, Option.some.injEq] at he
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := w_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, w_clean he⟩
  lu_walk [iW_6_0 he, iW_11_7 he, iW_14_12 he, iW_19_15 he, iW_24_20 he, iW_31_25 he, iW_31_20 he, iW_31_12 he,
      iW_31_31 he, iW_25_20 he, iW_31_26 he, iW_7_7 he, iW_30_25 he, iW_30_21 he, iW_20_20 he, iW_19_12 he,
      iW_14_0 he, iW_11_8 he, iW_11_0 he, iW_13_12 he, iW_14_14 he, iW_19_0 he]
    h : walk F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  lu_fin (w_roles he) (w_isSC he)

end Weak.Instr
