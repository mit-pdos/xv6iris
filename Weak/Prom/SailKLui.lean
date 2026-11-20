/-
Weak/Prom: **S-1 classes C8 `lui` and C9 `addiw` over the Sail model** (plan `S1_plan.md` rev 3, §2 C8/C9: `li r,v` for
a symbolic `v` beyond 12 bits is `lui + addiw`, MachSail.lean:105–138).  `lui rd, imm20`: `LRegW rd []` unless
`x0`, `fC = wrX f rd (luiVal imm20)`; `addiw rd, rs1, imm`: `LRegW rd (dsrcsOfNums [rs1])` unless `x0`,
`fC = wrX f rd (addiwVal x[rs1] imm)`; next PC `PC + 4` for both.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum dsrcsOfNums)
open PLabel

/-- **`lui`'s value** (plan §3 (a)): `sext (imm20 ++ 0x000)`. -/
def luiVal (imm : BitVec 20) : BitVec 64 := BitVec.signExtend 64 (imm ++ 0#12)

/-- **`addiw`'s value** (plan §3 (a)): the low word of `a + sext imm`, sign-extended. -/
def addiwVal (a : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  BitVec.signExtend 64 ((a + BitVec.signExtend 64 imm).extractLsb' 0 32)

/-- The U-type encoding of `lui`: `imm20 rd 0110111`. -/
def uEnc (imm : BitVec 20) (rd : BitVec 5) : BitVec 32 := imm ++ rd ++ 55#7

/-- The OP-IMM-32 encoding of `addiw`: `imm rs1 000 rd 0011011`. -/
def wEnc (imm : BitVec 12) (rs1 rd : BitVec 5) : BitVec 32 := imm ++ rs1 ++ 0#3 ++ rd ++ 27#7

section ufields
variable (u : BitVec 20) (e : BitVec 5) (op : BitVec 7)
/-! U-shape `u[31:12] e[11:7] op[6:0]`. -/
theorem uF_6_0 : ((u ++ e ++ op).extractLsb 6 0 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem uF_11_7 : ((u ++ e ++ op).extractLsb 11 7 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem uF_31_12 : ((u ++ e ++ op).extractLsb 31 12 : BitVec 20) = (u : BitVec 20) := by bv_decide
theorem uF_14_12 : ((u ++ e ++ op).extractLsb 14 12 : BitVec 3) = (u.extractLsb' 0 3 : BitVec 3) := by bv_decide
theorem uF_19_15 : ((u ++ e ++ op).extractLsb 19 15 : BitVec 5) = (u.extractLsb' 3 5 : BitVec 5) := by bv_decide
theorem uF_24_20 : ((u ++ e ++ op).extractLsb 24 20 : BitVec 5) = (u.extractLsb' 8 5 : BitVec 5) := by bv_decide
theorem uF_31_25 : ((u ++ e ++ op).extractLsb 31 25 : BitVec 7) = (u.extractLsb' 13 7 : BitVec 7) := by bv_decide
theorem uF_31_20 : ((u ++ e ++ op).extractLsb 31 20 : BitVec 12) = (u.extractLsb' 8 12 : BitVec 12) := by bv_decide
theorem uF_14_0 : ((u ++ e ++ op).extractLsb 14 0 : BitVec 15) = (u.extractLsb' 0 3 ++ e ++ op : BitVec 15) := by
  bv_decide
theorem uF_19_0 : ((u ++ e ++ op).extractLsb 19 0 : BitVec 20) = (u.extractLsb' 0 8 ++ e ++ op : BitVec 20) := by
  bv_decide
theorem uF_11_0 : ((u ++ e ++ op).extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by bv_decide
theorem uG_0_2 : ((u ++ e ++ op).extractLsb' 0 2 : BitVec 2) = (op.extractLsb' 0 2 : BitVec 2) := by bv_decide
theorem uG_0_7 : ((u ++ e ++ op).extractLsb' 0 7 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem uG_7_5 : ((u ++ e ++ op).extractLsb' 7 5 : BitVec 5) = (e : BitVec 5) := by bv_decide
end ufields

theorem u_roles (imm : BitVec 20) (rd : BitVec 5) : v2Roles (some (uEnc imm rd)) = .ORalu rd.toNat [] := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, uEnc,
    uG_0_2, uG_0_7, uG_7_5]
  rfl

theorem u_isSC (imm : BitVec 20) (rd : BitVec 5) : isSC (some (uEnc imm rd)) = false := by
  simp [isSC, opc, ibits_ext, uEnc, uG_0_7]

theorem u_cap (imm : BitVec 20) (rd : BitVec 5) : capFree (uEnc imm rd) = true := by simp [capFree, u_roles]

theorem u_clean (imm : BitVec 20) (rd : BitVec 5) : bndClean (ixL (uEnc imm rd)) :=
  kClean (by simp [opc, ibits_ext, uEnc, uG_0_7])

theorem w_roles (imm : BitVec 12) (rs1 rd : BitVec 5) : v2Roles (some (wEnc imm rs1 rd)) = .ORalu rd.toNat [rs1.toNat] := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, wEnc,
    iG_0_2, iG_0_7, iG_7_5, iG_15_5]
  rfl

theorem w_isSC (imm : BitVec 12) (rs1 rd : BitVec 5) : isSC (some (wEnc imm rs1 rd)) = false := by
  simp [isSC, opc, ibits_ext, wEnc, iG_0_7]

theorem w_cap (imm : BitVec 12) (rs1 rd : BitVec 5) : capFree (wEnc imm rs1 rd) = true := by simp [capFree, w_roles]

theorem w_clean (imm : BitVec 12) (rs1 rd : BitVec 5) : bndClean (ixL (wEnc imm rs1 rd)) :=
  kClean (by simp [opc, ibits_ext, wEnc, iG_0_7])

/-- The head walk of `lui`/`addiw` (both field sets). -/
local macro "lu_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, SailS0b.pageIn]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, uEnc, wEnc, uF_6_0, uF_11_7, uF_31_12, uF_14_12, uF_19_15,
      uF_24_20, uF_31_25, uF_31_20, uF_14_0, uF_19_0, uF_11_0, iF_6_0, iF_11_7, iF_14_12, iF_19_15, iF_24_20,
      iF_31_25, iF_31_20, iF_31_12, iF_31_31, iF_25_20, iF_31_26, iF_7_7, iF_30_25, iF_30_21, iF_20_20, iF_19_12,
      iF_14_0, iF_11_8, iF_11_0, iF_13_12, iF_14_14, iF_19_0, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set,
      uxaXget_mPin, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length,
      Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat]
      $h:ident : $t)

set_option hygiene false in
/-- The end of a `lui`/`addiw` lemma (the encoding's roles `ro`, isSC `sc`, clean `cl`, fold `fe`). -/
local macro "lu_fin " ro:term:max sc:term:max cl:term:max fe:ident rg:ident : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (alu_tick $ro $sc).1 (alu_tick $ro $sc).2 ?_ ?_ $cl ?_
  · simp only [aluTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      ← $fe:ident, kWrTm]
    by_cases h0 : rd = 0
    · simp [wrLab, $rg:ident, Weak.depsCtrl, h0]
    · simp [wrLab, $rg:ident, Weak.depsCtrl, h0, alu_srcs $ro $sc h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    try simp [luiVal, addiwVal, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.extractLsb]
    try rfl))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C8 `lui rd, imm20`**. -/
theorem lui_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 20) (rd : BitVec 5)
    (hp : KPre F mt f (uEnc imm rd)) :
    KStep F mt tick la f (uEnc imm rd) (aluTm (f .PC) (uEnc imm rd) rd (dsrcsOfNums [])) (f .PC + 4)
      (wrX f rd (luiVal imm)) := by
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := u_cap imm rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  lu_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  lu_fin (u_roles imm rd) (u_isSC imm rd) (u_clean imm rd) uEnc.eq_1 u_roles

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C9 `addiw rd, rs1, imm`**. -/
theorem addiw_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5)
    (hp : KPre F mt f (wEnc imm rs1 rd)) :
    KStep F mt tick la f (wEnc imm rs1 rd) (aluTm (f .PC) (wEnc imm rs1 rd) rd (dsrcsOfNums [rs1.toNat])) (f .PC + 4)
      (wrX f rd (addiwVal (uxaXget f rs1) imm)) := by
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := w_cap imm rs1 rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  lu_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  lu_fin (w_roles imm rs1 rd) (w_isSC imm rs1 rd) (w_clean imm rs1 rd) wEnc.eq_1 w_roles

#print axioms lui_class
#print axioms addiw_class

end Weak.Prom.SailK
