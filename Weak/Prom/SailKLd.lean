/-
Weak/Prom: **S-1 class C1, LOADS `lw`/`ld` over the Sail model, in the §3 shape** (plan `S1_plan.md` rev 3, §2 C1,
§3 (a)).  `lw` is S-0b's `lw_class` (SailS0bLwC.lean:81) restated (no new walk: the pins DERIVED by `agree_of_frame`,
the clean channel by the opcode); `ld` is walked here (one head walk, symbolic `mt`, + the shared tail).  The loaded
value is the NAMED function `ldVal sgn n bytes` (plan §3 (a)); `ldVal_ref` ties it to RefProg's `Ex.eval` of a load
(`sext sz (bytesVal …)`), Sail-free.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- The I-type load encoding `imm[11:0] rs1 f3 rd 0000011` (`f3` = width/sign, rv32i "Load and Store"). -/
def lEnc (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : BitVec 32 := imm ++ rs1 ++ f3 ++ rd ++ 3#7

/-- **The loaded value** (plan §3 (a)): the `n` answered bytes, sign- (`sgn`) or zero-extended to 64 bits. -/
def ldVal (sgn : Bool) (n : Nat) (b : Nat → BitVec 8) : BitVec 64 :=
  if sgn then (wordOf b n).signExtend 64 else (wordOf b n).setWidth 64

/-- **C1's templates**: the fetch, `LCtrl []`, the load at `a` (address source `rs1`), `LRegW rd [DLdRes, rs1]`
unless `rd = x0`. -/
def ldTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (rs1 rd : BitVec 5) (la : LAns) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .rd n (wordOf (la 0) n) (fun tvs => LLoad false false (paZ a) tvs (dsrcOfNum rs1.toNat))] ++
  (if rd = 0 then [] else [.lab (LRegW rd.toNat (.DLdRes :: dsrcOfNum rs1.toNat))])

/-! ## `ld` (walked) -/

theorem l_roles (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    v2Roles (some (lEnc f3 imm rs1 rd)) = .ORload rd.toNat rs1.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, lEnc,
    iG_0_2, iG_0_7, iG_7_5, iG_15_5]
  rfl

theorem l_isSC (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : isSC (some (lEnc f3 imm rs1 rd)) = false := by
  simp [isSC, opc, ibits_ext, lEnc, iG_0_7]

theorem l_cap (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : capFree (lEnc f3 imm rs1 rd) = true := by
  simp [capFree, l_roles]

theorem l_clean (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) : bndClean (ixL (lEnc f3 imm rs1 rd)) :=
  kClean (by simp [opc, ibits_ext, lEnc, iG_0_7])

theorem l_tick (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) :
    wrLab (ixL (lEnc f3 imm rs1 rd)) .mtime = .LRegW 49 [] ∧ wrLab (ixL (lEnc f3 imm rs1 rd)) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLab (l_roles f3 imm rs1 rd) (l_isSC f3 imm rs1 rd) ?_ (by simp [v2Rd2, l_roles, Weak.depsRd2])
  intro p h
  simp only [Weak.depsRd, Weak.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

theorem l_srcs (f3 : BitVec 3) (imm : BitVec 12) (rs1 rd : BitVec 5) (h : rd ≠ 0) :
    regSrcs (some (lEnc f3 imm rs1 rd)) false rd.toNat = .DLdRes :: dsrcOfNum rs1.toNat := by
  have h0n : rd.toNat ≠ 0 := by
    intro e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  have h0 : (rd.toNat : Int) ≠ 0 := by omega
  simp [regSrcs, l_isSC, l_roles, Weak.depsRd, Weak.wregOfNum, h0, h0n, Weak.depsAddr]

/-- A full-width update of a doubleword is the value (the model's load data assembly). -/
theorem updFull64 (y : BitVec 64) : Sail.BitVec.updateSubrange (0#64) 63 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide

theorem ld_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lEnc 3#3 imm rs1 rd)) 8 = false := by
  simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, lEnc, iG_0_2, iG_0_7, iG_12_3]

/-! ## `lw` (S-0b's lemma, restated) -/

/-- **C1 `lw rd, imm(rs1)`** in the §3 shape (from `lw_class`; no walk). -/
theorem lw_k (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5)
    (hp : KPre F mt f (lwEnc imm rs1 rd)) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4) :
    KStep F mt tick la f (lwEnc imm rs1 rd)
      (ldTm (f .PC) (uxaXget f rs1 + BitVec.signExtend 64 imm) (lwEnc imm rs1 rd) 4 rs1 rd la) (f .PC + 4)
      (wrX f rd (ldVal true 4 (la 0))) := by
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  obtain ⟨g, W, e, hpc, hmip, hfr⟩ := lw_class F mt tick la f imm rs1 rd hf hal hlo hhi himg haal halo hahi
  refine ⟨g, W, e, hpc, agree_of_frame hf hmip hfr (fun r _ h2 => wrX_other _ _ _ _ h2), ?_, hfr⟩
  exact l_clean 2#3 imm rs1 rd

/-- The head walk of `ld` (lemma lists of the walk). -/
local macro "ld_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam8, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, ld_split,
      SailS0b.pageIn, pageIn8]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, lEnc, iF_6_0, iF_11_7, iF_14_12, iF_19_15, iF_24_20, iF_31_25,
      iF_31_20, iF_31_12, iF_31_31, iF_25_20, iF_31_26, iF_7_7, iF_30_25, iF_30_21, iF_20_20, iF_19_12, iF_14_0,
      iF_11_8, iF_11_0, iF_13_12, iF_14_14, iF_19_0, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C1 `ld rd, imm(rs1)`** (plan §3 shape). -/
theorem ld_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5)
    (hp : KPre F mt f (lEnc 3#3 imm rs1 rd)) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 8) :
    KStep F mt tick la f (lEnc 3#3 imm rs1 rd)
      (ldTm (f .PC) (uxaXget f rs1 + BitVec.signExtend 64 imm) (lEnc 3#3 imm rs1 rd) 8 rs1 rd la) (f .PC + 4)
      (wrX f rd (ldVal true 8 (la 0))) := by
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := l_cap 3#3 imm rs1 rd
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  ld_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (l_tick _ _ _ _).1 (l_tick _ _ _ _).2 ?_ ?_ (l_clean _ _ _ _) ?_
  · simp only [ldTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, ← lEnc.eq_1, kWrTm]
    by_cases h0 : rd = 0
    · simp [ex63, wrLab, l_roles, Weak.depsCtrl, Weak.depsAddr, akAcq, akStrong, h0]
    · simp [ex63, wrLab, l_roles, Weak.depsCtrl, Weak.depsAddr, akAcq, akStrong, h0, l_srcs _ _ _ _ h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp [ldVal, extend_value, sign_extend, Sail.BitVec.signExtend, updFull64]

#print axioms lw_k
#print axioms ld_class

end Weak.Prom.SailK
