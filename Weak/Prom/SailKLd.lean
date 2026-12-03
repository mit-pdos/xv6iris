/-
Weak/Prom: **S-1 class C1, LOADS over the Sail model, in the §3 shape** (plan `S1_plan.md` rev 3, §2 C1, §3 (a);
plan of record rev 2 §1.2: stated over the model's own `LOAD` through the encoder): the shared part of every load
class — the loaded value `ldVal sgn n bytes` (plan §3 (a), Sail-free), the templates `ldTm`, the decode facts of a
load word of any width (`l_roles` …), the head walk and its proof (`ld_walk`, `ld_proof`) — and `ld` (one head walk,
symbolic `mt`, + the shared tail).  The narrow widths and `lw` are SailKWid.lean (S-0b's four-walk `lw_class` is
deleted: `lw` is one more width of this proof, plan rev 2 §1.2 "the `lw` dedup").
The load's register write carries `[DLdRes]` only (F5′ dropped, plan rev 2 §1.2 item 3: the address sources are on
the `LLoad` label).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- **The loaded value** (plan §3 (a)): the `n` answered bytes, sign- (`sgn`) or zero-extended to 64 bits. -/
def ldVal (sgn : Bool) (n : Nat) (b : Nat → BitVec 8) : BitVec 64 :=
  if sgn then (wordOf b n).signExtend 64 else (wordOf b n).setWidth 64

/-- **C1's templates**: the fetch, `LCtrl []`, the load at `a` (address source `rs1`), `LRegW rd [DLdRes]` unless
`rd = x0`. -/
def ldTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (rs1 rd : BitVec 5) (la : LAns) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .rd n (wordOf (la 0) n) (fun tvs => LLoad false false (paZ a) tvs (dsrcOfNum rs1.toNat))] ++
  (if rd = 0 then [] else [.lab (LRegW rd.toNat [.DLdRes])])

/-! ## The decode facts of a load word (any width) -/

section ld
variable {imm : BitVec 12} {rs1 rd : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) (imm +++ rs1 +++ f3 +++ rd +++ 3#7) w)
include he

theorem l_roles : v2Roles (some w) = .ORload rd.toNat rs1.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    iWG_0_2 he, iWG_0_7 he, iWG_7_5 he, iWG_15_5 he]
  rfl

theorem l_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, iWG_0_7 he]

theorem l_cap : capFree w = true := by simp [capFree, l_roles he]

theorem l_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, iWG_0_7 he])

theorem l_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLab (l_roles he) (l_isSC he) ?_ (by simp [v2Rd2, l_roles he, Weak.depsRd2])
  intro p h
  simp only [Weak.depsRd, Weak.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

/-- The write-back's sources (F5′ dropped: the load result only). -/
theorem l_srcs (h : rd ≠ 0) : regSrcs (some w) false rd.toNat = [.DLdRes] := by
  have h0n : rd.toNat ≠ 0 := by
    intro e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  have h0 : (rd.toNat : Int) ≠ 0 := by omega
  simp [regSrcs, l_isSC he, l_roles he, Weak.depsRd, Weak.wregOfNum, h0, h0n]

/-- A load request of the instruction's own width `n` is never a decomposable piece. -/
theorem l_split (n : Nat) (hn : ((f3 = 0#3 ∨ f3 = 4#3) ∧ n = 1) ∨ ((f3 = 1#3 ∨ f3 = 5#3) ∧ n = 2) ∨
    ((f3 = 2#3 ∨ f3 = 6#3) ∧ n = 4) ∨ (f3 = 3#3 ∧ n = 8)) : splittable (some w) n = false := by
  rcases hn with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, iWG_0_2 he, iWG_0_7 he, iWG_12_3 he]

end ld

/-- A full-width update is the value (the model's load data assembly at 8, 16, 64 bits). -/
theorem updFull8 (y : BitVec 8) : Sail.BitVec.updateSubrange (0#8) 7 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
theorem updFull16 (y : BitVec 16) : Sail.BitVec.updateSubrange (0#16) 15 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
theorem updFull64 (y : BitVec 64) : Sail.BitVec.updateSubrange (0#64) 63 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide

/-- The head walk of a load (lemma lists of the walk; `sp`: the split fact, `fs`: the word's field lemmas). -/
macro "ld_walk " sp:term:max " [" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam1, pmaRam2, pmaRam8, clintRam, kRdLab, kRdIx, kxRX, kxWX,
      uc_runHartActive_eqP, $sp, SailS0b.pageIn, pageIn1, pageIn2, pageIn8]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The proof of a load lemma of width `n` (`he` is the word's field equation, `enc_loadU`). -/
macro "ld_proof " n:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := l_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, l_clean he⟩
  ld_walk (l_split he $n (by decide)) [iW_6_0 he, iW_11_7 he, iW_14_12 he, iW_19_15 he, iW_24_20 he, iW_31_25 he,
      iW_31_20 he, iW_31_12 he, iW_31_31 he, iW_25_20 he, iW_31_26 he, iW_7_7 he, iW_30_25 he, iW_30_21 he,
      iW_20_20 he, iW_19_12 he, iW_14_0 he, iW_11_8 he, iW_11_0 he, iW_13_12 he, iW_14_14 he, iW_19_0 he]
    h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (l_tick he).1 (l_tick he).2 ?_ ?_ ?_
  · simp only [ldTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, kWrTm]
    by_cases h0 : rd = 0
    · simp [ex63, wrLab, l_roles he, Weak.depsCtrl, Weak.depsAddr, akAcq, akStrong, h0]
    · simp [ex63, wrLab, l_roles he, Weak.depsCtrl, Weak.depsAddr, akAcq, akStrong, h0, l_srcs he h0]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp [ldVal, extend_value, sign_extend, Sail.BitVec.signExtend, zero_extend, Sail.BitVec.zeroExtend, updFull8,
      updFull16, updFull, updFull64]))

/-- The statement of a load lemma (`n` bytes, `sgn`: sign-extending). -/
abbrev KLoad (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (n : Nat) (sgn : Bool)
    (imm : BitVec 12) (rs1 rd : BitVec 5) : Prop :=
  KStep F mt tick la f w (ldTm (f .PC) (uxaXget f rs1 + BitVec.signExtend 64 imm) w n rs1 rd la) (f .PC + 4)
    (wrX f rd (ldVal sgn n (la 0)))
/-- `KLoad` at platform `P`. -/
abbrev KLoadP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (n : Nat) (sgn : Bool)
    (imm : BitVec 12) (rs1 rd : BitVec 5) : Prop :=
  KStepP P F mt tick la f w (ldTm (f .PC) (uxaXget f rs1 + BitVec.signExtend 64 imm) w n rs1 rd la) (f .PC + 4)
    (wrX f rd (ldVal sgn n (la 0)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C1 `ld rd, imm(rs1)`** (plan §3 shape). -/
theorem ld_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 8) :
    KLoadP P F mt tick la f w 8 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 8 (by decide) 3#3 rfl, Option.some.injEq] at he
  ld_proof 8
kfix% ld_classP ld_class

#print axioms ld_class

end Weak.Prom.SailK
