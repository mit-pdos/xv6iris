/-
Weak/Instr: **LOADS over the Sail model, in the kit's statement shape**, stated over the model's own `LOAD` through the
encoder: the shared part of every load class — the loaded value `ldVal sgn n bytes` (Sail-free), the templates `ldTm`,
the decode facts of a load word of any width (`l_roles` …), the head walk and its proof (`ld_walk`, `ld_proof`) — and
`ld` (one head walk, symbolic `mt`, + the shared tail).  The narrow widths and `lw` are Instr/Width.lean (`lw` is one more
width of this proof).
The load's register write carries `[DLdRes]` only: the address sources are on the `LLoad` label.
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

/-- **The loaded value**: the `n` answered bytes, sign- (`sgn`) or zero-extended to 64 bits. -/
def ldVal (sgn : Bool) (n : Nat) (b : Nat → BitVec 8) : BitVec 64 :=
  if sgn then (wordOf b n).signExtend 64 else (wordOf b n).setWidth 64

/-- **The loads' templates**: the fetch, `LCtrl []`, the load at `a` (address source `rs1`), `LRegW rd [DLdRes]` unless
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

theorem l_roles : roles (some w) = .ORload rd.toNat rs1.toNat := by
  simp only [roles, PromiseMach.depsOfIb, PromiseMach.depsOfBits, PromiseMach.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    iWG_0_2 he, iWG_0_7 he, iWG_7_5 he, iWG_15_5 he]
  rfl

theorem l_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, iWG_0_7 he]

theorem l_cap : capFree w = true := by simp [capFree, l_roles he]

theorem l_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, iWG_0_7 he])

theorem l_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLab (l_roles he) (l_isSC he) ?_ (by simp [rolesRd2, l_roles he, PromiseMach.depsRd2])
  intro p h
  simp only [PromiseMach.depsRd, PromiseMach.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

/-- The write-back's sources (the load result only). -/
theorem l_srcs (h : rd ≠ 0) : regSrcs (some w) false rd.toNat = [.DLdRes] := by
  have h0n : rd.toNat ≠ 0 := by
    intro e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  have h0 : (rd.toNat : Int) ≠ 0 := by omega
  simp [regSrcs, l_isSC he, l_roles he, PromiseMach.depsRd, PromiseMach.wregOfNum, h0, h0n]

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
      uc_runHartActive_eqP, $sp, Instr.pageIn, pageIn1, pageIn2, pageIn8]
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
  have hcf := Weak.Instr.l_cap he
  have e := Weak.Walk.pf_eq (Weak.Instr.agree_cfg hf)
  have hb0 := Weak.Instr.accAl _ 0 (by omega) hal
  have hb1 := Weak.Instr.accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, Weak.Instr.l_clean he⟩
  ld_walk (Weak.Instr.l_split he $n (by decide)) [Weak.Program.iW_6_0 he, Weak.Program.iW_11_7 he, Weak.Program.iW_14_12 he, Weak.Program.iW_19_15 he, Weak.Program.iW_24_20 he, Weak.Program.iW_31_25 he,
      Weak.Program.iW_31_20 he, Weak.Program.iW_31_12 he, Weak.Program.iW_31_31 he, Weak.Program.iW_25_20 he, Weak.Program.iW_31_26 he, Weak.Program.iW_7_7 he, Weak.Program.iW_30_25 he, Weak.Program.iW_30_21 he,
      Weak.Program.iW_20_20 he, Weak.Program.iW_19_12 he, Weak.Program.iW_14_0 he, Weak.Program.iW_11_8 he, Weak.Program.iW_11_0 he, Weak.Program.iW_13_12 he, Weak.Program.iW_14_14 he, Weak.Program.iW_19_0 he]
    h : Weak.Walk.walk F la sc (Weak.Walk.pf Weak.Walk.cfgPin f) Weak.Emit.ixNone [] (Weak.Walk.cyHeadP P)
  rw [e] at h
  refine Weak.Instr.kStep_of tick hf hcf h (by simp [Weak.Instr.gprR_okW, Weak.Instr.okW])
    (by simp [Weak.Instr.wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (Weak.Instr.l_tick he).1 (Weak.Instr.l_tick he).2 ?_ ?_ ?_
  · simp only [Weak.Instr.ldTm, Weak.Walk.fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, Weak.Instr.kWrTm]
    by_cases h0 : rd = 0
    · simp [Weak.Instr.ex63, Weak.Emit.wrLab, Weak.Instr.l_roles he, Weak.PromiseMach.depsCtrl, Weak.PromiseMach.depsAddr, akAcq, Weak.Emit.akStrong, h0]
    · simp [Weak.Instr.ex63, Weak.Emit.wrLab, Weak.Instr.l_roles he, Weak.PromiseMach.depsCtrl, Weak.PromiseMach.depsAddr, akAcq, Weak.Emit.akStrong, h0, Weak.Instr.l_srcs he h0]
  · simp [RegFile.set_other, Weak.Walk.wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [Weak.Instr.cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [Weak.Instr.wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp [Weak.Instr.ldVal, extend_value, sign_extend, Sail.BitVec.signExtend, zero_extend, Sail.BitVec.zeroExtend, Weak.Instr.updFull8,
      Weak.Instr.updFull16, Weak.Instr.updFull, Weak.Instr.updFull64]))

/-- The statement of a load lemma (`n` bytes, `sgn`: sign-extending) at platform `P`. -/
abbrev LoadStep (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (w : BitVec 32) (n : Nat) (sgn : Bool)
    (imm : BitVec 12) (rs1 rd : BitVec 5) : Prop :=
  InstrStep P F mt tick la f w (ldTm (f .PC) (uxaXget f rs1 + BitVec.signExtend 64 imm) w n rs1 rd la) (f .PC + 4)
    (wrX f rd (ldVal sgn n (la 0)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`ld rd, imm(rs1)`** (the kit's statement shape). -/
theorem ld_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 8) :
    LoadStep P F mt tick la f w 8 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 8 (by decide) 3#3 rfl, Option.some.injEq] at he
  ld_proof 8

end Weak.Instr
