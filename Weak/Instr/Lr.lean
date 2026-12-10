/-
Weak/Instr: **the LR CLASS over the Sail model**: `lr.w`/`lr.d` (`LOADRES`), stated over the MODEL'S OWN instruction
through the encoder, in the kit's `InstrStep` shape at a free reservation predicate `P` (`lr_class`).

* The walk passes the model's `execute_LOADRES` (InstsEnd.lean:18235): `vmem_read rs1 0 width (LoadReserved …) aq
  (aq && rl) true`, whose `res` branch calls the reservation hook `load_reservation` (`pure ()`, Xv6Extras.lean) and
  reaches the exclusive read; the walker's LR arm (Walk.Walker `walk`, `Emit.isLR`; stepper `xk_exload`) records
  `LExLoad (akAcq) (Emit.akStrong)` and answers it from the load-answer stream; `rd := sign_extend data`.  No arm reads the
  reservation predicate (the LR sets, the SC tests), so `P` is free and unused here.
* THE EMIT LR GUARD along each walk: the walker's LR arm tests Emit's A-EXAL guard `Emit.lrscGuard` (Emit/Step.lean §3).  The
  fresh channel gives its `amoWr` clause (`xk_exload`'s `hw`); its alignment clause is this class's own premise
  `KAddr` (`hal`), so it is assumed here, not re-confirmed (a misaligned LR traps before any access, not walked).
* The channel is the instruction's own `ixL w` at the end (an LR changes no exclusive field), which is a clean
  boundary (`kCleanX`, `funct5 = 00010`).
* The label's annotations are Sail's (Emit/Step.lean `Emit.akStrong`): `LExLoad aq (aq && rl)`; the template `lrTm` records
  them as the instruction's own bits.
* Coverage: both widths (`.w`, `.d`) and all four annotation pairs, eight head walks of ≈4.2k steps each.
No `sorry`, no axiom, no `native_decide` (`bv_decide` certificates only, the audit's allowed kind).
-/
import Weak.Instr.Load

namespace Weak.Instr

open MachCSL Weak.Walk Weak.Emit Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image dsrcOfNum)
open Weak.Emit (paZ ibOfBvn)
open PromiseMach.PLabel

/-- **The LR's templates**: the fetch, `LCtrl []`, the exclusive read of `n` bytes at `a` (annotations `aq`, `sg`;
address source `rs1`), `LRegW rd [DLdRes]` unless `rd = x0`. -/
def lrTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (aq sg : Bool) (rs1 rd : BitVec 5) (la : LAns) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .rd n (wordOf (la 0) n) (fun tvs => LExLoad aq sg (paZ a) tvs (dsrcOfNum rs1.toNat))] ++
  (if rd = 0 then [] else [.lab (LRegW rd.toNat [.DLdRes])])

/-! ## The decode facts of an LR word (`funct5 = 00010`, `rs2 = 0`, any width and annotations) -/

section lr
variable {aq rl : BitVec 1} {rs1 rd : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) (2#5 +++ aq +++ rl +++ 0#5 +++ rs1 +++ f3 +++ rd +++ 47#7) w)
include he

theorem lr_roles : roles (some w) = .ORload rd.toNat rs1.toNat := by
  simp only [roles, PromiseMach.depsOfIb, PromiseMach.depsOfBits, PromiseMach.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    aWG_0_2 he, aWG_0_7 he, aWG_7_5 he, aWG_15_5 he, aWG_20_5 he, aWG_27_5 he]
  rfl

theorem lr_isSC : isSC (some w) = false := by simp [isSC, opc, fn5, ibits_ext, aWG_0_7 he, aWG_27_5 he]

theorem lr_isLR : isLR (some w) = true := by simp [isLR, opc, fn5, ibits_ext, aWG_0_7 he, aWG_27_5 he]

theorem lr_cap : capFree w = true := by simp [capFree, lr_roles he]

theorem lr_clean : bndClean (ixL w) :=
  kCleanX (by simp [opc, fn5, ibits_ext, aWG_0_7 he, aWG_27_5 he]) false none false

theorem lr_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLab (lr_roles he) (lr_isSC he) ?_ (by simp [rolesRd2, lr_roles he, PromiseMach.depsRd2])
  intro p h
  simp only [PromiseMach.depsRd, PromiseMach.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

/-- The write-back's sources: the exclusive read's result only. -/
theorem lr_srcs (h : rd ≠ 0) : regSrcs (some w) false rd.toNat = [.DLdRes] := by
  have h0n : rd.toNat ≠ 0 := by
    intro e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  simp [regSrcs, lr_isSC he, lr_roles he, PromiseMach.depsRd, PromiseMach.wregOfNum, h0n]

end lr

/-- The head walk of an LR (lemma lists of the walk; `fs`: the word's field lemmas). -/
macro "lr_walk " "[" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam8, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eqP,
      Instr.pageIn, pageIn8]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

/-- The statement of the LR class (`n` bytes, annotations `aq`/`rl`): the exclusive read at `x[rs1]`, `rd` gets the
sign-extended answer. -/
abbrev LrStep (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (n : Nat)
    (aq rl : Bool) (rs1 rd : BitVec 5) : Prop :=
  InstrStep P F mt tick la f w (lrTm (f .PC) (uxaXget f rs1) w n aq (aq && rl) rs1 rd la) (f .PC + 4)
    (wrX f rd (ldVal true n (la 0)))

set_option hygiene false in
/-- The proof of an LR lemma at one width and one pair of annotations (`he` is the word's field equation,
`enc_lrU`; `ha` the access premise at the width `n`). -/
macro "lr_proof" : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := Weak.Instr.lr_cap he
  have e := Weak.Walk.pf_eq (Weak.Instr.agree_cfg hf)
  have hb0 := Weak.Instr.accAl _ 0 (by omega) hal
  have hb1 := Weak.Instr.accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, Weak.Instr.lr_clean he⟩
  lr_walk [Weak.Instr.lr_isLR he, Weak.Program.aW_6_0 he, Weak.Program.aW_11_7 he, Weak.Program.aW_14_12 he, Weak.Program.aW_19_15 he, Weak.Program.aW_24_20 he, Weak.Program.aW_25_25 he, Weak.Program.aW_26_26 he,
      Weak.Program.aW_31_27 he, Weak.Program.aW_31_25 he, Weak.Program.aW_31_20 he, Weak.Program.aW_31_12 he, Weak.Program.aW_31_31 he, Weak.Program.aW_31_28 he, Weak.Program.aW_27_24 he, Weak.Program.aW_23_20 he,
      Weak.Program.aW_25_20 he, Weak.Program.aW_31_26 he, Weak.Program.aW_7_7 he, Weak.Program.aW_30_25 he, Weak.Program.aW_30_21 he, Weak.Program.aW_20_20 he, Weak.Program.aW_19_12 he, Weak.Program.aW_14_0 he,
      Weak.Program.aW_11_8 he, Weak.Program.aW_13_12 he, Weak.Program.aW_14_14 he, Weak.Program.aW_19_0 he, Weak.Program.aW_11_0 he]
    h : Weak.Walk.walk F la sc (Weak.Walk.pf Weak.Walk.cfgPin f) Weak.Emit.ixNone [] (Weak.Walk.cyHeadP P)
  rw [e] at h
  refine Weak.Instr.kStep_of tick hf hcf h (by simp [Weak.Instr.gprR_okW, Weak.Instr.okW])
    (by simp [Weak.Instr.wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (Weak.Instr.lr_tick he).1 (Weak.Instr.lr_tick he).2 ?_ ?_ ?_
  · simp only [Weak.Instr.lrTm, Weak.Walk.fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, Weak.Instr.kWrTm]
    by_cases h0 : rd = 0
    · simp [Weak.Instr.ex63, Weak.Emit.wrLab, Weak.Instr.lr_roles he, Weak.PromiseMach.depsCtrl, Weak.PromiseMach.depsAddr, akAcq, Weak.Emit.akStrong, zeros, h0]
    · simp [Weak.Instr.ex63, Weak.Emit.wrLab, Weak.Instr.lr_roles he, Weak.PromiseMach.depsCtrl, Weak.PromiseMach.depsAddr, akAcq, Weak.Emit.akStrong, zeros, Weak.Instr.lr_srcs he h0]
  · simp [Weak.Walk.wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [Weak.Instr.cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [Weak.Instr.wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp [Weak.Instr.ldVal, sign_extend, Sail.BitVec.signExtend, Weak.Instr.updFull8, Weak.Instr.updFull16, Weak.Instr.updFull, Weak.Instr.updFull64]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lr.w`/`lr.d` (`LOADRES`), every annotation pair `aq`/`rl`**: at a free reservation
predicate `P`, the exclusive read `LExLoad aq (aq && rl)` of `n` bytes at `x[rs1]` (aligned, in RAM: `KAddr`), `rd`
gets the sign-extended answer, the next PC, the instruction's own clean channel.  Eight head walks (2 widths × 4
annotation pairs) and the shared tail. -/
theorem lr_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (aq rl : Bool)
    {n : Int} {rs1 rd : BitVec 5} {w : BitVec 32} (hn : n = 4 ∨ n = 8)
    (he : enc (.LOADRES (aq, rl, .Regidx rs1, n, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n.toNat) :
    LrStep P F mt tick la f w n.toNat aq rl rs1 rd := by
  rcases hn with rfl | rfl
  · rw [enc_lrU rs1 rd aq rl 4 (by decide) 2#3 rfl, Option.some.injEq] at he
    replace ha : KAddr (uxaXget f rs1) 4 := ha
    show LrStep P F mt tick la f w 4 aq rl rs1 rd
    cases aq <;> cases rl <;> lr_proof
  · rw [enc_lrU rs1 rd aq rl 8 (by decide) 3#3 rfl, Option.some.injEq] at he
    replace ha : KAddr (uxaXget f rs1) 8 := ha
    show LrStep P F mt tick la f w 8 aq rl rs1 rd
    cases aq <;> cases rl <;> lr_proof

end Weak.Instr
