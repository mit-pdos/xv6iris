/-
Weak/Prom: **THE SC CLASS over the Sail model** (plan of record rev 2 §1.2 "Class inventory", §2 lanes A2/A3/A4/A6 row
A4; decisions Rev 3 delta 2: the reservation predicate is a parameter; spike U0.2, change `tltprollpwvr`,
`SpikeU2Sc.lean`).

`sc.w`/`sc.d rd, rs2, (rs1)` with `rl = false` (`aq` free: at `rl = false` Sail's write flags `(aq && rl, rl)` are
`(false, false)`, so `aq` changes nothing), stated over the model's own `STORECON` through the encoder
(`he : enc (.STORECON …) = some w`), at every platform `P` (the LR/SC reservation predicate `P` for the model's opaque
`xv6_resv_matches`, `riscvStepP P`, SailExec.lean), from an M-mode boundary (`KPre`) with `x[rs1]` aligned in RAM
(`KAddr`).  PC, `rs1`, `rs2`, `rd`, `aq`, `x[rs1]`, `x[rs2]` SYMBOLIC; the gate `P x[rs1]` by hypothesis `hm`, decided
inside the walk (no `kxScGate` sub-fact was needed: `hm` in the walk's simp set decides `match_reservation`).  The
three paths of `execute_STORECON` (InstsEnd.lean:17767, `vmem_write_addr._rp P`):
* `sc_nomatch` (`hm : P x[rs1] = false`): no reservation match, NO memory event, `rd := 1`; for EVERY SC outcome `sc`
  (the walker's SC input is never consumed); end channel `ixL w`.
* `sc_match` (`hm : P x[rs1] = true`) at the SC outcome `sc`: the exclusive write — `LExStore` (`rd := 0`) if `sc`,
  else the memory-level failure answer `LExFail` (`.Err ()`, `rd := 1`); end channel `ixG w sc none true`, i.e.
  `{ixL w with scOk := sc, amoWr := true}` (A-SC: the instruction's exclusive write happened, either answer).
* `sc_classP`: the two in one statement at the gate's own value `b := P x[rs1]` (no hypothesis on `P`; end channel
  `ixG w (b && sc) none b`), the form a program cover uses.
Each end channel is THE END OF AN SC (`ScEnd`, `bndOk`'s second case, M16 (c1)): the boundary emits the end-of-SC
`LExFail` and then the channel is clean (`pstepV2P_scBnd`, the generalised `pstepV2_bnd`; then `pstepV2P_bndClean`:
`LInstr` only).  `rd`'s write carries `[DLdRes]` after a successful SC and `[]` otherwise (`regSrcs`, M4/[R3.s2]).
Fixed-hook forms (`hm : xv6_resv_matches … = b`, `KStepX`): `sc_nomatch_fix`, `sc_match_fix`, `sc_class`
(`KStepXP_opaque`, no second walk); the boundary at the fixed hook: `pstepV2_scBnd`.
Widths: W (`n = 4`) and D (`n = 8`), one head walk per (width, path) — six walks — plus the shared tail (`kStep_of`).
The walk needs four facts the other classes do not (all `rfl`/`cases`): the decoder's `aq`/`rl` bits
(`bool_bit_backwards_ofBool`, `…_matches_ofBool`), the derived `BEq` of a `StoreConditional` access with `aq` symbolic
(`scA_*`), and `write_kind_of_flags (aq && false) false true` (`wkf_sc`, a program equation: its match is on a tuple).
Scope (the kit's): M-mode, no translation, aligned RAM access, no devices, single size per access; Ziccid fetch from
the image `F`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit
import Weak.Prom.SailS0WalkRun

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image Dsrc paZ ibOfBvn dsrcOfNum)
open PLabel

/-! ## 1. The statement shape -/

/-- **THE END OF AN SC**: the instruction is an SC that did not trap, its end-of-SC `LExFail` is pending and nothing
else (`bndOk`'s second case, M16 (c1); Emit.lean `bndStep`'s first arm). -/
def ScEnd (ix : Ix) : Prop :=
  isSC ix.bits = true ∧ ix.trapped = false ∧ ix.scEnd = false ∧ bndClean { ix with scEnd := true }

theorem ScEnd.bndOk {ix : Ix} (h : ScEnd ix) : HL.bndOk ix := .inr h

/-- **The SC's exclusive-write label** at the SC outcome `sc` (`rl = false`: neither strong nor release): `LExStore`
of the low `n` bytes of `v` at `a` (address source `rs1`, data source `rs2`) if `sc`, else `LExFail`. -/
def scLab (sc : Bool) (a : BitVec 64) (n : Nat) (v : BitVec 64) (rs2 rs1 : BitVec 5) : PLabel :=
  if sc then LExStore false false (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) else LExFail

/-- The SC's memory templates at the gate `b`: none without a reservation match, else the exclusive write. -/
def scEx (b sc : Bool) (a : BitVec 64) (n : Nat) (v : BitVec 64) (rs2 rs1 : BitVec 5) : List Tm :=
  if b then [.lab (scLab sc a n v rs2 rs1)] else []

/-- **The SC's templates**: the fetch, `LCtrl []`, the memory templates `ex`, `LRegW rd srcs` unless `rd = x0`. -/
def scTm (pc : BitVec 64) (w : BitVec 32) (ex : List Tm) (rd : BitVec 5) (srcs : List Dsrc) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl [])] ++ ex ++ (if rd = 0 then [] else [.lab (LRegW rd.toNat srcs)])

/-- `rd`'s sources: the exclusive write's result after a successful SC (M4), none otherwise ([R3.s2]). -/
def scSrcs (ok : Bool) : List Dsrc := if ok then [.DLdRes] else []

/-- `rd`'s value: `0` after a successful SC, `1` otherwise (`zero_extend (bool_bit_forwards (! b))`). -/
def scVal (ok : Bool) : BitVec 64 := if ok then 0#64 else 1#64

/-- **`sc_nomatch`'s conclusion** at platform `P`: for EVERY SC outcome, the cycle walks to the fetch, `LCtrl []`,
`rd`'s write (no source), at the end channel `ixL w`, `rd := 1`; `ixL w` is the end of an SC. -/
abbrev KScNoMatchP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32)
    (rd : BitVec 5) : Prop :=
  (∀ sc, KStepXP P F mt tick la sc f w (ixL w) (scTm (f .PC) w [] rd []) (f .PC + 4) (wrX f rd 1#64)) ∧
    ScEnd (ixL w)

/-- **`sc_match`'s conclusion** at platform `P` and SC outcome `sc`: the cycle walks to the fetch, `LCtrl []`, the
exclusive write (`scLab sc`), `rd`'s write, at the end channel `ixG w sc none true`, `rd := scVal sc`; the end of an
SC. -/
abbrev KScMatchP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile)
    (w : BitVec 32) (n : Nat) (rs2 rs1 rd : BitVec 5) : Prop :=
  KStepXP P F mt tick la sc f w (ixG w sc none true)
      (scTm (f .PC) w [.lab (scLab sc (uxaXget f rs1) n (uxaXget f rs2) rs2 rs1)] rd (scSrcs sc)) (f .PC + 4)
      (wrX f rd (scVal sc)) ∧
    ScEnd (ixG w sc none true)

/-- **THE SC CLASS CONCLUSION** at platform `P`, SC outcome `sc` and the gate's own value `b := P x[rs1]`: end
channel `ixG w (b && sc) none b`. -/
abbrev KScP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile)
    (w : BitVec 32) (n : Nat) (rs2 rs1 rd : BitVec 5) : Prop :=
  KStepXP P F mt tick la sc f w (ixG w (P (uxaXget f rs1) && sc) none (P (uxaXget f rs1)))
      (scTm (f .PC) w (scEx (P (uxaXget f rs1)) sc (uxaXget f rs1) n (uxaXget f rs2) rs2 rs1) rd
        (scSrcs (P (uxaXget f rs1) && sc))) (f .PC + 4) (wrX f rd (scVal (P (uxaXget f rs1) && sc))) ∧
    ScEnd (ixG w (P (uxaXget f rs1) && sc) none (P (uxaXget f rs1)))

/-! ## 2. The boundary of an SC (the generalised `pstepV2_bnd`) -/

/-- **THE END OF AN SC** at platform `P`: the hart's only step is the end-of-SC `LExFail` (`scEnd` set), after which
the boundary is clean (`pstepV2P_bndClean`: `LInstr` to the next cycle only). -/
theorem pstepV2P_scBnd {P : BitVec 64 → Bool} {cpu : CPU} {u : Unit} {rs : RegFile} {ix : Ix}
    {d d' : DevStates} {l : PLabel} {h' : HState} (hE : ScEnd ix)
    (h : pstepV2P P ⟨cpu, .pure u, rs, none, ix⟩ d l h' d') :
    l = LExFail ∧ h' = ⟨cpu, .pure u, rs, none, { ix with scEnd := true }⟩ ∧ bndClean { ix with scEnd := true } :=
  let ⟨hs, ht, he, hc⟩ := hE
  ⟨(pstepV2P_bndSC hs ht he hc h).1, (pstepV2P_bndSC hs ht he hc h).2, hc⟩

/-- The same at the model's own predicate (`pstepV2`). -/
theorem pstepV2_scBnd {cpu : CPU} {u : Unit} {rs : RegFile} {ix : Ix} {d d' : DevStates} {l : PLabel}
    {h' : HState} (hE : ScEnd ix) (h : pstepV2 ⟨cpu, .pure u, rs, none, ix⟩ d l h' d') :
    l = LExFail ∧ h' = ⟨cpu, .pure u, rs, none, { ix with scEnd := true }⟩ ∧ bndClean { ix with scEnd := true } := by
  rw [← pstepV2P_opaque] at h
  exact pstepV2P_scBnd hE h

/-! ## 3. Walk facts of an SC with `aq` symbolic -/

theorem bool_bit_backwards_ofBool (b : Bool) : bool_bit_backwards (BitVec.ofBool b) = b := by cases b <;> rfl

theorem bool_bit_backwards_matches_ofBool (b : Bool) : bool_bit_backwards_matches (BitVec.ofBool b) = true := by
  cases b <;> rfl

section beq
variable (x : Bool × Bool × mem_payload)
theorem scA_bne_if : (MemoryAccessType.StoreConditional x != MemoryAccessType.InstructionFetch ()) = true := rfl
theorem scA_beq_if : (MemoryAccessType.StoreConditional x == MemoryAccessType.InstructionFetch ()) = false := rfl
theorem scA_beq_ld (y : mem_payload) : (MemoryAccessType.StoreConditional x == MemoryAccessType.Load y) = false := rfl
theorem scA_beq_st (y : mem_payload) : (MemoryAccessType.StoreConditional x == MemoryAccessType.Store y) = false :=
  rfl
theorem scA_bne_ld (y : mem_payload) : (MemoryAccessType.StoreConditional x != MemoryAccessType.Load y) = true := rfl
theorem scA_bne_st (y : mem_payload) : (MemoryAccessType.StoreConditional x != MemoryAccessType.Store y) = true :=
  rfl
theorem scA_beq_lr (y : Bool × Bool × mem_payload) :
    (MemoryAccessType.StoreConditional x == MemoryAccessType.LoadReserved y) = false := rfl
theorem scA_isSC : is_store_conditional (MemoryAccessType.StoreConditional x) = true := rfl
end beq

/-- The SC's write kind at `rl = false` (`write_kind_of_flags (aq && rl) rl true`, Mem.lean:240): a program equation,
since the model matches on the tuple `(aq && rl, rl, con)`, which the stepper does not split. -/
theorem wkf_sc (a : Bool) :
    write_kind_of_flags (a && false) false true = (pure write_kind.Write_RISCV_conditional : SailM write_kind) := by
  cases a <;> rfl

/-! ## 4. The decode facts of an SC word (any width) -/

section sc
variable {aq rl : Bool} {rs2 rs1 rd : BitVec 5} {f3 : BitVec 3} {w : BitVec 32}
  (he : @Eq (BitVec 32) (3#5 +++ BitVec.ofBool aq +++ BitVec.ofBool rl +++ rs2 +++ rs1 +++ f3 +++ rd +++ 47#7) w)
include he

theorem sc_roles : v2Roles (some w) = .ORamo rd.toNat rs1.toNat rs2.toNat := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    aWG_0_2 he, aWG_0_7 he, aWG_7_5 he, aWG_15_5 he, aWG_20_5 he, aWG_27_5 he]
  rfl

theorem sc_isSC : isSC (some w) = true := by simp [isSC, opc, fn5, ibits_ext, aWG_0_7 he, aWG_27_5 he]

theorem sc_cap : capFree w = true := by simp [capFree, sc_roles he]

theorem sc_tick (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) :
    wrLab (ixG w s a b) .mtime = .LRegW 49 [] ∧ wrLab (ixG w s a b) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLabG (sc_roles he) s a b ?_ (by simp [v2Rd2, sc_roles he, Weak.depsRd2])
  intro p h
  simp only [Weak.depsRd, Weak.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

/-- Every channel of an SC word without an AMO slot is the end of an SC. -/
theorem sc_end (s b : Bool) : ScEnd (ixG w s none b) :=
  ⟨sc_isSC he, rfl, rfl, Or.inr (Or.inr rfl), Or.inl (by simp [cboKind, opc, ibits_ext, aWG_0_7 he]),
    Or.inr (Or.inl rfl)⟩

/-- `rd`'s sources after a successful SC. -/
theorem sc_srcsT (h : rd ≠ 0) : regSrcs (some w) true rd.toNat = [.DLdRes] := by
  have h0n : rd.toNat ≠ 0 := by
    intro e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  simp [regSrcs, sc_roles he, Weak.depsRd, Weak.wregOfNum, h0n]

/-- `rd`'s sources after a failed SC (none, [R3.s2]). -/
theorem sc_srcsF (k : Nat) : regSrcs (some w) false k = [] := by simp [regSrcs, sc_isSC he]

/-- An SC request of the instruction's own width is never a decomposable piece. -/
theorem sc_split (n : Nat) (hn : (f3 = 2#3 ∧ n = 4) ∨ (f3 = 3#3 ∧ n = 8)) : splittable (some w) n = false := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, aWG_0_2 he, aWG_0_7 he, aWG_12_3 he]

end sc

/-! ## 5. The head walk and the proof of one (width, path) -/

/-- The head walk of an SC (`sp`: the split fact, `ss`: `isSC`, `fs`: the word's field lemmas and the gate). -/
macro "sc_walk " sp:term:max ss:term:max " [" fs:term,* "] " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, pmaRam8, clintRam, kRdLab, kRdIx, kxRX, kxWX, kRdLabG, kRdIxG, kxRXG, kxWXG,
      kxScOk, kxScFail, wkf_sc, uc_runHartActive_eqP, $sp, $ss, SailS0b.pageIn, pageIn8]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, $fs,*, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set,
      uxaXget_mPin, uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat, bool_bit_backwards_ofBool, bool_bit_backwards_matches_ofBool, scA_bne_if, scA_beq_if,
      scA_beq_ld, scA_beq_st, scA_bne_ld, scA_bne_st, scA_beq_lr, scA_isSC, Functions.match_reservation,
      Functions.match_reservation._rp] $h:ident : $t)

set_option hygiene false in
/-- The proof of the step predicate of one (width `n`, SC outcome `S`) case: the head walk at the gate `hm`, then the
shared tail (`kStep_of`).  `he` is the word's field equation (`enc_scU`). -/
macro "sc_step " n:term:max S:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := sc_cap he
  have e := pf_eq (agree_cfg hf)
  have hm' := hm
  rw [← e] at hm'
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  sc_walk (sc_split he $n (by decide)) (sc_isSC he) [aW_6_0 he, aW_11_7 he, aW_14_12 he, aW_19_15 he, aW_24_20 he,
      aW_25_25 he, aW_26_26 he, aW_31_27 he, aW_31_25 he, aW_31_20 he, aW_31_12 he, aW_31_31 he, aW_31_28 he,
      aW_27_24 he, aW_23_20 he, aW_25_20 he, aW_31_26 he, aW_7_7 he, aW_30_25 he, aW_30_21 he, aW_20_20 he,
      aW_19_12 he, aW_14_0 he, aW_11_8 he, aW_13_12 he, aW_14_14 he, aW_19_0 he, aW_11_0 he, hm, hm']
    h : wkX F la $S (pf cfgPin f) ixNone [] (cyHeadP P)
  rw [e] at h
  refine kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (sc_tick he _ _ _).1 (sc_tick he _ _ _).2 ?_ ?_ ?_
  · simp only [scTm, scLab, scSrcs, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, kWrTmG, kWrTm]
    by_cases h0 : rd = 0
    · simp [ex63, wbytes_ext, stBytes, wrLab, sc_roles he, Weak.depsCtrl, Weak.depsAddr, Weak.depsVsrc, h0]
    · simp [ex63, wbytes_ext, stBytes, wrLab, sc_roles he, Weak.depsCtrl, Weak.depsAddr, Weak.depsVsrc, h0,
        sc_srcsT he h0, sc_srcsF he]
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    try simp [scVal]))

/-! ## 6. The class lemmas -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **SC, NO RESERVATION MATCH** (`P x[rs1] = false`): no memory event, `rd := 1`, for every SC outcome; the end of
an SC at `ixL w`.  `sc.w` (`wd = 4`) and `sc.d` (`wd = 8`), `rl = false`, `aq` free. -/
theorem sc_nomatch (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {aq : Bool}
    {wd : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {w : BitVec 32} (hn : (wd = 4 ∧ n = 4) ∨ (wd = 8 ∧ n = 8))
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wd, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n) (hm : P (uxaXget f rs1) = false) :
    KScNoMatchP P F mt tick la f w rd := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [enc_scU rs1 rs2 rd aq false 4 (by decide) 2#3 rfl, Option.some.injEq] at he
    refine ⟨fun sc => ?_, sc_end he false false⟩
    sc_step 4 sc
  · rw [enc_scU rs1 rs2 rd aq false 8 (by decide) 3#3 rfl, Option.some.injEq] at he
    refine ⟨fun sc => ?_, sc_end he false false⟩
    sc_step 8 sc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **SC, RESERVATION MATCH** (`P x[rs1] = true`) at the SC outcome `sc`: the exclusive write — `LExStore` and
`rd := 0` if `sc`, else `LExFail` (the memory-level failure answer) and `rd := 1` — the end of an SC at
`ixG w sc none true`.  `sc.w` (`wd = 4`) and `sc.d` (`wd = 8`), `rl = false`, `aq` free. -/
theorem sc_match (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {aq : Bool}
    {wd : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {w : BitVec 32} (hn : (wd = 4 ∧ n = 4) ∨ (wd = 8 ∧ n = 8))
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wd, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n) (hm : P (uxaXget f rs1) = true) (sc : Bool) :
    KScMatchP P F mt tick la sc f w n rs2 rs1 rd := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [enc_scU rs1 rs2 rd aq false 4 (by decide) 2#3 rfl, Option.some.injEq] at he
    refine ⟨?_, sc_end he sc true⟩
    cases sc
    · sc_step 4 false
    · sc_step 4 true
  · rw [enc_scU rs1 rs2 rd aq false 8 (by decide) 3#3 rfl, Option.some.injEq] at he
    refine ⟨?_, sc_end he sc true⟩
    cases sc
    · sc_step 8 false
    · sc_step 8 true

/-- **THE SC CLASS** at platform `P`: both gates in one statement, at the gate's own value `P x[rs1]` (no hypothesis
on `P`), every SC outcome. -/
theorem sc_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {aq : Bool}
    {wd : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {w : BitVec 32} (hn : (wd = 4 ∧ n = 4) ∨ (wd = 8 ∧ n = 8))
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wd, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n) (sc : Bool) :
    KScP P F mt tick la sc f w n rs2 rs1 rd := by
  unfold KScP
  cases hb : P (uxaXget f rs1)
  · obtain ⟨h1, h2⟩ := sc_nomatch P F mt tick la f hn he hp ha hb
    exact ⟨h1 sc, h2⟩
  · exact sc_match P F mt tick la f hn he hp ha hb sc

/-! ## 7. At the model's own reservation predicate -/

/-- `sc_nomatch` at the fixed hook (`hm : xv6_resv_matches x[rs1] = false`, `KStepX`). -/
theorem sc_nomatch_fix (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {aq : Bool}
    {wd : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {w : BitVec 32} (hn : (wd = 4 ∧ n = 4) ∨ (wd = 8 ∧ n = 8))
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wd, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n) (hm : xv6_resv_matches (uxaXget f rs1) = false) :
    (∀ sc, KStepX F mt tick la sc f w (ixL w) (scTm (f .PC) w [] rd []) (f .PC + 4) (wrX f rd 1#64)) ∧
      ScEnd (ixL w) := by
  have h := sc_nomatch _ F mt tick la f hn he hp ha hm
  unfold KScNoMatchP at h
  rw [KStepXP_opaque] at h
  exact h

/-- `sc_match` at the fixed hook (`hm : xv6_resv_matches x[rs1] = true`, `KStepX`). -/
theorem sc_match_fix (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {aq : Bool}
    {wd : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {w : BitVec 32} (hn : (wd = 4 ∧ n = 4) ∨ (wd = 8 ∧ n = 8))
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wd, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n) (hm : xv6_resv_matches (uxaXget f rs1) = true)
    (sc : Bool) :
    KStepX F mt tick la sc f w (ixG w sc none true)
        (scTm (f .PC) w [.lab (scLab sc (uxaXget f rs1) n (uxaXget f rs2) rs2 rs1)] rd (scSrcs sc)) (f .PC + 4)
        (wrX f rd (scVal sc)) ∧
      ScEnd (ixG w sc none true) := by
  have h := sc_match _ F mt tick la f hn he hp ha hm sc
  unfold KScMatchP at h
  rw [KStepXP_opaque] at h
  exact h

/-- `sc_classP` at the fixed hook (the gate `xv6_resv_matches x[rs1]`, `KStepX`). -/
theorem sc_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {aq : Bool}
    {wd : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {w : BitVec 32} (hn : (wd = 4 ∧ n = 4) ∨ (wd = 8 ∧ n = 8))
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wd, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n) (sc : Bool) :
    let b := xv6_resv_matches (uxaXget f rs1)
    KStepX F mt tick la sc f w (ixG w (b && sc) none b)
        (scTm (f .PC) w (scEx b sc (uxaXget f rs1) n (uxaXget f rs2) rs2 rs1) rd (scSrcs (b && sc))) (f .PC + 4)
        (wrX f rd (scVal (b && sc))) ∧
      ScEnd (ixG w (b && sc) none b) := by
  have h := sc_classP xv6_resv_matches F mt tick la f hn he hp ha sc
  unfold KScP at h
  rw [KStepXP_opaque] at h
  exact h

#print axioms sc_nomatch
#print axioms sc_match
#print axioms sc_classP
#print axioms sc_class
#print axioms pstepV2_scBnd

end Weak.Prom.SailK
