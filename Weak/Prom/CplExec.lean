/-
Weak/Prom: **THE RUN BUILDER: CONCRETE RVWMO EXECUTIONS OF A PROGRAM** (plan of record rev 2, series U, §1.8 item 3
"non-vacuity, kernel-checked", §2 "Lane C4": `<row>_exec` built by `walk_run` plus the reference's check by
`decide +kernel`).

A hart is run ABSTRACTLY (`AH`: the instruction index and the GPR values) one instruction at a time, each step
answering its load (if any) with given bytes (`aStep`, `aRun`): the step's labels are `LInstr` and the canonical
instances (`inst`, answer timestamps `0`) of the instruction's templates `tmI` (CplStep.lean).  `aStep_sound` turns
an abstract step into a run of the Sail program half (`pstepV2`): the boundary (`bnd_instr`), then the walk of the
class lemma (`kstepU`) replayed by `walk_run` (SailS0WalkRun.lean).  So:
* **`exec_of`** — if every hart's abstract run succeeds, the reference's decidable check `refCoreB` accepts the
  execution of the label streams under the order `g`, and every label is in scope (`labOkB`), then there are
  streams `Ls` of the program (their non-silent labels the computed ones) with `RvwmoExec ∧ InScope`;
* **`exec_ran`** — the same, and every hart RAN TO ITS END (`ranL`: its stream fetched the end idiom `j .` at `endPC`):
  THE NON-VACUITY WITNESS `<row>_exec`; `mach_ran` feeds it to `rvwmo_complete_sail` (CplCor.lean `mach_of_exec`): a
  valid run of machine v2 in which every hart ran to its end. Everything is stated at a reservation predicate `Pr`
  (`exec_ofP`, `exec_ranP`, `mach_ranP`; the `xv6_resv_matches` instances `exec_of`, `exec_ran`, `mach_ran`). LR/SC
  (merge note, lane C4): `walk_run` takes Emit's A-EXAL guards (LR/SC aligned, an LR before its window's exclusive
  write) from the instance labels (`ExOkL`, decided by `exOkLB`), since the walker does not check them; a memory-level
  SC failure (a walked `LExFail`) is not replayed, so an SC step is taken at SC outcome `true` (a success where `Pr`
  matches, the no-match path where it does not), followed by the end-of-SC `LExFail` of the boundary (`bnd_scEnd`).
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and `NoErrF` assumes text-faithful
fetches; no FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every
`ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplScope
import Weak.Prom.CplCor

namespace Weak.Prom.Cor

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.SailK
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ Dsrc)
open Weak.Prom.Prog (SProg enc codeBase)
open Weak.Prom.Ref
open Weak.Prom.SailK.LineCov (pcAt)
open PLabel

/-! ## 1. Canonical instances of templates -/

/-- The canonical answers of an `n`-byte read of `w`: its bytes, at timestamp `0`. -/
def canon (n : Nat) (w : BitVec (8 * n)) : List (Nat × BitVec 8) := (List.range n).map fun j => (0, nthByte w j)

theorem canon_answers (n : Nat) (w : BitVec (8 * n)) : answers n w (canon n w) := by
  refine ⟨by simp [canon], fun j hj => ?_⟩
  simp [canon, List.getElem?_range hj]

/-- The canonical instance of a template. -/
def inst : Tm → PLabel
  | .lab l => l
  | .rd n w mk => mk (canon n w)

theorem inst_ok (T : Tm) : T.ok (inst T) := by
  cases T with
  | lab l => rfl
  | rd n w mk => exact ⟨_, canon_answers n w, rfl⟩

theorem okL_inst : ∀ ts : List Tm, okL ts (ts.map inst)
  | [] => trivial
  | t :: ts => ⟨inst_ok t, okL_inst ts⟩

/-! ## 2. The boundary, forward -/

/-- **THE BOUNDARY STEP, FORWARD**: from a clean boundary, `LInstr` to the next cycle (here at `tick = false`). -/
theorem bnd_instr (Pr : BitVec 64 → Bool) (c : CPU) (f : RegFile) (ix : Ix) (d : DevStates) (hc : bndClean ix) :
    pstepV2P Pr ⟨c, .pure (), f, none, ix⟩ d LInstr ⟨c, riscvStepP Pr false, f, none, ixNone⟩ d := by
  obtain ⟨c1, c2, -⟩ := hc
  refine ⟨rfl, ⟨rfl, ?_⟩, .inr (.inr rfl)⟩
  unfold bndStepP
  exact .inr (.inr (.inr ⟨false, c1, c2, rfl, rfl⟩))

/-- **THE END OF AN SC, FORWARD**: from the end of an SC (no AMO read pending), the end-of-SC `LExFail`, to a clean
boundary. -/
theorem bnd_scEnd (Pr : BitVec 64 → Bool) (c : CPU) (g : RegFile) (ix : Ix) (d : DevStates) (hE : ScEnd ix)
    (hrd : ix.amoRd = none) :
    pstepV2P Pr ⟨c, .pure (), g, none, ix⟩ d LExFail ⟨c, .pure (), g, none, { ix with scEnd := true }⟩ d :=
  ⟨rfl, ⟨rfl, .inl ⟨hE.1, hE.2.1, hE.2.2.1, rfl, rfl⟩⟩, .inl hrd⟩

/-- A fabric value (the in-scope steps are fabric-free). -/
def dev0 : DevStates := ⟨fun _ => default⟩

/-! ## 3. The abstract hart -/

/-- An abstract hart at a clean boundary: the instruction index and the GPR values. -/
structure AH where
  k : Nat
  x : BitVec 5 → BitVec 64

/-- The GPR values after a write (`x0` stays `0`). -/
def updX (x : BitVec 5 → BitVec 64) : Option (BitVec 5 × BitVec 64) → BitVec 5 → BitVec 64
  | none => x
  | some (rd, v) => fun r => if r = rd ∧ rd ≠ 0 then v else x r

/-- Every GPR, pinned to its value. -/
def pinsAll (x : BitVec 5 → BitVec 64) : Pins := (List.range 32).map fun r => (BitVec.ofNat 5 r, x (BitVec.ofNat 5 r))

theorem pinsAll_sound {f : RegFile} {x : BitVec 5 → BitVec 64} (hx : ∀ r, uxaXget f r = x r) :
    ∀ p ∈ pinsAll x, uxaXget f p.1 = p.2 := by
  intro p hp
  simp only [pinsAll, List.mem_map] at hp
  obtain ⟨r, -, rfl⟩ := hp
  exact hx _

/-- A fetch label. -/
def isFetchL : PLabel → Bool
  | LIFetch .. => true
  | _ => false

/-- The model's own reservation predicate. -/
abbrev xr : BitVec 64 → Bool := LeanRV64D.Functions.xv6_resv_matches

/-- The canonical instances of the class templates of one step of instruction `i` at the abstract hart `s` of hart
`h` (reservation predicate `Pr`), its load answered by `a`, an SC at outcome `true`. -/
def instsI (Pr : BitVec 64 → Bool) (h : Nat) (s : AH) (a : Nat → BitVec 8) (i : instruction) : List PLabel :=
  (tmI Pr (pcAt h s.k) s.x ((enc i).getD 0) (fun _ => a) true i).map inst

/-- `exOk`, decided. -/
def exOkB (w : Bool) : PLabel → Bool
  | LExLoad _ _ x tvs _ => !w && x.toNat % tvs.length == 0
  | LExStore _ _ x d _ _ => x.toNat % d.length == 0
  | LExFail => false
  | _ => true

/-- `ExOkL`, decided. -/
def exOkLB : Bool → List PLabel → Bool
  | _, [] => true
  | w, l :: ls => exOkB w l && exOkLB (w || exW l) ls

theorem exOkL_of : ∀ {w : Bool} {ls : List PLabel}, exOkLB w ls = true → ExOkL w ls
  | _, [], _ => trivial
  | w, l :: ls, h => by
    simp only [exOkLB, Bool.and_eq_true] at h
    refine ⟨?_, exOkL_of h.2⟩
    have h1 := h.1
    cases l <;> simp_all [exOkB, exOk]

/-- **ONE ABSTRACT STEP** of hart `h` of `Pg` at the reservation predicate `Pr` (none: refused): the boundary, the
template instances, and after an SC the end-of-SC `LExFail`. -/
def aStep (Pr : BitVec 64 → Bool) (Pg : SProg) (h : Nat) (s : AH) (a : Nat → BitVec 8) : Option (List PLabel × AH) :=
  match (Pg.code h)[s.k]? with
  | none => none
  | some i =>
    if sideB i && accOk (pinsAll s.x) i &&
        decide (idxOf h (pcI (pcAt h s.k) s.x i) < (Pg.code h).length) &&
        decide (pcAt h (idxOf h (pcI (pcAt h s.k) s.x i)) = pcI (pcAt h s.k) s.x i) &&
        exOkLB false (instsI Pr h s a i) && ((instsI Pr h s a i).drop 1).all (fun l => !isFetchL l) then
      some (LInstr :: instsI Pr h s a i ++ (if isScI i then [LExFail] else []),
        ⟨idxOf h (pcI (pcAt h s.k) s.x i), updX s.x (wrI Pr s.x (fun _ => a) true i)⟩)
    else none

/-- **AN ABSTRACT RUN**: one step per answer. -/
def aRun (Pr : BitVec 64 → Bool) (Pg : SProg) (h : Nat) : AH → List (Nat → BitVec 8) → Option (List PLabel × AH)
  | s, [] => some ([], s)
  | s, a :: aa =>
    match aStep Pr Pg h s a with
    | none => none
    | some (ls, s') => (aRun Pr Pg h s' aa).map fun r => (ls ++ r.1, r.2)

/-- After an SC, no AMO read is pending. -/
theorem ixI_amoRd {Pr : BitVec 64 → Bool} {x : BitVec 5 → BitVec 64} {w : BitVec 32} {la : LAns} {sc : Bool}
    {i : instruction} (h : isScI i = true) : (ixI Pr x w la sc i).amoRd = none := by
  cases i with
  | STORECON y => obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := y; rfl
  | _ => simp [isScI] at h

/-- Every template list of a checked instruction starts with the fetch. -/
theorem tmI_head {Pr : BitVec 64 → Bool} {pc : BitVec 64} {x : BitVec 5 → BitVec 64} {w : BitVec 32} {la : LAns}
    {sc : Bool} {i : instruction} (hs : sideB i = true) :
    ∃ rest, tmI Pr pc x w la sc i = fetchTm (paZ pc) w :: rest := by
  cases i with
  | STORE y => obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := y; exact ⟨_, rfl⟩
  | LOAD y => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := y; exact ⟨_, rfl⟩
  | ITYPE y => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := y; exact ⟨_, rfl⟩
  | SHIFTIOP y => obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := y; exact ⟨_, rfl⟩
  | RTYPE y => obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := y; exact ⟨_, rfl⟩
  | BTYPE y => obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := y; exact ⟨_, rfl⟩
  | JAL y => obtain ⟨imm, ⟨rd⟩⟩ := y; exact ⟨_, rfl⟩
  | UTYPE y => obtain ⟨imm, ⟨rd⟩, op⟩ := y; exact ⟨_, rfl⟩
  | ADDIW y => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := y; exact ⟨_, rfl⟩
  | FENCE y => obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := y; exact ⟨_, rfl⟩
  | AMO y => obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := y; exact ⟨_, rfl⟩
  | LOADRES y => obtain ⟨aq, rl, ⟨rs1⟩, n, ⟨rd⟩⟩ := y; exact ⟨_, rfl⟩
  | STORECON y => obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := y; exact ⟨_, rfl⟩
  | _ => simp [sideB] at hs

/-- A fetch of a word of the text image is faithful to the program's image. -/
theorem fetchOk_word {Pg : SProg} {a : Int} {w : BitVec (8 * 4)} (hw : imgWord Pg.txt a 4 = some w) :
    fetchOk Pg.img (LIFetch a (canon 4 w)) := by
  intro j hj _
  have hj4 : j < 4 := by simpa [canon] using hj
  have ht := nthByte_imgWord Pg.txt a 4 w hw j hj4
  have hi : Pg.img (a + j) = some (nthByte w j) := by
    unfold SProg.txt SailL.textOf at ht
    split at ht
    · exact ht
    · cases ht
  rw [hi]
  simp [canon]

/-- **ONE ABSTRACT STEP IS A RUN OF THE PROGRAM HALF** at the reservation predicate `Pr`: from a clean boundary whose
file realises the abstract hart, the program half (`pstepV2P Pr`, any answers, any fabric) runs the step's labels (up
to silent ones), every fetch faithful to the image, to a clean boundary realising the next abstract hart. -/
theorem aStep_sound {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    {c : CPU} {s : AH} {a : Nat → BitVec 8} {ls : List PLabel} {s' : AH} (hst : aStep Pr Pg h s a = some (ls, s'))
    {f : RegFile} {ix : Ix} {mt : Bool} (hix : bndClean ix) (hpc : f .PC = pcAt h s.k) (hag : agree (mPin mt) f)
    (hx : ∀ r, uxaXget f r = s.x r) :
    ∃ L g ix', progRun (PF.anyFab (pstepV2P Pr)) () ⟨c, .pure (), f, none, ix⟩ L ⟨c, .pure (), g, none, ix'⟩ ∧
      nsL L = ls ∧ (∀ l ∈ L, fetchOk Pg.img l) ∧ bndClean ix' ∧ g .PC = pcAt h s'.k ∧ agree (mPin mt) g ∧
      ∀ r, uxaXget g r = s'.x r := by
  unfold aStep at hst
  cases hk : (Pg.code h)[s.k]? with
  | none => rw [hk] at hst; cases hst
  | some i =>
  rw [hk] at hst
  simp only at hst
  split at hst
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hsd, hok⟩, hlt⟩, hpcE⟩, hexc⟩, hfet⟩ := hc
    obtain ⟨w, he⟩ := Option.isSome_iff_exists.1 (hP.enc h i (List.mem_of_getElem? hk))
    have hwd : (enc i).getD 0 = w := by rw [he]; rfl
    have hp := SailL.kpreT hP hh hk he hag hpc
    have hside := kside_of (pinsAll_sound hx) hsd hok
    have hxf : uxaXget f = s.x := funext hx
    obtain ⟨⟨g, W, wd, la', e, hpc', hag', hfr⟩, hbnd⟩ :=
      kstepU Pr Pg.txt mt false (fun _ => a) true f he hp hside
    rw [hpc, hxf] at e hpc'
    rw [hxf] at hbnd
    have hok' : okL ((tmI Pr (pcAt h s.k) s.x w (fun _ => a) true i) ++ tickTm false)
        ((tmI Pr (pcAt h s.k) s.x w (fun _ => a) true i).map inst) := by
      rw [show tickTm false = [] from rfl, List.append_nil]
      exact okL_inst _
    have hexc' : ExOkL (ixNone.amoWr) ((tmI Pr (pcAt h s.k) s.x w (fun _ => a) true i).map inst) := by
      have := exOkL_of hexc
      rwa [instsI, hwd] at this
    obtain ⟨L, hr, hL⟩ := walk_run (P := Pr) (cpu := c) dev0 _ _ _ _ _ _ _ e _ hok' hexc'
    have hr0 := progRun.cons _ _ _ _ _ ⟨dev0, dev0, bnd_instr Pr c f ix dev0 hix⟩ hr
    -- the fetches of the step
    have hfL : ∀ l ∈ LInstr :: L, fetchOk Pg.img l := by
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · trivial
      rcases mem_nsL hl with hsil | hns
      · cases l <;> first | trivial | cases hsil
      rw [hL] at hns
      obtain ⟨rest, hrest⟩ := tmI_head (Pr := Pr) (pc := pcAt h s.k) (x := s.x) (w := w) (la := fun _ => a)
        (sc := true) hsd
      rw [hrest] at hns
      rcases List.mem_cons.1 hns with rfl | hns
      · have hw := hp.2.2.2.2
        rw [hpc] at hw
        exact fetchOk_word hw
      · have := hfet l (by rw [instsI, hwd, hrest]; exact hns)
        cases l <;> first | trivial | cases this
    have hregs : ∀ r, uxaXget g r = updX s.x (wrI Pr s.x (fun _ => a) true i) r := by
      intro r
      rw [SailL.uxaXget_frame hfr, uxaXget_fCI, hxf]
      cases wrI Pr s.x (fun _ => a) true i with
      | none => rfl
      | some q => obtain ⟨rd, v⟩ := q; rfl
    have hns0 : nsL (LInstr :: L) = LInstr :: instsI Pr h s a i := by
      rw [nsL_cons, labL_ns rfl, hL, instsI, hwd]
      rfl
    cases hsc : isScI i with
    | false =>
      refine ⟨LInstr :: L, g, _, hr0, by rw [hns0, if_neg (by simp), List.append_nil], hfL, hbnd.1 hsc, ?_,
        by simpa using hag',
        hregs⟩
      rw [hpc', hpcE]
    | true =>
      have hE := hbnd.2 hsc
      refine ⟨(LInstr :: L) ++ [LExFail], g, _, hr0.snoc ⟨dev0, dev0, bnd_scEnd Pr c g _ dev0 hE (ixI_amoRd hsc)⟩,
        ?_, ?_, hE.2.2.2, ?_, by simpa using hag', hregs⟩
      · rw [nsL_append, hns0, if_pos rfl]; rfl
      · intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hfL l hl
        · rw [List.mem_singleton] at hl; subst hl; trivial
      · rw [hpc', hpcE]
  · cases hst

/-- **AN ABSTRACT RUN IS A RUN OF THE PROGRAM HALF** (the steps chained). -/
theorem aRun_sound {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    {c : CPU} :
    ∀ (aa : List (Nat → BitVec 8)) {s : AH} {ls : List PLabel} {s' : AH}, aRun Pr Pg h s aa = some (ls, s') →
    ∀ {f : RegFile} {ix : Ix} {mt : Bool}, bndClean ix → f .PC = pcAt h s.k → agree (mPin mt) f →
      (∀ r, uxaXget f r = s.x r) →
      ∃ L q, progRun (PF.anyFab (pstepV2P Pr)) () ⟨c, .pure (), f, none, ix⟩ L q ∧ nsL L = ls ∧
        ∀ l ∈ L, fetchOk Pg.img l
  | [], s, ls, s', hr, f, ix, mt, _, _, _, _ => by
    simp only [aRun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact ⟨[], _, .nil _, rfl, fun l hl => by cases hl⟩
  | a :: aa, s, ls, s', hr, f, ix, mt, hix, hpc, hag, hx => by
    simp only [aRun] at hr
    cases hs : aStep Pr Pg h s a with
    | none => rw [hs] at hr; cases hr
    | some p =>
      obtain ⟨ls1, s1⟩ := p
      rw [hs] at hr
      simp only at hr
      cases hr2 : aRun Pr Pg h s1 aa with
      | none => rw [hr2] at hr; cases hr
      | some r =>
        obtain ⟨ls2, s2⟩ := r
        rw [hr2] at hr
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -⟩ := hr
        obtain ⟨L1, g, ix', h1, hn1, hf1, hcl, hpc1, hag1, hx1⟩ := aStep_sound hP hh (c := c) hs hix hpc hag hx
        obtain ⟨L2, q, h2, hn2, hf2⟩ := aRun_sound hP hh aa hr2 hcl hpc1 hag1 hx1
        refine ⟨L1 ++ L2, q, h1.append h2, by rw [nsL_append, hn1, hn2], fun l hl => ?_⟩
        rcases List.mem_append.1 hl with hl | hl
        · exact hf1 l hl
        · exact hf2 l hl

/-! ## 4. Executions -/

/-- The abstract start of hart `h`. -/
def ah0 (Pg : SProg) (h : Nat) : AH := ⟨0, Pg.gpr h⟩

/-- The computed label stream of hart `h` (answers `aa`). -/
def runH (Pr : BitVec 64 → Bool) (Pg : SProg) (aa : List (List (Nat → BitVec 8))) (h : Nat) : List PLabel :=
  ((aRun Pr Pg h (ah0 Pg h) (aa.getD h [])).map Prod.fst).getD []

/-- The computed label streams. -/
def runsOf (Pr : BitVec 64 → Bool) (Pg : SProg) (aa : List (List (Nat → BitVec 8))) : List (List PLabel) :=
  (List.range Pg.harts.length).map (runH Pr Pg aa)

/-- A label in scope, decided (`S`: the AMO base registers). -/
def labOkB (A : List (Nat × Nat)) (S : List Nat) (l : PLabel) : Bool :=
  l.cmpOk && (match memAcc l with | some p => A.contains p | none => true) &&
  (match regW l with | some rd => !(S.contains rd) | none => true) &&
  (amoSrc l).all fun d => match d with
    | .DReg r => S.contains r
    | .DLdRes => false

theorem labScope_of {A : List (Nat × Nat)} {S : List Nat} {l : PLabel} (h : labOkB A S l = true) :
    LabScope A S l := by
  simp only [labOkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hc, ha⟩, hr⟩, hs⟩ := h
  refine ⟨hc, fun p hp => ?_, fun rd hrd => ?_, fun d hd => ?_⟩
  · rw [hp] at ha; simpa using ha
  · rw [hrd] at hr; simpa using hr
  · have := hs d hd
    cases d with
    | DReg r => exact ⟨r, by simpa using this, rfl⟩
    | DLdRes => cases this

/-- The accesses of streams. -/
def accsOf (Ls : List (List PLabel)) : List (Nat × Nat) := Ls.flatMap (·.filterMap memAcc)

/-- The AMO base registers of a stream. -/
def basesL (L : List PLabel) : List Nat :=
  L.flatMap fun l => (amoSrc l).filterMap fun d => match d with
    | .DReg r => some r
    | .DLdRes => none

/-- **THE EXECUTION CHECK** (decided by the kernel): every hart's abstract run succeeds, the reference accepts the
execution of the computed streams under `g` (`refCoreB`), and every label is in scope. -/
def execB (Pr : BitVec 64 → Bool) (Pg : SProg) (aa : List (List (Nat → BitVec 8))) (g : List EvId) : Bool :=
  ((List.range Pg.harts.length).all fun h => (aRun Pr Pg h (ah0 Pg h) (aa.getD h [])).isSome) &&
  refCoreB (execOf Pg.img (runsOf Pr Pg aa) g) &&
  consistentB (accsOf (runsOf Pr Pg aa)) &&
  (runsOf Pr Pg aa).all fun L => L.all (labOkB (accsOf (runsOf Pr Pg aa)) (basesL L))

/-- Silent labels do not move the builder. -/
theorem foldl_nsL : ∀ (L : List PLabel) (b : BSt), (nsL L).foldl bStep b = L.foldl bStep b
  | [], _ => rfl
  | l :: L, b => by
    rw [nsL_cons, List.foldl_append, List.foldl_cons]
    unfold labL
    cases hs : isSil l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      exact foldl_nsL L _
    · cases l <;> simp only [isSil, Bool.false_eq_true] at hs
      simp only [↓reduceIte, List.foldl_nil]
      exact foldl_nsL L _

theorem evsOf_nsL (L : List PLabel) : evsOf (nsL L) = evsOf L := by
  unfold evsOf; rw [foldl_nsL]

/-- The number of start states is the number of harts. -/
theorem start_length {Pg : SProg} (hP : Pg.wf) : Pg.start.length = Pg.harts.length := by
  simp only [SProg.start, List.length_map, List.length_take, List.length_finRange]
  have := hP.harts
  omega

/-- A label of a stream's non-silent part is a label of the stream. -/
theorem mem_of_mem_nsL {l : PLabel} {L : List PLabel} (h : l ∈ nsL L) : l ∈ L := by
  obtain ⟨l', hl', hl⟩ := List.mem_flatMap.1 h
  unfold labL at hl
  split at hl
  · cases hl
  · rw [List.mem_singleton] at hl; subst hl; exact hl'

/-- **A CONCRETE IN-SCOPE RVWMO EXECUTION OF A PROGRAM** at the reservation predicate `Pr`, from the execution check:
streams of the program whose non-silent labels are the computed ones. -/
theorem exec_ofP {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) (aa : List (List (Nat → BitVec 8)))
    (g : List EvId) (hck : execB Pr Pg aa g = true) :
    ∃ Ls : List (List PLabel), RvwmoExecP Pr Pg.img Pg.start Ls g ∧ InScope Pg.img Ls g ∧
      Ls.map nsL = runsOf Pr Pg aa := by
  simp only [execB, Bool.and_eq_true, List.all_eq_true] at hck
  obtain ⟨⟨⟨hrun, href⟩, hcons⟩, hlab⟩ := hck
  -- one run per hart
  have hex : ∀ h, h < Pg.harts.length → ∃ L : List PLabel,
      (∀ s, Pg.start[h]? = some s → ∃ q, progRun (PF.anyFab (pstepV2P Pr)) () s L q) ∧
      nsL L = runH Pr Pg aa h ∧ ∀ l ∈ L, fetchOk Pg.img l := by
    intro h hh
    have hlt : h < Pg.start.length := by rw [start_length hP]; exact hh
    have hs : Pg.start[h]? = some Pg.start[h] := List.getElem?_eq_getElem hlt
    obtain ⟨-, c, hc, hsc⟩ := Prog.start_get hs
    have hso := hrun h (List.mem_range.2 hh)
    obtain ⟨⟨ls, s'⟩, hr⟩ := Option.isSome_iff_exists.1 hso
    have hpc0 : Pg.file c .PC = pcAt h (ah0 Pg h).k := by rw [Prog.file_pc, hc]; rfl
    have hx0 : ∀ r, uxaXget (Pg.file c) r = (ah0 Pg h).x r := fun r => by rw [Prog.file_gpr, hc]; rfl
    obtain ⟨L, q, hpr, hn, hf⟩ := aRun_sound hP hh (c := c) (aa.getD h []) hr (f := Pg.file c) (ix := ixNone)
      (mt := false) bndClean_none hpc0 (Prog.file_agree Pg c) hx0
    refine ⟨L, fun s hs' => ⟨q, ?_⟩, ?_, hf⟩
    · rw [hs, hsc] at hs'; cases hs'; exact hpr
    · rw [hn]; unfold runH; rw [hr]; rfl
  let Lof : Nat → List PLabel := fun h => if hh : h < Pg.harts.length then Classical.choose (hex h hh) else []
  have hLof : ∀ h (hh : h < Pg.harts.length),
      (∀ s, Pg.start[h]? = some s → ∃ q, progRun (PF.anyFab (pstepV2P Pr)) () s (Lof h) q) ∧
      nsL (Lof h) = runH Pr Pg aa h ∧ ∀ l ∈ Lof h, fetchOk Pg.img l := by
    intro h hh
    simp only [Lof, dif_pos hh]
    exact Classical.choose_spec (hex h hh)
  let Ls := (List.range Pg.harts.length).map Lof
  have hLs : ∀ h L, Ls[h]? = some L → h < Pg.harts.length ∧ L = Lof h := by
    intro h L hL
    simp only [Ls, List.getElem?_map, Option.map_eq_some_iff] at hL
    obtain ⟨h', hh', rfl⟩ := hL
    have hlt : h < Pg.harts.length := by
      have := (List.getElem?_eq_some_iff.1 hh').1; simpa using this
    rw [List.getElem?_range hlt] at hh'
    cases hh'
    exact ⟨hlt, rfl⟩
  have hmap : Ls.map nsL = runsOf Pr Pg aa := by
    simp only [Ls, runsOf, List.map_map]
    apply List.map_congr_left
    intro h hh
    exact (hLof h (List.mem_range.1 hh)).2.1
  have hX : execOf Pg.img Ls g = execOf Pg.img (runsOf Pr Pg aa) g := by
    rw [← hmap]
    simp only [execOf, List.map_map]
    congr 2
    funext L
    exact (evsOf_nsL L).symm
  refine ⟨Ls, ⟨by simp [Ls, start_length hP], fun h s L hs hL => ?_, ?_⟩, ?_, hmap⟩
  · obtain ⟨hh, rfl⟩ := hLs h L hL
    obtain ⟨hq, -, hf⟩ := hLof h hh
    exact ⟨hq s hs, hf⟩
  · rw [hX]; exact refCoreB_sound _ href
  · refine inScope_of_lab (A := accsOf (runsOf Pr Pg aa)) (S := fun h => basesL (runH Pr Pg aa h))
      (consistent_of hcons) fun h L hL l hl => ?_
    obtain ⟨hh, rfl⟩ := hLs h L hL
    rcases mem_nsL hl with hsil | hns
    · cases l <;> first | exact .quiet rfl rfl rfl rfl | cases hsil
    rw [(hLof h hh).2.1] at hns
    have hmem : runH Pr Pg aa h ∈ runsOf Pr Pg aa := List.mem_map.2 ⟨h, List.mem_range.2 hh, rfl⟩
    exact labScope_of (hlab _ hmem l hns)

/-- `exec_ofP` at the model's own reservation predicate (`RvwmoExec`). -/
theorem exec_of {Pg : SProg} (hP : Pg.wf) (aa : List (List (Nat → BitVec 8))) (g : List EvId)
    (hck : execB xr Pg aa g = true) :
    ∃ Ls : List (List PLabel), RvwmoExec Pg.img Pg.start Ls g ∧ InScope Pg.img Ls g ∧
      Ls.map nsL = runsOf xr Pg aa := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofP hP aa g hck
  rw [rvwmoExecP_opaque] at hE
  exact ⟨Ls, hE, hin, hm⟩

/-! ## 5. Every hart ran to its end -/

/-- A fetch at the address `a`. -/
def fetchAt (a : Int) : PLabel → Bool
  | LIFetch b _ => b == a
  | _ => false

/-- **HART `h` RAN TO ITS END**: its stream fetched the end idiom `j .` (at `endPC h`). -/
def ranL (Pg : SProg) (h : Nat) (L : List PLabel) : Prop := ∃ l ∈ L, fetchAt (Pg.endPC h : Int) l = true

/-- Every computed stream fetched its hart's end idiom. -/
def ranB (Pr : BitVec 64 → Bool) (Pg : SProg) (aa : List (List (Nat → BitVec 8))) : Bool :=
  (List.range Pg.harts.length).all fun h => (runH Pr Pg aa h).any (fetchAt (Pg.endPC h : Int))

/-- **NON-VACUITY** (plan §1.8 item 3): an in-scope RVWMO execution of `Pg` in which every hart ran to its end. -/
def ExecRan (Pg : SProg) : Prop :=
  ∃ (Ls : List (List PLabel)) (g : List EvId), RvwmoExec Pg.img Pg.start Ls g ∧ InScope Pg.img Ls g ∧
    ∀ h < Pg.harts.length, ranL Pg h (Ls.getD h [])

/-- `ExecRan` at the reservation predicate `Pr`. -/
def ExecRanP (Pr : BitVec 64 → Bool) (Pg : SProg) : Prop :=
  ∃ (Ls : List (List PLabel)) (g : List EvId), RvwmoExecP Pr Pg.img Pg.start Ls g ∧ InScope Pg.img Ls g ∧
    ∀ h < Pg.harts.length, ranL Pg h (Ls.getD h [])

/-- **MACHINE NON-VACUITY**: at every initial fabric, a valid run of machine v2 over `Pg` in which every hart ran to
its end. -/
def MachRan (Pg : SProg) : Prop :=
  ∀ d0 : DevStates, ∃ (M : List PMsg) (run : PF.PFRun HState DevStates),
    PF.validRun pstepV2 Pg.img d0 Pg.start M run ∧ ∀ h < Pg.harts.length, ranL Pg h ((run.trace h).map (·.1))

/-- `MachRan` at the reservation predicate `Pr` (machine v2 over `pstepV2P Pr`). -/
def MachRanP (Pr : BitVec 64 → Bool) (Pg : SProg) : Prop :=
  ∀ d0 : DevStates, ∃ (M : List PMsg) (run : PF.PFRun HState DevStates),
    PF.validRun (pstepV2P Pr) Pg.img d0 Pg.start M run ∧ ∀ h < Pg.harts.length, ranL Pg h ((run.trace h).map (·.1))

/-- The non-silent labels of hart `h`'s stream are the computed ones. -/
theorem getD_nsL {Ls R : List (List PLabel)} (hm : Ls.map nsL = R) (h : Nat) : nsL (Ls.getD h []) = R.getD h [] := by
  subst hm
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Ls[h]? <;> rfl

private theorem ran_of {Pr : BitVec 64 → Bool} {Pg : SProg} {aa : List (List (Nat → BitVec 8))}
    {Ls : List (List PLabel)} (hm : Ls.map nsL = runsOf Pr Pg aa) (hck : ranB Pr Pg aa = true) :
    ∀ h < Pg.harts.length, ranL Pg h (Ls.getD h []) := by
  intro h hh
  have hr := List.all_eq_true.1 hck h (List.mem_range.2 hh)
  obtain ⟨l, hl, hf⟩ := List.any_eq_true.1 hr
  have hn : nsL (Ls.getD h []) = runH Pr Pg aa h := by
    rw [getD_nsL hm, runsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
    rfl
  exact ⟨l, mem_of_mem_nsL (hn ▸ hl), hf⟩

/-- **THE NON-VACUITY WITNESS** of a program at the reservation predicate `Pr`. -/
theorem exec_ranP {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) (aa : List (List (Nat → BitVec 8)))
    (g : List EvId) (hck : (execB Pr Pg aa g && ranB Pr Pg aa) = true) : ExecRanP Pr Pg := by
  rw [Bool.and_eq_true] at hck
  obtain ⟨Ls, hE, hin, hmap⟩ := exec_ofP hP aa g hck.1
  exact ⟨Ls, g, hE, hin, ran_of hmap hck.2⟩

/-- **THE NON-VACUITY WITNESS** of a program from the execution check and the end check. -/
theorem exec_ran {Pg : SProg} (hP : Pg.wf) (aa : List (List (Nat → BitVec 8))) (g : List EvId)
    (hck : (execB xr Pg aa g && ranB xr Pg aa) = true) : ExecRan Pg := by
  rw [Bool.and_eq_true] at hck
  obtain ⟨Ls, hE, hin, hmap⟩ := exec_of hP aa g hck.1
  exact ⟨Ls, g, hE, hin, ran_of hmap hck.2⟩

theorem fetchAt_erase (a : Int) (l : PLabel) : fetchAt a l.erase = fetchAt a l := by
  cases l <;> rfl

private theorem ran_trace {Pg : SProg} {Ls : List (List PLabel)} {run : PF.PFRun HState DevStates}
    (hT : ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase)
    (hran : ∀ h < Pg.harts.length, ranL Pg h (Ls.getD h [])) :
    ∀ h < Pg.harts.length, ranL Pg h ((run.trace h).map (·.1)) := by
  intro h hh
  obtain ⟨l, hl, hf⟩ := hran h hh
  have hm : l.erase ∈ (run.trace h).map (·.1.erase) := by
    rw [hT h]; exact List.mem_map.2 ⟨l, hl, rfl⟩
  obtain ⟨e, he, hel⟩ := List.mem_map.1 hm
  refine ⟨e.1, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
  rw [← fetchAt_erase, hel, fetchAt_erase]
  exact hf

/-- **MACHINE NON-VACUITY** (plan §1.8 item 3): the witness, fed to `rvwmo_complete_sail`: a valid run of machine v2
over the program in which every hart ran to its end. -/
theorem mach_ran {Pg : SProg} (h : ExecRan Pg) : MachRan Pg := by
  intro d0
  obtain ⟨Ls, g, hE, hin, hran⟩ := h
  obtain ⟨M, run, hv, hT⟩ := Prog.mach_of_exec hE hin d0
  exact ⟨M, run, hv, ran_trace hT hran⟩

/-- **MACHINE NON-VACUITY at the reservation predicate `Pr`** (`rvwmo_completeP`). -/
theorem mach_ranP {Pr : BitVec 64 → Bool} {Pg : SProg} (h : ExecRanP Pr Pg) : MachRanP Pr Pg := by
  intro d0
  obtain ⟨Ls, g, hE, hin, hran⟩ := h
  obtain ⟨run, hv, hT⟩ := rvwmo_completeP (Prog.img_total Pg) (Prog.start_bnd Pg) hE hin d0
  exact ⟨_, run, hv, ran_trace hT hran⟩

theorem isMemL_sil {l : PLabel} (h : isSil l = true) : SailL.isMemL l = false := by
  cases l <;> first | rfl | cases h

theorem loadLike_sil {l : PLabel} (h : isSil l = true) : PF.loadLikeTvs l = none := by
  cases l <;> first | rfl | cases h

theorem filter_nsL {p : PLabel → Bool} (hp : ∀ l, isSil l = true → p l = false) :
    ∀ L : List PLabel, (nsL L).filter p = L.filter p
  | [] => rfl
  | l :: L => by
    rw [nsL_cons, List.filter_append, filter_nsL hp L, List.filter_cons]
    unfold labL
    cases hs : isSil l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]; split <;> rfl
    · simp only [↓reduceIte, List.filter_nil, List.nil_append, hp l hs]; rfl

theorem filterMap_nsL {α : Type} {p : PLabel → Option α} (hp : ∀ l, isSil l = true → p l = none) :
    ∀ L : List PLabel, (nsL L).filterMap p = L.filterMap p
  | [] => rfl
  | l :: L => by
    rw [nsL_cons, List.filterMap_append, filterMap_nsL hp L, List.filterMap_cons]
    unfold labL
    cases hs : isSil l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]; cases p l <;> rfl
    · simp only [↓reduceIte, List.filterMap_nil, List.nil_append, hp l hs]

/-- `doneL` does not see silent labels. -/
theorem doneL_nsL (n : Nat) (L : List PLabel) : Prog.doneL n (nsL L) ↔ Prog.doneL n L := by
  unfold Prog.doneL Prog.memL
  rw [filter_nsL (fun l h => isMemL_sil h)]

/-- `obsL` does not see silent labels. -/
theorem obsL_nsL (L : List PLabel) (k : Nat) : Prog.obsL (nsL L) k = Prog.obsL L k := by
  unfold Prog.obsL
  rw [filterMap_nsL (fun l h => loadLike_sil h)]

/-- The answer bytes of the value `v` (little-endian). -/
def ans (v : Nat) : Nat → BitVec 8 := fun j => BitVec.ofNat 8 (v >>> (8 * j))

/-- No answer (an instruction with no read). -/
def z : Nat → BitVec 8 := fun _ => 0

end Weak.Prom.Cor
