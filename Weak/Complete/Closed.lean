/-
Weak/Complete: **CLOSED RUNS: CONCRETE EXECUTIONS WALKED BY THE KERNEL, AND THE TRAP-PATH WITNESSES**
(notes/progress/I6.md).

A hart is run one model cycle at a time from its CONCRETE start file (`Program.file`, then each walk's own output file:
every register value known), each cycle walked by THE walker `walk` (Walk/Walker.lean) at the model's cycle
`Emit.riscvStepP Pr false` and replayed as a program-half run by `walk_run` (Walk/Run.lean) after the boundary's
`LInstr` (`bnd_instr`).  No class lemma, pin or abstract hart is used (contrast `aRun`, Complete/Exec.lean), so every
instruction the walker walks is admitted, CSR accesses and the TRAP PATH included, except a cycle that does not end
at a clean boundary (`bndCleanB`: an SC, AMOCAS or Zicbom cycle whose end-of-instruction event is pending; closed runs
have no end-of-SC step).  A data access that faults issues no memory request (the model's PMA check throws first,
Mem.lean:264-269, :406-411), Emit has memory labels only at `.memRead`/`.memWrite` (Emit/Step.lean:536-552), and the trap
entry is register reads and writes.  The kernel evaluates the walks (closed files: notes/progress/SailS0.md:152-158).
* §1 `cRun` (one `Cyc` per cycle: its labels and its literal-reading sources), `cRun_sound`;
* §2 `exec_of_hex` (an in-scope RVWMO execution from per-hart runs: the second half of `exec_of`, for any run
  builder), `execC`/`exec_ofC` (its closed-run instance);
* §3 THE LITERAL VIEW `cycLit`, for ADDRESS-FAULT TRAPS: the closed streams with rule 13's literal edge after an
  instruction that trapped on an address fault (the trap's cause: exception code 4, 5, 6, 7, 13 or 15), as a control
  label carrying its address sources (rule 11 then orders exactly the pairs literal rule 13 orders: Spec/Trap.lean
  header).  A view of the same walks, not an emission: nothing runs it.  A failed SC's literal edge is stated at the
  label level only (Spec.Trap);
* §4 the trap-path witnesses on `Program.Lit.trapLb` and `Program.Lit.trapOota` (Program/LitmusTrap.lean): with rule 13 over
  memory operations ([OWN.P6]) RVWMO ALLOWS load buffering through a trap handler over the programs' own Sail streams,
  and, with the trap's CSR writes carrying no dependency, an out-of-thin-air value through `mtval`; so does
  the promise machine (`mach_obsL`).  These are not allowed VERDICTS (herd has no exceptions) but spec weaknesses relative to
  rule 13's literal prose: the literal views of the same streams are FORBIDDEN.  The `_allowed` theorems are
  TRIPWIRES: they become false the day the faulting instruction contributes an ordering (an emission edge or a spec
  event; for trapOota also the day the trap's `mtval` write carries the access's sources) and are then replaced by
  forbidden twins (notes/progress/I6.md).
Scope: M-mode programs from the boot pins; `InScope` is checked for the one execution (`labOkB`, `consistentB`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Allowed
import Weak.Spec.Trap
import Weak.Program.LitmusTrap

namespace Weak.Complete

open MachCSL Weak.PromiseMach Weak.Walk Weak.Emit
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image Dsrc depsAddr)
open Weak.Program (Program)
open Weak.Spec
open PLabel

/-! ## 1. Closed runs -/

/-- `bndClean` (Emit/Inv.lean:158-161), decided. -/
def bndCleanB (ix : Ix) : Bool :=
  (!isSC ix.bits || ix.trapped || ix.scEnd) && ((cboKind ix.bits).isNone || ix.trapped || ix.cmoDone) &&
  (!isAmocas ix.bits || ix.amoRd.isNone || ix.amoWr || ix.wbDone || ix.trapped)

theorem bndClean_of_B {ix : Ix} (h : bndCleanB ix = true) : bndClean ix := by
  simp only [bndCleanB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨or_assoc.1 h1, or_assoc.1 h2, ?_⟩
  rw [← Option.isNone_iff_eq_none]; simpa only [or_assoc] using h3

/-- `fetchOk` (PromiseMach/Run.lean:354-356), decided. -/
def fetchOkB (F : Image) : PLabel → Bool
  | LIFetch base tvs => (List.range tvs.length).all fun j =>
      match F (base + j) with
      | some b => decide ((tvs.getD j (0, 0)).2 = b)
      | none => true
  | _ => true

theorem fetchOk_of_B {F : Image} {l : PLabel} (h : fetchOkB F l = true) : fetchOk F l := by
  cases l <;> try trivial
  rename_i base tvs
  intro j hj hs
  have hj' := List.all_eq_true.1 h j (List.mem_range.2 hj)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  rw [hb] at hj' ⊢
  simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hj'
  rw [hj']

/-- An exception (bit 63 clear) whose code is a failed ADDRESS resolution of an explicit access: load/store/AMO
address-misaligned (4, 6), access fault (5, 7), page fault (13, 15) (the privileged spec's cause table). -/
def addrCause (c : BitVec 64) : Bool := !c.msb && [4, 5, 6, 7, 13, 15].contains c.toNat

/-- The literal-reading sources of a cycle that ended at channel `ix` and file `g`: if the instruction trapped on an
ADDRESS fault, its address sources (`depsAddr`, the `rs1` of a load, store or AMO); else none.  The trap's cause is
the one it wrote: a trap to M-mode writes `mcause`, one delegated to S-mode `scause` (SysControl.lean:768-790), and
the hart is then at the trap's privilege (`cur_privilege`).  A trap at decode (an illegal instruction) or a fetch fault
needs no address and orders nothing (lens-reading §3.1). -/
def afSrcs (ix : Ix) (g : RegFile) : List Dsrc :=
  let c : BitVec 64 := if (g .cur_privilege : Privilege) == .Machine then g .mcause else g .scause
  if ix.trapped && addrCause c then depsAddr (roles ix.bits) else []

/-- One closed cycle: the boundary's `LInstr` and the walk's template instances; and its literal-reading sources. -/
abbrev Cyc := List PLabel × List Dsrc

/-- **A CLOSED RUN** of a hart from the file `f`: one model cycle per answer (no tick, SC outcome `true`), each walked
by THE walker at the closed file it reaches, from a clean boundary to a clean boundary. -/
def cRun (Pr : BitVec 64 → Bool) (F : Image) : List (Nat → BitVec 8) → RegFile → Option (List Cyc)
  | [], _ => some []
  | a :: aa, f =>
    match Walk.walk F (fun _ => a) true f ixNone [] (riscvStepP Pr false) with
    | some (_, tms, g, ix, _, _, _) =>
      if bndCleanB ix then (cRun Pr F aa g).map ((LInstr :: tms.map Complete.inst, afSrcs ix g) :: ·) else none
    | none => none

/-- The labels of closed cycles. -/
def cycL (cs : List Cyc) : List PLabel := cs.flatMap (·.1)

/-- **A CLOSED RUN IS A RUN OF THE PROGRAM HALF** at `step Pr` (any answers, any fabric), from a clean boundary;
its non-silent labels are the cycles' labels. -/
theorem cRun_sound {Pr : BitVec 64 → Bool} {F : Image} (c : CPU) :
    ∀ (aa : List (Nat → BitVec 8)) (f : RegFile) (ix : Ix) {cs : List Cyc}, cRun Pr F aa f = some cs →
      bndClean ix → ∃ L q, progRun (PromiseMach.anyFab (step Pr)) () ⟨c, .pure (), f, none, ix⟩ L q ∧ nsL L = cycL cs
  | [], f, ix, cs, h, _ => by
    simp only [cRun, Option.some.injEq] at h; subst h; exact ⟨[], _, .nil _, rfl⟩
  | a :: aa, f, ix, cs, h, hix => by
    unfold cRun at h
    split at h
    · next x tms g ix' W R la e =>
      split at h
      · next hc =>
        obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨L1, hr1, hn1⟩ := walk_run (P := Pr) (cpu := c) dev0 _ _ _ _ _ _ _ e _ (okL_inst _)
        obtain ⟨L2, q, hr2, hn2⟩ := cRun_sound c aa g ix' h' (bndClean_of_B hc)
        refine ⟨LInstr :: L1 ++ L2, q, ?_, ?_⟩
        · exact (progRun.cons _ _ _ _ _ ⟨dev0, dev0, bnd_instr Pr c f ix dev0 hix⟩ hr1).append hr2
        · rw [nsL_append, nsL_cons, hn1, hn2]; rfl
      · cases h
    · cases h

/-! ## 2. Executions -/

/-- Hart `h`'s CPU (the start's `List.finRange NCPU` order, Program/Program.lean `start`). -/
def cpuOf (h : Nat) : CPU := ⟨h % NCPU, Nat.mod_lt _ (by decide)⟩

theorem cpuOf_eq {h : Nat} {c : CPU} (hc : c.val = h) : cpuOf h = c := by
  subst hc; exact Fin.ext (Nat.mod_eq_of_lt c.isLt)

/-- Hart `h`'s closed run from its start file (answers `aa[h]`). -/
def cRunH (Pr : BitVec 64 → Bool) (Pg : Program) (aa : List (List (Nat → BitVec 8))) (h : Nat) : Option (List Cyc) :=
  cRun Pr Pg.img (aa.getD h []) (Pg.file (cpuOf h))

/-- **THE CLOSED STREAMS** of a program (one per hart; `[]` where a walk fails). -/
def runsC (Pr : BitVec 64 → Bool) (Pg : Program) (aa : List (List (Nat → BitVec 8))) : List (List PLabel) :=
  (List.range Pg.harts.length).map fun h => cycL ((cRunH Pr Pg aa h).getD [])

/-- **THE CLOSED EXECUTION CHECK** (decided by the kernel): every hart's closed run succeeds, every fetch returns the
image's bytes, the reference accepts the execution of the closed streams under `g` (`refCoreB`), and every label is in
scope (`consistentB`, `labOkB`: Complete/Scope.lean:85, Complete/Exec.lean:332-358). -/
def execC (Pr : BitVec 64 → Bool) (Pg : Program) (aa : List (List (Nat → BitVec 8))) (g : List EvId) : Bool :=
  ((List.range Pg.harts.length).all fun h => (cRunH Pr Pg aa h).isSome) &&
  ((runsC Pr Pg aa).all fun L => L.all (fetchOkB Pg.img)) &&
  refCoreB (execOf Pg.img (runsC Pr Pg aa) g) &&
  consistentB (accsOf (runsC Pr Pg aa)) &&
  (runsC Pr Pg aa).all fun L => L.all (labOkB (accsOf (runsC Pr Pg aa)) (basesL L))

/-- **AN IN-SCOPE RVWMO EXECUTION FROM PER-HART RUNS** (the second half of `exec_of`, Complete/Exec.lean:401-461, for any run
builder): if every hart `h` of `Pg` has a program-half run from its start state whose non-silent labels are `rH h` and
whose fetches are faithful, and the reference and the scope checks accept the streams under `g`, they form an in-scope
RVWMO execution at `Pr`. -/
theorem exec_of_hex {Pr : BitVec 64 → Bool} {Pg : Program} (hP : Pg.wf) (rH : Nat → List PLabel) (g : List EvId)
    (hex : ∀ h, h < Pg.harts.length → ∃ L : List PLabel,
      (∀ s, Pg.start[h]? = some s → ∃ q, progRun (PromiseMach.anyFab (step Pr)) () s L q) ∧
      nsL L = rH h ∧ ∀ l ∈ L, fetchOk Pg.img l)
    (href : refCoreB (execOf Pg.img ((List.range Pg.harts.length).map rH) g) = true)
    (hcons : consistentB (accsOf ((List.range Pg.harts.length).map rH)) = true)
    (hlab : ∀ L ∈ (List.range Pg.harts.length).map rH, ∀ l ∈ L,
      labOkB (accsOf ((List.range Pg.harts.length).map rH)) (basesL L) l = true) :
    ∃ Ls : List (List PLabel), RvwmoExec Pr Pg.img Pg.start Ls g ∧ InScope Pg.img Ls g ∧
      Ls.map nsL = (List.range Pg.harts.length).map rH := by
  let Lof : Nat → List PLabel := fun h => if hh : h < Pg.harts.length then Classical.choose (hex h hh) else []
  have hLof : ∀ h (hh : h < Pg.harts.length),
      (∀ s, Pg.start[h]? = some s → ∃ q, progRun (PromiseMach.anyFab (step Pr)) () s (Lof h) q) ∧
      nsL (Lof h) = rH h ∧ ∀ l ∈ Lof h, fetchOk Pg.img l := by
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
  have hmap : Ls.map nsL = (List.range Pg.harts.length).map rH := by
    simp only [Ls, List.map_map]
    apply List.map_congr_left
    intro h hh
    exact (hLof h (List.mem_range.1 hh)).2.1
  have hX : execOf Pg.img Ls g = execOf Pg.img ((List.range Pg.harts.length).map rH) g := by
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
  · refine inScope_of_lab (A := accsOf ((List.range Pg.harts.length).map rH)) (S := fun h => basesL (rH h))
      (consistent_of hcons) fun h L hL l hl => ?_
    obtain ⟨hh, rfl⟩ := hLs h L hL
    rcases mem_nsL hl with hsil | hns
    · cases l <;> first | exact .quiet rfl rfl rfl rfl | cases hsil
    rw [(hLof h hh).2.1] at hns
    have hmem : rH h ∈ (List.range Pg.harts.length).map rH := List.mem_map.2 ⟨h, List.mem_range.2 hh, rfl⟩
    exact labScope_of (hlab _ hmem l hns)

/-- **A CONCRETE IN-SCOPE RVWMO EXECUTION OF A PROGRAM FROM CLOSED RUNS** at the policy `Pr`: streams of the program
whose non-silent labels are the closed streams. -/
theorem exec_ofC {Pr : BitVec 64 → Bool} {Pg : Program} (hP : Pg.wf) (aa : List (List (Nat → BitVec 8)))
    (g : List EvId) (hck : execC Pr Pg aa g = true) :
    ∃ Ls : List (List PLabel), RvwmoExec Pr Pg.img Pg.start Ls g ∧ InScope Pg.img Ls g ∧
      Ls.map nsL = runsC Pr Pg aa := by
  simp only [execC, Bool.and_eq_true, List.all_eq_true] at hck
  obtain ⟨⟨⟨⟨hrun, hfet⟩, href⟩, hcons⟩, hlab⟩ := hck
  refine exec_of_hex hP (fun h => cycL ((cRunH Pr Pg aa h).getD [])) g (fun h hh => ?_) href hcons hlab
  have hlt : h < Pg.start.length := by rw [start_length hP]; exact hh
  have hs : Pg.start[h]? = some Pg.start[h] := List.getElem?_eq_getElem hlt
  obtain ⟨-, c, hc, hsc⟩ := Program.start_get hs
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 (hrun h (List.mem_range.2 hh))
  have hcs' : cRun Pr Pg.img (aa.getD h []) (Pg.file c) = some cs := by rw [← cpuOf_eq hc]; exact hcs
  obtain ⟨L, q, hr, hn⟩ := cRun_sound c (aa.getD h []) (Pg.file c) ixNone hcs' bndClean_none
  have hL : nsL L = cycL ((cRunH Pr Pg aa h).getD []) := by rw [hn, hcs]; rfl
  refine ⟨L, fun s hs' => ⟨q, ?_⟩, hL, fun l hl => ?_⟩
  · rw [hs, hsc] at hs'; cases hs'; exact hr
  · rcases mem_nsL hl with hsil | hns
    · cases l <;> first | trivial | cases hsil
    · have hmem : cycL ((cRunH Pr Pg aa h).getD []) ∈ runsC Pr Pg aa :=
        List.mem_map.2 ⟨h, List.mem_range.2 hh, rfl⟩
      exact fetchOk_of_B (hfet _ hmem l (hL ▸ hns))

/-! ## 3. The literal view (address-fault traps) -/

/-- The literal view of closed cycles: after each cycle with literal-reading sources, a control label carrying them. -/
def cycLit (cs : List Cyc) : List PLabel := cs.flatMap fun c => c.1 ++ (if c.2.isEmpty then [] else [LCtrl c.2])

/-- **THE LITERAL VIEW OF THE CLOSED STREAMS** for ADDRESS-FAULT TRAPS: rule 13 read literally ("some instruction m
… has an address dependency on a", rvwmo.adoc:301-302), counting the trapping instruction as an instruction of the
hart's dynamic stream, its edge fed as a control source (§3 of the header).  A failed SC's literal edge is only at the
label level (Spec.Trap). -/
def runsLit (Pr : BitVec 64 → Bool) (Pg : Program) (aa : List (List (Nat → BitVec 8))) : List (List PLabel) :=
  (List.range Pg.harts.length).map fun h => cycLit ((cRunH Pr Pg aa h).getD [])

end Weak.Complete

namespace Weak.Complete

open Weak.Emit Weak.Litmus Weak.Logic Weak.PromiseMach

open Weak.Spec Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit
open Weak.PromiseMach.PLabel (LInstr)

/-- trapLb's trap-path answers (H0: `csrw`; `lwu` ← 1; the faulting `lb`; the handler `sw`; H1: `lw` ← 1; fence;
`sw`): every instruction of both harts is walked. -/
def trapLbAns : List (List (Nat → BitVec 8)) := [[Complete.z, ans 1, Complete.z, Complete.z], [ans 1, Complete.z, Complete.z]]
/-- Its global memory order (the handler's `sw y`, H1's `lw y`, H1's `sw x`, H0's `lwu x`). -/
def trapLbGmo : List EvId := [(0, 1), (1, 0), (1, 2), (0, 0)]

/-- Every check behind trapLb's three roots, in ONE kernel evaluation of the walks (`trapLb_check`), and the TIE of
Spec.Trap's label-level trap entry to the walk: hart 0's faulting cycle (cycle 2, the `lb`), fetches aside, is `LInstr`
followed by `Spec.rsFault []` without its boundary.  The tie is checked at every build: if the emission's trap labels
change, this fails and `rsFault` is re-derived. -/
def trapLbB (Pr : BitVec 64 → Bool) : Bool :=
  execC Pr trapLb trapLbAns trapLbGmo &&
  obsL ((runsC Pr trapLb trapLbAns).getD 0 []) 0 == some 1 &&
  obsL ((runsC Pr trapLb trapLbAns).getD 1 []) 0 == some 1 &&
  (evsOf ((runsC Pr trapLb trapLbAns).getD 0 [])).map (·.sk.kind) == [.ld, .st] &&
  (runsLit Pr trapLb trapLbAns).map (·.filter fun l => !(l matches .LCtrl ..)) ==
    (runsC Pr trapLb trapLbAns).map (·.filter fun l => !(l matches .LCtrl ..)) &&
  streamForbidB trapLb.img (runsLit Pr trapLb trapLbAns) &&
  (((cRunH Pr trapLb trapLbAns 0).getD []).getD 2 ([], [])).1.filter
      (fun l => !(l matches .LIFetch ..)) == LInstr :: (rsFault []).dropLast

theorem trapLb_check (Pr : BitVec 64 → Bool) : trapLbB Pr = true := by kernel_rfl

/-- **`trapLb_rvwmo_allowed`** (at every reservation policy `Pr`): with rule 13 over MEMORY OPERATIONS
(`Spec.rule13`, [OWN.P6]), RVWMO ALLOWS load buffering through a trap handler over trapLb's own Sail streams (the
closed runs, `runsC`): hart 0's dereference of the `1` it read is a load access fault (address 1 is in no `bootPMA`
region), so it is no event (hart 0's events are its `lwu x` and its handler's `sw y`) and nothing orders `lwu x`
before the handler's `sw y`.  Not an allowed VERDICT (herd has no exceptions): a spec weakness
relative to rule 13's literal prose, under which the witnessed execution is forbidden (`trapLb_literal_forbidden`).
A TRIPWIRE: false the day the faulting instruction contributes an ordering (an emission edge or a spec event); it is
then replaced by its forbidden twin (notes/progress/I6.md). -/
theorem _root_.Weak.Litmus.trapLb_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr trapLb.img trapLb.start Ls g ∧ InScope trapLb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 0 = some 1 ∧
      (evsOf (Ls.getD 0 [])).map (·.sk.kind) = [.ld, .st] ∧
      Ls.map Walk.nsL = runsC Pr trapLb trapLbAns := by
  have hb := trapLb_check Pr
  simp only [trapLbB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hck, h0⟩, h1⟩, hev⟩, -⟩, -⟩, -⟩ := hb
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofC trapLb_wf trapLbAns trapLbGmo hck
  refine ⟨Ls, _, hE, hin, ?_, ?_, ?_, hm⟩
  · rw [← obsL_nsL (Ls.getD 0 []) 0, getD_nsL hm]; exact h0
  · rw [← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm]; exact h1
  · rw [← evsOf_nsL (Ls.getD 0 []), getD_nsL hm]; exact hev

/-- **`trapLb_allowed_mach`** (at every reservation policy `Pr`, every initial fabric): the promise machine allows it too
(`trapLb_rvwmo_allowed` through `mach_obsL`, i.e. `rvwmo_complete_sail`): a valid run over the Sail emission of trapLb in
which hart 0 reads `x = 1` and hart 1 reads `y = 1`.  A TRIPWIRE, as `trapLb_rvwmo_allowed`. -/
theorem _root_.Weak.Litmus.trapLb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates),
      PromiseMach.validRun (Emit.step Pr) trapLb.img d0 trapLb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 1 := by
  obtain ⟨Ls, g, hE, hin, h1, h2, -⟩ := trapLb_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **`trapLb_literal_forbidden`** (at every reservation policy `Pr`): the literal-reading consequence, on the
witnessed execution.  The streams of a real RVWMO execution of trapLb (`Ls`, whose non-silent labels are the closed
streams `runsC`), with rule 13's literal edge added after the faulting dereference (the LITERAL VIEW `runsLit`: a
control label carrying the dereference's address source, Complete.Closed §3), differ from them only in control labels, and
admit NO RVWMO order.  (Each hart's stream is fixed by its load answers, so this is the only execution with trapLb's
outcome: argued, not proved, notes/progress/I6.md §8.) -/
theorem _root_.Weak.Litmus.trapLb_literal_forbidden (Pr : BitVec 64 → Bool) : ∃ Ls : List (List PLabel),
    (∃ g, RvwmoExec Pr trapLb.img trapLb.start Ls g) ∧
    Ls.map Walk.nsL = runsC Pr trapLb trapLbAns ∧
    (runsLit Pr trapLb trapLbAns).map (·.filter fun l => !(l matches .LCtrl ..)) =
      (runsC Pr trapLb trapLbAns).map (·.filter fun l => !(l matches .LCtrl ..)) ∧
    ∀ g, ¬ rvwmoRef (execOf trapLb.img (runsLit Pr trapLb trapLbAns) g) := by
  have hb := trapLb_check Pr
  simp only [trapLbB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hck, -⟩, -⟩, -⟩, hfil⟩, hforb⟩, -⟩ := hb
  obtain ⟨Ls, hE, -, hm⟩ := exec_ofC trapLb_wf trapLbAns trapLbGmo hck
  exact ⟨Ls, ⟨_, hE⟩, hm, hfil, streamForbidB_sound hforb⟩

/-- trapOota's answers (H0: `csrw`; `lwu` ← 42; the faulting `lb`; `csrr`; `sw`; H1: `lw` ← 42; `sw`). -/
def trapOotaAns : List (List (Nat → BitVec 8)) := [[Complete.z, ans 42, Complete.z, Complete.z, Complete.z], [ans 42, Complete.z]]
/-- Its order (H0's `sw y`, H1's `lw y`, H1's `sw x`, H0's `lwu x`). -/
def trapOotaGmo : List EvId := [(0, 1), (1, 0), (1, 1), (0, 0)]

/-- Every check behind trapOota's three roots, and the same tie of `Spec.rsFault []` to hart 0's faulting cycle. -/
def trapOotaB (Pr : BitVec 64 → Bool) : Bool :=
  execC Pr trapOota trapOotaAns trapOotaGmo &&
  obsL ((runsC Pr trapOota trapOotaAns).getD 0 []) 0 == some 42 &&
  obsL ((runsC Pr trapOota trapOotaAns).getD 1 []) 0 == some 42 &&
  (evsOf ((runsC Pr trapOota trapOotaAns).getD 0 [])).map (·.sk.kind) == [.ld, .st] &&
  (runsLit Pr trapOota trapOotaAns).map (·.filter fun l => !(l matches .LCtrl ..)) ==
    (runsC Pr trapOota trapOotaAns).map (·.filter fun l => !(l matches .LCtrl ..)) &&
  streamForbidB trapOota.img (runsLit Pr trapOota trapOotaAns) &&
  (((cRunH Pr trapOota trapOotaAns 0).getD []).getD 2 ([], [])).1.filter
      (fun l => !(l matches .LIFetch ..)) == LInstr :: (rsFault []).dropLast

theorem trapOota_check (Pr : BitVec 64 → Bool) : trapOotaB Pr = true := by kernel_rfl

/-- **`trapOota_rvwmo_allowed`** (at every reservation policy `Pr`, as `trapLb_rvwmo_allowed`): with rule
13 over memory operations ([OWN.P6]) AND the trap's CSR writes carrying no dependency (the trap's `mtval`
write gets no sources, `mtval` is untracked and `csrr rd, mtval` has no source), RVWMO ALLOWS AN OUT-OF-THIN-AIR VALUE
over trapOota's own Sail streams: both harts read 42, which no store writes unless its hart read 42 (cf. `oota42_rvwmo`).
The value flows from hart 0's faulting dereference of the 42 it read through `mtval` to its handler's store.  Not an
allowed verdict: under rule 13's literal reading the witnessed execution is forbidden (`trapOota_literal_forbidden`),
and so it is if the trap's `mtval` write carries the access's sources (notes/progress/I6.md Q3 (b)).  A TRIPWIRE:
false the day the faulting instruction contributes an ordering OR the trap's `mtval` write carries the faulting
access's sources; then replaced by its forbidden twin. -/
theorem _root_.Weak.Litmus.trapOota_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr trapOota.img trapOota.start Ls g ∧ InScope trapOota.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 42 ∧ obsL (Ls.getD 1 []) 0 = some 42 ∧
      (evsOf (Ls.getD 0 [])).map (·.sk.kind) = [.ld, .st] ∧
      Ls.map Walk.nsL = runsC Pr trapOota trapOotaAns := by
  have hb := trapOota_check Pr
  simp only [trapOotaB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hck, h0⟩, h1⟩, hev⟩, -⟩, -⟩, -⟩ := hb
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofC trapOota_wf trapOotaAns trapOotaGmo hck
  refine ⟨Ls, _, hE, hin, ?_, ?_, ?_, hm⟩
  · rw [← obsL_nsL (Ls.getD 0 []) 0, getD_nsL hm]; exact h0
  · rw [← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm]; exact h1
  · rw [← evsOf_nsL (Ls.getD 0 []), getD_nsL hm]; exact hev

/-- **`trapOota_allowed_mach`** (at every reservation policy `Pr`, every initial fabric): the promise machine too
(`trapOota_rvwmo_allowed` through `mach_obsL`).  A TRIPWIRE, as `trapOota_rvwmo_allowed`. -/
theorem _root_.Weak.Litmus.trapOota_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates),
      PromiseMach.validRun (Emit.step Pr) trapOota.img d0 trapOota.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 42 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 42 := by
  obtain ⟨Ls, g, hE, hin, h1, h2, -⟩ := trapOota_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **`trapOota_literal_forbidden`** (at every reservation policy `Pr`): the literal view of a real execution's
streams of trapOota admits no RVWMO order (as `trapLb_literal_forbidden`). -/
theorem _root_.Weak.Litmus.trapOota_literal_forbidden (Pr : BitVec 64 → Bool) : ∃ Ls : List (List PLabel),
    (∃ g, RvwmoExec Pr trapOota.img trapOota.start Ls g) ∧
    Ls.map Walk.nsL = runsC Pr trapOota trapOotaAns ∧
    (runsLit Pr trapOota trapOotaAns).map (·.filter fun l => !(l matches .LCtrl ..)) =
      (runsC Pr trapOota trapOotaAns).map (·.filter fun l => !(l matches .LCtrl ..)) ∧
    ∀ g, ¬ rvwmoRef (execOf trapOota.img (runsLit Pr trapOota trapOotaAns) g) := by
  have hb := trapOota_check Pr
  simp only [trapOotaB, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hck, -⟩, -⟩, -⟩, hfil⟩, hforb⟩, -⟩ := hb
  obtain ⟨Ls, hE, -, hm⟩ := exec_ofC trapOota_wf trapOotaAns trapOotaGmo hck
  exact ⟨Ls, ⟨_, hE⟩, hm, hfil, streamForbidB_sound hforb⟩

end Weak.Complete
