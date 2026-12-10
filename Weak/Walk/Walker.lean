/-
Weak/Walk: **THE WALKER `walk`** (the ONLY walker) and its three structural facts: bind, frame, TRANSFER.

`walk F la sc rs ix wd m` walks the residual Sail computation `m` of ONE hart exactly as the emission's node dispatch
(Emit/Step.lean `Emit.nodeStep`) steps it, and returns the value, the label TEMPLATES of its non-silent events (`Tm`,
Walk/Templates.lean), the final register file and channel, the registers written, the registers READ BEFORE WRITTEN, and
the rest of the load-answer stream:
* a register read / write: the label of Emit/Inv.lean's `rdLab` / `wrLab`, recorded only when it is not `LSilent`;
* a FETCH: answered by the image `F` (Ziccid's frozen text), template `rd n w (LIFetch pa)`;
* a plain RAM LOAD (of at least one byte, as Emit's arm): answered by the head of the load-answer stream `la`
  (SYMBOLIC data in every use);
* a plain RAM STORE: the `Emit.ramWrite` label (undecomposed); a barrier: `Emit.barLabel b`, then its parked half if any
  (FENCE.TSO's `rw,w`, `parkTm`: Emit's hart step emits it next, before anything else);
* every silent event (announce, cache/TLB ops, messages, exception markers): nothing.
* an EXCLUSIVE READ (Emit `Emit.ramRead`'s `akExcl` branch): an LR's `LExLoad` under A-EXAL (`Emit.lrscGuard`:
  aligned to its width, before its instruction's exclusive write), or an AMO's read half `LAmoLd` under A-AMO-rd
  (`Emit.amoRdGuard`: the slot is fresh), which banks `amoRd := (base, the answered bytes)`; answered by the stream `la`;
* an EXCLUSIVE WRITE (Emit `Emit.ramWrite`'s `akExcl` branch): an SC's write under A-EXAL and A-SC (`Emit.lrscGuard`), whose
  outcome is the walker's input `sc` (`LExStore` with `scOk := true` and the answer `.Ok (some true)` if `sc`, else
  `LExFail` with `.Err ()`; `amoWr` set by either), or an AMO's write half `LAmoSt` under A-AMO (`Emit.amoWrGuard`: the
  pending read's base and width, `amoWr`).
`sc` is THE SC OUTCOME input: it is threaded through every arm and is consumed only by the SC write; after it
(`amoWr`) no arm reads it again (`walk_sc_irrel`).  Every arm that emits a memory label
other than the AMO write also checks Emit's A-AMO-adj (`Emit.amoBusy`: no AMO read of this instruction is pending), so that
every walk step IS an emission step (the parked half's step: Walk/Run.lean `walk_inv_park`).
The exclusive arms test the channel only through Emit's guard functions (Emit/Step.lean §3), so each guard's condition on
the channel is written once.  Which arms test `Emit.amoBusy` (those that can emit a label `Emit.amoQuiet` does not let
through) is A-AMO-adj's label side, mirrored here and checked by `walk_run`, which proves `Emit.amoAdj` at every node step
(Walk/Run.lean `amoAdj_of_free`/`amoAdj_of_quiet`); an arm that tested it needlessly could only make walks fail.
Anything outside the classes (MMIO, decomposable accesses, `choose`, `getCycleCount`, raw RAM, a Sail ERROR) or
refused by an emission guard (A-AMO, A-AMO-rd, A-AMO-adj, A-SC, A-EXAL) makes the walk FAIL (`none`): it is never
silently accepted, so a walk that succeeds never passes an error node.

Why a polymorphic walker with reads-before-write: the kernel evaluates a whole Sail cycle in ~0.7 s at a CLOSED
register file, not at a file with a free variable (notes/progress/SailS0.md run 2).  So a cycle is cut (the cycle
at a reservation predicate `P`, `Emit.riscvStepP P tick = cyHeadP P >>= cyTail · tick`, Walk/Cycle.lean): the HEAD is
walked at a closed REPRESENTATIVE file and moved to every file that agrees with it on the registers the head READS
BEFORE WRITING (`walk_transfer`); the short TAIL is walked at a symbolic file directly.
* `walk_bind` — the walk of `m >>= f` is the walk of `m`, then of `f x` from where `m` landed;
* `walk_frame` — registers outside the write list are untouched;
* `walk_transfer` — the walk from a file agreeing on the reads-before-write gives the same templates, value,
  channel, write list, and the same values on the written registers.
* `walk_sc_irrel` — once the instruction's exclusive write happened (`amoWr`), the SC outcome is irrelevant.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Walk.Templates

namespace Weak.Walk

open Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak.PromiseMach (Image Dsrc depsCtrl depsAddr depsVsrc)
open Weak.Emit (eregNum ebarPark ibOfBvn paZ)
open Weak.Emit
open PLabel

/-- A polymorphic walk result: value, templates, file, channel, writes, reads-before-write, rest of the answers. -/
abbrev XRes (X : Type) := X × List Tm × RegFile × Ix × List Register × List Register × LAns

/-- Prepend templates, writes and reads to a walk result (irreducible to the elaborator, so that `split` keeps it
folded; the kernel evaluates it). -/
@[irreducible] def xwrap {X : Type} (ts : List Tm) (wr rd : List Register) : Option (XRes X) → Option (XRes X)
  | some (x, t, f, i, w, r, l) => some (x, ts ++ t, f, i, wr ++ w, rd ++ r, l)
  | none => none

theorem xwrap_some {X : Type} (ts : List Tm) (wr rd : List Register) (x : X) (t : List Tm) (f : RegFile) (i : Ix)
    (w r : List Register) (l : LAns) :
    xwrap ts wr rd (some (x, t, f, i, w, r, l)) = some (x, ts ++ t, f, i, wr ++ w, rd ++ r, l) := by
  unfold xwrap; rfl

theorem xwrap_none {X : Type} (ts : List Tm) (wr rd : List Register) : xwrap ts wr rd (none : Option (XRes X)) = none := by
  unfold xwrap; rfl

theorem xwrap_eq_some {X : Type} {ts : List Tm} {wr rd : List Register} {o : Option (XRes X)} {res : XRes X}
    (h : xwrap ts wr rd o = some res) : ∃ x t f i w r l, o = some (x, t, f, i, w, r, l) ∧
      res = (x, ts ++ t, f, i, wr ++ w, rd ++ r, l) := by
  match o with
  | none => rw [xwrap_none] at h; cases h
  | some (x, t, f, i, w, r, l) => rw [xwrap_some] at h; exact ⟨x, t, f, i, w, r, l, rfl, (Option.some.inj h).symm⟩

/-- A read of `r` is recorded unless `r` was written before. -/
def rdRec (wd : List Register) (r : Register) : List Register := if wd.contains r then [] else [r]

/-- The PARKED FENCE.TSO HALF as a label (Emit `stepHart`'s parked arm, M6): nothing when none is parked. -/
def parkL : Option (Bool × Bool × Bool × Bool) → List PLabel
  | none => []
  | some (pr, pw, sr, sw) => [LFence pr pw sr sw]

/-- Its template. -/
def parkTm (p : Option (Bool × Bool × Bool × Bool)) : List Tm := (parkL p).map Walk.Tm.lab

@[simp] theorem parkTm_none : parkTm none = [] := rfl

/-- **THE WALKER** (see the header; `sc`: the SC outcome, `wd`: the registers written so far). -/
def walk (F : Image) {X : Type} : LAns → Bool → RegFile → Ix → List Register → SailM X → Option (XRes X)
  | la, _, rs, ix, _, .pure x => some (x, [], rs, ix, [], [], la)
  | _, _, _, _, _, .impure (.error _) _ => none
  | la, sc, rs, ix, wd, .impure (.ok o) k =>
    match o, k with
    | .regRead r, k => xwrap (labTm (rdLab ix r)) [] (rdRec wd r) (Walk.walk F la sc rs (rdIx ix r) wd (k (rs r)))
    | .regWrite r v, k =>
      xwrap (labTm (wrLab ix r)) [r] [] (Walk.walk F la sc (rs.set r v) (wrIx ix r) (r :: wd) (k PUnit.unit))
    | .memRead n _ req, k =>
      if devAddr req.pa then none
      else if isTtw req.access_kind then none
      else if amoBusy ix then none
      else if akIfetch req.access_kind then
        match imgWord F (paZ req.pa) n with
        | some w =>
          xwrap [.rd n w (fun tvs => LIFetch (paZ req.pa) tvs)] [] [] (Walk.walk F la sc rs ix wd (k (.Ok (w, none))))
        | none => none
      else if akExcl req.access_kind then
        if isLR ix.bits then
          if lrscGuard ix req.pa n then
            xwrap [.rd n (wordOf (la 0) n) (fun tvs => LExLoad (akAcq req.access_kind) (akStrong req.access_kind)
                (paZ req.pa) tvs (depsAddr (roles ix.bits)))] [] []
              (Walk.walk F la.tl sc rs ix wd (k (.Ok (wordOf (la 0) n, none))))
          else none
        else if amoRdGuard ix then
          xwrap [.rd n (wordOf (la 0) n) (fun tvs => LAmoLd (akAcq req.access_kind) (paZ req.pa) tvs
              (depsAddr (roles ix.bits)))] [] []
            (Walk.walk F la.tl sc rs { ix with amoRd := some (paZ req.pa, (List.range n).map (la 0)) } wd
              (k (.Ok (wordOf (la 0) n, none))))
        else none
      else if Emit.splittable ix.bits n then none
      else if n = 0 then none
      else if ix.racc.isEmpty then
        xwrap [.rd n (wordOf (la 0) n) (fun tvs => LLoad (akAcq req.access_kind) (akStrong req.access_kind)
            (paZ req.pa + ix.racc.length) tvs (depsAddr (roles ix.bits)))] [] []
          (Walk.walk F la.tl sc rs { ix with racc := [] } wd (k (.Ok (wordOf (la 0) n, none))))
      else none
    | .memWrite n _ req, k =>
      match req.value with
      | none => none
      | some v =>
        if devAddr req.pa then none
        else if n = 0 then none
        else if akExcl req.access_kind then
          if isSC ix.bits then
            if !lrscGuard ix req.pa n || amoBusy ix then none
            else if sc then
              xwrap [.lab (LExStore (akStrong req.access_kind) (akRel req.access_kind) (paZ req.pa)
                  (Weak.Emit.wbytes n v) (depsAddr (roles ix.bits)) (depsVsrc (roles ix.bits)))] [] []
                (Walk.walk F la sc rs { ix with scOk := true, amoWr := true } wd (k (.Ok (some true))))
            else
              xwrap [.lab LExFail] [] [] (Walk.walk F la sc rs { ix with amoWr := true } wd (k (.Err ())))
          else if amoWrGuard ix req.pa n then
            xwrap [.lab (LAmoSt (akAcq req.access_kind) (paZ req.pa) (Weak.Emit.wbytes n v)
                (depsAddr (roles ix.bits)) (depsVsrc (roles ix.bits)))] [] []
              (Walk.walk F la sc rs { ix with amoWr := true } wd (k (.Ok (some true))))
          else none
        else if amoBusy ix then none
        else if Emit.splittable ix.bits n then none
        else if ix.woff = 0 then
          xwrap [.lab (LStore (akStrong req.access_kind) (akRel req.access_kind) (paZ req.pa + ix.woff)
              (((Weak.Emit.wbytes n v).drop ix.woff).take n) (depsAddr (roles ix.bits))
              (depsVsrc (roles ix.bits)))] [] []
            (Walk.walk F la sc rs { ix with woff := 0 } wd (k (.Ok (some true))))
        else none
    | .barrier b, k =>
      if amoBusy ix then none else xwrap (labTm (barLabel b) ++ parkTm (ebarPark b)) [] [] (Walk.walk F la sc rs ix wd (k ()))
    | .instrAnnounce _ w, k => Walk.walk F la sc rs { ix with bits := some (ibOfBvn w) } wd (k ())
    | .branchAnnounce _ _, k => Walk.walk F la sc rs ix wd (k ())
    | .cacheOp _, k => Walk.walk F la sc rs ix wd (k ())
    | .tlbi _, k => Walk.walk F la sc rs ix wd (k ())
    | .takeException _, k => Walk.walk F la sc rs { ix with trapped := true } wd (k ())
    | .returnException _, k => Walk.walk F la sc rs ix wd (k ())
    | .translationStart _, k => Walk.walk F la sc rs ix wd (k ())
    | .translationEnd _, k => Walk.walk F la sc rs ix wd (k ())
    | .cycleCount, k => Walk.walk F la sc rs ix wd (k ())
    | .message _, k => Walk.walk F la sc rs ix wd (k ())
    | .getCycleCount, _ => none
    | .choose _, _ => none
    | .readRam .., _ => none
    | .writeRam .., _ => none

/-! ## Bind -/

theorem xwrap_xwrap {X : Type} (ts ts' : List Tm) (wr wr' rd rd' : List Register) (o : Option (XRes X)) :
    xwrap ts wr rd (xwrap ts' wr' rd' o) = xwrap (ts ++ ts') (wr ++ wr') (rd ++ rd') o := by
  match o with
  | none => simp only [xwrap_none]
  | some (x, t, f, i, w, r, l) => simp only [xwrap_some, List.append_assoc]

/-- The continuation of a bind. -/
def xcont {X Y : Type} (F : Image) (sc : Bool) (wd : List Register) (f : X → SailM Y) :
    Option (XRes X) → Option (XRes Y)
  | some (x, t, rs, ix, w, r, la) => xwrap t w r (walk F la sc rs ix (w.reverse ++ wd) (f x))
  | none => none

theorem xcont_xwrap {X Y : Type} (F : Image) (sc : Bool) (wd : List Register) (f : X → SailM Y) (ts : List Tm)
    (rd : List Register) (o : Option (XRes X)) :
    xcont F sc wd f (xwrap ts [] rd o) = xwrap ts [] rd (xcont F sc wd f o) := by
  match o with
  | none => simp only [xwrap_none, xcont]
  | some (x, t, rs, ix, w, r, la) => simp only [xwrap_some, xcont, xwrap_xwrap, List.nil_append]

theorem xcont_xwrap_w {X Y : Type} (F : Image) (sc : Bool) (wd : List Register) (f : X → SailM Y) (ts : List Tm)
    (r0 : Register) (o : Option (XRes X)) :
    xwrap ts [r0] [] (xcont F sc (r0 :: wd) f o) = xcont F sc wd f (xwrap ts [r0] [] o) := by
  match o with
  | none => simp only [xwrap_none, xcont]
  | some (x, t, rs, ix, w, r, la) =>
    simp only [xwrap_some, xcont, xwrap_xwrap, List.nil_append, List.singleton_append, List.reverse_cons,
      List.append_assoc]

theorem xwrap_nil {X : Type} (o : Option (XRes X)) : xwrap [] [] [] o = o := by
  match o with
  | none => rw [xwrap_none]
  | some (x, t, f, i, w, r, l) => rw [xwrap_some]; rfl

/-- **BIND**: the walk of `m >>= f` is the walk of `m`, then the walk of `f x` from where `m` landed. -/
theorem walk_bind (F : Image) {X Y : Type} (f : X → SailM Y) : ∀ (m : SailM X) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register),
    walk F la sc rs ix wd (m >>= f) = xcont F sc wd f (walk F la sc rs ix wd m) := by
  intro m
  induction m with
  | pure x =>
    intro la sc rs ix wd
    show walk F la sc rs ix wd (f x) = xwrap [] [] [] (walk F la sc rs ix ([].reverse ++ wd) (f x))
    rw [xwrap_nil]; rfl
  | impure call k ih =>
    intro la sc rs ix wd
    cases call with
    | error e => rfl
    | ok o =>
      show walk F la sc rs ix wd (FreeM.impure (.ok o) (fun r => k r >>= f)) = _
      cases o <;> simp only [walk, ih]
      all_goals first
        | (rw [xcont_xwrap]; done)
        | (rw [xcont_xwrap_w]; done)
        | rfl
        | skip
      all_goals
        repeat' split
        all_goals first
          | rfl
          | (rw [xcont_xwrap]; done)
          | (simp_all; done)
          | skip

/-! ## Frame and transfer -/

theorem set_agree {f1 f2 : RegFile} {r r' : Register} (v : RegisterType r) (h : r' = r ∨ f1 r' = f2 r') :
    f1.set r v r' = f2.set r v r' := by
  by_cases e : r' = r
  · subst e; simp only [RegFile.set_same]
  · rw [RegFile.set_other _ _ _ _ e, RegFile.set_other _ _ _ _ e]; exact h.resolve_left e

/-- **THE FRAME** of `walk`. -/
theorem walk_frame (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix)
    (wd : List Register) (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns),
    walk F la sc rs ix wd m = some (x, t, g, i, w, rd, l) → ∀ r, r ∉ w → g r = rs r := by
  intro m
  induction m with
  | pure x => intro la sc rs ix wd x' t g i w rd l h r _; simp only [walk, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2.2.1]
  | impure call k ih =>
    intro la sc rs ix wd x t g i w rd l h r hr
    cases call with
    | error e => simp [walk] at h
    | ok o =>
      cases o <;> simp only [walk] at h
      all_goals
        repeat' (split at h)
        all_goals first
          | cases h
          | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h r hr
          | (obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
             simp only [Prod.mk.injEq] at e
             obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
             first
               | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h1 r (by simpa using hr)
               | (rename_i r0 _
                  have hne : r ≠ r0 := fun e => hr (by simp [e])
                  rw [ih _ _ _ _ _ _ _ _ _ _ _ _ _ h1 r (fun hm => hr (by simp [hm]))]
                  exact RegFile.set_other _ _ _ _ hne))

theorem xwrap_tr {X : Type} {o1 o2 : Option (XRes X)} {ts : List Tm} {f1 f2 : RegFile} {wd : List Register}
    {x : X} {t : List Tm} {g1 : RegFile} {i : Ix} {w rd : List Register} {l : LAns}
    (h : xwrap ts [] [] o1 = some (x, t, g1, i, w, rd, l)) (hrd : ∀ r ∈ rd, f1 r = f2 r)
    (hih : ∀ x' t' g' i' w' r' l', o1 = some (x', t', g', i', w', r', l') → (∀ r ∈ r', f1 r = f2 r) →
      ∃ g2, o2 = some (x', t', g2, i', w', r', l') ∧ ∀ r, r ∈ w' ∨ r ∈ wd → g2 r = g' r) :
    ∃ g2, xwrap ts [] [] o2 = some (x, t, g2, i, w, rd, l) ∧ ∀ r, r ∈ w ∨ r ∈ wd → g2 r = g1 r := by
  obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨g2, e2, hg⟩ := hih _ _ _ _ _ _ _ h1 (fun r hr => hrd r (by simpa using hr))
  exact ⟨g2, by rw [e2, xwrap_some] <;> rfl, by simpa using hg⟩

/-- **THE TRANSFER**: a walk from `f1` is also a walk from every `f2` that agrees with `f1` on the walk's
reads-before-write (and on the registers written before, `wd`): same value, templates, channel, write and read
lists, rest of the answers, and the same final values on the written registers. -/
theorem walk_transfer (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (sc : Bool) (f1 f2 : RegFile) (ix : Ix)
    (wd : List Register) (x : X) (t : List Tm) (g1 : RegFile) (i : Ix) (w rd : List Register) (l : LAns),
    walk F la sc f1 ix wd m = some (x, t, g1, i, w, rd, l) → (∀ r ∈ rd, f1 r = f2 r) → (∀ r ∈ wd, f1 r = f2 r) →
    ∃ g2, walk F la sc f2 ix wd m = some (x, t, g2, i, w, rd, l) ∧ ∀ r, r ∈ w ∨ r ∈ wd → g2 r = g1 r := by
  intro m
  induction m with
  | pure x =>
    intro la sc f1 f2 ix wd x' t g1 i w rd l h _ hwd
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨f2, rfl, fun r hr => ?_⟩
    rcases hr with hr | hr
    · cases hr
    · exact (hwd r hr).symm
  | impure call k ih =>
    intro la sc f1 f2 ix wd x t g1 i w rd l h hrd hwd
    cases call with
    | error e => simp [walk] at h
    | ok o =>
      cases o with
      | regRead r =>
        simp only [walk] at h ⊢
        obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        have hr : f1 r = f2 r := by
          by_cases hc : wd.contains r = true
          · exact hwd r (by simpa using hc)
          · apply hrd r
            apply List.mem_append_left
            rw [show rdRec wd r = [r] by simp only [rdRec, hc, Bool.false_eq_true, ↓reduceIte]]
            exact List.mem_singleton_self r
        obtain ⟨g2, e2, hg⟩ := ih (f1 r) la sc f1 f2 _ wd _ _ _ _ _ _ _ h1
          (fun r0 h0 => hrd r0 (List.mem_append_right _ h0)) hwd
        refine ⟨g2, ?_, hg⟩
        rw [← hr, e2, xwrap_some] <;> rfl
      | regWrite r v =>
        simp only [walk] at h ⊢
        obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        obtain ⟨g2, e2, hg⟩ := ih PUnit.unit la sc (f1.set r v) (f2.set r v) _ (r :: wd) _ _ _ _ _ _ _ h1
          (fun r0 h0 => set_agree v (.inr (hrd r0 (by simpa using h0))))
          (fun r0 h0 => set_agree v (by
            rcases List.mem_cons.1 h0 with h0 | h0
            · exact .inl h0
            · exact .inr (hwd r0 h0)))
        refine ⟨g2, by rw [e2, xwrap_some] <;> rfl, fun r0 h0 => hg r0 ?_⟩
        simp only [List.singleton_append, List.mem_cons] at h0
        rcases h0 with (h0 | h0) | h0
        · exact .inr (List.mem_cons.2 (.inl h0))
        · exact .inl h0
        · exact .inr (List.mem_cons_of_mem _ h0)
      | memRead n va req =>
        simp only [walk] at h ⊢
        cases c1 : devAddr req.pa with
        | true => simp only [c1, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c2 : isTtw req.access_kind with
        | true => simp only [c2, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases cb : amoBusy ix with
        | true => simp only [cb, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [cb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c3 : akIfetch req.access_kind with
        | true =>
          simp only [c3, ↓reduceIte] at h ⊢
          cases hiw : imgWord F (paZ req.pa) n with
          | none => simp only [hiw, reduceCtorEq] at h
          | some wd0 =>
            simp only [hiw] at h ⊢
            exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
        | false =>
        simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c4 : akExcl req.access_kind with
        | true =>
          simp only [c4, ↓reduceIte] at h ⊢
          cases cl : isLR ix.bits with
          | true =>
            simp only [cl, ↓reduceIte] at h ⊢
            cases cg : lrscGuard ix req.pa n with
            | false => simp only [cg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
            | true =>
              simp only [cg, ↓reduceIte] at h ⊢
              exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
          | false =>
          simp only [cl, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases ca : amoRdGuard ix with
          | false => simp only [ca, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
          | true =>
            simp only [ca, ↓reduceIte] at h ⊢
            exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
        | false =>
        simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c5 : splittable ix.bits n with
        | true => simp only [c5, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c5, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases cn : n = 0
        · simp only [cn, ↓reduceIte, reduceCtorEq] at h
        simp only [cn, ↓reduceIte] at h ⊢
        cases c6 : ix.racc.isEmpty with
        | false => simp only [c6, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
        | true =>
        simp only [c6, ↓reduceIte] at h ⊢
        exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
      | memWrite n va req =>
        simp only [walk] at h ⊢
        cases hv : req.value with
        | none => simp only [hv, reduceCtorEq] at h
        | some v =>
        simp only [hv] at h ⊢
        cases c1 : devAddr req.pa with
        | true => simp only [c1, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases c2 : n = 0
        · simp only [c2, ↓reduceIte, reduceCtorEq] at h
        simp only [c2, ↓reduceIte] at h ⊢
        cases c4 : akExcl req.access_kind with
        | true =>
          simp only [c4, ↓reduceIte] at h ⊢
          cases cs : isSC ix.bits with
          | true =>
            simp only [cs, ↓reduceIte] at h ⊢
            cases cw : (!lrscGuard ix req.pa n || amoBusy ix) with
            | true => simp only [cw, ↓reduceIte, reduceCtorEq] at h
            | false =>
            simp only [cw, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases sc with
            | true =>
              simp only [↓reduceIte] at h ⊢
              exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ true f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ false f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
          | false =>
          simp only [cs, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases cg : amoWrGuard ix req.pa n with
          | false => simp only [cg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
          | true =>
            simp only [cg, ↓reduceIte] at h ⊢
            exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
        | false =>
        simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases cb : amoBusy ix with
        | true => simp only [cb, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [cb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c5 : splittable ix.bits n with
        | true => simp only [c5, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c5, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases c6 : ix.woff = 0
        · simp only [c6, ↓reduceIte] at h ⊢
          obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
          obtain ⟨g2, e2, hg⟩ := ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 (by simpa using hrd) hwd
          exact ⟨g2, by rw [e2, xwrap_some] <;> rfl, by simpa using hg⟩
        · simp only [c6, ↓reduceIte, reduceCtorEq] at h
      | barrier b =>
        simp only [walk] at h ⊢
        cases cb : amoBusy ix with
        | true => simp only [cb, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [cb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        obtain ⟨g2, e2, hg⟩ := ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 (by simpa using hrd) hwd
        exact ⟨g2, by rw [e2, xwrap_some] <;> rfl, by simpa using hg⟩
      | getCycleCount => simp [walk] at h
      | choose _ => simp [walk] at h
      | readRam _ _ _ => simp [walk] at h
      | writeRam _ _ _ _ => simp [walk] at h
      | cacheOp c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | tlbi c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | translationStart c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | translationEnd c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | takeException c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | returnException c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | cycleCount =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | message c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | instrAnnounce n c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | branchAnnounce n c =>
        simp only [walk] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd

/-! ## The SC outcome is consumed once -/

theorem rdIx_amoWr (ix : Ix) (r : Register) : (rdIx ix r).amoWr = ix.amoWr := by
  unfold rdIx; split <;> rfl

theorem wrIx_amoWr (ix : Ix) (r : Register) : (wrIx ix r).amoWr = ix.amoWr := rfl

/-- **THE SC OUTCOME IS IRRELEVANT** once the instruction's exclusive write happened (`amoWr`, A-SC): no arm reads
`sc` again (a second SC write, or any AMO write, is refused). -/
theorem walk_sc_irrel (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (sc sc' : Bool) (rs : RegFile) (ix : Ix)
    (wd : List Register), ix.amoWr = true → walk F la sc rs ix wd m = walk F la sc' rs ix wd m := by
  intro m
  induction m with
  | pure x => intro la sc sc' rs ix wd _; rfl
  | impure call k ih =>
    intro la sc sc' rs ix wd hw
    cases call with
    | error e => rfl
    | ok o =>
      have ih' : ∀ a la rs ix wd, ix.amoWr = true → walk F la sc rs ix wd (k a) = walk F la sc' rs ix wd (k a) :=
        fun a la rs ix wd h => ih a la sc sc' rs ix wd h
      cases o <;> simp only [walk, hw, rdIx_amoWr, wrIx_amoWr, lrscGuard, amoRdGuard, Bool.not_false, Bool.true_or,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih']

/-- The answered bytes of `answers n w tvs` are the bytes of `w` (the slot an AMO read banks). -/
theorem answers_snd {n : Nat} {w : BitVec (8 * n)} {tvs : List (Nat × BitVec 8)} (h : answers n w tvs) :
    tvs.map Prod.snd = (List.range n).map (fun j => nthByte w j) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · rw [h.2 j hj]; simp [hj]
  · rw [List.getElem?_eq_none (by simp [h.1]; omega), List.getElem?_eq_none (by simp; omega)]

end Weak.Walk
