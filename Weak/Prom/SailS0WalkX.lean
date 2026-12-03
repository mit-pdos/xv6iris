/-
Weak/Prom: **THE WALKER `wkX`** (plan of record rev 2 §1.2: the ONLY walker; spike S-0 run 2, brief item (2)) and its
three structural facts: bind, frame, TRANSFER.

`wkX F la sc rs ix wd m` walks the residual Sail computation `m` of ONE hart exactly as emission v2's node dispatch
(Emit.lean `hnodeStep`) steps it, and returns the value, the label TEMPLATES of its non-silent events (`Tm`,
SailS0Walk.lean), the final register file and channel, the registers written, the registers READ BEFORE WRITTEN, and
the rest of the load-answer stream:
* a register read / write: the label of PInv.lean's `rdLab` / `wrLab`, recorded only when it is not `LSilent`;
* a FETCH: answered by the image `F` (Ziccid's frozen text), template `rd n w (LIFetch pa)`;
* a plain RAM LOAD: answered by the head of the load-answer stream `la` (SYMBOLIC data in every use);
* a plain RAM STORE: the `ramWrite` label (undecomposed); a barrier without a parked half: `barLabel b`;
* every silent event (announce, cache/TLB ops, messages, exception markers): nothing.
`sc` is THE SC OUTCOME input (plan §1.2 `KStepX`): it is threaded through every arm and is consumed only by the
exclusive-write SC arm (lane A1b); every exclusive access is still refused here.  Anything outside the classes
(MMIO, exclusive/AMO accesses, decomposable accesses, FENCE.TSO's parked half, `choose`, `getCycleCount`, raw RAM,
a Sail ERROR) makes the walk FAIL (`none`): it is never silently accepted, so a walk that succeeds never passes an
error node.

Why a polymorphic walker with reads-before-write: the kernel evaluates a whole Sail cycle in ~0.7 s at a CLOSED
register file, not at a file with a free variable (notes/progress/SailS0.md run 2).  So a cycle is cut
(`riscvStep tick = cyHead >>= cyTail tick`, SailCyc.lean): the HEAD is walked at a closed REPRESENTATIVE file and
moved to every file that agrees with it on the registers the head READS BEFORE WRITING (`wkX_transfer`); the short
TAIL is walked at a symbolic file directly.
* `wkX_bind` — the walk of `m >>= f` is the walk of `m`, then of `f x` from where `m` landed;
* `wkX_frame` — registers outside the write list are untouched;
* `wkX_transfer` — the walk from a file agreeing on the reads-before-write gives the same templates, value,
  channel, write list, and the same values on the written registers.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Walk

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image Dsrc depsCtrl depsAddr depsVsrc eregNum ebarPark ibOfBvn paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL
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

/-- **THE WALKER** (see the header; `sc`: the SC outcome, `wd`: the registers written so far). -/
def wkX (F : Image) {X : Type} : LAns → Bool → RegFile → Ix → List Register → SailM X → Option (XRes X)
  | la, _, rs, ix, _, .pure x => some (x, [], rs, ix, [], [], la)
  | _, _, _, _, _, .impure (.error _) _ => none
  | la, sc, rs, ix, wd, .impure (.ok o) k =>
    match o, k with
    | .regRead r, k => xwrap (labTm (rdLab ix r)) [] (rdRec wd r) (wkX F la sc rs (rdIx ix r) wd (k (rs r)))
    | .regWrite r v, k =>
      xwrap (labTm (wrLab ix r)) [r] [] (wkX F la sc (rs.set r v) (wrIx ix r) (r :: wd) (k PUnit.unit))
    | .memRead n _ req, k =>
      if devAddr req.pa then none
      else if isTtw req.access_kind then none
      else if akIfetch req.access_kind then
        match imgWord F (paZ req.pa) n with
        | some w =>
          xwrap [.rd n w (fun tvs => LIFetch (paZ req.pa) tvs)] [] [] (wkX F la sc rs ix wd (k (.Ok (w, none))))
        | none => none
      else if akExcl req.access_kind then none
      else if splittable ix.bits n then none
      else if ix.racc.isEmpty then
        xwrap [.rd n (wordOf (la 0) n) (fun tvs => LLoad (akAcq req.access_kind) (akStrong req.access_kind)
            (paZ req.pa + ix.racc.length) tvs (depsAddr (v2Roles ix.bits)))] [] []
          (wkX F la.tl sc rs { ix with racc := [] } wd (k (.Ok (wordOf (la 0) n, none))))
      else none
    | .memWrite n _ req, k =>
      match req.value with
      | none => none
      | some v =>
        if devAddr req.pa then none
        else if n = 0 then none
        else if akExcl req.access_kind then none
        else if splittable ix.bits n then none
        else if ix.woff = 0 then
          xwrap [.lab (LStore (akStrong req.access_kind) (akRel req.access_kind) (paZ req.pa + ix.woff)
              (((Weak.WeakInterpProj.wbytes n v).drop ix.woff).take n) (depsAddr (v2Roles ix.bits))
              (depsVsrc (v2Roles ix.bits)))] [] []
            (wkX F la sc rs { ix with woff := 0 } wd (k (.Ok (some true))))
        else none
    | .barrier b, k =>
      match ebarPark b with
      | none => xwrap (labTm (barLabel b)) [] [] (wkX F la sc rs ix wd (k ()))
      | some _ => none
    | .instrAnnounce _ w, k => wkX F la sc rs { ix with bits := some (ibOfBvn w) } wd (k ())
    | .branchAnnounce _ _, k => wkX F la sc rs ix wd (k ())
    | .cacheOp _, k => wkX F la sc rs ix wd (k ())
    | .tlbi _, k => wkX F la sc rs ix wd (k ())
    | .takeException _, k => wkX F la sc rs { ix with trapped := true } wd (k ())
    | .returnException _, k => wkX F la sc rs ix wd (k ())
    | .translationStart _, k => wkX F la sc rs ix wd (k ())
    | .translationEnd _, k => wkX F la sc rs ix wd (k ())
    | .cycleCount, k => wkX F la sc rs ix wd (k ())
    | .message _, k => wkX F la sc rs ix wd (k ())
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
  | some (x, t, rs, ix, w, r, la) => xwrap t w r (wkX F la sc rs ix (w.reverse ++ wd) (f x))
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
theorem wkX_bind (F : Image) {X Y : Type} (f : X → SailM Y) : ∀ (m : SailM X) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register),
    wkX F la sc rs ix wd (m >>= f) = xcont F sc wd f (wkX F la sc rs ix wd m) := by
  intro m
  induction m with
  | pure x =>
    intro la sc rs ix wd
    show wkX F la sc rs ix wd (f x) = xwrap [] [] [] (wkX F la sc rs ix ([].reverse ++ wd) (f x))
    rw [xwrap_nil]; rfl
  | impure call k ih =>
    intro la sc rs ix wd
    cases call with
    | error e => rfl
    | ok o =>
      show wkX F la sc rs ix wd (FreeM.impure (.ok o) (fun r => k r >>= f)) = _
      cases o <;> simp only [wkX, ih]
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

/-- **THE FRAME** of `wkX`. -/
theorem wkX_frame (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix)
    (wd : List Register) (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns),
    wkX F la sc rs ix wd m = some (x, t, g, i, w, rd, l) → ∀ r, r ∉ w → g r = rs r := by
  intro m
  induction m with
  | pure x => intro la sc rs ix wd x' t g i w rd l h r _; simp only [wkX, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2.2.1]
  | impure call k ih =>
    intro la sc rs ix wd x t g i w rd l h r hr
    cases call with
    | error e => simp [wkX] at h
    | ok o =>
      cases o <;> simp only [wkX] at h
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
theorem wkX_transfer (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (sc : Bool) (f1 f2 : RegFile) (ix : Ix)
    (wd : List Register) (x : X) (t : List Tm) (g1 : RegFile) (i : Ix) (w rd : List Register) (l : LAns),
    wkX F la sc f1 ix wd m = some (x, t, g1, i, w, rd, l) → (∀ r ∈ rd, f1 r = f2 r) → (∀ r ∈ wd, f1 r = f2 r) →
    ∃ g2, wkX F la sc f2 ix wd m = some (x, t, g2, i, w, rd, l) ∧ ∀ r, r ∈ w ∨ r ∈ wd → g2 r = g1 r := by
  intro m
  induction m with
  | pure x =>
    intro la sc f1 f2 ix wd x' t g1 i w rd l h _ hwd
    simp only [wkX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨f2, rfl, fun r hr => ?_⟩
    rcases hr with hr | hr
    · cases hr
    · exact (hwd r hr).symm
  | impure call k ih =>
    intro la sc f1 f2 ix wd x t g1 i w rd l h hrd hwd
    cases call with
    | error e => simp [wkX] at h
    | ok o =>
      cases o with
      | regRead r =>
        simp only [wkX] at h ⊢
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
        simp only [wkX] at h ⊢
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
        simp only [wkX] at h ⊢
        cases c1 : devAddr req.pa with
        | true => simp only [c1, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c2 : isTtw req.access_kind with
        | true => simp only [c2, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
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
        | true => simp only [c4, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c5 : splittable ix.bits n with
        | true => simp only [c5, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c5, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases c6 : ix.racc.isEmpty with
        | false => simp only [c6, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
        | true =>
        simp only [c6, ↓reduceIte] at h ⊢
        exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
      | memWrite n va req =>
        simp only [wkX] at h ⊢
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
        | true => simp only [c4, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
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
        simp only [wkX] at h ⊢
        cases hb : ebarPark b with
        | some _ => simp only [hb, reduceCtorEq] at h
        | none =>
          simp only [hb] at h ⊢
          obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
          obtain ⟨g2, e2, hg⟩ := ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h1 (by simpa using hrd) hwd
          exact ⟨g2, by rw [e2, xwrap_some] <;> rfl, by simpa using hg⟩
      | getCycleCount => simp [wkX] at h
      | choose _ => simp [wkX] at h
      | readRam _ _ _ => simp [wkX] at h
      | writeRam _ _ _ _ => simp [wkX] at h
      | cacheOp c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | tlbi c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | translationStart c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | translationEnd c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | takeException c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | returnException c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | cycleCount =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | message c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | instrAnnounce n c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | branchAnnounce n c =>
        simp only [wkX] at h ⊢
        exact ih _ _ sc f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd

end Weak.Prom.SailS0
