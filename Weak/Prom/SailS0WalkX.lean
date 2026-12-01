/-
Weak/Prom: **spike S-0 run 2, the polymorphic walker `wkX`: bind, frame, TRANSFER** (brief item (2)).

Why: the kernel evaluates a whole Sail cycle in ~0.7 s at a CLOSED register file, but not at a file with a free
variable (the walk carries the file through the fetch's PMP scan and the decoder; with a free variable no
intermediate result is shared and the check does not finish in 400 s — measured, notes/progress/SailS0.md run 2).  So a
cycle is cut (`riscvStep tick = cyHead >>= cyTail tick`, SailS0Emit.lean): the HEAD (prelude, dispatch, fetch,
decode, execute) is walked at a closed REPRESENTATIVE file and moved to every file that agrees with it on the
registers the head READS BEFORE WRITING (`wkX_transfer`); the short TAIL (`tick_pc`, `minstret`, the clock tick)
is walked at a symbolic file directly (cheap).
* `wkX` = `wk` (SailS0Walk.lean) for any result type, also returning the value, the reads-before-write and the rest
  of the load-answer stream; `wk_eq_wkX`;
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

/-- Prepend templates, writes and reads to a walk result (irreducible to the elaborator, see `wmap`). -/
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

/-- **THE POLYMORPHIC WALKER** (`wk` with value, reads-before-write and the rest of the answers; `wd`: the
registers written so far). -/
def wkX (F : Image) {X : Type} : LAns → RegFile → Ix → List Register → SailM X → Option (XRes X)
  | la, rs, ix, _, .pure x => some (x, [], rs, ix, [], [], la)
  | _, _, _, _, .impure (.error _) _ => none
  | la, rs, ix, wd, .impure (.ok o) k =>
    match o, k with
    | .regRead r, k => xwrap (labTm (rdLab ix r)) [] (rdRec wd r) (wkX F la rs (rdIx ix r) wd (k (rs r)))
    | .regWrite r v, k =>
      xwrap (labTm (wrLab ix r)) [r] [] (wkX F la (rs.set r v) (wrIx ix r) (r :: wd) (k PUnit.unit))
    | .memRead n _ req, k =>
      if devAddr req.pa then none
      else if isTtw req.access_kind then none
      else if akIfetch req.access_kind then
        match imgWord F (paZ req.pa) n with
        | some w => xwrap [.rd n w (fun tvs => LIFetch (paZ req.pa) tvs)] [] [] (wkX F la rs ix wd (k (.Ok (w, none))))
        | none => none
      else if akExcl req.access_kind then none
      else if splittable ix.bits n then none
      else if ix.racc.isEmpty then
        xwrap [.rd n (wordOf (la 0) n) (fun tvs => LLoad (akAcq req.access_kind) (akStrong req.access_kind)
            (paZ req.pa + ix.racc.length) tvs (depsAddr (v2Roles ix.bits)))] [] []
          (wkX F la.tl rs { ix with racc := [] } wd (k (.Ok (wordOf (la 0) n, none))))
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
            (wkX F la rs { ix with woff := 0 } wd (k (.Ok (some true))))
        else none
    | .barrier b, k =>
      match ebarPark b with
      | none => xwrap (labTm (barLabel b)) [] [] (wkX F la rs ix wd (k ()))
      | some _ => none
    | .instrAnnounce _ w, k => wkX F la rs { ix with bits := some (ibOfBvn w) } wd (k ())
    | .branchAnnounce _ _, k => wkX F la rs ix wd (k ())
    | .cacheOp _, k => wkX F la rs ix wd (k ())
    | .tlbi _, k => wkX F la rs ix wd (k ())
    | .takeException _, k => wkX F la rs { ix with trapped := true } wd (k ())
    | .returnException _, k => wkX F la rs ix wd (k ())
    | .translationStart _, k => wkX F la rs ix wd (k ())
    | .translationEnd _, k => wkX F la rs ix wd (k ())
    | .cycleCount, k => wkX F la rs ix wd (k ())
    | .message _, k => wkX F la rs ix wd (k ())
    | .getCycleCount, _ => none
    | .choose _, _ => none
    | .readRam .., _ => none
    | .writeRam .., _ => none

/-- The `wk` part of a polymorphic result. -/
def xproj {X : Type} (r : XRes X) : WRes := (r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1)

theorem xwrap_proj {X : Type} (ts : List Tm) (wr rd : List Register) (o : Option (XRes X)) :
    (xwrap ts wr rd o).map xproj = wmap ts wr (o.map xproj) := by
  match o with
  | none => rw [xwrap_none]; unfold wmap; rfl
  | some (x, t, f, i, w, r, l) => rw [xwrap_some]; unfold wmap; rfl

/-- `wk` is the `wk` part of `wkX`. -/
theorem wk_eq_wkX (F : Image) : ∀ (m : SailM Unit) (la : LAns) (rs : RegFile) (ix : Ix) (wd : List Register),
    wk F la rs ix m = (wkX F la rs ix wd m).map xproj := by
  intro m
  induction m with
  | pure x => intro la rs ix wd; rfl
  | impure call k ih =>
    intro la rs ix wd
    cases call with
    | error e => rfl
    | ok o =>
      cases o <;> simp only [wk, wkX]
      all_goals first
        | (rw [xwrap_proj, ← ih]; done)
        | exact ih _ _ _ _ _
        | skip
      all_goals
        repeat' split
        all_goals first
          | rfl
          | (rw [xwrap_proj, ← ih]; done)
          | (simp_all; done)
          | (simp_all [xwrap_proj, ← ih]; done)

/-! ## Bind -/

theorem xwrap_xwrap {X : Type} (ts ts' : List Tm) (wr wr' rd rd' : List Register) (o : Option (XRes X)) :
    xwrap ts wr rd (xwrap ts' wr' rd' o) = xwrap (ts ++ ts') (wr ++ wr') (rd ++ rd') o := by
  match o with
  | none => simp only [xwrap_none]
  | some (x, t, f, i, w, r, l) => simp only [xwrap_some, List.append_assoc]

/-- The continuation of a bind. -/
def xcont {X Y : Type} (F : Image) (wd : List Register) (f : X → SailM Y) : Option (XRes X) → Option (XRes Y)
  | some (x, t, rs, ix, w, r, la) => xwrap t w r (wkX F la rs ix (w.reverse ++ wd) (f x))
  | none => none

theorem xcont_xwrap {X Y : Type} (F : Image) (wd : List Register) (f : X → SailM Y) (ts : List Tm)
    (rd : List Register) (o : Option (XRes X)) :
    xcont F wd f (xwrap ts [] rd o) = xwrap ts [] rd (xcont F wd f o) := by
  match o with
  | none => simp only [xwrap_none, xcont]
  | some (x, t, rs, ix, w, r, la) => simp only [xwrap_some, xcont, xwrap_xwrap, List.nil_append]

theorem xcont_xwrap_w {X Y : Type} (F : Image) (wd : List Register) (f : X → SailM Y) (ts : List Tm)
    (r0 : Register) (o : Option (XRes X)) :
    xwrap ts [r0] [] (xcont F (r0 :: wd) f o) = xcont F wd f (xwrap ts [r0] [] o) := by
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
theorem wkX_bind (F : Image) {X Y : Type} (f : X → SailM Y) : ∀ (m : SailM X) (la : LAns) (rs : RegFile) (ix : Ix)
    (wd : List Register), wkX F la rs ix wd (m >>= f) = xcont F wd f (wkX F la rs ix wd m) := by
  intro m
  induction m with
  | pure x =>
    intro la rs ix wd
    show wkX F la rs ix wd (f x) = xwrap [] [] [] (wkX F la rs ix ([].reverse ++ wd) (f x))
    rw [xwrap_nil]; rfl
  | impure call k ih =>
    intro la rs ix wd
    cases call with
    | error e => rfl
    | ok o =>
      show wkX F la rs ix wd (FreeM.impure (.ok o) (fun r => k r >>= f)) = _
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
theorem wkX_frame (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (rs : RegFile) (ix : Ix) (wd : List Register)
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns),
    wkX F la rs ix wd m = some (x, t, g, i, w, rd, l) → ∀ r, r ∉ w → g r = rs r := by
  intro m
  induction m with
  | pure x => intro la rs ix wd x' t g i w rd l h r _; simp only [wkX, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2.2.1]
  | impure call k ih =>
    intro la rs ix wd x t g i w rd l h r hr
    cases call with
    | error e => simp [wkX] at h
    | ok o =>
      cases o <;> simp only [wkX] at h
      all_goals
        repeat' (split at h)
        all_goals first
          | cases h
          | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h r hr
          | (obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
             simp only [Prod.mk.injEq] at e
             obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
             first
               | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h1 r (by simpa using hr)
               | (rename_i r0 _
                  have hne : r ≠ r0 := fun e => hr (by simp [e])
                  rw [ih _ _ _ _ _ _ _ _ _ _ _ _ h1 r (fun hm => hr (by simp [hm]))]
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
theorem wkX_transfer (F : Image) {X : Type} : ∀ (m : SailM X) (la : LAns) (f1 f2 : RegFile) (ix : Ix)
    (wd : List Register) (x : X) (t : List Tm) (g1 : RegFile) (i : Ix) (w rd : List Register) (l : LAns),
    wkX F la f1 ix wd m = some (x, t, g1, i, w, rd, l) → (∀ r ∈ rd, f1 r = f2 r) → (∀ r ∈ wd, f1 r = f2 r) →
    ∃ g2, wkX F la f2 ix wd m = some (x, t, g2, i, w, rd, l) ∧ ∀ r, r ∈ w ∨ r ∈ wd → g2 r = g1 r := by
  intro m
  induction m with
  | pure x =>
    intro la f1 f2 ix wd x' t g1 i w rd l h _ hwd
    simp only [wkX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨f2, rfl, fun r hr => ?_⟩
    rcases hr with hr | hr
    · cases hr
    · exact (hwd r hr).symm
  | impure call k ih =>
    intro la f1 f2 ix wd x t g1 i w rd l h hrd hwd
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
        obtain ⟨g2, e2, hg⟩ := ih (f1 r) la f1 f2 _ wd _ _ _ _ _ _ _ h1
          (fun r0 h0 => hrd r0 (List.mem_append_right _ h0)) hwd
        refine ⟨g2, ?_, hg⟩
        rw [← hr, e2, xwrap_some] <;> rfl
      | regWrite r v =>
        simp only [wkX] at h ⊢
        obtain ⟨x', t', g', i', w', r', l', h1, e⟩ := xwrap_eq_some h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        obtain ⟨g2, e2, hg⟩ := ih PUnit.unit la (f1.set r v) (f2.set r v) _ (r :: wd) _ _ _ _ _ _ _ h1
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
            exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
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
        exact xwrap_tr h hrd (fun _ _ _ _ _ _ _ h1 h2 => ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h1 h2 hwd)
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
          obtain ⟨g2, e2, hg⟩ := ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h1 (by simpa using hrd) hwd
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
          obtain ⟨g2, e2, hg⟩ := ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h1 (by simpa using hrd) hwd
          exact ⟨g2, by rw [e2, xwrap_some] <;> rfl, by simpa using hg⟩
      | getCycleCount => simp [wkX] at h
      | choose _ => simp [wkX] at h
      | readRam _ _ _ => simp [wkX] at h
      | writeRam _ _ _ _ => simp [wkX] at h
      | cacheOp c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | tlbi c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | translationStart c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | translationEnd c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | takeException c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | returnException c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | cycleCount =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | message c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | instrAnnounce n c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd
      | branchAnnounce n c =>
        simp only [wkX] at h ⊢
        exact ih _ _ f1 f2 _ wd _ _ _ _ _ _ _ h hrd hwd

end Weak.Prom.SailS0
