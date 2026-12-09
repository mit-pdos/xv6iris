/-
Weak/Prom: **THE PROGRAM COVER** (plan of record rev 2 §1.2 "Program cover", §2 lane A1b; decisions Rev 3 delta 3;
item 1: the one `Cover` instance left is the scope cover `covS`, CplScope.lean).

The construct for what labels ALL program-half runs of a hart carry (any answers, any fabric, faithful fetches): the
`InScope` discharge of lane C4.  ONE cover construction, the phased `Cor.CoverO` (§3; item 1's lane F16 added it for
addrpo's outcome-pinned scope, CplScope.lean §5, and item 4 moved it here); `Cover` is its constant-phase case
(`Cover.toO`, §4).  A cover is a set `Cov` of instruction-boundary states (`.pure ()`, no parked fence, `bndOk`)
closed under the walk of the next cycle: from every covered state and every `tick`, the cycle `riscvStepP P tick`
walks for every SC outcome and load-answer stream, and every walk's end is covered again (`WalkC`, `Cover`).  A phased
cover has two phases (`false`: no load-like label yet; `true`: one was made) and is closed only along the walks that
keep the first load-like answer `Good` (`Prog.obsL`, which ignores the silent labels: `obsL_nsL`, §2).
* `cover_labelsO` — a pure fold of `progRun_walk` (SailS0WalkRun.lean) and the boundary inversions (`cover_auxO`, the
  phase threaded through the run): every non-silent label of a program-half run from a covered state with faithful
  fetches, whose first load-like answer is `Good` (if the phase is `false`), is the boundary's (`LInstr`, the SC's
  `LExFail`) or an instance of a template of a covered walk.
* `cover_labels` — the same for a `Cover`: `cover_labelsO`'s constant-phase instance (`Good := fun _ => True`).
* `ProgCover` — a cover of hart `h` of an `SProg`, over its text image `txt`, holding the hart's start state.
The covers' former use, the havoc half `NoErrF` (`cover_runs`, `NoErrFP`, `noErrF(P)_of_cover`, `walkC_of_K*`), is
deleted (item 1: the havoc half is `Prog.NoHavoc`, from the logic).  `covS`'s walk clause comes from the uniform step
`kstepU` (CplStep.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0WalkRun
import Weak.Prom.SRow

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D
open Weak (Image)
open PLabel

/-! ## 1. Covers -/

/-- The walk clause of a covered state: from file `f`, for every `tick`, the next cycle at platform `P` walks for every
SC outcome and stream, and every walk's end (`.pure ()`, its file and channel, hart `cpu`) is in `Cov`. -/
def WalkC (P : BitVec 64 → Bool) (F : Image) (Cov : HState → Prop) (cpu : CPU) (f : RegFile) : Prop :=
  ∀ tick, (∀ sc la, ∃ res, wkX F la sc f ixNone [] (riscvStepP P tick) = some res) ∧
    ∀ sc la res, wkX F la sc f ixNone [] (riscvStepP P tick) = some res →
      Cov ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩

/-- **A COVER** at platform `P` over the image `F`: boundary states closed under the next cycle's walk. -/
structure Cover (P : BitVec 64 → Bool) (F : Image) (Cov : HState → Prop) : Prop where
  bnd : ∀ s, Cov s → s.m = .pure () ∧ s.fn = none ∧ bndOk s.ix
  walk : ∀ s, Cov s → WalkC P F Cov s.cpu s.rs

end Weak.Prom.SailK

namespace Weak.Prom.Cor

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.SailK
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D
open Weak (Image)
open PLabel

/-! ## 2. Silent labels and the first load-like answer -/

theorem filterMap_nsL {α : Type} {p : PLabel → Option α} (hp : ∀ l, isSil l = true → p l = none) :
    ∀ L : List PLabel, (nsL L).filterMap p = L.filterMap p
  | [] => rfl
  | l :: L => by
    rw [nsL_cons, List.filterMap_append, filterMap_nsL hp L, List.filterMap_cons]
    unfold labL
    cases hs : isSil l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]; cases p l <;> rfl
    · simp only [↓reduceIte, List.filterMap_nil, List.nil_append, hp l hs]

/-- `obsL` does not see silent labels. -/
theorem obsL_nsL (L : List PLabel) (k : Nat) : Prog.obsL (nsL L) k = Prog.obsL L k := by
  unfold Prog.obsL
  rw [filterMap_nsL (fun l h => loadLike_sil h)]

/-- The first load-like answer of a stream, past a label that is not load-like. -/
theorem obsL_cons0 {l : PLabel} (h : PF.loadLikeTvs l = none) (L : List PLabel) :
    Prog.obsL (l :: L) 0 = Prog.obsL L 0 := by
  simp only [Prog.obsL, List.filterMap_cons, h]

theorem obsL_append_none {A B : List PLabel} (h : Prog.obsL A 0 = none) : Prog.obsL (A ++ B) 0 = Prog.obsL B 0 := by
  unfold Prog.obsL at h ⊢
  rw [List.filterMap_append]
  cases hA : A.filterMap PF.loadLikeTvs with
  | nil => rw [List.nil_append]
  | cons a t => rw [hA] at h; simp at h

theorem obsL_append_some {A B : List PLabel} {x : Nat} (h : Prog.obsL A 0 = some x) :
    Prog.obsL (A ++ B) 0 = some x := by
  unfold Prog.obsL at h ⊢
  rw [List.filterMap_append]
  cases hA : A.filterMap PF.loadLikeTvs with
  | nil => rw [hA] at h; simp at h
  | cons a t => rw [hA] at h; simpa using h

/-! ## 3. THE cover construction: a cover along the first load -/

/-- **A COVER ALONG THE FIRST LOAD** at platform `P` over the image `F`, for the first load-like answers `Good`:
boundary states in two phases (`false`: no load-like label yet; `true`: one was made); from each, the next cycle walks
for every SC outcome and stream, and the walk's end is covered in the next phase along every walk that keeps the first
load-like answer `Good` (from phase `true`: along every walk). -/
structure CoverO (P : BitVec 64 → Bool) (F : Image) (Good : Nat → Prop) (Cov : Bool → HState → Prop) : Prop where
  bnd : ∀ b s, Cov b s → s.m = .pure () ∧ s.fn = none ∧ bndOk s.ix
  walk : ∀ b s, Cov b s → ∀ tick, (∀ sc la, ∃ res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res) ∧
    ∀ sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res → ∀ Lw, okL res.2.1 Lw →
      (b = false → ∀ x, Prog.obsL Lw 0 = some x → Good x) →
      Cov (b || (Prog.obsL Lw 0).isSome) ⟨s.cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩

/-- The runs from a covered boundary whose first load-like answer is `Good` (if the phase is `false`): every non-silent
label is `LInstr`, `LExFail` or an instance of a template of a covered walk (THE cover induction: `cover_labels`
is its constant-phase case, through `cover_labelsO`). -/
theorem cover_auxO {P : BitVec 64 → Bool} {F : Image} {Good : Nat → Prop} {Cov : Bool → HState → Prop}
    (hC : CoverO P F Good Cov) :
    ∀ (n : Nat) (L : List PLabel) (b : Bool) (cpu : CPU) (f : RegFile) (ix : Ix) (q : HState), L.length ≤ n →
    (∃ ix0, Cov b ⟨cpu, .pure (), f, none, ix0⟩) → bndOk ix →
    progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, .pure (), f, none, ix⟩ L q → (∀ l ∈ L, fetchOk F l) →
    (b = false → ∀ x, Prog.obsL L 0 = some x → Good x) →
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ b' s, Cov b' s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l
  | _, [], _, _, _, _, _, _, _, _, _, _, _ => fun l hl => by simp at hl
  | 0, l :: L, _, _, _, _, _, hn, _, _, _, _, _ => absurd hn (by simp)
  | n + 1, l :: L, b, cpu, f, ix, q, hn, hC0, hb, hr, hf, hg => by
    obtain ⟨ix0, hs0⟩ := hC0
    have hW := hC.walk _ _ hs0
    obtain ⟨s1, ⟨d, d', hs⟩, hr1⟩ := progRun.cons_iff.1 hr
    have hf1 : ∀ l' ∈ L, fetchOk F l' := fun l' h' => hf l' (List.mem_cons_of_mem _ h')
    have hlen : L.length ≤ n := by simp at hn; omega
    rcases hb with hcl | ⟨hsc, htr, hse, hcl⟩
    · -- a clean boundary: `LInstr`, then the next cycle's walk
      obtain ⟨rfl, tick, rfl⟩ := pstepV2P_bndClean hcl hs
      have hg1 : b = false → ∀ x, Prog.obsL L 0 = some x → Good x := fun hb0 x hx =>
        hg hb0 x ((obsL_cons0 (l := LInstr) rfl L).trans hx)
      obtain ⟨hw0, hcov⟩ := hW tick
      obtain ⟨sc, la, res, e, hc⟩ := progRun_walk L _ f ixNone [] q hw0 hr1 hf1
      rcases hc with ⟨hp, -⟩ | ⟨L1, L2, rfl, hok, hr2⟩
      · intro l' hl'
        simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := pfxL_mem hp hl'
          exact .inr (.inr ⟨b, _, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
      · have hgw : b = false → ∀ x, Prog.obsL (nsL L1) 0 = some x → Good x := fun hb0 x hx =>
          hg1 hb0 x (obsL_append_some ((obsL_nsL L1 0).symm.trans hx))
        have hcov' := hcov sc la res e (nsL L1) hok hgw
        obtain ⟨hm, hfn, hb'⟩ := hC.bnd _ _ hcov'
        have hl2 : L2.length ≤ n := by simp at hlen; omega
        have hg2 : (b || (Prog.obsL (nsL L1) 0).isSome) = false → ∀ x, Prog.obsL L2 0 = some x → Good x := by
          intro h0 x hx
          have ⟨hb0, hn0⟩ : b = false ∧ Prog.obsL (nsL L1) 0 = none := by
            revert h0; cases b <;> cases Prog.obsL (nsL L1) 0 <;> simp
          rw [obsL_nsL] at hn0
          exact hg1 hb0 x ((obsL_append_none hn0).trans hx)
        have hlab := cover_auxO hC n L2 _ cpu _ _ q hl2 ⟨_, hcov'⟩ hb' hr2
          (fun l' h' => hf1 l' (List.mem_append_right _ h')) hg2
        intro l' hl'
        simp only [nsL_cons, nsL_append, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons, List.mem_append] at hl'
        rcases hl' with rfl | hl' | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := okL_mem hok hl'
          exact .inr (.inr ⟨b, _, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
        · exact hlab l' hl'
    · -- an SC's end: `LExFail`, then a clean boundary
      obtain ⟨rfl, rfl⟩ := pstepV2P_bndSC hsc htr hse hcl hs
      have hlab := cover_auxO hC n L b cpu f _ q hlen ⟨ix0, hs0⟩ (Or.inl hcl) hr1 hf1
        (fun hb0 x hx => hg hb0 x ((obsL_cons0 (l := LExFail) rfl L).trans hx))
      intro l' hl'
      simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact .inr (.inl rfl)
      · exact hlab l' hl'

/-- **`cover_labelsO`**: every non-silent label of a program-half run from a covered state with faithful fetches,
whose first load-like answer is `Good` (if the phase is `false`), is the boundary's (`LInstr`, an SC's `LExFail`) or an
instance of a template of a covered walk. -/
theorem cover_labelsO {P : BitVec 64 → Bool} {F : Image} {Good : Nat → Prop} {Cov : Bool → HState → Prop}
    (hC : CoverO P F Good Cov) {b : Bool} {s q : HState} {L : List PLabel} (hs : Cov b s)
    (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (hf : ∀ l ∈ L, fetchOk F l)
    (hg : b = false → ∀ x, Prog.obsL L 0 = some x → Good x) :
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ b' s, Cov b' s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l := by
  obtain ⟨cpu, m, f, fn, ix⟩ := s
  obtain ⟨hm, hfn, hb⟩ := hC.bnd _ _ hs
  simp only at hm hfn hb
  subst hm hfn
  exact cover_auxO hC L.length L b cpu f ix q (Nat.le_refl _) ⟨ix, hs⟩ hb hr hf hg

end Weak.Prom.Cor

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D
open Weak (Image)
open PLabel

/-! ## 4. A cover is a phased cover that ignores the phase -/

/-- A cover is a phased cover that ignores the phase (`Good := fun _ => True`): every walk's end is covered. -/
theorem Cover.toO {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} (hC : Cover P F Cov) :
    Cor.CoverO P F (fun _ => True) (fun _ => Cov) :=
  ⟨fun _ s hs => hC.bnd s hs,
   fun _ s hs tick => ⟨(hC.walk s hs tick).1, fun sc la res e _ _ _ => (hC.walk s hs tick).2 sc la res e⟩⟩

/-- **`cover_labels`** (item 4: the constant-phase instance of `Cor.cover_labelsO`): every non-silent label of such a
run is the boundary's (`LInstr`, an SC's `LExFail`) or an instance of a template of a covered walk. -/
theorem cover_labels {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} (hC : Cover P F Cov) {s q : HState}
    {L : List PLabel} (hs : Cov s) (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (hf : ∀ l ∈ L, fetchOk F l) :
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ s, Cov s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l := fun l hl =>
  (Cor.cover_labelsO hC.toO (b := false) hs hr hf (fun _ _ _ => trivial) l hl).imp_right
    (Or.imp_right fun ⟨_, s', hs', h⟩ => ⟨s', hs', h⟩)

/-! ## 5. Programs -/

/-- **A PROGRAM COVER** (plan rev 2 §1.2) of hart `h` of `Pg` at platform `P`: a cover over the program's text image
holding the hart's start state. -/
structure ProgCover (P : BitVec 64 → Bool) (Pg : Prog.SProg) (h : Nat) (Cov : HState → Prop) : Prop where
  start : ∀ s, Pg.start[h]? = some s → Cov s
  cover : Cover P Pg.txt Cov

end Weak.Prom.SailK
