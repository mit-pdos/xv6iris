/-
Weak/Prom: **THE PROGRAM COVER** (plan of record rev 2 §1.2 "Program cover", §2 lane A1b; decisions Rev 3 delta 3).

One construct for the facts about ALL program-half runs of a hart (any answers, any fabric, faithful fetches): no
Sail error node (`NoErrF`), and, through `cover_labels`, what labels the runs carry (the `InScope` discharge of lane
C4).  A cover is a set `Cov` of instruction-boundary states (`.pure ()`, no parked fence, `bndOk`) closed under the
walk of the next cycle: from every covered state and every `tick`, the cycle `riscvStepP P tick` walks for every SC
outcome and load-answer stream, and every walk's end is covered again (`Cover`).
* `cover_runs` — a pure fold of `progRun_walk` (SailS0WalkRun.lean) and the boundary inversions: every program-half
  run from a covered state with faithful fetches avoids the Sail error nodes.
* `cover_labels` — and every non-silent label of it is the boundary's (`LInstr`, the SC's `LExFail`) or an instance
  of a template of a covered walk.
* `NoErrFP P` (`Prog.NoErrF` at every platform; `noErrF_of_P`), `ProgCover` (a cover of hart `h` of an `SProg`, over
  its text image `txt`), `noErrFP_of_cover` / `noErrF_of_cover`: a program with a cover for every hart has no error.
* `walkC_of_K` — a cover's walk clause from a class conclusion (`KStepXP`, SailKKit.lean): the class lemmas build the
  cover, one instruction at a time.
* `KStepI` / `kstepI_sound` (SailKCoverI.lean) dispatch on the instruction constructor.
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

/-- The runs from a covered boundary (the induction behind `cover_runs`/`cover_labels`): no error node, and every
non-silent label is `LInstr`, `LExFail` or an instance of a template of a covered walk. -/
theorem cover_aux {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} (hC : Cover P F Cov) :
    ∀ (n : Nat) (L : List PLabel) (cpu : CPU) (f : RegFile) (ix : Ix) (q : HState), L.length ≤ n →
    (∃ ix0, Cov ⟨cpu, .pure (), f, none, ix0⟩) → bndOk ix →
    progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, .pure (), f, none, ix⟩ L q → (∀ l ∈ L, fetchOk F l) →
    ¬ HL.sailErr q ∧ ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ s, Cov s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l
  | _, [], cpu, f, ix, q, _, _, _, hr, _ => by
    obtain rfl := progRun.nil_iff.1 hr
    refine ⟨?_, fun l hl => by simp at hl⟩
    rintro ⟨e, k, he⟩
    cases he
  | 0, l :: L, _, _, _, _, hn, _, _, _, _ => absurd hn (by simp)
  | n + 1, l :: L, cpu, f, ix, q, hn, hC0, hb, hr, hf => by
    obtain ⟨ix0, hs0⟩ := hC0
    have hW := hC.walk _ hs0
    obtain ⟨s1, ⟨d, d', hs⟩, hr1⟩ := progRun.cons_iff.1 hr
    have hf1 : ∀ l' ∈ L, fetchOk F l' := fun l' h' => hf l' (List.mem_cons_of_mem _ h')
    have hlen : L.length ≤ n := by simp at hn; omega
    rcases hb with hcl | ⟨hsc, htr, hse, hcl⟩
    · -- a clean boundary: `LInstr`, then the next cycle's walk
      obtain ⟨rfl, tick, rfl⟩ := pstepV2P_bndClean hcl hs
      obtain ⟨hw0, hcov⟩ := hW tick
      obtain ⟨sc, la, res, e, hc⟩ := progRun_walk L _ f ixNone [] q hw0 hr1 hf1
      have hcov' := hcov sc la res e
      rcases hc with ⟨hp, hne⟩ | ⟨L1, L2, rfl, hok, hr2⟩
      · refine ⟨hne, fun l' hl' => ?_⟩
        simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := pfxL_mem hp hl'
          exact .inr (.inr ⟨_, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
      · obtain ⟨hm, hfn, hb'⟩ := hC.bnd _ hcov'
        have hl2 : L2.length ≤ n := by simp at hlen; omega
        obtain ⟨hne, hlab⟩ := cover_aux hC n L2 cpu _ _ q hl2 ⟨_, hcov'⟩ hb' hr2
          (fun l' h' => hf1 l' (List.mem_append_right _ h'))
        refine ⟨hne, fun l' hl' => ?_⟩
        simp only [nsL_cons, nsL_append, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons, List.mem_append] at hl'
        rcases hl' with rfl | hl' | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := okL_mem hok hl'
          exact .inr (.inr ⟨_, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
        · exact hlab l' hl'
    · -- an SC's end: `LExFail`, then a clean boundary
      obtain ⟨rfl, rfl⟩ := pstepV2P_bndSC hsc htr hse hcl hs
      obtain ⟨hne, hlab⟩ := cover_aux hC n L cpu f _ q hlen ⟨ix0, hs0⟩ (Or.inl hcl) hr1 hf1
      refine ⟨hne, fun l' hl' => ?_⟩
      simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact .inr (.inl rfl)
      · exact hlab l' hl'

/-- **`cover_runs`** (plan rev 2 §1.2): no program-half run from a covered state, with faithful fetches, ends at a Sail
error node. -/
theorem cover_runs {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} (hC : Cover P F Cov) {s q : HState}
    {L : List PLabel} (hs : Cov s) (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (hf : ∀ l ∈ L, fetchOk F l) :
    ¬ HL.sailErr q := by
  obtain ⟨cpu, m, f, fn, ix⟩ := s
  obtain ⟨hm, hfn, hb⟩ := hC.bnd _ hs
  simp only at hm hfn hb
  subst hm hfn
  exact (cover_aux hC L.length L cpu f ix q (Nat.le_refl _) ⟨ix, hs⟩ hb hr hf).1

/-- **`cover_labels`**: every non-silent label of such a run is the boundary's (`LInstr`, an SC's `LExFail`) or an
instance of a template of a covered walk. -/
theorem cover_labels {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} (hC : Cover P F Cov) {s q : HState}
    {L : List PLabel} (hs : Cov s) (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (hf : ∀ l ∈ L, fetchOk F l) :
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ s, Cov s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l := by
  obtain ⟨cpu, m, f, fn, ix⟩ := s
  obtain ⟨hm, hfn, hb⟩ := hC.bnd _ hs
  simp only at hm hfn hb
  subst hm hfn
  exact (cover_aux hC L.length L cpu f ix q (Nat.le_refl _) ⟨ix, hs⟩ hb hr hf).2

/-! ## 2. Programs -/

/-- **`NoErrF` AT PLATFORM `P`** (SRow.lean `Prog.NoErrF` with `pstepV2P P`; the LR/SC rows are stated `∀ P`). -/
def NoErrFP (P : BitVec 64 → Bool) (Pg : Prog.SProg) : Prop :=
  ∀ (h : Nat) (s : HState) (L : List PLabel) (q : HState), Pg.start[h]? = some s →
    progRun (PF.anyFab (pstepV2P P)) () s L q → (∀ l ∈ L, fetchOk Pg.txt l) → ¬ HL.sailErr q

/-- `Prog.NoErrF` is `NoErrFP` at the model's own predicate. -/
theorem noErrF_of_P {Pg : Prog.SProg} (h : NoErrFP LeanRV64D.Functions.xv6_resv_matches Pg) : Prog.NoErrF Pg := by
  intro hh s L q hs hr hf
  rw [← pstepV2P_opaque] at hr
  exact h hh s L q hs hr hf

/-- **A PROGRAM COVER** (plan rev 2 §1.2) of hart `h` of `Pg` at platform `P`: a cover over the program's text image
holding the hart's start state. -/
structure ProgCover (P : BitVec 64 → Bool) (Pg : Prog.SProg) (h : Nat) (Cov : HState → Prop) : Prop where
  start : ∀ s, Pg.start[h]? = some s → Cov s
  cover : Cover P Pg.txt Cov

/-- **`noErrFP_of_cover`**: a program with a cover for every hart has no error, at platform `P`. -/
theorem noErrFP_of_cover {P : BitVec 64 → Bool} {Pg : Prog.SProg}
    (hC : ∀ h < Pg.harts.length, ∃ Cov, ProgCover P Pg h Cov) : NoErrFP P Pg := by
  intro h s L q hs hr hf
  obtain ⟨Cov, hPC⟩ := hC h (Prog.start_get hs).1
  exact cover_runs hPC.cover (hPC.start s hs) hr hf

/-- **`noErrF_of_cover`**: a program with a cover for every hart (at the model's own predicate) has no error. -/
theorem noErrF_of_cover {Pg : Prog.SProg}
    (hC : ∀ h < Pg.harts.length, ∃ Cov, ProgCover LeanRV64D.Functions.xv6_resv_matches Pg h Cov) :
    Prog.NoErrF Pg :=
  noErrF_of_P (noErrFP_of_cover hC)

/-! ## 3. A cover's walk clause from the class lemmas -/

/-- **A COVER'S WALK CLAUSE FROM A CLASS CONCLUSION**: if the cycle's walk satisfies the class conclusion `KStepXP`
at every `tick`, SC outcome and stream (end channel `ixE`), every file with the class's end facts is covered at `ixE`.
(The walk is deterministic: its end IS the class conclusion's.) -/
theorem walkC_of_K {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} {cpu : CPU} {mt : Bool} {f : RegFile}
    {w : BitVec 32} {ixE : Ix} {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hK : ∀ tick sc la, KStepXP P F mt tick la sc f w ixE (tm la) pc' (fC la))
    (hE : ∀ tick la (g : RegFile), g .PC = pc' → agree (mPin (mt || tick)) g → (∀ r, r ∉ cycW → g r = fC la r) →
      Cov ⟨cpu, .pure (), g, none, ixE⟩) :
    WalkC P F Cov cpu f := by
  intro tick
  refine ⟨fun sc la => ?_, fun sc la res e => ?_⟩
  · obtain ⟨g, W, wd, la', e, -⟩ := hK tick sc la
    exact ⟨_, e⟩
  · obtain ⟨g, W, wd, la', e', hpc, hag, hfr⟩ := hK tick sc la
    rw [e'] at e
    cases e
    exact hE tick la g hpc hag hfr

/-- The same from a fixed-hook class conclusion (`KStep`, the class lemmas' `<class>_class` form) at the model's own
predicate (the end channel `ixL w`, a clean boundary). -/
theorem walkC_of_KStep {F : Image} {Cov : HState → Prop} {cpu : CPU} {mt : Bool} {f : RegFile}
    {w : BitVec 32} {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hK : ∀ tick la, KStep F mt tick la f w (tm la) pc' (fC la))
    (hE : ∀ tick la (g : RegFile), bndClean (ixL w) → g .PC = pc' → agree (mPin (mt || tick)) g →
      (∀ r, r ∉ cycW → g r = fC la r) → Cov ⟨cpu, .pure (), g, none, ixL w⟩) :
    WalkC LeanRV64D.Functions.xv6_resv_matches F Cov cpu f :=
  walkC_of_K (fun tick sc la => KStepX.toP ((hK tick la).1 sc)) (fun tick la g => hE tick la g (hK tick la).2)

/-- The same from a class conclusion at platform `P` (`KStepP`, the class lemmas' `<class>_classP` form). -/
theorem walkC_of_KStepP {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} {cpu : CPU} {mt : Bool}
    {f : RegFile} {w : BitVec 32} {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hK : ∀ tick la, KStepP P F mt tick la f w (tm la) pc' (fC la))
    (hE : ∀ tick la (g : RegFile), bndClean (ixL w) → g .PC = pc' → agree (mPin (mt || tick)) g →
      (∀ r, r ∉ cycW → g r = fC la r) → Cov ⟨cpu, .pure (), g, none, ixL w⟩) :
    WalkC P F Cov cpu f :=
  walkC_of_K (fun tick sc la => (hK tick la).1 sc) (fun tick la g => hE tick la g (hK tick la).2)

end Weak.Prom.SailK
