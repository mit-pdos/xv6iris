/-
Weak/Prom: **THE PROGRAM COVER** (plan of record rev 2 §1.2 "Program cover", §2 lane A1b; decisions Rev 3 delta 3;
item 1: the one `Cover` instance left is the scope cover `covS`, CplScope.lean).

The construct for what labels ALL program-half runs of a hart carry (any answers, any fabric, faithful fetches): the
`InScope` discharge of lane C4.  Item 1's lane F16 added a second, phased construction for addrpo's outcome-pinned
scope, CplScope.lean §5 (`CoverO`, `covO`): its `cover_auxO`/`cover_labelsO` repeat `cover_aux`/`cover_labels` with a
phase threaded, a duplication left for plan item 4 (notes/progress/I1.md §6.3).  A cover is a set `Cov` of
instruction-boundary states (`.pure ()`, no parked fence, `bndOk`) closed under the walk of the next cycle: from
every covered state and every `tick`, the cycle
`riscvStepP P tick` walks for every SC outcome and load-answer stream, and every walk's end is covered again
(`WalkC`, `Cover`).
* `cover_labels` — a pure fold of `progRun_walk` (SailS0WalkRun.lean) and the boundary inversions (`cover_aux`):
  every non-silent label of a program-half run from a covered state with faithful fetches is the boundary's
  (`LInstr`, the SC's `LExFail`) or an instance of a template of a covered walk.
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

/-- The runs from a covered boundary (the induction behind `cover_labels`): every non-silent label is `LInstr`,
`LExFail` or an instance of a template of a covered walk. -/
theorem cover_aux {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} (hC : Cover P F Cov) :
    ∀ (n : Nat) (L : List PLabel) (cpu : CPU) (f : RegFile) (ix : Ix) (q : HState), L.length ≤ n →
    (∃ ix0, Cov ⟨cpu, .pure (), f, none, ix0⟩) → bndOk ix →
    progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, .pure (), f, none, ix⟩ L q → (∀ l ∈ L, fetchOk F l) →
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ s, Cov s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l
  | _, [], _, _, _, _, _, _, _, _, _ => fun l hl => by simp at hl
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
      rcases hc with ⟨hp, -⟩ | ⟨L1, L2, rfl, hok, hr2⟩
      · intro l' hl'
        simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := pfxL_mem hp hl'
          exact .inr (.inr ⟨_, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
      · obtain ⟨hm, hfn, hb'⟩ := hC.bnd _ hcov'
        have hl2 : L2.length ≤ n := by simp at hlen; omega
        have hlab := cover_aux hC n L2 cpu _ _ q hl2 ⟨_, hcov'⟩ hb' hr2
          (fun l' h' => hf1 l' (List.mem_append_right _ h'))
        intro l' hl'
        simp only [nsL_cons, nsL_append, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons, List.mem_append] at hl'
        rcases hl' with rfl | hl' | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := okL_mem hok hl'
          exact .inr (.inr ⟨_, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
        · exact hlab l' hl'
    · -- an SC's end: `LExFail`, then a clean boundary
      obtain ⟨rfl, rfl⟩ := pstepV2P_bndSC hsc htr hse hcl hs
      have hlab := cover_aux hC n L cpu f _ q hlen ⟨ix0, hs0⟩ (Or.inl hcl) hr1 hf1
      intro l' hl'
      simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact .inr (.inl rfl)
      · exact hlab l' hl'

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
  exact cover_aux hC L.length L cpu f ix q (Nat.le_refl _) ⟨ix, hs⟩ hb hr hf

/-! ## 2. Programs -/

/-- **A PROGRAM COVER** (plan rev 2 §1.2) of hart `h` of `Pg` at platform `P`: a cover over the program's text image
holding the hart's start state. -/
structure ProgCover (P : BitVec 64 → Bool) (Pg : Prog.SProg) (h : Nat) (Cov : HState → Prop) : Prop where
  start : ∀ s, Pg.start[h]? = some s → Cov s
  cover : Cover P Pg.txt Cov

end Weak.Prom.SailK
