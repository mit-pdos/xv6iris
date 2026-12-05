/-
Weak/Prom: **the walker's vocabulary: words, label TEMPLATES, load-answer streams, template lists** (spike S-0
run 2; brief `~/dev/weak-orch/promising/SailS0_prompt.txt` item (2); owner rulings [OWN.P20], [OWN.P21], [OWN.P22]).

THE walker is `wkX` (SailS0WalkX.lean, plan of record rev 2 §1.2: the only walker).  It walks the residual Sail
computation of ONE hart exactly as emission v2's node dispatch (Emit.lean `hnodeStepP`) steps it and records, per
non-silent event, a LABEL TEMPLATE `Tm`: a fixed label, or a read whose answers carry a given word (a FETCH answered
by the image `F`, a plain RAM LOAD answered by the load-answer stream `la`).  This file holds what the walker and its
clients share: `wordOf`/`imgWord` (words from bytes), `Tm`/`Tm.ok`, `LAns`, `labTm`, the non-silent labels of a
trace `nsl`, the pointwise instances `okL` (all templates) and `pfxL` (a prefix), and `HX`, a hart's solo-run state.
(The spike's first walker and its machine-level bridge are deleted, plan rev 2 lane A1a: the logic's
`wp_walk`, SailLWalk.lean, follows `wkX` directly.)
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.PInv
import Weak.Prom.Run
import MachCSL.URunRW

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image Dsrc depsCtrl depsAddr depsVsrc eregNum ebarPark ibOfBvn paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL
open PLabel

/-! ## 1. Words from bytes -/

/-- The little-endian word of the bytes `f 0 … f (n-1)`. -/
def wordOf (f : Nat → BitVec 8) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => ((f n) ++ wordOf f n).cast (by omega)

/-- The little-endian word of the image bytes at `a … a+n-1`, if all are present. -/
def imgWord (F : Image) (a : Int) : (n : Nat) → Option (BitVec (8 * n))
  | 0 => some 0#0
  | n + 1 =>
    match imgWord F a n, F (a + n) with
    | some w, some b => some ((b ++ w).cast (by omega))
    | _, _ => none

theorem nthByte_wordOf (f : Nat → BitVec 8) : ∀ (n j : Nat), j < n → nthByte (wordOf f n) j = f j
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
    unfold wordOf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [bm_nthByte_cast_append_lt _ _ _ _ hj]; exact nthByte_wordOf f n j hj
    · rw [bm_nthByte_cast_append_eq]

theorem nthByte_imgWord (F : Image) (a : Int) : ∀ (n : Nat) (w : BitVec (8 * n)), imgWord F a n = some w →
    ∀ j, j < n → F (a + j) = some (nthByte w j)
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, w, h, j, hj => by
    unfold imgWord at h
    split at h
    · rename_i w₀ b h1 h2
      obtain rfl := Option.some.inj h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [bm_nthByte_cast_append_lt _ _ _ _ hj]; exact nthByte_imgWord F a n w₀ h1 j hj
      · rw [bm_nthByte_cast_append_eq]; exact h2
    · exact absurd h (by simp)

/-- A word is determined by its bytes. -/
theorem bv_eq_of_nthByte {n : Nat} {w w' : BitVec (8 * n)} (h : ∀ j, j < n → nthByte w j = nthByte w' j) :
    w = w' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by omega)
  have := congrArg (fun b => BitVec.getLsbD b (i % 8)) (h (i / 8) hj)
  simp only [nthByte, BitVec.getLsbD_extractLsb', h8, decide_true, Bool.true_and] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  rw [e] at this
  exact this

theorem wordOf_nthByte {n : Nat} (w : BitVec (8 * n)) : wordOf (fun j => nthByte w j) n = w :=
  bv_eq_of_nthByte (fun j hj => nthByte_wordOf _ n j hj)

/-- `answers` determines the word (its bytes are the answered values). -/
theorem answers_nthByte {n : Nat} {w : BitVec (8 * n)} {tvs : List (Nat × BitVec 8)} (h : answers n w tvs)
    (j : Nat) (hj : j < n) : (tvs[j]'(by rw [h.1]; exact hj)).2 = nthByte w j := by
  have := h.2 j hj
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [h.1]; exact hj)] at this
  exact Option.some.inj this

/-! ## 2. Templates, load-answer streams -/

/-- A label template: a fixed label, or a read whose answers carry the word `w` (`Emit.answers`). -/
inductive Tm where
  | lab (l : PLabel)
  | rd (n : Nat) (w : BitVec (8 * n)) (mk : List (Nat × BitVec 8) → PLabel)

/-- A label is an instance of a template. -/
def Tm.ok : Tm → PLabel → Prop
  | .lab l, l' => l' = l
  | .rd n w mk, l' => ∃ tvs, answers n w tvs ∧ l' = mk tvs

/-- `LSilent`. -/
def isSil : PLabel → Bool
  | LSilent => true
  | _ => false

/-- The template of a label, nothing for `LSilent`. -/
def labTm (l : PLabel) : List Tm := if isSil l then [] else [.lab l]

/-- The load-answer stream: answer `k`, byte `j`. -/
abbrev LAns := Nat → Nat → BitVec 8

/-- The stream after its head. -/
def LAns.tl (la : LAns) : LAns := fun k => la (k + 1)

/-- A stream with `f` at its head. -/
def LAns.cons (f : Nat → BitVec 8) (la : LAns) : LAns
  | 0 => f
  | k + 1 => la k

@[simp] theorem LAns.tl_cons (f : Nat → BitVec 8) (la : LAns) : (LAns.cons f la).tl = la := rfl
@[simp] theorem LAns.cons_zero (f : Nat → BitVec 8) (la : LAns) : LAns.cons f la 0 = f := rfl

/-! ## 3. Label lists -/

-- `fetchOk` moved, unchanged, to Run.lean (plan rev 2, lane E); the inversions `inv_memRead`/`inv_memWrite`/
-- `inv_sil` (formerly §4) to PInv.lean.

/-- The label as a list, nothing for `LSilent`. -/
def labL (l : PLabel) : List PLabel := if isSil l then [] else [l]

/-- The non-silent labels of a trace. -/
def nsl : List (PLabel × Option Nat) → List PLabel
  | [] => []
  | (l, _) :: tr => labL l ++ nsl tr

theorem nsl_append (tr1 tr2 : List (PLabel × Option Nat)) : nsl (tr1 ++ tr2) = nsl tr1 ++ nsl tr2 := by
  induction tr1 with
  | nil => rfl
  | cons e tr ih => obtain ⟨l, o⟩ := e; simp only [List.cons_append, nsl, ih, List.append_assoc]

/-- Pointwise instances. -/
def okL : List Tm → List PLabel → Prop
  | [], [] => True
  | t :: ts, l :: ls => t.ok l ∧ okL ts ls
  | _, _ => False

/-- Pointwise instances of a prefix. -/
def pfxL : List Tm → List PLabel → Prop
  | _, [] => True
  | t :: ts, l :: ls => t.ok l ∧ pfxL ts ls
  | [], _ :: _ => False

theorem pfxL_nil : ∀ (ts : List Tm), pfxL ts []
  | [] => trivial
  | _ :: _ => trivial

theorem okL_append : ∀ {ts1 ts2 : List Tm} {ls1 ls2 : List PLabel}, okL ts1 ls1 → okL ts2 ls2 →
    okL (ts1 ++ ts2) (ls1 ++ ls2)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h1, h2 => ⟨h1.1, okL_append h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem pfxL_append : ∀ {ts1 ts2 : List Tm} {ls1 ls2 : List PLabel}, okL ts1 ls1 → pfxL ts2 ls2 →
    pfxL (ts1 ++ ts2) (ls1 ++ ls2)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h1, h2 => ⟨h1.1, pfxL_append h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem okL_labTm (l : PLabel) : okL (labTm l) (labL l) := by
  unfold labTm labL; split
  · trivial
  · exact ⟨rfl, trivial⟩

theorem labL_ns {l : PLabel} (h : isSil l = false) : labL l = [l] := by unfold labL; rw [h]; rfl

/-- A hart's solo-run state: program state, `PState`, promises. -/
abbrev HX := HState × PState × GSet Nat

end Weak.Prom.SailS0
