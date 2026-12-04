/-
Weak/Prom: **THE VERDICT SHAPES of the rows** (plan of record rev 2, series U, §1.5 `SRow.lean`, §1.7; lane D0a;
decisions Rev 3 delta 3; spike U0.3, change `rpqurzxlnyxl`, `SpikeU03.lean` §3 and §7).

* `NoErrF P` — THE no-error definition (decisions Rev 3 delta 3): no program-half run of a hart of `P`, with any
  answers but TEXT-FAITHFUL FETCHES (`fetchOk P.txt`: every fetched byte inside the text is the text's; a fetch
  outside the text is unconstrained), reaches a Sail error node.  The plan's unguarded `NoErr` is not
  provable by any per-program cover: the program half answers a fetch with arbitrary bytes.
* `SailForbidden P O` — no valid machine run of `P` satisfies the outcome `O` (over the run's label streams and its
  final bytes `PF.lastByte`), and `NoErrF P`: "forbidden" under the owner's havoc semantics.
* The outcome vocabulary over label streams: `obsL` (the value of the `k`-th load-like label), `memL` (the memory
  labels, `SailL.isMemL`), `doneL` (a hart made `n` memory labels), `memVal` (the little-endian value of `n` final
  bytes, THE decoder `leVal`).  `obsLoad_obsL` (`run.obsLoad` IS `obsL` of the run's stream), `memL_trace`,
  `doneL_trace` read them off a run.  Each is invariant under `PLabel.erase` (`obsL_erase`, `memL_erase`,
  `doneL_erase`, the `_congr` forms), and `EraseInv` is the hypothesis `CplCor.refForbidden_of` asks of `O`.
* `noHavoc`, `NoHavoc`, `noHavoc_of` — from `NoErrF P` and the FETCH EXPORT of the row's adequacy
  (`SailL.sail_adequacy_g`'s `Q` branch, `SailL.sail_adequacy_textF`), no started hart of a valid run ends at a Sail
  error node.  `SailForbidden` does NOT include this machine-level claim (its havoc half is `NoErrF`, about
  program-half runs), and no row states `NoHavoc` yet: notes/progress/U-final.md §8's follow-up.
Scope: the statements with these shapes are about M-mode programs (the boot pins); `NoErrF` assumes text-faithful
fetches.  The spec-level scope (no FENCE.I, no devices/CMOs, NA-6, `amoSrcOk`) is `Ref.InScope` (RefSail.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SProg
import Weak.Prom.SailLRules

namespace Weak.Prom.Prog

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image)
open Weak.Prom
open Weak.Prom.PF (Trace PFRun PFRun.trace PFRun.obsLoad loadLikeTvs loadsOf obsOf validRun_soloD)
open Weak.Prom.SailS0 (fetchOk)
open Weak.Prom.SailL (isMemL memEvS fetchesOk)
open PLabel

/-! ## 1. No error; forbidden -/

/-- **`NoErrF P`** (decisions Rev 3 delta 3): no program-half run of a hart of `P` from its start state, with any
answers but text-faithful fetches (`fetchOk P.txt`: every fetched byte INSIDE the text is the text's; a fetch outside
the text is unconstrained), ends at a Sail error node.  A statement about program-half runs: that the harts of a VALID
machine run are text-faithful is exported by the row's adequacy (`sail_adequacy_textF`/`_g`), and the machine-level
`NoHavoc` (§5) combines the two. -/
def NoErrF (P : SProg) : Prop :=
  ∀ (h : Nat) (s : HState) (L : List PLabel) (q : HState), P.start[h]? = some s →
    progRun (PF.anyFab pstepV2) () s L q → (∀ l ∈ L, fetchOk P.txt l) → ¬ HL.sailErr q

/-- **`SailForbidden P O`** (plan §1.5 with `NoErrF`): over every initial fabric `d0`, final memory `M` and valid run of
machine v2 over the Sail emission `pstepV2` from `P`'s image and harts, the outcome `O` does not hold of the run's label
streams and final bytes; and no hart with text-faithful fetches reaches a Sail error (`NoErrF P`, a statement about
program-half runs, not about the valid runs: see `NoErrF`).  Scope of the statement: M-mode programs (the boot pins);
`NoErrF` assumes text-faithful fetches. -/
def SailForbidden (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  (∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates), PF.validRun pstepV2 P.img d0 P.start M run →
     ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x)) ∧ NoErrF P

/-- Both halves of a verdict from ONE argument per valid run (TRANSITIONAL, item 1 lane CORE: the havoc half is still
`NoErrF`; lane SWITCH drops `hE`). -/
theorem SailForbidden.intro {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop} (hE : NoErrF P)
    (h : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
      PF.validRun pstepV2 P.img d0 P.start M run →
        ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x) ∧ SailL.NoHavocRun P.start run) :
    SailForbidden P O :=
  ⟨fun d0 M run hv => (h d0 M run hv).1, hE⟩

/-- The valid-run half of a verdict (`SailForbidden`'s first component; plan §1.7's `sail_<row>_valid` fallback). -/
theorem SailForbidden.valid {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop} (hS : SailForbidden P O)
    {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 P.img d0 P.start M run) :
    ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x) :=
  hS.1 d0 M run hv

/-! ## 2. The outcome vocabulary -/

/-- The value of the `k`-th load-like label of a stream (`PF.obsOf`: little-endian, timestamps forgotten). -/
def obsL (L : List PLabel) (k : Nat) : Option Nat := ((L.filterMap loadLikeTvs)[k]?).map obsOf

/-- The memory labels of a stream (every load-like and write label, `SailL.isMemL`). -/
def memL (L : List PLabel) : List PLabel := L.filter isMemL

/-- **"Hart done"** (plan §1.5): the stream made at least `n` memory labels. -/
def doneL (n : Nat) (L : List PLabel) : Prop := n ≤ (memL L).length

/-- The little-endian value of the `n` bytes of `B` from `a` (THE decoder `leVal`). -/
def memVal (B : Nat → Nat) (a n : Nat) : Nat := leVal ((List.range n).map (fun k => B (a + k)))

instance (n : Nat) (L : List PLabel) : Decidable (doneL n L) := inferInstanceAs (Decidable (n ≤ _))

/-! ## 3. Reading the vocabulary off a run -/

/-- `run.obsLoad` IS `obsL` of the run's stream. -/
theorem obsLoad_obsL {P D : Type} (run : PFRun P D) (h k : Nat) :
    run.obsLoad h k = obsL ((run.trace h).map (·.1)) k := by
  unfold PFRun.obsLoad obsL loadsOf
  rw [List.filterMap_map]
  rfl

/-- The memory labels of a trace's stream are its memory entries' labels. -/
theorem memL_trace (τ : Trace) : memL (τ.map (·.1)) = (memEvS τ).map (·.1) := by
  unfold memL memEvS
  rw [List.filter_map]
  rfl

theorem doneL_trace (n : Nat) (τ : Trace) : doneL n (τ.map (·.1)) ↔ n ≤ (memEvS τ).length := by
  unfold doneL; rw [memL_trace, List.length_map]

/-! ## 4. Erase-invariance -/

theorem loadLikeTvs_erase (l : PLabel) : loadLikeTvs l.erase = (loadLikeTvs l).map eraseTs := by
  cases l <;> rfl

theorem obsOf_eraseTs (tvs : List (Nat × BitVec 8)) : obsOf (eraseTs tvs) = obsOf tvs := by
  simp only [obsOf, eraseTs, List.map_map]; rfl

theorem filterMap_loadLike_erase :
    ∀ L : List PLabel, (L.map PLabel.erase).filterMap loadLikeTvs = (L.filterMap loadLikeTvs).map eraseTs
  | [] => rfl
  | l :: L => by
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, loadLikeTvs_erase]
    cases loadLikeTvs l <;> simp [filterMap_loadLike_erase L]

@[simp] theorem obsL_erase (L : List PLabel) (k : Nat) : obsL (L.map PLabel.erase) k = obsL L k := by
  unfold obsL
  rw [filterMap_loadLike_erase, List.getElem?_map, Option.map_map]
  cases (L.filterMap loadLikeTvs)[k]? with
  | none => rfl
  | some tvs => exact congrArg some (obsOf_eraseTs tvs)

@[simp] theorem isMemL_erase (l : PLabel) : isMemL l.erase = isMemL l := by
  cases l <;> rfl

theorem memL_erase (L : List PLabel) : memL (L.map PLabel.erase) = (memL L).map PLabel.erase := by
  unfold memL
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro l _
  exact isMemL_erase l

@[simp] theorem doneL_erase (n : Nat) (L : List PLabel) : doneL n (L.map PLabel.erase) ↔ doneL n L := by
  unfold doneL; rw [memL_erase, List.length_map]

theorem obsL_congr {L L' : List PLabel} (h : L.map PLabel.erase = L'.map PLabel.erase) (k : Nat) :
    obsL L k = obsL L' k := by
  rw [← obsL_erase L, h, obsL_erase]

theorem memL_congr {L L' : List PLabel} (h : L.map PLabel.erase = L'.map PLabel.erase) :
    (memL L).map PLabel.erase = (memL L').map PLabel.erase := by
  rw [← memL_erase, h, memL_erase]

theorem doneL_congr {L L' : List PLabel} (h : L.map PLabel.erase = L'.map PLabel.erase) (n : Nat) :
    doneL n L ↔ doneL n L' := by
  rw [← doneL_erase n L, h, doneL_erase]

/-- An outcome is ERASE-INVARIANT (`CplCor.refForbidden_of`'s `hO`): it sees the streams only up to
`PLabel.erase`. -/
def EraseInv (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  ∀ T T' B, (∀ h, (T h).map PLabel.erase = (T' h).map PLabel.erase) → O T B → O T' B

/-- An outcome that does not change when every stream is erased is erase-invariant (for an outcome built from
`obsL`, `doneL`, `memVal`: `simp [obsL_erase, doneL_erase]` discharges `h`). -/
theorem EraseInv.of_self {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (h : ∀ T B, O (fun h => (T h).map PLabel.erase) B ↔ O T B) : EraseInv O := by
  intro T T' B hT hO
  rw [← h] at hO ⊢
  have e : (fun h => (T h).map PLabel.erase) = (fun h => (T' h).map PLabel.erase) := funext hT
  rwa [← e]

/-! ## 5. `memVal` -/

@[simp] theorem memVal_zero (B : Nat → Nat) (a : Nat) : memVal B a 0 = 0 := rfl

theorem memVal_succ (B : Nat → Nat) (a n : Nat) : memVal B a (n + 1) = B a + 256 * memVal B (a + 1) n := by
  unfold memVal
  rw [List.range_succ_eq_map, List.map_cons, leVal_cons, List.map_map]
  congr 3
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  congr 1
  omega

/-- `memVal` sees only the `n` bytes from `a`. -/
theorem memVal_congr {B B' : Nat → Nat} {a n : Nat} (h : ∀ k, k < n → B (a + k) = B' (a + k)) :
    memVal B a n = memVal B' a n := by
  unfold memVal
  congr 1
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.1 hk)

/-- `memVal` of the bytes `bs`. -/
theorem memVal_of_bytes {B : Nat → Nat} {a : Nat} {bs : List Nat}
    (h : ∀ k (hk : k < bs.length), B (a + k) = bs[k]) : memVal B a bs.length = leVal bs := by
  unfold memVal
  congr 1
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h k h2

/-- Byte 0 of `memVal` (bytes below 256). -/
theorem memVal_b0 {B : Nat → Nat} {a n : Nat} (hn : 0 < n) (hB : B a < 256) : memVal B a n % 256 = B a := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [memVal_succ]; omega

/-- A value with every byte above byte 0 zero is its byte 0. -/
theorem memVal_low {B : Nat → Nat} {a n : Nat} (hn : 0 < n) (h : ∀ k, 0 < k → k < n → B (a + k) = 0) :
    memVal B a n = B a := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [memVal_succ]
  have : memVal B (a + 1) n' = 0 := by
    unfold memVal
    apply leVal_eq_zero
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
    have := h (k + 1) (by omega) (by have := List.mem_range.1 hk; omega)
    rwa [show a + (k + 1) = a + 1 + k by omega] at this
  rw [this]; omega

/-! ## 6. No havoc -/

/-- A solo run forgets its memory half: a program-half run. -/
theorem progRun_of_solo {P : Type} {pst : P → Unit → PLabel → P → Unit → Prop} {img : Image} {M : List PMsg}
    {i : Nat} : ∀ {x y : P × PState × GSet Nat} {tr : Trace},
      soloSteps pst img M i x tr y → progRun pst () x.1 (tr.map (·.1)) y.1 := by
  intro x y tr h
  induction h with
  | refl x => exact .nil _
  | step x l ots p' ws' prom' tr y hp _ _ ih => exact .cons _ _ _ _ _ hp ih

/-- **NO HAVOC IN A VALID RUN** (decisions Rev 3 delta 3): with `NoErrF P` and the fetch export of the row's adequacy
(`SailL.sail_adequacy_g`'s `Q` branch or `SailL.sail_adequacy_textF`, at the text range `P.text`), every started
hart's final state is not a Sail error node. -/
theorem noHavoc {P : SProg} (hN : NoErrF P) {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 P.img d0 P.start M run) (hF : ∀ h, fetchesOk P.txt (run.trace h))
    {h : Nat} {s : HState} (hs : P.start[h]? = some s) :
    ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧ ¬ HL.sailErr ag.paSt := by
  obtain ⟨ag, hag, P0, _, hsolo⟩ := validRun_soloD hv.1 h s hs
  rw [hv.2] at hsolo
  refine ⟨ag, hag, hN h s _ _ hs (progRun_of_solo hsolo) ?_⟩
  intro l hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  exact hF h e (by unfold PFRun.trace; exact he)

/-- No hart of any valid run of `P` ends at a Sail error node. -/
def NoHavoc (P : SProg) : Prop :=
  ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates), PF.validRun pstepV2 P.img d0 P.start M run →
    ∀ (h : Nat) (s : HState), P.start[h]? = some s →
      ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧ ¬ HL.sailErr ag.paSt

/-- `NoHavoc` from `NoErrF` and the fetch export over every valid run. -/
theorem noHavoc_of {P : SProg} (hN : NoErrF P)
    (hF : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
      PF.validRun pstepV2 P.img d0 P.start M run → ∀ h, fetchesOk P.txt (run.trace h)) : NoHavoc P :=
  fun d0 M run hv _ _ hs => noHavoc hN hv (hF d0 M run hv) hs

end Weak.Prom.Prog
