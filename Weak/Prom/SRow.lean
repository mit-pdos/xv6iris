/-
Weak/Prom: **THE VERDICT SHAPES of the rows** (plan of record rev 2, series U, §1.5 `SRow.lean`, §1.7; lane D0a;
decisions Rev 3 delta 3; spike U0.3, change `rpqurzxlnyxl`, `SpikeU03.lean` §3 and §7).

Every verdict takes the reservation policy `Pr : BitVec 64 → Bool` (the SC's platform hook, a predicate of the
physical address; item 2) as its FIRST parameter, and is stated at that policy, over `pstepV2P Pr`; every row proves
it at every reservation policy `Pr`.
* `SailForbidden Pr P O` — no valid machine run of `P` at the policy `Pr` satisfies the outcome `O` (over the run's
  label streams and its final bytes `PF.lastByte`), and `NoHavoc Pr P`: "forbidden" under the owner's havoc semantics.
* `NoHavoc Pr P` — THE havoc half (item 1): no started hart of any VALID run of machine v2 over the Sail emission
  `pstepV2P Pr` from `P` ends at a Sail error node (it reads the run's FINAL configuration, `run.cfg.pcAgs[h]`'s
  `paSt`); error nodes are absorbing, so none is ever at one (`NoHavoc.ever`).  Each row proves it from the logic,
  through `SailForbidden.intro` and the `SailL.NoHavocRun` export of its adequacy call: the hart wp is false at an
  error node unless the hart's invariant is already vacuous there (`doomed`), and in a valid run of a row's program no
  started hart is doomed (`SailL.not_doomed`).  Runs in which a hart errs with its own promise outstanding are not
  valid runs and are not covered (HAVOC-PROM, MachFix.md:61-64: an open owner question).
* The outcome vocabulary over label streams: `obsL` (the value of the `k`-th load-like label), `memL` (the memory
  labels, `SailL.isMemL`), `doneL` (a hart made `n` memory labels), `memVal` (the little-endian value of `n` final
  bytes, THE decoder `leVal`).  `obsLoad_obsL` (`run.obsLoad` IS `obsL` of the run's stream), `memL_trace`,
  `doneL_trace` read them off a run.  Each is invariant under `PLabel.erase` (`obsL_erase`, `memL_erase`,
  `doneL_erase`, the `_congr` forms), and `EraseInv` is the hypothesis `CplCor.refForbidden_of` asks of `O`.
(The havoc half before item 1, `NoErrF` with `noHavoc`/`noHavoc_of`, is deleted: item 1's CLEANUP lane.)
Scope: the statements with these shapes are about M-mode programs (the boot pins).  The spec-level scope (no
FENCE.I, no devices/CMOs, NA-6, `amoSrcOk`) is `Ref.InScope` (RefSail.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SProg
import Weak.Prom.SailLRules

namespace Weak.Prom.Prog

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.Prom
open Weak.Prom.PF (Trace PFRun PFRun.trace PFRun.obsLoad loadLikeTvs loadsOf obsOf)
open Weak.Prom.SailL (isMemL memEvS)
open PLabel

/-! ## 1. No havoc; forbidden -/

/-- **`NoHavoc Pr P`** (item 1; [OWN.P8]/[OWN.P9] havoc): no started hart of any VALID run of machine v2 over the Sail
emission `pstepV2P Pr` (at the reservation policy `Pr`, item 2) from `P` ends at a Sail error node (`run.cfg.pcAgs[h]`,
the hart's agent in the run's final configuration); error nodes are absorbing, so none is ever at one (`NoHavoc.ever`).
Each row proves it from the logic: the hart wp is false at an error node unless the hart's invariant is already vacuous
there (`doomed`); in a valid run of a row's program no started hart is doomed (`SailL.not_doomed`).  Runs in which a
hart errs with its own promise outstanding are not valid runs and are not covered (HAVOC-PROM, MachFix.md:61-64: an open
owner question). -/
def NoHavoc (Pr : BitVec 64 → Bool) (P : SProg) : Prop :=
  ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun (pstepV2P Pr) P.img d0 P.start M run →
    ∀ (h : Nat) (s : HState), P.start[h]? = some s →
      ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧ ¬ HL.sailErr ag.paSt

/-- **"EVER"** (item 1; a root): at every reservation policy `Pr`, in a valid run, no state from which hart `h`
reaches its final agent is a Sail error node (`NoHavoc Pr` at the end; error nodes are absorbing,
`HL.sailErr_soloSteps`). -/
theorem NoHavoc.ever {Pr : BitVec 64 → Bool} {P : SProg} (hN : NoHavoc Pr P) {d0 : DevStates} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) P.img d0 P.start M run) {h : Nat} {s : HState}
    (hs : P.start[h]? = some s) {ag : PAgent HState} (hag : run.cfg.pcAgs[h]? = some ag)
    {z : HState × PState × GSet Nat} {B : Trace}
    (hB : soloSteps (PF.anyFab (pstepV2P Pr)) P.img M h z B (ag.paSt, ag.paWs, ag.paProm)) : ¬ HL.sailErr z.1 := by
  obtain ⟨ag', hag', hne⟩ := hN d0 M run hv h s hs
  rw [hag] at hag'; cases hag'
  exact fun he => hne (HL.sailErr_soloSteps hB he)

/-- **`SailForbidden Pr P O`** (plan §1.5; item 1; item 2): at the reservation policy `Pr`, no valid run of machine
v2 over the Sail emission `pstepV2P Pr` from `P` satisfies `O`, and no valid run havocs (`NoHavoc Pr P`).  Scope:
M-mode programs (the boot pins). -/
def SailForbidden (Pr : BitVec 64 → Bool) (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  (∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
     PF.validRun (pstepV2P Pr) P.img d0 P.start M run →
     ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x)) ∧ NoHavoc Pr P

/-- Both halves of a verdict from ONE argument per valid run (item 1): the outcome half and `SailL.NoHavocRun`, the
body of `NoHavoc Pr` at that run, which every row takes from its one adequacy call (at the row's policy `Pr`). -/
theorem SailForbidden.intro {Pr : BitVec 64 → Bool} {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (h : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
      PF.validRun (pstepV2P Pr) P.img d0 P.start M run →
        ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x) ∧ SailL.NoHavocRun P.start run) :
    SailForbidden Pr P O :=
  ⟨fun d0 M run hv => (h d0 M run hv).1, fun d0 M run hv => (h d0 M run hv).2⟩   -- NoHavocRun unfolds to the body

/-- The valid-run half of a verdict (`SailForbidden Pr`'s first component, at its policy; plan §1.7's
`sail_<row>_valid` fallback). -/
theorem SailForbidden.valid {Pr : BitVec 64 → Bool} {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (hS : SailForbidden Pr P O) {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun (pstepV2P Pr) P.img d0 P.start M run) :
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

end Weak.Prom.Prog
