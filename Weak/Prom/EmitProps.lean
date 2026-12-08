/-
Weak/Prom: **properties of emission v2** (plan of record rev 2, series U, §1.5; decisions Rev 3 deltas 2 and 6;
lane E2).

Pure facts about the program step `pstepV2P P` at EVERY reservation predicate `P` (Emit.lean header, "The
reservation predicate is a parameter"; item 2: there is no fixed-hook copy, the model's own predicate is one `P`):
* §0, THE GUARDS IN THE HEADER'S WORDS: Emit.lean §3's `lrscGuard`, `amoRdGuard`, `amoWrGuard`, `amoWbGuard`,
  `SailS0.amoBusy` and `amoAdj`, each restated as the condition the Emit header names (`lrscGuard_iff`, …,
  `amoAdj_iff`), so an edit that changes a guard's meaning breaks the build;
* `pstepV2P_tsBlind` — THE PROGRAM HALF IS TIMESTAMP-BLIND (`TsBlind`, ProgRun.lean): the channel keeps answered VALUES
  only (`Ix.racc : List (BitVec 8)`, `amoRd`) and no guard reads a timestamp.  Ported from the U0.4 (c) spike (change
  mvymuvomnvsm, `SpikeUEmit.lean`, over a scratch copy of the dispatch) to the real dispatch and its guards A-AMO-rd and
  A-AMO-adj (`amoAdj` reads the label's constructor only, `amoQuiet_erase`);
* `pstepV2P_fab` — a step whose label is in the completeness scope (`cmpOk`: not `LDev`) leaves the fabric unchanged and
  is a step at every fabric value (plan §1.5);
* §3, THE EXCLUSIVE ACCESSES: the Emit-side facts that the shape of a stream (RefStream.lean `shapeOk`; its proof,
  `pstepV2P_shape`, belongs to RefSail.lean, plan §1.5) needs, over Emit's own state: the pending AMO read `amoPend`,
  the window's exclusive write `exSeen`, the reachable-state invariant `ExInv` (true at every channel reset,
  `ExInv.of_ixNone`), and the label facts `labOk`.  Step by step: `pstepV2P_amoPend_some` (while an AMO read is pending
  the label is `LSilent`/`LRegW`/`LCtrl`, the boundary, or the AMO write at the read's base and width),
  `pstepV2P_amoPend_none`, `pstepV2P_exSeen` (an `LExStore` needs a window with no exclusive write yet: at most one per
  SC instruction), `pstepV2P_labOk`.  Along program runs (`progRun`, any answers): `progRun_amoRd_next` (between an AMO
  read and its write only `LSilent`/`LRegW`/`LCtrl` occur), `progRun_amoSt_prev` (every AMO write follows its own read
  so), `progRun_exStore_first` (an `LExStore` is the first exclusive write label of its instruction window).  All rest
  on the emission assumptions A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj and A-SC (Emit.lean header), through one inversion,
  `pstepV2P_foot` (the step's effect on the exclusive slot, `ExFoot`).  For `shapeOk` the scanner state of a run from
  `s` (with `ExInv s`, e.g. `s.ix = ixNone`) after a prefix ending in state `t` is related to Emit's by
  `amo = amoPend t.ix` and `sc = true → exSeen t.ix = true`; the step lemmas keep that relation and discharge each
  scanner clause.  The run lemmas are stated for `pstepV2P P`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.Emit
import Weak.Prom.Run

namespace Weak.Prom.EmitP

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Dsrc depsCtrl depsAddr depsVsrc paZ ebarNow ebarPark)
open Weak.Prom
open PLabel

theorem paZ_nonneg (pa : PAddr) : 0 ≤ paZ pa := by unfold paZ; omega

/-! ## 0. Emit's exclusive-access guards (Emit.lean §3) in the words of its header -/

/-- A-EXAL (both clauses; at an SC also A-SC), in the header's words. -/
theorem lrscGuard_iff {ix : Ix} {pa : PAddr} {n : Nat} :
    lrscGuard ix pa n = true ↔ (paZ pa).toNat % n = 0 ∧ ix.amoWr = false := by
  simp [lrscGuard]

/-- A-AMO-rd, in the header's words. -/
theorem amoRdGuard_iff {ix : Ix} : amoRdGuard ix = true ↔ ix.amoRd = none ∧ ix.amoWr = false := by
  simp [amoRdGuard]

/-- A-AMO, in the header's words. -/
theorem amoWrGuard_iff {ix : Ix} {pa : PAddr} {n : Nat} :
    amoWrGuard ix pa n = true ↔ (∃ old, ix.amoRd = some (paZ pa, old) ∧ old.length = n) ∧ ix.amoWr = false := by
  unfold amoWrGuard
  cases h : ix.amoRd with
  | none => simp
  | some r =>
    obtain ⟨b, old⟩ := r
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hl⟩, hw⟩; exact ⟨⟨old, ⟨rfl, rfl⟩, hl⟩, hw⟩
    · rintro ⟨⟨o, ⟨hb, rfl⟩, hl⟩, hw⟩; exact ⟨⟨hb, hl⟩, hw⟩

/-- A-AMO-wb, in the header's words. -/
theorem amoWbGuard_iff {old : List (BitVec 8)} : amoWbGuard old ↔ old ≠ [] := Iff.rfl

/-- No AMO read of this instruction is pending. -/
theorem amoBusy_eq_false_iff {ix : Ix} : SailS0.amoBusy ix = false ↔ ix.amoRd = none ∨ ix.amoWr = true := by
  unfold SailS0.amoBusy
  cases h : ix.amoRd <;> cases hw : ix.amoWr <;> simp

/-- A-AMO-adj, in the header's words. -/
theorem amoAdj_iff {ix : Ix} {l : PLabel} :
    amoAdj ix l ↔ ix.amoRd = none ∨ ix.amoWr = true ∨ amoQuiet l = true := by
  unfold amoAdj; rw [amoBusy_eq_false_iff, or_assoc]

/-! ## 1. Timestamp blindness (the U0.4 (c) spike, on the real dispatch) -/

/-- A label that carries answers (the only ones `PLabel.erase` changes). -/
def isRdL : PLabel → Bool
  | LLoad .. | LExLoad .. | LAmoLd .. | LIFetch .. => true
  | _ => false

theorem erase_self {l : PLabel} (hl : isRdL l = false) : l.erase = l := by
  cases l <;> first | rfl | simp [isRdL] at hl

/-- A label erasing like a non-read label IS that label. -/
theorem erase_nonRd {l l' : PLabel} (he : l'.erase = l.erase) (hl : isRdL l = false) : l' = l := by
  rw [erase_self hl] at he
  cases l' <;> first | exact he | (subst he; simp [isRdL, PLabel.erase] at hl)

theorem erase_eq_LLoad {l' : PLabel} {aq rl : Bool} {b : Int} {tvs : List (Nat × BitVec 8)} {a : List Dsrc}
    (he : l'.erase = (LLoad aq rl b tvs a).erase) :
    ∃ tvs', l' = LLoad aq rl b tvs' a ∧ tvs'.map Prod.snd = tvs.map Prod.snd := by
  cases l' with
  | LLoad aq' rl' b' tvs' a' =>
    simp only [PLabel.erase, LLoad.injEq] at he
    obtain ⟨rfl, rfl, rfl, h, rfl⟩ := he
    exact ⟨tvs', rfl, eraseTs_eq_iff.1 h⟩
  | _ => simp [PLabel.erase] at he

theorem erase_eq_LExLoad {l' : PLabel} {aq rl : Bool} {b : Int} {tvs : List (Nat × BitVec 8)} {a : List Dsrc}
    (he : l'.erase = (LExLoad aq rl b tvs a).erase) :
    ∃ tvs', l' = LExLoad aq rl b tvs' a ∧ tvs'.map Prod.snd = tvs.map Prod.snd := by
  cases l' with
  | LExLoad aq' rl' b' tvs' a' =>
    simp only [PLabel.erase, LExLoad.injEq] at he
    obtain ⟨rfl, rfl, rfl, h, rfl⟩ := he
    exact ⟨tvs', rfl, eraseTs_eq_iff.1 h⟩
  | _ => simp [PLabel.erase] at he

theorem erase_eq_LAmoLd {l' : PLabel} {aq : Bool} {b : Int} {tvs : List (Nat × BitVec 8)} {a : List Dsrc}
    (he : l'.erase = (LAmoLd aq b tvs a).erase) :
    ∃ tvs', l' = LAmoLd aq b tvs' a ∧ tvs'.map Prod.snd = tvs.map Prod.snd := by
  cases l' with
  | LAmoLd aq' b' tvs' a' =>
    simp only [PLabel.erase, LAmoLd.injEq] at he
    obtain ⟨rfl, rfl, h, rfl⟩ := he
    exact ⟨tvs', rfl, eraseTs_eq_iff.1 h⟩
  | _ => simp [PLabel.erase] at he

theorem erase_eq_LIFetch {l' : PLabel} {b : Int} {tvs : List (Nat × BitVec 8)}
    (he : l'.erase = (LIFetch b tvs).erase) :
    ∃ tvs', l' = LIFetch b tvs' ∧ tvs'.map Prod.snd = tvs.map Prod.snd := by
  cases l' with
  | LIFetch b' tvs' =>
    simp only [PLabel.erase, LIFetch.injEq] at he
    obtain ⟨rfl, h⟩ := he
    exact ⟨tvs', rfl, eraseTs_eq_iff.1 h⟩
  | _ => simp [PLabel.erase] at he

/-- `answers` reads only the answered bytes (and their number). -/
theorem answers_blind {n : Nat} {w : BitVec (8 * n)} {tvs tvs' : List (Nat × BitVec 8)}
    (pre : List (Nat × BitVec 8)) (h : tvs'.map Prod.snd = tvs.map Prod.snd) (ha : answers n w (pre ++ tvs)) :
    answers n w (pre ++ tvs') := by
  obtain ⟨h1, h2⟩ := ha
  have hl : tvs'.length = tvs.length := by simpa using congrArg List.length h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [List.length_append, hl, ← List.length_append]; exact h1
  · rw [List.map_append, h, ← List.map_append]; exact h2 j hj

theorem answers_blind0 {n : Nat} {w : BitVec (8 * n)} {tvs tvs' : List (Nat × BitVec 8)}
    (h : tvs'.map Prod.snd = tvs.map Prod.snd) (ha : answers n w tvs) : answers n w tvs' := by
  simpa using answers_blind [] h (by simpa using ha)

/-- THE RAM READ ARM IS TIMESTAMP-BLIND (`racc : List (BitVec 8)`; A-AMO-rd reads the slot, not the label). -/
theorem ramRead_blind {h : HState} {n : Nat} {pa : PAddr} {ak : AK}
    {k : Result ((BitVec (8 * n)) × Option Bool) Unit → SailM Unit} {l l' : PLabel} {h' : HState}
    (he : l'.erase = l.erase) (H : ramRead h n pa ak k l h') : ramRead h n pa ak k l' h' := by
  unfold ramRead at H ⊢
  obtain ⟨htt, H⟩ := H
  refine ⟨htt, ?_⟩
  split at H
  · rename_i hif
    rw [if_pos hif]
    obtain ⟨w, tvs, ha, rfl, hh⟩ := H
    obtain ⟨tvs', rfl, ht⟩ := erase_eq_LIFetch he
    exact ⟨w, tvs', answers_blind0 ht ha, rfl, hh⟩
  · rename_i hif
    rw [if_neg hif]
    split at H
    · rename_i hex
      rw [if_pos hex]
      obtain ⟨w, tvs, ha, h1, h2, h3, h4, H⟩ := H
      split at H
      · rename_i hlr
        obtain ⟨hg, rfl, hix⟩ := H
        obtain ⟨tvs', rfl, ht⟩ := erase_eq_LExLoad he
        refine ⟨w, tvs', answers_blind0 ht ha, h1, h2, h3, h4, ?_⟩
        rw [if_pos hlr]
        exact ⟨hg, rfl, hix⟩
      · rename_i hlr
        obtain ⟨hg, rfl, hix⟩ := H
        obtain ⟨tvs', rfl, ht⟩ := erase_eq_LAmoLd he
        refine ⟨w, tvs', answers_blind0 ht ha, h1, h2, h3, h4, ?_⟩
        rw [if_neg hlr]
        exact ⟨hg, rfl, by rw [hix, ht]⟩
    · rename_i hex
      rw [if_neg hex]
      obtain ⟨tvs, hne, hlen, hsp, rfl, H⟩ := H
      obtain ⟨tvs', rfl, ht⟩ := erase_eq_LLoad he
      have hl : tvs'.length = tvs.length := by simpa using congrArg List.length ht
      refine ⟨tvs', ?_, by rw [hl]; exact hlen, by rw [hl]; exact hsp, rfl, ?_⟩
      · intro h0
        subst h0
        exact hne (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
      · split at H
        · rename_i hc
          have hc' : h.ix.racc.length + tvs'.length = n := by rw [hl]; exact hc
          rw [if_pos hc']
          obtain ⟨w, ha, hh⟩ := H
          exact ⟨w, answers_blind _ ht ha, hh⟩
        · rename_i hc
          have hc' : ¬ (h.ix.racc.length + tvs'.length = n) := by rw [hl]; exact hc
          rw [if_neg hc']
          rw [H, ht]

theorem barLabel_nonRd (b : barrier_kind) : isRdL (barLabel b) = false := by
  unfold barLabel; split
  · rfl
  · split <;> rfl

theorem bndStepP_nonRd {P : BitVec 64 → Bool} {h : HState} {l : PLabel} {h' : HState} (H : bndStepP P h l h') :
    isRdL l = false := by
  unfold bndStepP at H
  rcases H with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, rfl, _⟩ <;> rfl

theorem regWriteStep_nonRd {h : HState} {r : Register} {v : RegisterType r} {k : PUnit → SailM Unit} {l : PLabel}
    {h' : HState} (H : regWriteStep h r v k l h') : isRdL l = false := by
  obtain ⟨_, H⟩ := H
  split at H
  · rw [H]; rfl
  · split at H <;> (rw [H]; rfl)

theorem ramWrite_nonRd {h : HState} {n : Nat} {pa : PAddr} {ak : AK} {v : BitVec (8 * n)}
    {k : Result (Option Bool) Unit → SailM Unit} {l : PLabel} {h' : HState}
    (H : ramWrite h n pa ak v k l h') : isRdL l = false := by
  simp only [ramWrite] at H
  obtain ⟨_, H⟩ := H
  split at H
  · split at H
    · obtain ⟨_, H⟩ := H
      rcases H with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    · obtain ⟨_, rfl, _⟩ := H; rfl
  · obtain ⟨_, _, _, _, rfl, _⟩ := H; rfl

/-- A read label comes only from the RAM read arm. -/
theorem hnodeStepP_rd {P : BitVec 64 → Bool} {h : HState} {d d' : DevStates} {l : PLabel} {h' : HState}
    (H : hnodeStepP P h d l h' d') (hr : isRdL l = true) :
    ∃ n va req k, h.m = .impure (.ok (.memRead n va req)) k ∧ devAddr req.pa = false ∧ d' = d ∧
      ramRead h n req.pa req.access_kind k l h' := by
  obtain ⟨cpu, m, rs, fn, ix⟩ := h
  cases m with
  | pure u =>
    simp only [hnodeStepP] at H
    rw [bndStepP_nonRd H.2] at hr; cases hr
  | impure call k =>
    cases call with
    | error e => simp only [hnodeStepP] at H
    | ok o =>
      cases o with
      | memRead n va req =>
        simp only [hnodeStepP] at H
        split at H
        · obtain ⟨_, _, rfl, _⟩ := H; cases hr
        · rename_i hdev
          exact ⟨n, va, req, k, rfl, by simpa using hdev, H.1, H.2⟩
      | regRead r =>
        simp only [hnodeStepP] at H
        obtain ⟨_, H⟩ := H
        split at H <;> (rw [H.1] at hr; cases hr)
      | regWrite r v =>
        simp only [hnodeStepP] at H
        rw [regWriteStep_nonRd H.2] at hr; cases hr
      | memWrite n va req =>
        simp only [hnodeStepP] at H
        split at H
        · split at H
          · obtain ⟨_, rfl, _⟩ := H; cases hr
          · rw [ramWrite_nonRd H.2] at hr; cases hr
        · exact H.elim
      | barrier b =>
        simp only [hnodeStepP] at H
        rw [H.1, barLabel_nonRd] at hr; cases hr
      | getCycleCount =>
        simp only [hnodeStepP] at H
        obtain ⟨_, rfl, _⟩ := H; cases hr
      | choose p =>
        simp only [hnodeStepP] at H
        obtain ⟨_, rfl, _⟩ := H; cases hr
      | readRam => simp only [hnodeStepP] at H
      | writeRam => simp only [hnodeStepP] at H
      | _ =>
        simp only [hnodeStepP] at H
        rw [H.1] at hr; cases hr

/-- `amoQuiet` (A-AMO-adj) reads the label's constructor only. -/
theorem amoQuiet_erase (l : PLabel) : amoQuiet l.erase = amoQuiet l := by
  cases l <;> rfl

theorem amoAdj_blind {ix : Ix} {l l' : PLabel} (he : l'.erase = l.erase) (H : amoAdj ix l) : amoAdj ix l' := by
  rw [amoAdj_iff] at H ⊢
  rcases H with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    rw [← amoQuiet_erase, he, amoQuiet_erase]; exact h

/-! ## 2. The fabric -/

/-- A node step in the completeness scope leaves the fabric unchanged and is a step at every fabric value. -/
theorem hnodeStepP_fab {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel}
    (H : hnodeStepP P s d l s' d') (hc : l.cmpOk = true) : d' = d ∧ ∀ e, hnodeStepP P s e l s' e := by
  obtain ⟨cpu, m, rs, fn, ix⟩ := s
  cases m with
  | pure u =>
    simp only [hnodeStepP] at H
    exact ⟨H.1, fun _ => ⟨rfl, H.2⟩⟩
  | impure call k =>
    cases call with
    | error e => simp only [hnodeStepP] at H
    | ok o =>
      cases o with
      | regRead r =>
        simp only [hnodeStepP] at H
        exact ⟨H.1, fun _ => ⟨rfl, H.2⟩⟩
      | regWrite r v =>
        simp only [hnodeStepP] at H
        exact ⟨H.1, fun _ => ⟨rfl, H.2⟩⟩
      | memRead n va req =>
        simp only [hnodeStepP] at H
        split at H
        · obtain ⟨_, _, rfl, _⟩ := H; simp [PLabel.cmpOk] at hc
        · rename_i hdev
          refine ⟨H.1, fun _ => ?_⟩
          simp only [hnodeStepP, hdev, Bool.false_eq_true, ↓reduceIte]
          first | exact ⟨rfl, H.2⟩ | exact ⟨trivial, H.2⟩ | exact H.2
      | memWrite n va req =>
        simp only [hnodeStepP] at H
        split at H
        · rename_i v hv
          split at H
          · obtain ⟨_, rfl, _⟩ := H; simp [PLabel.cmpOk] at hc
          · rename_i hdev
            refine ⟨H.1, fun _ => ?_⟩
            simp only [hnodeStepP, hv, hdev, Bool.false_eq_true, ↓reduceIte]
            first | exact ⟨rfl, H.2⟩ | exact ⟨trivial, H.2⟩ | exact H.2
        · exact H.elim
      | barrier b =>
        simp only [hnodeStepP] at H
        exact ⟨H.2.1, fun _ => ⟨H.1, rfl, H.2.2⟩⟩
      | getCycleCount =>
        simp only [hnodeStepP] at H
        obtain ⟨c, h1, rfl, h3⟩ := H
        exact ⟨rfl, fun _ => ⟨c, h1, rfl, h3⟩⟩
      | choose p =>
        simp only [hnodeStepP] at H
        obtain ⟨c, h1, rfl, h3⟩ := H
        exact ⟨rfl, fun _ => ⟨c, h1, rfl, h3⟩⟩
      | readRam => simp only [hnodeStepP] at H
      | writeRam => simp only [hnodeStepP] at H
      | _ =>
        simp only [hnodeStepP] at H
        exact ⟨H.2.1, fun _ => ⟨H.1, rfl, H.2.2⟩⟩

end Weak.Prom.EmitP

namespace Weak.Prom

open MachCSL MachCSL.Stdpp Iris.Std
open EmitP

/-- **THE PROGRAM HALF IS TIMESTAMP-BLIND** at every reservation predicate (plan §1.5; the U0.4 (c) spike over the
real dispatch). -/
theorem pstepV2P_tsBlind (P : BitVec 64 → Bool) : TsBlind (pstepV2P P) := by
  intro p d l p' d' l' he H
  cases hr : isRdL l with
  | false => rw [erase_nonRd he hr]; exact H
  | true =>
    obtain ⟨hc, H⟩ := H
    refine ⟨hc, ?_⟩
    obtain ⟨cpu, m, rs, fn, ix⟩ := p
    cases fn with
    | some f =>
      obtain ⟨p1, p2, p3, p4⟩ := f
      simp only [hstepP] at H
      rw [H.1] at hr; cases hr
    | none =>
      simp only [hstepP] at H ⊢
      obtain ⟨Hn, hadj⟩ := H
      obtain ⟨n, va, req, k, hm, hdev, hd, hR⟩ := hnodeStepP_rd Hn hr
      simp only at hm
      subst hm
      refine ⟨?_, amoAdj_blind he hadj⟩
      simp only [hnodeStepP, hdev, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hd, ramRead_blind he hR⟩

/-- **A STEP IN THE COMPLETENESS SCOPE IS FABRIC-FREE** (plan §1.5), at every reservation predicate: it leaves the
fabric unchanged and is a step at every fabric value. -/
theorem pstepV2P_fab {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel}
    (H : pstepV2P P s d l s' d') (hc : l.cmpOk = true) : d' = d ∧ ∀ e, pstepV2P P s e l s' e := by
  obtain ⟨hcpu, H⟩ := H
  obtain ⟨cpu, m, rs, fn, ix⟩ := s
  cases fn with
  | some f =>
    obtain ⟨p1, p2, p3, p4⟩ := f
    simp only [hstepP] at H
    exact ⟨H.2.1, fun _ => ⟨hcpu, H.1, rfl, H.2.2⟩⟩
  | none =>
    simp only [hstepP] at H
    obtain ⟨Hn, hadj⟩ := H
    obtain ⟨hd, he⟩ := hnodeStepP_fab Hn hc
    exact ⟨hd, fun e => ⟨hcpu, he e, hadj⟩⟩

end Weak.Prom

namespace Weak.Prom.EmitP

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Dsrc depsCtrl depsAddr depsVsrc paZ ebarNow ebarPark)
open Weak.Prom
open PLabel

/-! ## 3. The exclusive accesses (the Emit side of the stream shape) -/

/-- The labels of the exclusive slot: the AMO halves, the SC answers and the end of SC, the boundary. -/
def exL : PLabel → Bool
  | LAmoLd .. | LAmoSt .. | LExStore .. | LExFail | LInstr => true
  | _ => false

/-- The labels that may come between an AMO's read and its write: `LSilent`, `LRegW`, `LCtrl`. -/
def silL : PLabel → Bool
  | LSilent | LRegW .. | LCtrl .. => true
  | _ => false

/-- The exclusive write labels (`LExStore`, `LExFail`). -/
def exW : PLabel → Bool
  | LExStore .. | LExFail => true
  | _ => false

/-- What a label of Emit promises about its own fields: memory bases are ≥ 0, written data is nonempty, and (A-EXAL)
an LR or SC is aligned to its width. -/
def labOk : PLabel → Prop
  | LLoad _ _ x _ _ | LAmoLd _ x _ _ => 0 ≤ x
  | LExLoad _ _ x tvs _ => 0 ≤ x ∧ x.toNat % tvs.length = 0
  | LStore _ _ x dd _ _ => 0 ≤ x ∧ dd ≠ []
  | LExStore _ _ x dd _ _ => 0 ≤ x ∧ dd ≠ [] ∧ x.toNat % dd.length = 0
  | LAmoSt _ _ dd _ _ => dd ≠ []
  | _ => True

/-- THE AMO READ PENDING in a channel: the base and the width of this instruction's AMO read, until its exclusive
write (the AMO write half, `amoWr`) or its failed-`amocas` write-back (`wbDone`). -/
def amoPend (ix : Ix) : Option (Int × Nat) :=
  if ix.amoWr = false ∧ ix.wbDone = false then ix.amoRd.map (fun x => (x.1, x.2.length)) else none

/-- THE WINDOW HAS HAD AN EXCLUSIVE WRITE: `amoWr` (the AMO write half, or an SC write with either answer, A-SC) or
the end-of-SC `LExFail` (`scEnd`). -/
def exSeen (ix : Ix) : Bool := ix.amoWr || ix.scEnd

/-- THE REACHABLE-STATE INVARIANT of the exclusive slot: the end-of-SC event and the write-back happen at the
boundary (the Sail node is `.pure` from then on), and no FENCE.TSO half is parked while an AMO read is pending. -/
structure ExInv (s : HState) : Prop where
  scEnd : s.ix.scEnd = true → ∃ u, s.m = .pure u
  wbDone : s.ix.wbDone = true → ∃ u, s.m = .pure u
  fn : ∀ p, amoPend s.ix = some p → s.fn = none

/-- THE EFFECT OF ONE STEP ON THE EXCLUSIVE SLOT (`amoRd`, `amoWr`, `wbDone`, `scEnd`), by the arm that took it. -/
inductive ExFoot : HState → PLabel → HState → Prop
  /-- the AMO read half (A-AMO-rd: the slot is fresh) -/
  | amoRd {s s' : HState} {aq : Bool} {x : Int} {tvs : List (Nat × BitVec 8)} {a : List Dsrc}
      (hm : ∀ u, s.m ≠ .pure u) (hfn : s.fn = none) (hr : s.ix.amoRd = none) (hw : s.ix.amoWr = false)
      (hix : s'.ix = { s.ix with amoRd := some (x, tvs.map Prod.snd) }) (hfn' : s'.fn = s.fn) :
      ExFoot s (LAmoLd aq x tvs a) s'
  /-- the AMO write half (A-AMO: after the read, at its base and width, once) -/
  | amoWr {s s' : HState} {rl : Bool} {x : Int} {dd : List (BitVec 8)} {a v : List Dsrc} {old : List (BitVec 8)}
      (hm : ∀ u, s.m ≠ .pure u) (hfn : s.fn = none) (hr : s.ix.amoRd = some (x, old))
      (hlen : old.length = dd.length) (hw : s.ix.amoWr = false) (hix : s'.ix = { s.ix with amoWr := true })
      (hfn' : s'.fn = s.fn) :
      ExFoot s (LAmoSt rl x dd a v) s'
  /-- the failed-`amocas` write-back (A-AMO-wb: at least one byte; checked by `labOk`) -/
  | wb {s s' : HState} {x : Int} {dd : List (BitVec 8)} {a : List Dsrc} (u : Unit) (hm : s.m = .pure u)
      (hfn : s.fn = none) (hr : s.ix.amoRd = some (x, dd)) (hw : s.ix.amoWr = false) (hb : s.ix.wbDone = false)
      (hs' : s' = { s with ix := { s.ix with wbDone := true } }) :
      ExFoot s (LAmoSt false x dd a []) s'
  /-- the SC write, success (A-SC: the window's first exclusive write) -/
  | scSt {s s' : HState} {aq rl : Bool} {x : Int} {dd : List (BitVec 8)} {a v : List Dsrc}
      (hm : ∀ u, s.m ≠ .pure u) (hfn : s.fn = none) (hw : s.ix.amoWr = false)
      (hix : s'.ix = { s.ix with scOk := true, amoWr := true }) (hfn' : s'.fn = s.fn) :
      ExFoot s (LExStore aq rl x dd a v) s'
  /-- the SC write, the memory-level failure answer (A-SC) -/
  | scFail {s s' : HState} (hm : ∀ u, s.m ≠ .pure u) (hfn : s.fn = none) (hw : s.ix.amoWr = false)
      (hix : s'.ix = { s.ix with amoWr := true }) (hfn' : s'.fn = s.fn) :
      ExFoot s LExFail s'
  /-- the end-of-SC `LExFail` at the boundary -/
  | scEnd {s s' : HState} (u : Unit) (hm : s.m = .pure u) (hfn : s.fn = none)
      (hs' : s' = { s with ix := { s.ix with scEnd := true } }) :
      ExFoot s LExFail s'
  /-- the boundary: the channel reset -/
  | instr {s s' : HState} (hfn : s.fn = none) (hix : s'.ix = ixNone) (hfn' : s'.fn = s.fn) : ExFoot s LInstr s'
  /-- every other step: the slot unchanged; a FENCE.TSO half parked only by a non-quiet label (a barrier); a
  `.pure` node kept -/
  | other {s s' : HState} {l : PLabel} (hl : exL l = false)
      (hslot : s'.ix.amoRd = s.ix.amoRd ∧ s'.ix.amoWr = s.ix.amoWr ∧ s'.ix.wbDone = s.ix.wbDone ∧
        s'.ix.scEnd = s.ix.scEnd)
      (hfn : s'.fn = none ∨ s'.fn = s.fn ∨ amoQuiet l = false) (hm : ∀ u, s.m = .pure u → s'.m = s.m) :
      ExFoot s l s'

theorem barLabel_exL (b : barrier_kind) : exL (barLabel b) = false := by
  unfold barLabel; split
  · rfl
  · split <;> rfl

theorem barLabel_amoQuiet (b : barrier_kind) : amoQuiet (barLabel b) = false := by
  unfold barLabel; split
  · rfl
  · split <;> rfl

theorem barLabel_labOk (b : barrier_kind) : labOk (barLabel b) := by
  unfold barLabel; split
  · trivial
  · split <;> trivial

/-- THE NODE DISPATCH'S FOOTPRINT on the exclusive slot, and its labels' fields. -/
theorem hnodeStepP_foot {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel}
    (hfn : s.fn = none) (H : hnodeStepP P s d l s' d') : labOk l ∧ ExFoot s l s' := by
  obtain ⟨cpu, m, rs, fn, ix⟩ := s
  change fn = none at hfn
  subst hfn
  cases m with
  | pure u =>
    simp only [hnodeStepP, bndStepP] at H
    obtain ⟨_, H⟩ := H
    rcases H with ⟨_, _, _, rfl, rfl⟩ | ⟨b, old, _, hrd, hwr, hwb, _, rfl, rfl, hne⟩ |
      ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨tick, _, _, rfl, rfl⟩
    · exact ⟨trivial, .scEnd u rfl rfl rfl⟩
    · exact ⟨amoWbGuard_iff.1 hne, .wb u rfl rfl hrd hwr hwb rfl⟩
    · exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ _ => rfl)⟩
    · exact ⟨trivial, .instr rfl rfl rfl⟩
  | impure call k =>
    have hm : ∀ u, (⟨cpu, .impure call k, rs, none, ix⟩ : HState).m ≠ .pure u := fun _ h => by cases h
    cases call with
    | error e => simp only [hnodeStepP] at H
    | ok o =>
      cases o with
      | regRead r =>
        simp only [hnodeStepP] at H
        obtain ⟨_, H⟩ := H
        split at H
        · obtain ⟨rfl, rfl⟩ := H
          exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
        · obtain ⟨rfl, rfl⟩ := H
          exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
      | regWrite r v =>
        simp only [hnodeStepP, regWriteStep] at H
        obtain ⟨_, rfl, H⟩ := H
        have hl : labOk l ∧ exL l = false := by
          split at H
          · subst H; exact ⟨trivial, rfl⟩
          · split at H <;> (subst H; exact ⟨trivial, rfl⟩)
        exact ⟨hl.1, .other hl.2 ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
      | memRead n va req =>
        simp only [hnodeStepP] at H
        split at H
        · obtain ⟨_, _, rfl, rfl⟩ := H
          exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
        · obtain ⟨_, H⟩ := H
          simp only [ramRead] at H
          obtain ⟨_, H⟩ := H
          split at H
          · obtain ⟨_, _, _, rfl, rfl⟩ := H
            exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
          · split at H
            · obtain ⟨_, tvs, hans, _, _, _, hfn', H⟩ := H
              split at H
              · obtain ⟨hg, rfl, hix⟩ := H
                obtain ⟨hal, -⟩ := lrscGuard_iff.1 hg
                exact ⟨⟨paZ_nonneg _, by rw [hans.1]; exact hal⟩,
                  .other rfl ⟨by rw [hix], by rw [hix], by rw [hix], by rw [hix]⟩
                  (Or.inr (Or.inl hfn')) (fun _ h => by cases h)⟩
              · obtain ⟨hg, rfl, hix⟩ := H
                obtain ⟨hr0, hw0⟩ := amoRdGuard_iff.1 hg
                exact ⟨paZ_nonneg _, .amoRd hm rfl hr0 hw0 hix hfn'⟩
            · obtain ⟨tvs, _, _, _, rfl, H⟩ := H
              refine ⟨by show 0 ≤ paZ req.pa + _; have := paZ_nonneg req.pa; omega, ?_⟩
              split at H
              · obtain ⟨_, _, rfl⟩ := H
                exact .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)
              · subst H
                exact .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)
      | memWrite n va req =>
        simp only [hnodeStepP] at H
        split at H
        · rename_i v hv
          split at H
          · obtain ⟨_, rfl, rfl⟩ := H
            exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
          · obtain ⟨_, H⟩ := H
            simp only [ramWrite] at H
            obtain ⟨hn0, H⟩ := H
            have hbl := Weak.wbytesLength n v
            have hbne : Weak.WeakInterpProj.wbytes n v ≠ [] := fun h0 => hn0 (by rw [h0] at hbl; exact hbl.symm)
            split at H
            · split at H
              · obtain ⟨hg, H⟩ := H
                obtain ⟨hal, hw0⟩ := lrscGuard_iff.1 hg
                rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨⟨paZ_nonneg _, hbne, by rw [hbl]; exact hal⟩, .scSt hm rfl hw0 rfl rfl⟩
                · exact ⟨trivial, .scFail hm rfl hw0 rfl rfl⟩
              · obtain ⟨hg, rfl, rfl⟩ := H
                obtain ⟨⟨old, hrd, hol⟩, hwr⟩ := amoWrGuard_iff.1 hg
                exact ⟨hbne, .amoWr hm rfl hrd (by rw [hol, hbl]) hwr rfl rfl⟩
            · obtain ⟨c, hc, hwc, _, rfl, H⟩ := H
              refine ⟨⟨by have := paZ_nonneg req.pa; omega, ?_⟩, ?_⟩
              · intro h0
                have := congrArg List.length h0
                simp only [List.length_take, List.length_drop, hbl, List.length_nil] at this
                omega
              · split at H
                · subst H; exact .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)
                · subst H; exact .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)
        · exact H.elim
      | barrier b =>
        simp only [hnodeStepP] at H
        obtain ⟨rfl, _, rfl⟩ := H
        exact ⟨barLabel_labOk b, .other (barLabel_exL b) ⟨rfl, rfl, rfl, rfl⟩
          (Or.inr (Or.inr (barLabel_amoQuiet b))) (fun _ h => by cases h)⟩
      | getCycleCount =>
        simp only [hnodeStepP] at H
        obtain ⟨_, rfl, _, rfl⟩ := H
        exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
      | choose p =>
        simp only [hnodeStepP] at H
        obtain ⟨_, rfl, _, rfl⟩ := H
        exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩
      | readRam => simp only [hnodeStepP] at H
      | writeRam => simp only [hnodeStepP] at H
      | _ =>
        simp only [hnodeStepP] at H
        obtain ⟨rfl, _, rfl⟩ := H
        exact ⟨trivial, .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl rfl)) (fun _ h => by cases h)⟩

/-- **THE STEP'S FOOTPRINT** on the exclusive slot: its label's fields (`labOk`), A-AMO-adj (`amoAdj`) when no FENCE.TSO
half is parked, and the arm's effect (`ExFoot`). -/
theorem pstepV2P_foot {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel}
    (H : pstepV2P P s d l s' d') : labOk l ∧ (s.fn = none → amoAdj s.ix l) ∧ ExFoot s l s' := by
  obtain ⟨_, H⟩ := H
  obtain ⟨cpu, m, rs, fn, ix⟩ := s
  cases fn with
  | some f =>
    obtain ⟨p1, p2, p3, p4⟩ := f
    simp only [hstepP] at H
    obtain ⟨rfl, _, rfl⟩ := H
    exact ⟨trivial, fun h => (by cases h), .other rfl ⟨rfl, rfl, rfl, rfl⟩ (Or.inl rfl) (fun _ _ => rfl)⟩
  | none =>
    simp only [hstepP] at H
    obtain ⟨Hn, hadj⟩ := H
    obtain ⟨h1, h2⟩ := hnodeStepP_foot rfl Hn
    exact ⟨h1, fun _ => hadj, h2⟩

/-- Every label of emission v2 has its fields in shape: memory bases ≥ 0, written data nonempty. -/
theorem pstepV2P_labOk {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel}
    (H : pstepV2P P s d l s' d') : labOk l :=
  (pstepV2P_foot H).1

/-! ### The pending AMO read and the window's exclusive write, step by step -/

theorem amoPend_eq_some {ix : Ix} {x : Int} {n : Nat} :
    amoPend ix = some (x, n) ↔
      ix.amoWr = false ∧ ix.wbDone = false ∧ ∃ old, ix.amoRd = some (x, old) ∧ old.length = n := by
  unfold amoPend
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    cases hr : ix.amoRd with
    | none => simp
    | some p =>
      obtain ⟨y, old⟩ := p
      simp only [h1, h2, true_and]
      constructor
      · intro hm
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨old, rfl, rfl⟩
      · rintro ⟨o, ho, rfl⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        rfl
  · rename_i h
    constructor
    · intro h'; cases h'
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ h

/-- The pending read depends only on the slot. -/
theorem amoPend_congr {ix ix' : Ix} (h1 : ix'.amoRd = ix.amoRd) (h2 : ix'.amoWr = ix.amoWr)
    (h3 : ix'.wbDone = ix.wbDone) : amoPend ix' = amoPend ix := by
  unfold amoPend; rw [h1, h2, h3]

theorem amoPend_none_of_amoWr {ix : Ix} (h : ix.amoWr = true) : amoPend ix = none := by
  unfold amoPend; simp [h]

theorem amoPend_none_of_wbDone {ix : Ix} (h : ix.wbDone = true) : amoPend ix = none := by
  unfold amoPend; simp [h]

@[simp] theorem amoPend_ixNone : amoPend ixNone = none := rfl

@[simp] theorem exSeen_ixNone : exSeen ixNone = false := rfl

/-- A pending AMO read makes A-AMO-adj a constraint on the label. -/
theorem amoQuiet_of_pend {ix : Ix} {l : PLabel} {p : Int × Nat} (hp : amoPend ix = some p) (ha : amoAdj ix l) :
    amoQuiet l = true := by
  obtain ⟨x, n⟩ := p
  obtain ⟨hw, -, old, hr, -⟩ := amoPend_eq_some.1 hp
  rw [amoAdj_iff] at ha
  rcases ha with h | h | h
  · rw [hr] at h; cases h
  · rw [hw] at h; cases h
  · exact h

theorem silL_of_amoQuiet {l : PLabel} (hq : amoQuiet l = true) (he : exL l = false) : silL l = true := by
  cases l <;> simp_all [amoQuiet, exL, silL]

/-- At an impure node neither the end-of-SC event nor the write-back has happened. -/
theorem ExInv.impure {s : HState} (I : ExInv s) (hm : ∀ u, s.m ≠ .pure u) :
    s.ix.scEnd = false ∧ s.ix.wbDone = false := by
  constructor
  · cases h : s.ix.scEnd
    · rfl
    · obtain ⟨u, hu⟩ := I.scEnd h; exact absurd hu (hm u)
  · cases h : s.ix.wbDone
    · rfl
    · obtain ⟨u, hu⟩ := I.wbDone h; exact absurd hu (hm u)

/-- The invariant holds at every channel reset (an instruction boundary, `hartInit`). -/
theorem ExInv.of_ixNone {s : HState} (h : s.ix = ixNone) : ExInv s where
  scEnd hs := by rw [h] at hs; cases hs
  wbDone hs := by rw [h] at hs; cases hs
  fn p hp := by rw [h, amoPend_ixNone] at hp; cases hp

/-- **THE INVARIANT IS PRESERVED** by every step. -/
theorem ExInv.step {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel} (I : ExInv s)
    (H : pstepV2P P s d l s' d') : ExInv s' := by
  obtain ⟨-, hadj, hf⟩ := pstepV2P_foot H
  cases hf with
  | amoRd hm hfn hr hw hix hfn' =>
    obtain ⟨hse, hwb⟩ := I.impure hm
    exact ⟨fun h => by simp [hix, hse] at h, fun h => by simp [hix, hwb] at h, fun _ _ => by rw [hfn', hfn]⟩
  | amoWr hm hfn hr hlen hw hix hfn' =>
    obtain ⟨hse, hwb⟩ := I.impure hm
    exact ⟨fun h => by simp [hix, hse] at h, fun h => by simp [hix, hwb] at h, fun _ _ => by rw [hfn', hfn]⟩
  | wb u hm hfn hr hw hb hs' =>
    subst hs'
    exact ⟨fun _ => ⟨u, hm⟩, fun _ => ⟨u, hm⟩, fun _ _ => hfn⟩
  | scSt hm hfn hw hix hfn' =>
    obtain ⟨hse, hwb⟩ := I.impure hm
    exact ⟨fun h => by simp [hix, hse] at h, fun h => by simp [hix, hwb] at h, fun _ _ => by rw [hfn', hfn]⟩
  | scFail hm hfn hw hix hfn' =>
    obtain ⟨hse, hwb⟩ := I.impure hm
    exact ⟨fun h => by simp [hix, hse] at h, fun h => by simp [hix, hwb] at h, fun _ _ => by rw [hfn', hfn]⟩
  | scEnd u hm hfn hs' =>
    subst hs'
    exact ⟨fun _ => ⟨u, hm⟩, fun _ => ⟨u, hm⟩, fun _ _ => hfn⟩
  | instr hfn hix hfn' =>
    refine ⟨fun h => ?_, fun h => ?_, fun p hp => ?_⟩
    · rw [hix] at h; cases h
    · rw [hix] at h; cases h
    · rw [hix, amoPend_ixNone] at hp; cases hp
  | other hl hslot hfn hm =>
    obtain ⟨h1, h2, h3, h4⟩ := hslot
    refine ⟨fun h => ?_, fun h => ?_, fun p hp => ?_⟩
    · rw [h4] at h
      obtain ⟨u, hu⟩ := I.scEnd h
      exact ⟨u, by rw [hm u hu, hu]⟩
    · rw [h3] at h
      obtain ⟨u, hu⟩ := I.wbDone h
      exact ⟨u, by rw [hm u hu, hu]⟩
    · rw [amoPend_congr h1 h2 h3] at hp
      have hn := I.fn p hp
      rcases hfn with h | h | h
      · exact h
      · rw [h, hn]
      · rw [amoQuiet_of_pend hp (hadj hn)] at h; cases h

/-- **WHILE AN AMO READ IS PENDING** (A-AMO-adj, A-AMO, A-AMO-wb) the step's label is `LSilent`/`LRegW`/`LCtrl` (the
read still pending), the boundary `LInstr`, or the AMO write at the read's base, as many bytes, nonempty (the read
done). -/
theorem pstepV2P_amoPend_some {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel} {x : Int}
    {n : Nat} (I : ExInv s) (H : pstepV2P P s d l s' d') (hp : amoPend s.ix = some (x, n)) :
    (silL l = true ∧ amoPend s'.ix = some (x, n)) ∨ (l = LInstr ∧ amoPend s'.ix = none) ∨
      (∃ rl dd a v, l = LAmoSt rl x dd a v ∧ dd.length = n ∧ dd ≠ [] ∧ amoPend s'.ix = none) := by
  obtain ⟨hok, hadj, hf⟩ := pstepV2P_foot H
  have hq := amoQuiet_of_pend hp (hadj (I.fn _ hp))
  obtain ⟨-, -, old0, hr0, hl0⟩ := amoPend_eq_some.1 hp
  cases hf with
  | amoRd hm hfn hr hw hix hfn' => rw [hr] at hr0; cases hr0
  | amoWr hm hfn hr hlen hw hix hfn' =>
    rw [hr] at hr0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr0)
    exact Or.inr (Or.inr ⟨_, _, _, _, rfl, by rw [← hlen, hl0], hok, amoPend_none_of_amoWr (by simp [hix])⟩)
  | wb u hm hfn hr hw hb hs' =>
    rw [hr] at hr0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr0)
    subst hs'
    exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hl0, hok, amoPend_none_of_wbDone rfl⟩)
  | scSt => cases hq
  | scFail => cases hq
  | scEnd => cases hq
  | instr hfn hix hfn' => exact Or.inr (Or.inl ⟨rfl, by rw [hix, amoPend_ixNone]⟩)
  | other hl hslot hfn hm =>
    obtain ⟨h1, h2, h3, -⟩ := hslot
    exact Or.inl ⟨silL_of_amoQuiet hq hl, by rw [amoPend_congr h1 h2 h3, hp]⟩

/-- **WITH NO AMO READ PENDING** the step is the AMO read (now pending, at its base, as many bytes as it answers), or
neither AMO half (none pending after). -/
theorem pstepV2P_amoPend_none {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel}
    (I : ExInv s) (H : pstepV2P P s d l s' d') (hp : amoPend s.ix = none) :
    (∃ aq x tvs a, l = LAmoLd aq x tvs a ∧ amoPend s'.ix = some (x, tvs.length)) ∨
      ((∀ aq x tvs a, l ≠ LAmoLd aq x tvs a) ∧ (∀ rl x dd a v, l ≠ LAmoSt rl x dd a v) ∧
        amoPend s'.ix = none) := by
  obtain ⟨-, -, hf⟩ := pstepV2P_foot H
  cases hf with
  | amoRd hm hfn hr hw hix hfn' =>
    obtain ⟨-, hwb⟩ := I.impure hm
    exact Or.inl ⟨_, _, _, _, rfl, amoPend_eq_some.2 ⟨by simp [hix, hw], by simp [hix, hwb],
      List.map Prod.snd _, by simp [hix], List.length_map ..⟩⟩
  | amoWr hm hfn hr hlen hw hix hfn' =>
    obtain ⟨-, hwb⟩ := I.impure hm
    rw [amoPend_eq_some.2 ⟨hw, hwb, _, hr, rfl⟩] at hp; cases hp
  | wb u hm hfn hr hw hb hs' =>
    rw [amoPend_eq_some.2 ⟨hw, hb, _, hr, rfl⟩] at hp; cases hp
  | scSt hm hfn hw hix hfn' =>
    exact Or.inr ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
      amoPend_none_of_amoWr (by simp [hix])⟩
  | scFail hm hfn hw hix hfn' =>
    exact Or.inr ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
      amoPend_none_of_amoWr (by simp [hix])⟩
  | scEnd u hm hfn hs' =>
    subst hs'
    exact Or.inr ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), hp⟩
  | instr hfn hix hfn' =>
    exact Or.inr ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), by rw [hix, amoPend_ixNone]⟩
  | other hl hslot hfn hm =>
    obtain ⟨h1, h2, h3, -⟩ := hslot
    refine Or.inr ⟨fun _ _ _ _ h => (by subst h; cases hl), fun _ _ _ _ _ h => (by subst h; cases hl), ?_⟩
    rw [amoPend_congr h1 h2 h3, hp]

/-- **THE WINDOW'S EXCLUSIVE WRITE** (A-SC): an `LExStore` needs a window with no exclusive write yet; an exclusive
write label (`LExStore`/`LExFail`) records one; only the boundary clears it.  So an SC instruction writes at most
once, and its `LExStore` is the first exclusive write label of its window. -/
theorem pstepV2P_exSeen {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel} (I : ExInv s)
    (H : pstepV2P P s d l s' d') :
    (∀ aq rl x dd a v, l = LExStore aq rl x dd a v → exSeen s.ix = false) ∧
      (exW l = true → exSeen s'.ix = true) ∧ (l = LInstr → exSeen s'.ix = false) ∧
      (l ≠ LInstr → exSeen s.ix = true → exSeen s'.ix = true) := by
  obtain ⟨-, -, hf⟩ := pstepV2P_foot H
  cases hf with
  | amoRd hm hfn hr hw hix hfn' =>
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun _ h => by simpa [exSeen, hix] using h⟩
  | amoWr hm hfn hr hlen hw hix hfn' =>
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun _ _ => by simp [exSeen, hix]⟩
  | wb u hm hfn hr hw hb hs' =>
    subst hs'
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun _ h => by simpa [exSeen] using h⟩
  | scSt hm hfn hw hix hfn' =>
    obtain ⟨hse, -⟩ := I.impure hm
    exact ⟨fun _ _ _ _ _ _ _ => (by simp [exSeen, hw, hse]), fun _ => (by simp [exSeen, hix]), fun h => (by cases h),
      fun _ _ => by simp [exSeen, hix]⟩
  | scFail hm hfn hw hix hfn' =>
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ => (by simp [exSeen, hix]), fun h => (by cases h),
      fun _ _ => by simp [exSeen, hix]⟩
  | scEnd u hm hfn hs' =>
    subst hs'
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ => (by simp [exSeen]), fun h => (by cases h),
      fun _ _ => by simp [exSeen]⟩
  | instr hfn hix hfn' =>
    exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun h => (by cases h), fun _ => (by rw [hix, exSeen_ixNone]),
      fun h => absurd rfl h⟩
  | other hl hslot hfn hm =>
    obtain ⟨-, h2, -, h4⟩ := hslot
    refine ⟨fun _ _ _ _ _ _ h => (by subst h; cases hl), fun h => ?_, fun h => (by subst h; cases hl),
      fun _ h => ?_⟩
    · revert hl h; cases l <;> simp [exL, exW]
    · unfold exSeen at h ⊢; rw [h2, h4]; exact h

/-- **AN LR READ FINDS ITS WINDOW WITHOUT AN EXCLUSIVE WRITE** (A-EXAL; lane C3): neither an exclusive write
(`amoWr`, the guard) nor the end-of-SC event (`scEnd`: at the boundary only, `ExInv`) precedes an `LExLoad` in its
instruction window. -/
theorem pstepV2P_lrFresh {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {aq rl : Bool} {x : Int}
    {tvs : List (Nat × BitVec 8)} {a : List Dsrc} (I : ExInv s) (H : pstepV2P P s d (LExLoad aq rl x tvs a) s' d') :
    exSeen s.ix = false := by
  obtain ⟨_, H⟩ := H
  obtain ⟨cpu, m, rs, fn, ix⟩ := s
  cases fn with
  | some f =>
    obtain ⟨p1, p2, p3, p4⟩ := f
    simp only [hstepP] at H
    obtain ⟨he, -⟩ := H
    cases he
  | none =>
    simp only [hstepP] at H
    obtain ⟨n, va, req, k, hm, -, -, hr⟩ := hnodeStepP_rd H.1 rfl
    have hse : ix.scEnd = false := (I.impure (fun u h => nomatch h.symm.trans hm)).1
    unfold ramRead at hr
    obtain ⟨-, hr⟩ := hr
    split at hr
    · obtain ⟨_, _, _, he, _⟩ := hr; cases he
    · split at hr
      · obtain ⟨_, _, _, _, _, _, _, hr⟩ := hr
        split at hr
        · obtain ⟨hg, -⟩ := hr
          have hw' : ix.amoWr = false := (lrscGuard_iff.1 hg).2
          show (ix.amoWr || ix.scEnd) = false
          rw [hw', hse]
        · obtain ⟨_, he, _⟩ := hr; cases he
      · obtain ⟨_, _, _, _, he, _⟩ := hr; cases he

/-! ### Along program runs (any answers, any fabric) -/

section runs

variable {P : BitVec 64 → Bool}

/-- The invariant holds along every program run. -/
theorem progRun_exInv {s q : HState} {L : List PLabel} (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) :
    ExInv s → ExInv q := by
  induction hr with
  | nil => exact id
  | cons s l s' L q hs _ ih =>
    intro I
    obtain ⟨d, d', hs⟩ := hs
    exact ih (I.step hs)

/-- From a pending AMO read, the first label that is not `LSilent`/`LRegW`/`LCtrl` is the boundary or the AMO write at
the read's base, as many bytes, nonempty. -/
theorem progRun_amoPend_next {x : Int} {n : Nat} {l : PLabel} {B : List PLabel} (M : List PLabel) :
    ∀ {s q : HState}, progRun (PF.anyFab (pstepV2P P)) () s (M ++ l :: B) q → ExInv s →
      amoPend s.ix = some (x, n) → (∀ m ∈ M, silL m = true) →
      silL l = true ∨ l = LInstr ∨ ∃ rl dd a v, l = LAmoSt rl x dd a v ∧ dd.length = n ∧ dd ≠ [] := by
  induction M with
  | nil =>
    intro s q hr I hp _
    rw [List.nil_append] at hr
    obtain ⟨s', ⟨d, d', hs⟩, -⟩ := progRun.cons_iff.1 hr
    rcases pstepV2P_amoPend_some I hs hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨rl, dd, a, v, h1, h2, h3, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rl, dd, a, v, h1, h2, h3⟩)
  | cons m M ih =>
    intro s q hr I hp hM
    rw [List.cons_append] at hr
    obtain ⟨s', ⟨d, d', hs⟩, hr'⟩ := progRun.cons_iff.1 hr
    have hm := hM m (List.mem_cons_self ..)
    rcases pstepV2P_amoPend_some I hs hp with ⟨-, hp'⟩ | ⟨rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩
    · exact ih hr' (I.step hs) hp' (fun m' h => hM m' (List.mem_cons_of_mem _ h))
    · cases hm
    · cases hm

/-- An AMO read needs no AMO read pending, and leaves its own pending. -/
theorem amoLd_step {s s' : HState} {d d' : DevStates} {aq : Bool} {x : Int} {tvs : List (Nat × BitVec 8)}
    {a : List Dsrc} (I : ExInv s) (H : pstepV2P P s d (LAmoLd aq x tvs a) s' d') :
    amoPend s.ix = none ∧ amoPend s'.ix = some (x, tvs.length) := by
  cases hp : amoPend s.ix with
  | some p =>
    obtain ⟨y, k⟩ := p
    rcases pstepV2P_amoPend_some I H hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, _, h, -⟩ <;> cases h
  | none =>
    rcases pstepV2P_amoPend_none I H hp with ⟨aq', x', tvs', a', h, hp'⟩ | ⟨h, -, -⟩
    · cases h; exact ⟨rfl, hp'⟩
    · exact absurd rfl (h aq x tvs a)

/-- **BETWEEN AN AMO READ AND ITS WRITE ONLY `LSilent`/`LRegW`/`LCtrl` OCCUR** (A-AMO-adj): after an `LAmoLd`, the first
label that is not one of them is the boundary `LInstr` (no write: a failed `amocas`) or the AMO write at the read's
base with as many bytes as the read answered, nonempty. -/
theorem progRun_amoRd_next {s q : HState} {A M B : List PLabel} {aq : Bool} {x : Int}
    {tvs : List (Nat × BitVec 8)} {a : List Dsrc} {l : PLabel}
    (hr : progRun (PF.anyFab (pstepV2P P)) () s (A ++ LAmoLd aq x tvs a :: (M ++ l :: B)) q) (I : ExInv s)
    (hM : ∀ m ∈ M, silL m = true) :
    silL l = true ∨ l = LInstr ∨
      ∃ rl dd a' v, l = LAmoSt rl x dd a' v ∧ dd.length = tvs.length ∧ dd ≠ [] := by
  obtain ⟨s1, h1, h2⟩ := progRun.split hr
  have I1 := progRun_exInv h1 I
  obtain ⟨s2, ⟨d, d', hs⟩, h3⟩ := progRun.cons_iff.1 h2
  exact progRun_amoPend_next M h3 (I1.step hs) (amoLd_step I1 hs).2 hM

/-- The source of a pending AMO read at the end of a run: pending already at its start with only
`LSilent`/`LRegW`/`LCtrl` since, or an `LAmoLd` of the run with only those after it. -/
theorem progRun_pend_src {s q : HState} {L : List PLabel} {x : Int} {n : Nat}
    (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) :
    ExInv s → amoPend q.ix = some (x, n) →
      (amoPend s.ix = some (x, n) ∧ ∀ m ∈ L, silL m = true) ∨
      ∃ A₁ M aq tvs a, L = A₁ ++ LAmoLd aq x tvs a :: M ∧ (∀ m ∈ M, silL m = true) ∧ tvs.length = n := by
  induction hr with
  | nil => intro _ hp; exact Or.inl ⟨hp, by simp⟩
  | cons s l s' L q hs _ ih =>
    intro I hq
    obtain ⟨d, d', hs⟩ := hs
    rcases ih (I.step hs) hq with ⟨hp', hL⟩ | ⟨A₁, M, aq, tvs, a, rfl, hM, hn⟩
    · cases hp : amoPend s.ix with
      | none =>
        rcases pstepV2P_amoPend_none I hs hp with ⟨aq, x', tvs, a, rfl, hp''⟩ | ⟨-, -, hp''⟩
        · rw [hp'] at hp''
          obtain ⟨rfl, hn⟩ := Prod.mk.inj (Option.some.inj hp'')
          exact Or.inr ⟨[], L, aq, tvs, a, rfl, hL, hn.symm⟩
        · rw [hp'] at hp''; cases hp''
      | some p =>
        obtain ⟨y, k⟩ := p
        rcases pstepV2P_amoPend_some I hs hp with ⟨hl, hp''⟩ | ⟨-, hp''⟩ | ⟨_, _, _, _, -, -, -, hp''⟩
        · rw [hp'] at hp''
          refine Or.inl ⟨hp''.symm, fun m hm => ?_⟩
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hl
          · exact hL m hm
        · rw [hp'] at hp''; cases hp''
        · rw [hp'] at hp''; cases hp''
    · exact Or.inr ⟨l :: A₁, M, aq, tvs, a, rfl, hM, hn⟩

/-- **EVERY AMO WRITE FOLLOWS ITS OWN READ** (A-AMO, A-AMO-wb, A-AMO-adj): from a state with no AMO read pending, the
last label before an `LAmoSt` that is not `LSilent`/`LRegW`/`LCtrl` is an `LAmoLd` at the same base that answered as
many bytes, and the written data is nonempty. -/
theorem progRun_amoSt_prev {s q : HState} {A B : List PLabel} {rl : Bool} {x : Int} {dd : List (BitVec 8)}
    {a v : List Dsrc} (hr : progRun (PF.anyFab (pstepV2P P)) () s (A ++ LAmoSt rl x dd a v :: B) q)
    (I : ExInv s) (h0 : amoPend s.ix = none) :
    ∃ A₁ M aq tvs a', A = A₁ ++ LAmoLd aq x tvs a' :: M ∧ (∀ m ∈ M, silL m = true) ∧
      tvs.length = dd.length ∧ dd ≠ [] := by
  obtain ⟨s1, h1, h2⟩ := progRun.split hr
  have I1 := progRun_exInv h1 I
  obtain ⟨s2, ⟨d, d', hs⟩, -⟩ := progRun.cons_iff.1 h2
  cases hp : amoPend s1.ix with
  | none =>
    rcases pstepV2P_amoPend_none I1 hs hp with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩
    · cases h
    · exact absurd rfl (h rl x dd a v)
  | some p =>
    obtain ⟨y, k⟩ := p
    rcases pstepV2P_amoPend_some I1 hs hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨rl', dd', a', v', h, hk, hne, -⟩
    · cases h
    · cases h
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := LAmoSt.inj h
      rcases progRun_pend_src h1 I hp with ⟨hp0, -⟩ | ⟨A₁, M, aq, tvs, a'', rfl, hM, hn⟩
      · rw [h0] at hp0; cases hp0
      · exact ⟨A₁, M, aq, tvs, a'', rfl, hM, by rw [hn, hk], hne⟩

/-- Without a boundary, a window's exclusive write stays recorded. -/
theorem progRun_exSeen {s q : HState} {L : List PLabel} (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) :
    ExInv s → (∀ m ∈ L, m ≠ LInstr) → exSeen s.ix = true → exSeen q.ix = true := by
  induction hr with
  | nil => intro _ _ h; exact h
  | cons s l s' L q hs _ ih =>
    intro I hL h
    obtain ⟨d, d', hs⟩ := hs
    exact ih (I.step hs) (fun m hm => hL m (List.mem_cons_of_mem _ hm))
      ((pstepV2P_exSeen I hs).2.2.2 (hL l (List.mem_cons_self ..)) h)

/-- **AN `LExStore` IS THE FIRST EXCLUSIVE WRITE LABEL OF ITS WINDOW** (A-SC: at most one exclusive write per SC
instruction): no `LExStore`/`LExFail` precedes it since the last boundary (in any stretch `A₂` before it with no
`LInstr`). -/
theorem progRun_exStore_first {s q : HState} {A₁ A₂ B : List PLabel} {aq rl : Bool} {x : Int}
    {dd : List (BitVec 8)} {a v : List Dsrc}
    (hr : progRun (PF.anyFab (pstepV2P P)) () s (A₁ ++ A₂ ++ LExStore aq rl x dd a v :: B) q) (I : ExInv s)
    (hA : ∀ m ∈ A₂, m ≠ LInstr) : ∀ m ∈ A₂, exW m = false := by
  intro m hm
  cases hw : exW m with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨s2, h12, h3⟩ := progRun.split hr
    obtain ⟨s1, h1, h2⟩ := progRun.split h12
    have I1 := progRun_exInv h1 I
    have I2 := progRun_exInv h2 I1
    obtain ⟨s3, ⟨d, d', hs⟩, -⟩ := progRun.cons_iff.1 h3
    have hfree := (pstepV2P_exSeen I2 hs).1 aq rl x dd a v rfl
    obtain ⟨C, D, rfl⟩ := List.append_of_mem hm
    obtain ⟨t, hC, hD⟩ := progRun.split h2
    obtain ⟨t', ⟨e, e', ht⟩, hD'⟩ := progRun.cons_iff.1 hD
    have It := progRun_exInv hC I1
    have hseen := (pstepV2P_exSeen It ht).2.1 hw
    have := progRun_exSeen hD' (It.step ht)
      (fun m' h => hA m' (List.mem_append_right _ (List.mem_cons_of_mem _ h))) hseen
    rw [hfree] at this; cases this

end runs

end Weak.Prom.EmitP
