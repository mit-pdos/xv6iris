/-
Weak/Complete: **the generic completeness proof, the READ-side and silent simulations**.  Every theorem is stated
against the interface of `Complete/Inv.lean` (`GCtx`, `GInv`, `GStep`), in the shape
`(c : GCtx …) (hinv : GInv … k ws prom) (hk : L[k]? = some l) : GStep … k ws prom l`.
The store side (stores, `LExFail`) is Complete.SimW's; `Complete.simLab` (Complete/Main.lean) assembles the per-label steps into
`Complete.rvwmo_complete`.

## The labels
* `simSilent` (`LSilent`) and `simFetch` (`LIFetch`): the builder and the agent state are unchanged.  A fetch reads
  the IMAGE at fetch view `0` (`ifv = ifl = 0`): the stream's fetch returns the image's bytes (`fetchOk`, the one
  fetch predicate, in `StreamOk`), the image is total (`GCtx.himg`), and the machine's answer timestamps
  are all `0` (`eraseTs`), so `fetchByteOk … 0` holds byte by byte and the window `(0, 0]` is empty.  Ziccid's arm
  (`memStep.fetch`, `vf := 0`) then leaves the state as it was (`wIfr` takes `bytesMax … = 0`, `wIfv` stays `0`).
* `simRegW` (`LRegW rd srcs`) and `simCtrl` (`LCtrl srcs`): also between an AMO's halves (`dv` is the pending mark's);
  the register's view and the capture view are dominated by the sources' builder events (`srcsView_domF`), exactly
  as `taint rd` and `ctl` grow.
* `simInstr` (`LInstr`): `wLdv := 0`, `wRmw := none`; a read still pending at the boundary (a failed `amocas`, or a
  stream cut between the halves) stays an `ld` (`GCtx.pending_instr`), so the dominating view, the write boundary
  `nWr`, the forward bank and the promise set agree on both sides of it.
* `simFence` (`LFence pr pw sr sw`): rule 4 (rvwmo.adoc:286) bounds the raised `vrNew`/`vwNew` by every later load
  (store) in the successor set, through the past loads (`vrOld`, `pr`) and past stores (`vwOld`, `pw`).
* `simLoad` (`LLoad aq rl …`, Zalasr `l*.aq[rl]` annotations at the label level, [OWN.P9]) and
  `simExLoad` (`LExLoad aq rl …`, the LR), both through ONE generic
  read `simRead`: every byte from the load value axiom's store (`loadOk_ref`, one timestamp under NA-6) at `ldPre`'s
  pre-view (rules 4, 5, 6, 7, 9 by `ldPre_le`); an ACQUIRE raises `vrNew`/`vwNew` below every later operation's view
  (rule 5); a RELEASE raises `wVRel` to the read view (`readView`, below the operation's view by `fwdView_le`), so
  `ExtraInv.vrel` holds with the operation itself (rule 7's `a`).  The LR sets `resOk`'s `some` case with the LR as
  `jr` (its base, its per-byte answer timestamp, its read view as rule 8's view).
* `simReadLab`: every label above, by case on the label (`readLab`), for the assembly `Complete.simLab`.

## Hypotheses outside `StreamOk` (as `Complete/Inv.lean`'s header lists them; Complete.Main discharges them on Sail streams)
`simExLoad` takes
* `hal : x.toNat % tvs.length = 0` — the LR is ALIGNED, for `lrAl` (the atomicity axiom is over aligned pairs only;
  Sail: a misaligned LR traps), and
* `hsc : (bAt L k).scSeen = false` — no LR after an exclusive write in one instruction window, for `scRes` (Sail: an
  SC instruction emits no `LExLoad`).
Every other simulation here needs only `GCtx` and `GInv`.

No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Complete.Inv

namespace Weak.Complete

open Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.PromiseMach (Image Dsrc)
open Weak.Spec
open PLabel

/-! ## 1. Helpers (file-local) -/

/-- The AMO slot conjunct depends on the builder only through its mark and its event count. -/
private theorem rmwG_congr {X : Exec} {h : Nat} {b b' : BSt} (ha : b'.amo = b.amo) (hi : b'.ii = b.ii) {R : Option PRmw}
    (hR : rmwG X h b R) : rmwG X h b' R := by
  cases R with
  | none => show b'.amo = none; rw [ha]; exact hR
  | some R => obtain ⟨i, h1, h2, h3⟩ := hR; exact ⟨i, by rw [ha]; exact h1, by rw [hi]; exact h2, h3⟩

/-- A run of answers with every timestamp `0` satisfies `P` byte by byte. -/
private theorem bytesAll_eraseTs (P : Int → Nat → BitVec 8 → Prop) :
    ∀ (tvs : List (Nat × BitVec 8)) (a : Int), (∀ j (hj : j < tvs.length), P (a + j) 0 (tvs[j]).2) →
      bytesAll P a (eraseTs tvs)
  | [], _, _ => trivial
  | tv :: tvs, a, hP => by
    have h0 := hP 0 (by simp)
    rw [show a + ((0 : Nat) : Int) = a by omega] at h0
    refine ⟨h0, bytesAll_eraseTs P tvs (a + 1) (fun j hj => ?_)⟩
    have := hP (j + 1) (by simp; omega)
    rwa [show a + ((j + 1 : Nat) : Int) = a + 1 + (j : Int) by push_cast; omega] at this

/-- No AMO pending: the slot is empty. -/
private theorem rmw_none {X : Exec} {h : Nat} {L : List PLabel} {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv X h L k ws prom) (hnp : (bAt L k).amo = none) : ws.wRmw = none := by
  have ha := hinv.amo
  revert ha
  cases ws.wRmw with
  | none => intro; rfl
  | some R => rintro ⟨i', hi', -⟩; rw [hnp] at hi'; cases hi'

/-- A run of answers with every timestamp `0` has maximum timestamp `0`. -/
private theorem bytesMax_eraseTs :
    ∀ (tvs : List (Nat × BitVec 8)) (a : Int), bytesMax (fun _ t => t) a (eraseTs tvs) = 0
  | [], _ => rfl
  | _ :: tvs, a => by simp only [eraseTs_cons, bytesMax]; rw [bytesMax_eraseTs tvs (a + 1)]; rfl

/-- The event a read label (`LLoad`, `LExLoad`) pushes, of kind `kd`. -/
abbrev ldEvOf (b : BSt) (kd : Kind) (aq rl : Bool) (x : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) : Ev :=
  ⟨{ kind := kd, ii := b.ii, sz := tvs.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc, cdep := b.ctl },
   x.toNat, tvBytes tvs, []⟩

/-- The event an `LFence` label pushes. -/
abbrev fenceEvOf (b : BSt) (pr pw sr sw : Bool) : Ev :=
  ⟨{ kind := .fence ⟨pr, pw, false, false, sr, sw, false, false⟩, ii := b.ii, sz := 0 }, 0, [], []⟩

section ctx

variable {img : Image} {Ls : List (List PLabel)} {g : List EvId} {h : Nat} {L : List PLabel}

set_option hygiene false in
/-- The execution of the streams (in this section's statements and proofs). -/
local notation "𝕏" => Weak.Spec.execOf img Ls g

/-! ## 2. Labels that build nothing: `Weak.PromiseMach.PLabel.LSilent`, `Weak.PromiseMach.PLabel.LIFetch` -/

/-- **`Weak.PromiseMach.PLabel.LSilent`**: nothing moves. -/
theorem simSilent {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    (hk : L[k]? = some .LSilent) : GStep img Ls g h L k ws prom .LSilent :=
  ⟨.LSilent, none, ws, prom, rfl, memStep.silent (img := img) (log := memOf 𝕏) (i := h) prom ws,
    hinv.of_bAt (bAt_succ hk)⟩

/-- **`LIFetch base tvs`: A FETCH READS THE IMAGE** at fetch view `0` (file header): the machine's answers are the
stream's bytes at timestamp `0` (`fetchOk`, the image total), the window `(0, 0]` is empty, and the post-state is the
pre-state. -/
theorem simFetch (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    {base : Int} {tvs : List (Nat × BitVec 8)} (hk : L[k]? = some (.LIFetch base tvs)) :
    GStep img Ls g h L k ws prom (.LIFetch base tvs) := by
  have hf : PromiseMach.fetchOk img (.LIFetch base tvs) := (c.ok.1 _ (List.mem_of_getElem? hk)).2
  have hok : bytesAll (fetchByteOk img (memOf 𝕏) 0) base (eraseTs tvs) :=
    bytesAll_eraseTs _ tvs base (fun j hj =>
      ⟨hf j hj (c.himg _), Nat.le_refl 0, fun ⟨_, h1, h2, _⟩ => by omega⟩)
  have hstep := memStep.fetch (img := img) (log := memOf 𝕏) (i := h) prom ws base (eraseTs tvs) 0
    (by simp [hinv.ifv, hinv.ifl]) (Nat.zero_le _) hok
  have hws : ({ ws with wIfr := max ws.wIfr (bytesMax (fun _ t => t) base (eraseTs tvs)), wIfv := 0 } : PState) =
      ws := by
    rw [bytesMax_eraseTs, Nat.max_zero, ← hinv.ifv]
  rw [hws] at hstep
  exact ⟨_, _, _, _, by simp, hstep, hinv.of_bAt (bAt_succ hk)⟩

/-! ## 3. Register writes and control dependencies (also between an AMO's halves) -/

/-- **`LRegW rd srcs`**: register `rd`'s view becomes the sources' view, dominated by their builder events, which
become `taint rd`. -/
theorem simRegW {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom) {rd : Nat}
    {srcs : List Dsrc} (hk : L[k]? = some (.LRegW rd srcs)) : GStep img Ls g h L k ws prom (.LRegW rd srcs) := by
  have hb' : bAt L (k + 1) = { bAt L k with
      taint := fun r => if r = rd then (bAt L k).srcs srcs else (bAt L k).taint r } := bAt_succ hk
  have e1 : (bAt L (k + 1)).ii = (bAt L k).ii := by rw [hb']
  have e2 : (bAt L (k + 1)).amo = (bAt L k).amo := by rw [hb']
  have e3 : ∀ r, (bAt L (k + 1)).taint r = if r = rd then (bAt L k).srcs srcs else (bAt L k).taint r := by
    intro r; rw [hb']
  have e4 : (bAt L (k + 1)).ldres = (bAt L k).ldres := by rw [hb']
  have e5 : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']
  have e6 : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']
  have e7 : nWr (bAt L (k + 1)) = nWr (bAt L k) := by rw [hb']; rfl
  refine ⟨_, _, _, _, rfl, memStep.regW (img := img) (log := memOf 𝕏) (i := h) prom ws rd srcs, ?_⟩
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun t => ?_, hinv.ifv, hinv.ifl, ?_, ?_, ?_,
    rmwG_congr e2 e1 hinv.amo⟩
  · show domF _ _ ((get? (insert ws.wRegv rd (srcsView ws srcs)) r).getD 0)
    rw [e2, e3 r]
    by_cases hr : rd = r
    · subst hr; rw [lookupInsert, if_pos rfl]; exact srcsView_domF hinv.regv hinv.ldv srcs
    · rw [lookupInsertNe hr, if_neg (Ne.symm hr)]; exact hinv.regv r
  · rw [e2, e4]; exact hinv.ldv
  · rw [e2, e5, e1]; exact hinv.vcap
  · rw [e2, e1]; exact hinv.vrOld
  · rw [e7]; exact hinv.vwOld
  · rw [e1]; exact hinv.vrNew
  · rw [e7]; exact hinv.vwNew
  · rw [e7]; exact hinv.coh1
  · rw [e1]; exact hinv.coh2
  · rw [e7, e1]; exact hinv.fwd x
  · rw [e7]; exact hinv.prom t
  · rw [e1]; exact hinv.extra
  · rw [e1]; exact hinv.lrAl
  · rw [e6]; exact hinv.scRes

/-- **`LCtrl srcs`** (rule 11): `vcap ⊔= view(srcs)`, dominated by the sources' builder events, which join `ctl`. -/
theorem simCtrl {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom) {srcs : List Dsrc}
    (hk : L[k]? = some (.LCtrl srcs)) : GStep img Ls g h L k ws prom (.LCtrl srcs) := by
  have hb' : bAt L (k + 1) = { bAt L k with ctl := (bAt L k).ctl ++ (bAt L k).srcs srcs } := bAt_succ hk
  have e1 : (bAt L (k + 1)).ii = (bAt L k).ii := by rw [hb']
  have e2 : (bAt L (k + 1)).amo = (bAt L k).amo := by rw [hb']
  have e3 : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']
  have e4 : (bAt L (k + 1)).ldres = (bAt L k).ldres := by rw [hb']
  have e5 : (bAt L (k + 1)).ctl = (bAt L k).ctl ++ (bAt L k).srcs srcs := by rw [hb']
  have e6 : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']
  have e7 : nWr (bAt L (k + 1)) = nWr (bAt L k) := by rw [hb']; rfl
  refine ⟨_, _, _, _, rfl, memStep.ctrl (img := img) (log := memOf 𝕏) (i := h) prom ws srcs, ?_⟩
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun t => ?_, hinv.ifv, hinv.ifl, ?_, ?_, ?_,
    rmwG_congr e2 e1 hinv.amo⟩
  · rw [e2, e3]; exact hinv.regv r
  · rw [e2, e4]; exact hinv.ldv
  · show domF _ _ (max (srcsView ws srcs) ws.wVcap)
    rw [e2, e5, e1]
    refine domF_max (domF_mono (srcsView_domF hinv.regv hinv.ldv srcs) (fun j hj => .inl (List.mem_append_right _ hj)))
      (domF_mono hinv.vcap (fun j hj => ?_))
    rcases hj with hj | hj
    · exact .inl (List.mem_append_left _ hj)
    · exact .inr hj
  · rw [e2, e1]; exact hinv.vrOld
  · rw [e7]; exact hinv.vwOld
  · rw [e1]; exact hinv.vrNew
  · rw [e7]; exact hinv.vwNew
  · rw [e7]; exact hinv.coh1
  · rw [e1]; exact hinv.coh2
  · rw [e7, e1]; exact hinv.fwd x
  · rw [e7]; exact hinv.prom t
  · rw [e1]; exact hinv.extra
  · rw [e1]; exact hinv.lrAl
  · rw [e6]; exact hinv.scRes

/-! ## 4. The instruction boundary -/

/-- **`LInstr`**: `wLdv := 0`, `wRmw := none`; the builder clears `ldres`, `scSeen` and the AMO mark.  A read still
pending here stays an `ld` (`GCtx.pending_instr`): no store, so its mark changes neither the dominating view nor which
events count as written. -/
theorem simInstr (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    (hk : L[k]? = some .LInstr) : GStep img Ls g h L k ws prom .LInstr := by
  have hb' : bAt L (k + 1) = { bAt L k with ldres := [], scSeen := false, amo := none } := bAt_succ hk
  have e1 : (bAt L (k + 1)).ii = (bAt L k).ii := by rw [hb']
  have e2 : (bAt L (k + 1)).amo = none := by rw [hb']
  have e3 : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']
  have e4 : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']
  have e5 : (bAt L (k + 1)).scSeen = false := by rw [hb']
  have e6 : nWr (bAt L (k + 1)) = (bAt L k).ii := by rw [nWr_none e2, e1]
  have hpend : ∀ i, (bAt L k).amo = some i → i + 1 = (bAt L k).ii ∧ ((𝕏).sk (h, i)).kind.isStore = false := by
    intro i hi
    refine ⟨?_, by rw [c.pending_instr hk hi]; rfl⟩
    have ha := hinv.amo
    revert ha
    cases ws.wRmw with
    | none => intro ha; simp only [rmwG] at ha; rw [hi] at ha; cases ha
    | some R => rintro ⟨i', hi', hii', -⟩; rw [hi] at hi'; cases hi'; exact hii'
  have hdv : dv 𝕏 h (bAt L k).amo = dv 𝕏 h none := by
    funext j
    cases ham : (bAt L k).amo with
    | none => rfl
    | some i =>
      have hns := (hpend i ham).2
      by_cases hji : i = j
      · subst hji; simp [dv, hns]
      · rw [dv_of_ne (by simp; exact hji)]; rfl
  have hnw : nWr (bAt L k) = (bAt L k).ii ∨
      (nWr (bAt L k) + 1 = (bAt L k).ii ∧ ((𝕏).sk (h, nWr (bAt L k))).kind.isStore = false) := by
    cases ham : (bAt L k).amo with
    | none => exact .inl (nWr_none ham)
    | some i => rw [nWr_some ham]; exact .inr (hpend i ham)
  have hle : nWr (bAt L k) ≤ (bAt L k).ii := by rcases hnw with e | ⟨e, -⟩ <;> omega
  refine ⟨_, _, _, _, rfl, memStep.instr (img := img) (log := memOf 𝕏) (i := h) prom ws, ?_⟩
  refine ⟨fun r => ?_, domF_zero _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun t => ?_, hinv.ifv, hinv.ifl, ?_,
    ?_, (fun hs => by rw [e5] at hs; cases hs), e2⟩
  · rw [e2, e3, ← hdv]; exact hinv.regv r
  · rw [e2, e4, e1, ← hdv]; exact hinv.vcap
  · rw [e2, e1, ← hdv]; exact hinv.vrOld
  · rw [e6]; exact domF_mono hinv.vwOld (fun j hj => ⟨by omega, hj.2⟩)
  · rw [e1]; exact hinv.vrNew
  · intro j h1 h2 h3; rw [e6] at h1; exact hinv.vwNew j (by omega) h2 h3
  · intro x j h1 h2 h3 h4; rw [e6] at h1; exact hinv.coh1 x j (by omega) h2 h3 h4
  · rw [e1]; exact hinv.coh2
  · rw [e6, e1]
    have hf := hinv.fwd x
    rcases hnw with e | ⟨e, hns⟩
    · rw [e] at hf; exact hf
    · rw [← e]; exact fwdG_step hf (fun hs => by rw [hns] at hs; cases hs) (by omega)
  · rw [e6, hinv.prom t]
    rcases hnw with e | ⟨e, hns⟩
    · rw [e]
    · constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        refine ⟨j, ?_, h2, h3, h4⟩
        rcases Nat.lt_or_ge j (bAt L k).ii with h5 | h5
        · have hj : j = nWr (bAt L k) := by omega
          rw [hj, hns] at h3; cases h3
        · exact h5
      · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by omega, h2, h3, h4⟩
  · rw [e1]; exact hinv.extra
  · rw [e1]; exact hinv.lrAl

/-! ## 5. Fences -/

/-- **`LFence pr pw sr sw`** (rule 4): the fence event `n` is pushed; the raised floors `vrNew` (if `sr`) and
`vwNew` (if `sw`) take `vrOld` (if `pr`) and `vwOld` (if `pw`), each dominated by past loads (stores) in the
predecessor set, which the fence orders before every later load (store) in the successor set. -/
theorem simFence (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    {pr pw sr sw : Bool} (hk : L[k]? = some (.LFence pr pw sr sw)) :
    GStep img Ls g h L k ws prom (.LFence pr pw sr sw) := by
  have hnp := c.amo_none hk rfl
  obtain ⟨n, hnk⟩ : ∃ n, (bAt L k).ii = n := ⟨_, rfl⟩
  have hnk' : (bAt L k).evs.length = n := hnk
  have hb' : bAt L (k + 1) = (bAt L k).push (fenceEvOf (bAt L k) pr pw sr sw) := bAt_succ hk
  have hb'ii : (bAt L (k + 1)).ii = n + 1 := by rw [hb']; simp [BSt.push, BSt.ii, hnk']
  have hb'amo : (bAt L (k + 1)).amo = none := by rw [hb']; exact hnp
  have e3 : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; rfl
  have e4 : (bAt L (k + 1)).ldres = (bAt L k).ldres := by rw [hb']; rfl
  have e5 : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; rfl
  have e6 : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']; rfl
  have hnWr : nWr (bAt L k) = n := by rw [nWr_none hnp, hnk]
  have hnWr' : nWr (bAt L (k + 1)) = n + 1 := by rw [nWr_none hb'amo, hb'ii]
  have hfin : (evsOf L)[n]? = some (fenceEvOf (bAt L k) pr pw sr sw) :=
    evsOf_deps_fixed L (k + 1) n _ (by show (bAt L (k + 1)).evs[n]? = _; rw [hb']; simp [BSt.push, ← hnk'])
      (by rw [hb'amo]; simp)
  have hn : n < (evsOf L).length := (List.getElem?_eq_some_iff.1 hfin).1
  have hkind : ((𝕏).sk (h, n)).kind = .fence ⟨pr, pw, false, false, sr, sw, false, false⟩ := by
    show ((𝕏).ev (h, n)).sk.kind = _; rw [c.ev hfin]
  have hnst : ((𝕏).sk (h, n)).kind.isStore = false := by rw [hkind]; rfl
  have hnld : ((𝕏).sk (h, n)).kind.isLoad = false := by rw [hkind]; rfl
  have hnls : ((𝕏).sk (h, n)).kind.isLrSc = false := by rw [hkind]; rfl
  -- rule 4 through the fence `n`
  have hr4 : ∀ j', j' < n → ((𝕏).sk (h, j')).kind.isMem = true →
      inPred (𝕏).sk (isIo 𝕏) ⟨pr, pw, false, false, sr, sw, false, false⟩ (h, j') = true →
      ∀ j, n < j → j < (evsOf L).length → ((𝕏).sk (h, j)).kind.isMem = true →
      inSucc (𝕏).sk (isIo 𝕏) ⟨pr, pw, false, false, sr, sw, false, false⟩ (h, j) = true →
      gB (𝕏).gmo (h, j') (h, j) = true := fun j' hj' hm' hp j hj1 hj2 hm hs =>
    gB_of_ppo c.ref c.hio (c.id (by omega)) (c.id hj2)
      (ppo_r4 hm' hm (c.id hn) hkind (c.po hj' hn) (c.po hj1 hj2) hp hs)
  have hv : ∀ j, n < j → j < (evsOf L).length → ((𝕏).sk (h, j)).kind.isMem = true →
      inSucc (𝕏).sk (isIo 𝕏) ⟨pr, pw, false, false, sr, sw, false, false⟩ (h, j) = true →
      max (if pr then ws.wVrOld else 0) (if pw then ws.wVwOld else 0) ≤ vo 𝕏 (h, j) ∧
      (((𝕏).sk (h, j)).kind.isStore = true →
        max (if pr then ws.wVrOld else 0) (if pw then ws.wVwOld else 0) < vo 𝕏 (h, j)) := by
    intro j hj1 hj2 hm hs
    have hjg := c.gmo hj2 hm
    have hpos : ((𝕏).sk (h, j)).kind.isStore = true → 0 < vo 𝕏 (h, j) := fun hst => c.vo_pos hj2 hst
    have a1 : (if pr then ws.wVrOld else 0) ≤ vo 𝕏 (h, j) ∧
        (((𝕏).sk (h, j)).kind.isStore = true → (if pr then ws.wVrOld else 0) < vo 𝕏 (h, j)) := by
      cases hpr : pr
      · exact ⟨Nat.zero_le _, fun hst => hpos hst⟩
      · exact domF_gB (domF_dv_vo hinv.vrOld) (fun j' ⟨hj', hl⟩ => hr4 j' (by omega) (Kind.isMem_of_isLoad _ hl)
          (by simp [inPred, hl, hpr]) j hj1 hj2 hm hs) hjg
    have a2 : (if pw then ws.wVwOld else 0) ≤ vo 𝕏 (h, j) ∧
        (((𝕏).sk (h, j)).kind.isStore = true → (if pw then ws.wVwOld else 0) < vo 𝕏 (h, j)) := by
      cases hpw : pw
      · exact ⟨Nat.zero_le _, fun hst => hpos hst⟩
      · exact domF_gB hinv.vwOld (fun j' ⟨hj', hst'⟩ => hr4 j' (by omega) (Kind.isMem_of_isStore _ hst')
          (by simp [inPred, hst', hpw]) j hj1 hj2 hm hs) hjg
    exact ⟨by omega, fun hst => by have := a1.2 hst; have := a2.2 hst; omega⟩
  have fVr : (PromiseMach.fencePost ws pr pw sr sw).wVrNew = if sr then max ws.wVrNew
      (max (if pr then ws.wVrOld else 0) (if pw then ws.wVwOld else 0)) else ws.wVrNew := rfl
  have fVw : (PromiseMach.fencePost ws pr pw sr sw).wVwNew = if sw then max ws.wVwNew
      (max (if pr then ws.wVrOld else 0) (if pw then ws.wVwOld else 0)) else ws.wVwNew := rfl
  refine ⟨_, _, _, _, rfl, memStep.fence (img := img) (log := memOf 𝕏) (i := h) prom ws pr pw sr sw, ?_⟩
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun t => ?_, hinv.ifv, hinv.ifl, ?_, ?_, ?_, ?_⟩
  · rw [hb'amo, e3, ← hnp]; exact hinv.regv r
  · rw [hb'amo, e4, ← hnp]; exact hinv.ldv
  · rw [hb'amo, e5, hb'ii, ← hnp]
    exact domF_mono hinv.vcap (fun j hj => by
      rcases hj with hj | ⟨m, hm, hmm, hjm⟩
      · exact .inl hj
      · exact .inr ⟨m, by omega, hmm, hjm⟩)
  · rw [hb'amo, hb'ii, ← hnp]; exact domF_mono hinv.vrOld (fun j hj => ⟨by omega, hj.2⟩)
  · rw [hnWr']; exact domF_mono hinv.vwOld (fun j hj => ⟨by omega, hj.2⟩)
  · -- vrNew: rule 4 for a load in the successor set (`sr`)
    intro j h1 h2 h3
    rw [hb'ii] at h1
    rw [fVr]
    have hold := hinv.vrNew j (by omega) h2 h3
    cases hsr : sr
    · simp only [Bool.false_eq_true, if_false]; exact hold
    · simp only [if_true]
      have hvj := hv j (by omega) h2 (Kind.isMem_of_isLoad _ h3) (by simp [inSucc, h3, hsr])
      exact ⟨by omega, fun hs => by have := hold.2 hs; have := hvj.2 hs; omega⟩
  · -- vwNew: rule 4 for a store in the successor set (`sw`)
    intro j h1 h2 h3
    rw [hnWr'] at h1
    rw [fVw]
    have hold := hinv.vwNew j (by omega) h2 h3
    cases hsw : sw
    · simp only [Bool.false_eq_true, if_false]; exact hold
    · simp only [if_true]
      have := (hv j (by omega) h2 (Kind.isMem_of_isStore _ h3) (by simp [inSucc, h3, hsw])).2 h3
      omega
  · intro x j h1 h2 h3 h4; rw [hnWr'] at h1; exact hinv.coh1 x j (by omega) h2 h3 h4
  · intro x j h1 h2 h3 h4; rw [hb'ii] at h1; exact hinv.coh2 x j (by omega) h2 h3 h4
  · rw [hnWr', hb'ii]
    have hf := hinv.fwd x; rw [hnWr, hnk] at hf
    exact fwdG_step hf (fun hs => by rw [hnst] at hs; cases hs) (by omega)
  · rw [hnWr', hinv.prom t, hnWr]
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩
      refine ⟨j, ?_, h2, h3, h4⟩
      rcases Nat.lt_or_ge j (n + 1) with h5 | h5
      · have hj : j = n := by omega
        rw [hj, hnst] at h3; cases h3
      · exact h5
    · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by omega, h2, h3, h4⟩
  · rw [hb'ii]
    have hx := hinv.extra; rw [hnk] at hx
    exact extra_mono hx (by omega) (fun j h1 h2 => by rw [show j = n by omega]; exact hnls)
  · intro j hj hlr
    rw [hb'ii] at hj
    rcases Nat.lt_or_ge j n with e | e
    · exact hinv.lrAl j (by omega) hlr
    · have hj : j = n := by omega
      rw [hj, hkind] at hlr; cases hlr
  · rw [e6]; exact hinv.scRes
  · show rmwG _ _ _ ws.wRmw
    rw [rmw_none hinv hnp]; exact hb'amo

/-! ## 6. Loads: the generic read, `LLoad` (Zalasr annotations), `LExLoad` (the LR) -/

/-- **THE GENERIC READ**: a load operation that is not a store (`kd = ld` for `LLoad`, `lr` for `LExLoad`) at no
pending AMO.  The caller gives the machine label `lab` and the reservation `rs` its arm leaves, as functions of the
answers, the arm itself (`hmem`), and the reservation conjunct (`hres`, with the event's facts and its read view
below its view), the LR's alignment (`hal`) and `scRes` (`hsc`). -/
theorem simRead (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {l : PLabel} (hk : L[k]? = some l) (hnp : (bAt L k).amo = none)
    {kd : Kind} (hkd : kd = .ld ∨ kd = .lr) {aq rl : Bool} {x : Int} {tvs : List (Nat × BitVec 8)}
    {asrc : List Dsrc} (hx0 : 0 ≤ x)
    (hb : bStep (bAt L k) l = { (bAt L k).push (ldEvOf (bAt L k) kd aq rl x tvs asrc) with
      ldres := (bAt L k).ldres ++ [(bAt L k).ii] })
    (lab : List (Nat × BitVec 8) → PLabel) (hlab : ∀ t, (lab (uniTvs t (tvs.map Prod.snd))).erase = l.erase)
    (rs : List (Nat × BitVec 8) → Option PResv)
    (hmem : ∀ tvs', loadOk img (memOf 𝕏) ws (ldPre ws aq rl (srcsView ws asrc)) x tvs' →
      memStep img (memOf 𝕏) h prom ws (lab tvs') none
        { loadRun ws aq rl (srcsView ws asrc) x tvs' with wRes := rs tvs' } prom)
    (hres : ∀ t, ((𝕏).sk (h, (bAt L k).ii)).kind = kd → (((𝕏).ev (h, (bAt L k).ii)).pa : Int) = x →
      ((𝕏).sk (h, (bAt L k).ii)).sz = tvs.length →
      kts 𝕏 (rfSrc 𝕏 (h, (bAt L k).ii) ((𝕏).ev (h, (bAt L k).ii)).pa) = t →
      readView ws aq rl (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd)) ≤ vo 𝕏 (h, (bAt L k).ii) →
      resOk 𝕏 h ((bAt L k).ii + 1) (rs (uniTvs t (tvs.map Prod.snd))))
    (hal : kd = .lr → x.toNat % tvs.length = 0)
    (hsc : (bAt L k).scSeen = true → ∀ t, rs (uniTvs t (tvs.map Prod.snd)) = none) :
    GStep img Ls g h L k ws prom l := by
  obtain ⟨n, hnk⟩ : ∃ n, (bAt L k).ii = n := ⟨_, rfl⟩
  rw [hnk] at hres
  have hnk' : (bAt L k).evs.length = n := hnk
  have hb' := (bAt_succ hk).trans hb
  have hb'ii : (bAt L (k + 1)).ii = n + 1 := by rw [hb']; simp [BSt.push, BSt.ii, hnk']
  have hb'amo : (bAt L (k + 1)).amo = none := by rw [hb']; exact hnp
  have hb'taint : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; rfl
  have hb'ldres : (bAt L (k + 1)).ldres = (bAt L k).ldres ++ [n] := by rw [hb', ← hnk]
  have hb'ctl : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; rfl
  have hb'sc : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']; rfl
  have hnWr : nWr (bAt L k) = n := by rw [nWr_none hnp, hnk]
  have hnWr' : nWr (bAt L (k + 1)) = n + 1 := by rw [nWr_none hb'amo, hb'ii]
  -- the event
  have hfin : (evsOf L)[n]? = some (ldEvOf (bAt L k) kd aq rl x tvs asrc) :=
    evsOf_deps_fixed L (k + 1) n _ (by show (bAt L (k + 1)).evs[n]? = _; rw [hb']; simp [BSt.push, ← hnk'])
      (by rw [hb'amo]; simp)
  have hn : n < (evsOf L).length := (List.getElem?_eq_some_iff.1 hfin).1
  have hev := c.ev hfin
  have hsk : (𝕏).sk (h, n) = (ldEvOf (bAt L k) kd aq rl x tvs asrc).sk := by show ((𝕏).ev (h, n)).sk = _; rw [hev]
  have hkind : ((𝕏).sk (h, n)).kind = kd := by rw [hsk]
  have hld : ((𝕏).sk (h, n)).kind.isLoad = true := by rw [hkind]; rcases hkd with rfl | rfl <;> rfl
  have hnst : ((𝕏).sk (h, n)).kind.isStore = false := by rw [hkind]; rcases hkd with rfl | rfl <;> rfl
  have hrm := Kind.isMem_of_isLoad _ hld
  have hpaN : (((𝕏).ev (h, n)).pa : Int) = x := by rw [hev]; exact Int.toNat_of_nonneg hx0
  have hszN : ((𝕏).sk (h, n)).sz = tvs.length := by rw [hsk]
  have hvs : ((𝕏).ev (h, n)).rdat = (tvs.map Prod.snd).map BitVec.toNat := by
    rw [hev]; simp [tvBytes, List.map_map, Function.comp_def]
  have hvsl : (tvs.map Prod.snd).length = ((𝕏).sk (h, n)).sz := by rw [List.length_map, hszN]
  have hadepN : ∀ j ∈ (bAt L k).srcs asrc, j ∈ ((𝕏).sk (h, n)).adep := fun j hj => by rw [hsk]; exact hj
  -- the read: every byte from the load value axiom's store at `ldPre`
  obtain ⟨hpre, -⟩ := ldPre_le c hinv hnp hnk hn hld hadepN (aq := aq) (rl := rl)
    (fun e => by rw [hsk]; exact e) (fun e => by rw [hsk]; exact e)
  have hlok := loadOk_ref c hinv hnk hn hld hvs hpre (fun hs => by rw [hnst] at hs; cases hs)
  rw [hpaN] at hlok
  generalize ht : kts 𝕏 (rfSrc 𝕏 (h, n) ((𝕏).ev (h, n)).pa) = t at hlok
  refine ⟨lab (uniTvs t (tvs.map Prod.snd)), none, _, prom, hlab t, hmem _ hlok, ?_⟩
  -- the per-byte facts
  have hbyte : ∀ kk, kk < (tvs.map Prod.snd).length →
      touches ((𝕏).ev (h, n)) (((𝕏).ev (h, n)).pa + kk) = true ∧
      kts 𝕏 (rfSrc 𝕏 (h, n) (((𝕏).ev (h, n)).pa + kk)) = t ∧
      fwdView ws aq (x + kk) t ≤ vo 𝕏 (h, n) := by
    intro kk hkk
    have htx : touches ((𝕏).ev (h, n)) (((𝕏).ev (h, n)).pa + kk) = true := by
      rw [touches_iff]; rw [hvsl] at hkk; unfold Exec.sk at hkk; omega
    have htp : touches ((𝕏).ev (h, n)) ((𝕏).ev (h, n)).pa = true := by
      rw [touches_iff]; rw [hvsl] at hkk; unfold Exec.sk at hkk; omega
    have hts : kts 𝕏 (rfSrc 𝕏 (h, n) (((𝕏).ev (h, n)).pa + kk)) = t := by
      rw [← ht, rfSrc_bytes c.ref c.ss (c.id hn) hrm htp htx]
    have hf := (fwdView_le c hinv hnp hnk hn hld aq htx).1
    rw [hts, show ((((𝕏).ev (h, n)).pa + kk : Nat) : Int) = x + kk by rw [← hpaN]; push_cast; rfl] at hf
    exact ⟨htx, hts, hf⟩
  have hBb : ∀ kk, kk < (tvs.map Prod.snd).length →
      max (ldPre ws aq rl (srcsView ws asrc)) (fwdView ws aq (x + kk) t) ≤ vo 𝕏 (h, n) :=
    fun kk hkk => by have := (hbyte kk hkk).2.2; omega
  have hrv : readView ws aq rl (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd)) ≤ vo 𝕏 (h, n) := by
    have := bytesMax_uni_le (fun a t => fwdView ws aq a t) t (vo 𝕏 (h, n)) (tvs.map Prod.snd) x
      (fun kk hkk => (hbyte kk hkk).2.2)
    unfold readView; omega
  have hres' := hres t hkind hpaN hszN ht hrv
  have hsc' : (bAt L k).scSeen = true → rs (uniTvs t (tvs.map Prod.snd)) = none := fun e => hsc e t
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, iB, iC⟩ :=
    loadBytes_uniG aq (ldPre ws aq rl (srcsView ws asrc)) t (tvs.map Prod.snd) ws x
  obtain ⟨j1, j2, j3, j4⟩ := iB (vo 𝕏 (h, n)) hBb
  have hrmw := rmw_none hinv hnp
  -- the post-state
  have hlr : loadRun ws aq rl (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd)) =
      { loadBytes aq (ldPre ws aq rl (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd)) with
        wVcap := max (srcsView ws asrc)
          (loadBytes aq (ldPre ws aq rl (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd))).wVcap
        wVRel := if rl then max (loadBytes aq (ldPre ws aq rl (srcsView ws asrc)) ws x
            (uniTvs t (tvs.map Prod.snd))).wVRel (readView ws aq rl (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd)))
          else (loadBytes aq (ldPre ws aq rl (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd))).wVRel } := by rw [loadRun_eq] <;> rfl
  rw [hlr]
  generalize loadBytes aq (ldPre ws aq rl (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd)) = ws1
    at i1 i2 i3 i4 i5 i6 i7 i8 i9 j1 j2 j3 j4 iC
  have hacq : aq = true → ∀ j, n < j → j < (evsOf L).length → ((𝕏).sk (h, j)).kind.isMem = true →
      vo 𝕏 (h, n) ≤ vo 𝕏 (h, j) ∧
        (((𝕏).sk (h, j)).kind.isStore = true → vo 𝕏 (h, n) < vo 𝕏 (h, j)) := by
    intro haq j h1 h2 hjm
    have hg := gB_of_ppo c.ref c.hio (c.id hn) (c.id h2) (ppo_r5 c.hio hrm hjm (c.po h1 h2) (by rw [hsk]; exact haq))
    exact ⟨vo_le_of_gB hg, fun hs => vo_lt_of_gB hg hs⟩
  have hcohR : ∀ y : Nat, coh ws1 (y : Int) = coh ws (y : Int) ∨
      (touches ((𝕏).ev (h, n)) y = true ∧
        coh ws1 (y : Int) ≤ max (coh ws (y : Int)) (max (vo 𝕏 (h, n)) (kts 𝕏 (rfSrc 𝕏 (h, n) y)))) := by
    intro y
    rcases iC (y : Int) with e | ⟨kk, hkk, hyk, e⟩
    · exact .inl e
    · right
      have hyN : y = ((𝕏).ev (h, n)).pa + kk := by have := hpaN; omega
      obtain ⟨htx, hts, -⟩ := hbyte kk hkk
      have hb := hBb kk hkk
      rw [← hyN] at htx hts
      refine ⟨htx, ?_⟩
      rw [e, hts, hyk]
      omega
  have hdvn : dv 𝕏 h none n = vo 𝕏 (h, n) := dv_none _ _ _
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y => ?_, fun tt => ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- regv
    show domF _ _ ((get? ws1.wRegv r).getD 0)
    rw [i2, hb'taint, hb'amo, ← hnp]; exact hinv.regv r
  · -- ldv: the read joins `ldres`
    show domF _ _ ws1.wLdv
    rw [hb'ldres, hb'amo]
    have hl0 := hinv.ldv; rw [hnp] at hl0
    refine domF_le (domF_max (domF_mono hl0 (fun j hj => List.mem_append_left _ hj))
      (domF_of _ n (List.mem_append_right _ (List.mem_singleton_self n)) (Nat.le_of_eq hdvn.symm))) j2
  · -- vcap: the address sources (rule 13 with `m` the read)
    show domF _ _ (max (srcsView ws asrc) ws1.wVcap)
    rw [i3, hb'ctl, hb'ii, hb'amo, ← hnp]
    refine domF_max (domF_mono (srcsView_domF hinv.regv hinv.ldv asrc)
      (fun j hj => .inr ⟨n, by omega, hrm, hadepN j hj⟩))
      (domF_mono hinv.vcap (fun j hj => ?_))
    rcases hj with hj | ⟨m, hm, hmm, hjm⟩
    · exact .inl hj
    · exact .inr ⟨m, by omega, hmm, hjm⟩
  · -- vrOld: the read is a past load
    show domF _ _ ws1.wVrOld
    rw [hb'ii, hb'amo]
    have hr0 := hinv.vrOld; rw [hnp] at hr0
    refine domF_le (domF_max (domF_mono hr0 (fun j hj => ⟨by omega, hj.2⟩))
      (domF_of _ n ⟨by omega, hld⟩ (Nat.le_of_eq hdvn.symm))) j1
  · -- vwOld: no store
    show domF _ _ ws1.wVwOld
    rw [i5, hnWr']
    have := hinv.vwOld; rw [hnWr] at this
    exact domF_mono this (fun j hj => ⟨by omega, hj.2⟩)
  · -- vrNew: rule 5 for an acquire
    intro j h1 h2 h3
    show ws1.wVrNew ≤ _ ∧ (_ → ws1.wVrNew < _)
    rw [hb'ii] at h1
    have hold := hinv.vrNew j (by omega) h2 h3
    cases haq : aq
    · rw [haq] at j3; simp only [Bool.false_eq_true, if_false] at j3
      exact ⟨by omega, fun hs => by have := hold.2 hs; omega⟩
    · rw [haq] at j3; simp only [if_true] at j3
      have hg := hacq haq j (by omega) h2 (Kind.isMem_of_isLoad _ h3)
      exact ⟨by omega, fun hs => by have := hold.2 hs; have := hg.2 hs; omega⟩
  · -- vwNew: rule 5 for an acquire
    intro j h1 h2 h3
    show ws1.wVwNew < _
    rw [hnWr'] at h1
    have hold := hinv.vwNew j (by rw [hnWr]; omega) h2 h3
    cases haq : aq
    · rw [haq] at j4; simp only [Bool.false_eq_true, if_false] at j4; omega
    · rw [haq] at j4; simp only [if_true] at j4
      have := (hacq haq j (by omega) h2 (Kind.isMem_of_isStore _ h3)).2 h3; omega
  · -- coh1: rule 1
    intro y j h1 h2 h3 h4
    show coh ws1 (y : Int) < _
    rw [hnWr'] at h1
    have hold := hinv.coh1 y j (by rw [hnWr]; omega) h2 h3 h4
    rcases hcohR y with e | ⟨hty, e⟩
    · rw [e]; exact hold
    · obtain ⟨a1, a2⟩ := c.kts_lt_store hn hrm hty (by omega : n < j) h2 h3 h4; omega
  · -- coh2: CoRR through the read
    intro y j h1 h2 h3 h4 w hw hww hle
    change vo 𝕏 w ≤ coh ws1 (y : Int) at hle
    rw [hb'ii] at h1
    rcases hcohR y with e | ⟨hty, e⟩
    · rw [e] at hle; exact hinv.coh2 y j (by omega) h2 h3 h4 w hw hww hle
    · exact read_coh2 c hinv hnk hn hld hty (Nat.le_refl _) (fun hs => by rw [hnst] at hs; cases hs) (by omega)
        h2 h3 h4 hw hww (by omega)
  · -- fwd: unchanged bank, one more load done, no store
    show fwdG _ _ _ _ _ _ (get? ws1.wFwd (y : Int))
    rw [i1, hnWr', hb'ii]
    have hf := hinv.fwd y; rw [hnWr, hnk] at hf
    exact fwdG_step hf (fun hs => by rw [hnst] at hs; cases hs) (by omega)
  · -- prom: no store
    rw [hnWr', hinv.prom tt, hnWr]
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩
      refine ⟨j, ?_, h2, h3, h4⟩
      rcases Nat.lt_or_ge j (n + 1) with h5 | h5
      · have hj : j = n := by omega
        rw [hj, hnst] at h3; cases h3
      · exact h5
    · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by omega, h2, h3, h4⟩
  · show ws1.wIfv = 0; rw [i6]; exact hinv.ifv
  · show ws1.wIfl = 0; rw [i7]; exact hinv.ifl
  · -- the release view: a release read raises it to its read view (rule 7's `a`)
    show domF _ _ (if rl then max ws1.wVRel _ else ws1.wVRel)
    rw [i4, hb'ii]
    have hv0 : domF (fun j => vo 𝕏 (h, j)) (fun j => j < n + 1 ∧ ((𝕏).sk (h, j)).kind.isMem = true ∧
        ((𝕏).sk (h, j)).rlSc = true) ws.wVRel := by
      have := hinv.extra.vrel; rw [hnk] at this; exact domF_mono this (fun j hj => ⟨by omega, hj.2⟩)
    cases hrl' : rl
    · exact hv0
    · rw [hrl'] at hrv; exact domF_max hv0 (domF_of _ n ⟨by omega, hrm, by rw [hsk]; exact hrl'⟩ hrv)
  · show resOk _ _ _ (rs _); rw [hb'ii]; exact hres'
  · -- lrAl: an LR is aligned
    intro j hj hlr'
    rw [hb'ii] at hj
    rcases Nat.lt_or_ge j n with e | e
    · exact hinv.lrAl j (by omega) hlr'
    · have hj : j = n := by omega
      rw [hj] at hlr' ⊢
      simp only [aligned, beq_iff_eq]; rw [hev]
      exact hal (by rw [← hkind]; exact hlr')
  · intro hs; exact hsc' (hb'sc ▸ hs)
  · show rmwG _ _ _ ws1.wRmw
    rw [i9, hrmw]; exact hb'amo

/-- **`LLoad aq rl x tvs asrc`: A LOAD, with its Zalasr annotations** ([OWN.P9]: label-level coverage;
on Sail streams `aq = rl = false`).  The reservation is untouched (`ExtraInv.res` moves past a non-LR/SC event). -/
theorem simLoad (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    {aq rl : Bool} {x : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc}
    (hk : L[k]? = some (.LLoad aq rl x tvs asrc)) : GStep img Ls g h L k ws prom (.LLoad aq rl x tvs asrc) := by
  have hx0 : 0 ≤ x := by
    obtain ⟨s, s', -, hs, -⟩ := shapeOk_at c.ok.2 hk
    simp only [shStep] at hs
    split at hs
    · rename_i hc; exact hc.2
    · cases hs
  refine simRead c hinv hk (c.amo_none hk rfl) (kd := .ld) (.inl rfl) hx0 rfl (fun tvs' => .LLoad aq rl x tvs' asrc)
    (fun t => by
      simp only [PLabel.erase_LLoad, PLabel.LLoad.injEq, true_and, and_true]
      exact eraseTs_eq_iff.2 (uniTvs_snd _ _))
    (fun tvs' => (loadRun ws aq rl (srcsView ws asrc) x tvs').wRes)
    (fun tvs' hl => memStep.load0 (memOf_noInval _) hl) (fun t hkind _ _ _ _ => ?_) (fun e => by cases e)
    (fun hs t => ?_)
  · show resOk _ _ _ (loadRun ws aq rl (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd))).wRes
    rw [loadRun_eq]; simp only
    rw [(loadBytes_uniG aq (ldPre ws aq rl (srcsView ws asrc)) t (tvs.map Prod.snd) ws x).2.2.2.2.2.2.2.1]
    exact resOk_mono hinv.extra.res (by omega) (fun j h1 h2 => by
      have : j = (bAt L k).ii := by omega
      rw [this, hkind]; rfl)
  · show (loadRun ws aq rl (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd))).wRes = none
    rw [loadRun_eq]; simp only
    rw [(loadBytes_uniG aq (ldPre ws aq rl (srcsView ws asrc)) t (tvs.map Prod.snd) ws x).2.2.2.2.2.2.2.1]
    exact hinv.scRes hs

/-- **`LExLoad aq rl x tvs asrc`: AN LR** (M3, M16): the read, then the reservation `some R` with `R` this LR — its
base, its per-byte answer timestamps (one under NA-6), its read view (rule 8's view, M5).  `hal` (the LR is aligned)
and `hsc` (no LR after an exclusive write in its window): see the file header. -/
theorem simExLoad (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    {aq rl : Bool} {x : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc}
    (hk : L[k]? = some (.LExLoad aq rl x tvs asrc)) (hal : x.toNat % tvs.length = 0)
    (hsc : (bAt L k).scSeen = false) : GStep img Ls g h L k ws prom (.LExLoad aq rl x tvs asrc) := by
  have hx0 : 0 ≤ x := by
    obtain ⟨s, s', -, hs, -⟩ := shapeOk_at c.ok.2 hk
    simp only [shStep] at hs
    split at hs
    · rename_i hc; exact hc.2
    · cases hs
  refine simRead c hinv hk (c.amo_none hk rfl) (kd := .lr) (.inr rfl) hx0 rfl (fun tvs' => .LExLoad aq rl x tvs' asrc)
    (fun t => by
      simp only [PLabel.erase_LExLoad, PLabel.LExLoad.injEq, true_and, and_true]
      exact eraseTs_eq_iff.2 (uniTvs_snd _ _))
    (fun tvs' => some ⟨x, tvs'.map Prod.fst, readView ws aq rl (srcsView ws asrc) x tvs'⟩)
    (fun tvs' hl => memStep.lr0 (memOf_noInval _) hl)
    (fun t hkind hpa hsz hts hrv => ⟨(bAt L k).ii, by omega, hkind, fun j h1 h2 => by omega, hpa.symm,
      by rw [uniTvs_fst, List.length_map, hsz, hts], hrv⟩)
    (fun _ => hal) (fun hs => by rw [hsc] at hs; cases hs)

/-! ## 7. The labels of this file, together (for `Complete.simLab`) -/

/-- The labels `Complete.SimR` simulates (the others, `LStore`, `LExStore`, `LExFail`, `LAmoLd`, `LAmoSt`, are Complete.SimW's
and Complete.Inv's). -/
def readLab : PLabel → Bool
  | .LSilent | .LIFetch .. | .LRegW .. | .LCtrl .. | .LInstr | .LFence .. | .LLoad .. | .LExLoad .. => true
  | _ => false

/-- **EVERY LABEL OF THIS FILE IS SIMULATED**, the LR under its two stream hypotheses (file header). -/
theorem simReadLab (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    {l : PLabel} (hk : L[k]? = some l) (hl : readLab l = true)
    (hlr : ∀ aq rl x tvs asrc, l = .LExLoad aq rl x tvs asrc →
      x.toNat % tvs.length = 0 ∧ (bAt L k).scSeen = false) :
    GStep img Ls g h L k ws prom l := by
  cases l with
  | LSilent => exact simSilent hinv hk
  | LIFetch => exact simFetch c hinv hk
  | LRegW => exact simRegW hinv hk
  | LCtrl => exact simCtrl hinv hk
  | LInstr => exact simInstr c hinv hk
  | LFence => exact simFence c hinv hk
  | LLoad => exact simLoad c hinv hk
  | LExLoad aq rl x tvs asrc =>
    obtain ⟨hal, hsc⟩ := hlr aq rl x tvs asrc rfl
    exact simExLoad c hinv hk hal hsc
  | _ => cases hl

end ctx

end Weak.Complete
