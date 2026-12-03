/-
Weak/Prom: **the generic completeness proof, the remaining write-side simulations** (plan of record rev 2, series U,
§2 "Lane C2b rest"; decisions Q1 / [OWN.P9]), stated against the FROZEN interface of CplInv.lean (`GCtx`, `GInv`,
`GStep`; this file changes none of them):
* `simStore` — `LStore aq rl x d asrc vsrc`, a store with its annotations: a plain store (`aq = rl = false`, class
  `plain`), and the Zalasr-annotated stores — the store-release `s*.rl` (`rl`, class `rel` = `stClass rl`: rule 6's
  `vrOld ⊔ vwOld` in `stPre`, rule 7's `wVRel` raised by `storeRun`) and `s*.aqrl` (`aq` as well: rule 7's `wVRel` in
  `stPreA`, rule 5 through `acqPost`).  The machine's `memStep.store` fulfils the promise `V n` with COH and EXT from
  `wPre`; the forward view is address ⊔ data view (M2), below every later load reading the store by rule 12; the
  post-state through `writePost`, every field the store arm does not set unchanged;
* `simStoreRl` — the Zalasr store-release instance (the old `sim_storeRl`, U-base `CmpSimSC.lean`, by instruction;
  here by label).  Zalasr is not in the Sail model (plan §0.1): on Sail streams `LStore` has `aq = rl = false`, and the
  annotated cases are the label-level coverage [OWN.P9] keeps for the generic theorem, which quantifies over every
  stream;
* `simExFail` — `LExFail`: `memStep.scFail` clears the reservation.  Before any exclusive write in its instruction
  window (`¬ scSeen`) it is a FAILED SC: the builder pushes an `scFail` event, which is no memory operation and closes
  every open LR (`resOk none`, pairing rvwmo.adoc:114–116, `resOk_afterSc`).  After one (`scSeen`) it is the END OF AN
  SC: the builder builds nothing, and `scRes` says the reservation is already gone, so the machine state is unchanged.
Neither simulation needs a stream hypothesis outside `StreamOk` (the header of CplInv.lean lists those of the others).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplInv

namespace Weak.Prom.Cmp

open Weak.Prom Weak.Prom.Ref

/-- `resOk none` after an SC instruction's event at index `n` (an `sc` or `scFail`: an LR/SC event that is no LR).
Ported from U-base `CmpSimWB.lean` (name kept). -/
theorem resOk_afterSc {X : Exec} {h n : Nat} (hk : (X.sk (h, n)).kind.isLrSc = true)
    (hnl : (X.sk (h, n)).kind ≠ .lr) : resOk X h (n + 1) none := by
  intro jr hjr hlr
  have : jr ≠ n := fun e => hnl (e ▸ hlr)
  exact ⟨n, by omega, by omega, hk⟩

end Weak.Prom.Cmp

namespace Weak.Prom.Cpl

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Ref Weak.Prom.Cmp
open PLabel

section ctx

variable {img : Image} {Ls : List (List PLabel)} {g : List EvId} {h : Nat} {L : List PLabel}

set_option hygiene false in
/-- The execution of the streams (in this section's statements and proofs). -/
local notation "𝕏" => execOf img Ls g

/-- No AMO pending, so the AMO slot is empty (`rmwG none`). -/
theorem GInv.rmw_none {X : Exec} {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv X h L k ws prom)
    (hnp : (bAt L k).amo = none) : ws.wRmw = none := by
  have ha := hinv.amo
  revert ha
  cases ws.wRmw with
  | none => intro; rfl
  | some R => rintro ⟨i', hi', -⟩; rw [hnp] at hi'; cases hi'

/-! ## 1. Stores -/

/-- **`LStore aq rl x d asrc vsrc`: A STORE, WITH ITS ANNOTATIONS** (M2; Zalasr `s*.rl`/`s*.aqrl` at the label
level, file header).  The `st` event `n` fulfils its promise `ts = V n` (`prom`); its message has class `stClass rl`
(`skCls`); COH and EXT at `stPreA` by `wPre` (rules 1, 4, 5, 6, 9, 10, 11, 13) and rule 7 for an acquire; the forward
view `va ⊔ vd` is below every later load that reads the store by rule 12 (`hfv`); post `acqPost (storeRun …)` through
`writePost`, with `wVrOld`, `wLdv`, `wRes`, `wRmw` unchanged. -/
theorem simStore (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {aq rl : Bool} {x : Int} {d : List (BitVec 8)} {asrc vsrc : List Dsrc}
    (hk : L[k]? = some (.LStore aq rl x d asrc vsrc)) :
    GStep img Ls g h L k ws prom (.LStore aq rl x d asrc vsrc) := by
  have hnp := c.amo_none hk rfl
  have hx0 : 0 ≤ x := by
    obtain ⟨s, s', -, hs, -⟩ := shapeOk_at c.ok.2 hk
    simp only [shStep] at hs
    split at hs
    · rename_i hc; exact hc.2.1
    · cases hs
  obtain ⟨n, hnk⟩ : ∃ n, (bAt L k).ii = n := ⟨_, rfl⟩
  have hnk' : (bAt L k).evs.length = n := hnk
  have hb' : bAt L (k + 1) = bStep (bAt L k) (.LStore aq rl x d asrc vsrc) := bAt_succ hk
  have hb'ii : (bAt L (k + 1)).ii = n + 1 := by rw [hb']; simp [bStep, BSt.push, BSt.ii, hnk']
  have hb'amo : (bAt L (k + 1)).amo = none := by rw [hb']; simp [bStep, BSt.push, hnp]
  have hb'taint : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; rfl
  have hb'ldres : (bAt L (k + 1)).ldres = (bAt L k).ldres := by rw [hb']; rfl
  have hb'ctl : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; rfl
  have hb'sc : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']; rfl
  have hnWr : nWr (bAt L k) = n := by rw [nWr_none hnp, hnk]
  -- the final event: the `st`
  have hfin : (evsOf L)[n]? = some
      ⟨{ kind := .st, ii := (bAt L k).ii, sz := d.length, aqSc := aq, rlSc := rl, adep := (bAt L k).srcs asrc,
         ddep := (bAt L k).srcs vsrc, cdep := (bAt L k).ctl }, x.toNat, [], wBytesOf d⟩ := by
    refine evsOf_deps_fixed L (k + 1) n _ ?_ (by rw [hb'amo]; simp)
    show (bAt L (k + 1)).evs[n]? = _
    rw [hb']; simp [bStep, BSt.push, ← hnk']
  have hn : n < (evsOf L).length := (List.getElem?_eq_some_iff.1 hfin).1
  have hev := c.ev hfin
  have hsk : (𝕏).sk (h, n) =
      { kind := .st, ii := (bAt L k).ii, sz := d.length, aqSc := aq, rlSc := rl, adep := (bAt L k).srcs asrc,
        ddep := (bAt L k).srcs vsrc, cdep := (bAt L k).ctl } := by
    show ((𝕏).ev (h, n)).sk = _; rw [hev]
  have hkind : ((𝕏).sk (h, n)).kind = .st := by rw [hsk]
  have hst : ((𝕏).sk (h, n)).kind.isStore = true := by rw [hkind]; rfl
  have hwm := Kind.isMem_of_isStore _ hst
  have hwg := c.gmo hn hwm
  have hid := c.id hn
  have hpaN : (((𝕏).ev (h, n)).pa : Int) = x := by rw [hev]; exact Int.toNat_of_nonneg hx0
  have hszN : ((𝕏).sk (h, n)).sz = d.length := by rw [hsk]
  -- rule 12: the forward view (address ⊔ data view) is below every later load that reads the store
  have hfv : ∀ j', n < j' → j' < (evsOf L).length → ((𝕏).sk (h, j')).kind.isLoad = true → ∀ y,
      touches ((𝕏).ev (h, j')) y = true → rfSrc 𝕏 (h, j') y = some (h, n) →
        max (srcsView ws asrc) (srcsView ws vsrc) ≤ vo 𝕏 (h, j') ∧
          (((𝕏).sk (h, j')).kind.isStore = true → max (srcsView ws asrc) (srcsView ws vsrc) < vo 𝕏 (h, j')) := by
    intro j' h1 h2 h3 y h4 hsrc
    have hk' : y - ((𝕏).ev (h, j')).pa < ((𝕏).sk (h, j')).sz := by rw [touches_iff] at h4; unfold Exec.sk; omega
    have hxk : ((𝕏).ev (h, j')).pa + (y - ((𝕏).ev (h, j')).pa) = y := by rw [touches_iff] at h4; omega
    have hg : ∀ j, (j ∈ ((𝕏).sk (h, n)).adep ∨ j ∈ ((𝕏).sk (h, n)).ddep) →
        gB (𝕏).gmo (h, j) (h, j') = true := by
      intro j hj
      have hjm : j < n ∧ ((𝕏).sk (h, j)).kind.isMem = true := by
        rcases hj with hj | hj
        · exact c.adep_lt hn hj
        · exact c.ddep_lt hn hj
      exact gB_of_ppo c.ref c.hio (c.id (by omega)) (c.id h2)
        (ppo_r12 c.hio hjm.2 h3 hid hst (c.po hjm.1 hn) (c.po h1 h2) hj hk' (by rw [hxk]; exact hsrc))
    have hj'g := c.gmo h2 (Kind.isMem_of_isLoad _ h3)
    have e1 := domF_gB (domF_dv_vo (srcsView_domF hinv.regv hinv.ldv asrc))
      (fun j hj => hg j (.inl (by rw [hsk]; exact hj))) hj'g
    have e2 := domF_gB (domF_dv_vo (srcsView_domF hinv.regv hinv.ldv vsrc))
      (fun j hj => hg j (.inr (by rw [hsk]; exact hj))) hj'g
    exact ⟨by omega, fun hs => by have := e1.2 hs; have := e2.2 hs; omega⟩
  generalize hts : vo 𝕏 (h, n) = ts
  -- the premises of the store arm
  have hpr : ts ∈ prom := (hinv.prom ts).2 ⟨n, by omega, hn, hst, hts⟩
  have hlog : (memOf 𝕏)[ts - 1]? = some ⟨x, d, some h, stClass rl⟩ := by
    rw [← hts]
    refine (memG_voG _ _ _ hwg hst).trans ?_
    simp only [msgOf, Option.some.injEq]
    rw [hpaN, hev, wBytesOf_ofNat]
    unfold skCls; rw [hsk]; cases rl <;> rfl
  have hcd : ∀ j ∈ (bAt L k).ctl, j < n → j ∈ ((𝕏).sk (h, n)).cdep := fun j hj _ => by rw [hsk]; exact hj
  obtain ⟨hcohb, hcap, hvwn, hrel, hsrcs⟩ := wPre c hinv hnWr (by omega) hn hst hcd
  have hva := hsrcs asrc (fun j hj _ => .inl (by rw [hsk]; exact hj))
  have hvd := hsrcs vsrc (fun j hj _ => .inr (by rw [hsk]; exact hj))
  have hvrel : (if aq then ws.wVRel else 0) < ts := by
    rw [← hts]
    cases haq : aq
    · simp only [Bool.false_eq_true, if_false]; exact c.vo_pos hn hst
    · simp only [if_true]
      exact (domF_gB hinv.extra.vrel (fun j ⟨hj, hjm, hjr⟩ => gB_of_ppo c.ref c.hio (c.id (by omega)) hid
        (ppo_r7 c.hio hjm hwm (c.po (by omega) hn) hjr (by rw [hsk]; exact haq))) hwg).2 hst
  have hpre : stPreA ws aq rl (srcsView ws asrc) (srcsView ws vsrc) < ts := by
    rw [← hts]
    rw [← hts] at hvrel
    have hifv := hinv.ifv
    unfold stPreA stPre
    cases hrl' : rl
    · simp only [Bool.false_eq_true, if_false]; omega
    · have := hrel (by rw [hsk]; exact hrl'); simp only [if_true]; omega
  have hstep := memStep.store (img := img) (log := memOf 𝕏) (i := h) prom ws aq rl x d asrc vsrc ts hpr hlog
    (by rw [← hpaN, ← hszN, ← hts]; exact hcohb) hpre
  refine ⟨_, _, _, _, rfl, hstep, ?_⟩
  -- the post-state, through `writePost`
  have hrmw := hinv.rmw_none hnp
  have hG := writePost c hinv hnWr (by omega) hn hst (by rw [hb'ii]) hb'amo (fun j hj => by rw [hb'ctl]; exact hj)
    (va := srcsView ws asrc) (domF_mono (domF_dv_vo (srcsView_domF hinv.regv hinv.ldv asrc))
      (fun j hj => by rw [hsk]; exact hj))
    (aq := aq) (rl := rl) (fun ha => by rw [hsk]; exact ha) (fun hr => by rw [hsk]; exact hr)
    (fv := max (srcsView ws asrc) (srcsView ws vsrc)) hfv
    (vrO := (storeRun ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc))
      (((𝕏).ev (h, n)).pa : Int) ((𝕏).sk (h, n)).sz (vo 𝕏 (h, n))).wVrOld)
    (ld := (storeRun ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc))
      (((𝕏).ev (h, n)).pa : Int) ((𝕏).sk (h, n)).sz (vo 𝕏 (h, n))).wLdv)
    (rs := (storeRun ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc))
      (((𝕏).ev (h, n)).pa : Int) ((𝕏).sk (h, n)).sz (vo 𝕏 (h, n))).wRes)
    (rm := (storeRun ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc))
      (((𝕏).ev (h, n)).pa : Int) ((𝕏).sk (h, n)).sz (vo 𝕏 (h, n))).wRmw)
    (fun r => by rw [hb'taint, ← hnp]; exact hinv.regv r)
    (by
      obtain ⟨-, -, -, -, -, -, -, -, e9, -, -⟩ := storeBytes_spec ((𝕏).sk (h, n)).sz ws
        (((𝕏).ev (h, n)).pa : Int) (vo 𝕏 (h, n)) (max (srcsView ws asrc) (srcsView ws vsrc))
      show domF _ _ (storeBytes ws _ _ _ _).wLdv
      rw [e9, hb'ldres, ← hnp]; exact hinv.ldv)
    (by
      obtain ⟨-, -, -, -, e5, -, -, -, -, -, -⟩ := storeBytes_spec ((𝕏).sk (h, n)).sz ws
        (((𝕏).ev (h, n)).pa : Int) (vo 𝕏 (h, n)) (max (srcsView ws asrc) (srcsView ws vsrc))
      show domF _ _ (storeBytes ws _ _ _ _).wVrOld
      rw [e5]
      have := hinv.vrOld; rw [hnp, hnk] at this
      exact domF_mono this (fun j hj => ⟨by omega, hj.2⟩))
    (by
      show resOk _ _ _ (storeBytes ws _ _ _ _).wRes
      rw [(storeBytes_other ws _ _ _ _).2.1]
      have := hinv.extra.res; rw [hnk] at this
      exact resOk_mono this (by omega) (fun j h1 h2 => by
        have : j = n := by omega
        subst this; rw [hkind]; rfl))
    (fun j hj hlr' => by
      rcases Nat.lt_or_ge j n with e | e
      · exact hinv.lrAl j (by omega) hlr'
      · have : j = n := by omega
        subst this; rw [hkind] at hlr'; cases hlr')
    (fun hs => by
      show (storeBytes ws _ _ _ _).wRes = none
      rw [(storeBytes_other ws _ _ _ _).2.1]; exact hinv.scRes (hb'sc ▸ hs))
    (by
      show rmwG _ _ _ (storeBytes ws _ _ _ _).wRmw
      rw [(storeBytes_other ws _ _ _ _).2.2, hrmw]; exact hb'amo)
  rw [hpaN, hszN, hts] at hG
  exact hG

/-- **THE ZALASR STORE-RELEASE** `s{b,h,w,d}.[aq]rl rs2, (rs1)` at the label level (unpriv_zalasr.adoc:122–123
"The instruction always has a release-RCsc annotation, and if the bit aq is set the instruction has an acquire-RCsc
annotation"): `LStore aq true …`, class `rel`.  The old `CmpSimSC.sim_storeRl` (U-base), by label; `simStore`'s
`rl = true` instance (file header: unreachable on Sail streams, kept per [OWN.P9]). -/
theorem simStoreRl (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {aq : Bool} {x : Int} {d : List (BitVec 8)} {asrc vsrc : List Dsrc}
    (hk : L[k]? = some (.LStore aq true x d asrc vsrc)) :
    GStep img Ls g h L k ws prom (.LStore aq true x d asrc vsrc) :=
  simStore c hinv hk

/-! ## 2. A failed SC, and the end of an SC -/

/-- **`LExFail`: A FAILED SC, OR THE END OF AN SC** (M16 (c1), (c2); file header).  The machine clears the
reservation (`memStep.scFail`, no premise: "these definitions permit an implementation to fail an sc instruction
occasionally for any reason", zalrsc.adoc:245–246).  A failed SC (`¬ scSeen`) is the `scFail` event `n`: no memory
operation, so every view, the promise set and the forward bank keep their meaning one event later, and it closes
every open LR (`resOk_afterSc`).  The end of an SC (`scSeen`) builds nothing and finds no reservation (`scRes`). -/
theorem simExFail (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) (hk : L[k]? = some .LExFail) :
    GStep img Ls g h L k ws prom .LExFail := by
  have hnp := c.amo_none hk rfl
  have hb' : bAt L (k + 1) = bStep (bAt L k) .LExFail := bAt_succ hk
  refine ⟨.LExFail, none, { ws with wRes := none }, prom, rfl, .scFail prom ws, ?_⟩
  cases hsc : (bAt L k).scSeen with
  | true =>
    -- the end of an SC: nothing built, no reservation left
    have hb : bAt L (k + 1) = bAt L k := by rw [hb']; simp [bStep, hsc]
    have hres : ws.wRes = none := hinv.scRes hsc
    have hws : { ws with wRes := none } = ws := by rw [← hres]
    rw [hws]
    exact hinv.of_bAt hb
  | false =>
    -- a failed SC: the `scFail` event `n`
    obtain ⟨n, hnk⟩ : ∃ n, (bAt L k).ii = n := ⟨_, rfl⟩
    have hnk' : (bAt L k).evs.length = n := hnk
    have hb'ii : (bAt L (k + 1)).ii = n + 1 := by rw [hb']; simp [bStep, hsc, BSt.push, BSt.ii, hnk']
    have hb'amo : (bAt L (k + 1)).amo = (bAt L k).amo := by rw [hb']; simp [bStep, hsc, BSt.push]
    have hb'taint : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; simp [bStep, hsc, BSt.push]
    have hb'ldres : (bAt L (k + 1)).ldres = (bAt L k).ldres := by rw [hb']; simp [bStep, hsc, BSt.push]
    have hb'ctl : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; simp [bStep, hsc, BSt.push]
    have hnWr : nWr (bAt L k) = n := by rw [nWr_none hnp, hnk]
    have hnWr' : nWr (bAt L (k + 1)) = n + 1 := by rw [nWr_none (hb'amo.trans hnp), hb'ii]
    have hfin : (evsOf L)[n]? = some ⟨{ kind := .scFail, ii := (bAt L k).ii, sz := 0 }, 0, [], []⟩ := by
      refine evsOf_deps_fixed L (k + 1) n _ ?_ (by rw [hb'amo, hnp]; simp)
      show (bAt L (k + 1)).evs[n]? = _
      rw [hb']; simp [bStep, hsc, BSt.push, ← hnk']
    have hkind : ((𝕏).sk (h, n)).kind = .scFail := by
      show ((𝕏).ev (h, n)).sk.kind = _; rw [c.ev hfin]
    have hnS : ((𝕏).sk (h, n)).kind.isStore = false := by rw [hkind]; rfl
    have hrmw := hinv.rmw_none hnp
    refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, fun j h1 h2 h3 => ?_, fun j h1 h2 h3 => ?_, fun y j h1 h2 h3 h4 => ?_,
      fun y j h1 h2 h3 h4 => ?_, fun y => ?_, fun t => ?_, hinv.ifv, hinv.ifl, ⟨?_, ?_⟩, fun j hj hlr => ?_,
      fun _ => rfl, ?_⟩
    · rw [hb'amo, hb'taint]; exact hinv.regv r
    · rw [hb'amo, hb'ldres]; exact hinv.ldv
    · -- vcap: one more event, no memory operation
      rw [hb'amo, hb'ctl, hb'ii]
      refine domF_mono hinv.vcap (fun j hj => ?_)
      rcases hj with hj | ⟨m, hm, hmm, hjm⟩
      · exact .inl hj
      · exact .inr ⟨m, by omega, hmm, hjm⟩
    · rw [hb'amo, hb'ii]; exact domF_mono hinv.vrOld (fun j hj => ⟨by omega, hj.2⟩)
    · rw [hnWr']; exact domF_mono hinv.vwOld (fun j hj => ⟨by rw [hnWr] at hj; omega, hj.2⟩)
    · rw [hb'ii] at h1; exact hinv.vrNew j (by omega) h2 h3
    · rw [hnWr'] at h1; exact hinv.vwNew j (by omega) h2 h3
    · rw [hnWr'] at h1; exact hinv.coh1 y j (by omega) h2 h3 h4
    · rw [hb'ii] at h1; exact hinv.coh2 y j (by omega) h2 h3 h4
    · -- fwd: the `scFail` event writes nothing
      show fwdG _ _ _ _ _ _ (get? ws.wFwd (y : Int))
      rw [hnWr', hb'ii]
      have := hinv.fwd y; rw [hnWr, hnk] at this
      exact fwdG_step this (fun hs => by rw [hnS] at hs; cases hs) (by omega)
    · -- prom: the `scFail` event is no store
      rw [hnWr', hinv.prom t, hnWr]
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        refine ⟨j, ?_, h2, h3, h4⟩
        rcases Nat.lt_or_ge j (n + 1) with e | e
        · have : j = n := by omega
          subst this; rw [hnS] at h3; cases h3
        · exact e
      · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by omega, h2, h3, h4⟩
    · rw [hb'ii]; exact domF_mono hinv.extra.vrel (fun j hj => ⟨by omega, hj.2⟩)
    · -- the reservation: every open LR is closed by the `scFail` event
      show resOk _ _ _ none
      rw [hb'ii]; exact resOk_afterSc (by rw [hkind]; rfl) (by rw [hkind]; simp)
    · rw [hb'ii] at hj
      rcases Nat.lt_or_ge j n with e | e
      · exact hinv.lrAl j (by omega) hlr
      · have : j = n := by omega
        subst this; rw [hkind] at hlr; cases hlr
    · show rmwG _ _ _ ws.wRmw
      rw [hrmw]; exact hb'amo.trans hnp

end ctx

end Weak.Prom.Cpl
