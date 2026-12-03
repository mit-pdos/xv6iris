/-
Weak/Prom: **S-2, `wp_walk` — THE PER-INSTRUCTION RULE of the base logic, following THE walker `wkX`** (plan
`S2_plan.md` rev 3, P2 [R1]; plan of record rev 2 §1.2: `wkX` is the only walker, `WObl`/`WK`/`wp_walk` are over it).

The hart state IS `HState` (Emit.lean), no front end and no LP view (plan [R1]).  `wp_walk` follows the walk event
by event: by induction on the residual Sail computation `m`, ONE `wpH_lift` per event, with the per-`Outcome`
inversions of `pstepV2` (PInv.lean `pstepV2_node`/`pstepV2_regRead`/…/`inv_memRead`/`inv_memWrite`).  The trace
invariant is the GUARDED one, `guarded F Q` (SailLAdeq.lean): a fetch whose bytes differ from the image `F` dooms the
trace (`wp_doom`), so the rule needs the faithful branch only.  The walk's SC outcome `sc` and write list `wd` are
parameters (`sc` is consumed by no arm yet: the exclusive accesses make every walk fail, SailS0WalkX.lean).

* `mrun img M h ws tr ws'`: the memory half of a sequence of steps (each `memStep` for SOME promise sets: the logic
  does not track promises).
* `WObl` — the client's obligation: `Q` of every walk-consistent extension of the trace (`pfxL` of the walk's
  templates), given `Q` of the trace (and its faithful fetches).
* `WK` — the client's continuation: at the walk's end (`.pure ()`, the walk's register file and channel), for every
  load-answer stream `la`, every label sequence that instantiates ALL the templates (`okL`) and its memory run.
* **`wp_walk`**: `hartSt γ ws τ ∗ WK … ⊢ wpH γ w (guarded F Q) ⟨cpu, m, rs, none, ix⟩`, given that the walk succeeds
  for every stream and `WObl`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLAdeq
import Weak.Prom.SailS0WalkX

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image ebarPark paZ)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Weak.Prom.HL (pstepV2_node pstepV2_regRead pstepV2_regWrite pstepV2_instrAnnounce pstepV2_branchAnnounce
  pstepV2_cycleCount pstepV2_message pstepV2_barrier rdLab rdIx wrLab wrIx)
open Weak.Prom.SailS0 (Tm LAns LAns.cons XRes wkX xwrap xwrap_some xwrap_none xwrap_eq_some xwrap_nil rdRec labTm
  labL nsl okL pfxL pfxL_nil okL_append pfxL_append okL_labTm labL_ns isSil fetchOk imgWord inv_memRead inv_memWrite
  inv_sil bv_eq_of_nthByte nthByte_imgWord answers_nthByte wordOf_nthByte)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Memory runs, the obligation, the continuation -/

/-- The memory half of a sequence of hart steps, each for some promise sets. -/
inductive mrun (img : Image) (M : List PMsg) (h : Nat) : PState → Trace → PState → Prop
  | nil (ws : PState) : mrun img M h ws [] ws
  | cons (ws : PState) (l : PLabel) (ots : Option Nat) (ws1 : PState) (tr : Trace) (ws2 : PState)
      (pr pr' : GSet Nat) :
      memStep img M h pr ws l ots ws1 pr' → mrun img M h ws1 tr ws2 → mrun img M h ws ((l, ots) :: tr) ws2

theorem mrun_append {img : Image} {M : List PMsg} {h : Nat} {ws ws1 ws2 : PState} {tr1 tr2 : Trace}
    (h1 : mrun img M h ws tr1 ws1) (h2 : mrun img M h ws1 tr2 ws2) : mrun img M h ws (tr1 ++ tr2) ws2 := by
  induction h1 with
  | nil => exact h2
  | cons ws l ots ws1 tr ws2' pr pr' hm _ ih => exact .cons _ _ _ _ _ _ _ _ hm (ih h2)

/-- **THE OBLIGATION** of a walk: `Q` of every walk-consistent extension of the trace. -/
def WObl (F : Image) (sc : Bool) (w : HW) (Q : Trace → Prop) (rs : RegFile) (ix : Ix) (wd : List Register)
    (m : SailM Unit) (ws : PState) (τ : Trace) : Prop :=
  ∀ la res tr ws', wkX F la sc rs ix wd m = some res → pfxL res.2.1 (nsl tr) → mrun w.img w.M w.h ws tr ws' →
    fetchesOk F τ → Q τ → Q (τ ++ tr)

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **THE CONTINUATION** of a walk: at its end, for every stream and every complete instance of its templates. -/
def WK (cpu : CPU) (γ : GName) (w : HW) (F : Image) (sc : Bool) (Q : Trace → Prop) (rs : RegFile) (ix : Ix)
    (wd : List Register) (m : SailM Unit) (ws : PState) (τ : Trace) : IProp GF :=
  iprop(∀ la res tr ws', ⌜wkX F la sc rs ix wd m = some res⌝ -∗ ⌜okL res.2.1 (nsl tr)⌝ -∗
    ⌜mrun w.img w.M w.h ws tr ws'⌝ -∗ hartSt γ ws' (τ ++ tr) -∗
    wpH γ w (guarded F Q) ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩)

/-! ## 2. One step of the walk -/

section step

variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {sc : Bool} {Q : Trace → Prop}

/-- The induction hypothesis of `wp_walk` at a node. -/
def WIH (cpu : CPU) (γ : GName) (w : HW) (F : Image) (sc : Bool) (Q : Trace → Prop) (rs : RegFile) (ix : Ix)
    (wd : List Register) (m : SailM Unit) : Prop :=
  ∀ (ws : PState) (τ : Trace), (∀ la, ∃ res, wkX F la sc rs ix wd m = some res) → WObl F sc w Q rs ix wd m ws τ →
    hartSt γ ws τ ∗ WK (GF := GF) cpu γ w F sc Q rs ix wd m ws τ ⊢ wpH γ w (guarded F Q) ⟨cpu, m, rs, none, ix⟩

/-- **ONE STEP AND THE REST**: the walk at the node is `xwrap ts wr rd` of the walk at the successor (the stream
moved by `g`), the step's label is an instance of `ts`. -/
theorem walk_step {m m' : SailM Unit} {rs rs' : RegFile} {ix ix' : Ix} {wd wd' : List Register} {ws ws1 : PState}
    {τ : Trace} {l : PLabel} {ots : Option Nat} {pr pr' : GSet Nat}
    (ih : WIH (GF := GF) cpu γ w F sc Q rs' ix' wd' m')
    (hw0 : ∀ la, ∃ res, wkX F la sc rs ix wd m = some res) (hob : WObl F sc w Q rs ix wd m ws τ)
    (hm : memStep w.img w.M w.h pr ws l ots ws1 pr') (hΨ : guarded F Q τ) (ts : List Tm)
    (wr rd : List Register) (g : LAns → LAns)
    (hw : ∀ la, wkX F (g la) sc rs ix wd m = xwrap ts wr rd (wkX F la sc rs' ix' wd' m')) (hok : okL ts (labL l)) :
    WK (GF := GF) cpu γ w F sc Q rs ix wd m ws τ ⊢ |={⊤}=> ⌜guarded F Q (τ ++ [(l, ots)])⌝ ∗
      (hartSt γ ws1 (τ ++ [(l, ots)]) -∗ wpH γ w (guarded F Q) ⟨cpu, m', rs', none, ix'⟩) := by
  have hw' : ∀ la, ∃ res, wkX F la sc rs' ix' wd' m' = some res := by
    intro la
    obtain ⟨res, e⟩ := hw0 (g la)
    rw [hw] at e
    obtain ⟨x, t, f, i, w', r, l', h1, _⟩ := xwrap_eq_some e
    exact ⟨_, h1⟩
  have hroot : ∀ la (res : XRes Unit), wkX F la sc rs' ix' wd' m' = some res →
      wkX F (g la) sc rs ix wd m = some (res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1, wr ++ res.2.2.2.2.1,
        rd ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) :=
    fun la res he => by rw [hw, he]; exact xwrap_some ..
  have happ : ∀ tr : Trace, τ ++ (l, ots) :: tr = (τ ++ [(l, ots)]) ++ tr := fun tr => by simp
  have hob' : WObl F sc w Q rs' ix' wd' m' ws1 (τ ++ [(l, ots)]) := by
    intro la res tr ws' he hp hmr hf _
    have hfτ := (fetchesOk_append.1 hf).1
    have := hob (g la) _ ((l, ots) :: tr) ws' (hroot la res he)
      (show pfxL (ts ++ res.2.1) (labL l ++ nsl tr) from pfxL_append hok hp) (.cons _ _ _ _ _ _ _ _ hm hmr) hfτ
      (hΨ hfτ)
    rwa [happ] at this
  iintro Hk
  imodintro
  isplitr
  · ipureintro
    intro hf
    have hfτ := (fetchesOk_append.1 hf).1
    obtain ⟨r', e⟩ := hw' (fun _ _ => 0)
    have := hob _ _ [(l, ots)] ws1 (hroot _ _ e)
      (show pfxL (ts ++ r'.2.1) (labL l ++ nsl []) from pfxL_append hok (pfxL_nil _))
      (.cons _ _ _ _ _ _ _ _ hm (.nil _)) hfτ (hΨ hfτ)
    exact this
  iintro Hst
  iapply (ih ws1 (τ ++ [(l, ots)]) hw' hob')
  iframe Hst
  unfold WK
  iintro %la %res %tr %ws' %he %hok' %hmr Hst'
  ihave H := Hk $$ %(g la) %(res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1, wr ++ res.2.2.2.2.1,
    rd ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) %((l, ots) :: tr) %ws' %(hroot la res he)
    %(show okL (ts ++ res.2.1) (labL l ++ nsl tr) from okL_append hok hok') %(.cons _ _ _ _ _ _ _ _ hm hmr)
  iapply H
  rw [happ tr]
  iexact Hst'

/-- One SILENT step and the rest. -/
theorem walk_sil {m m' : SailM Unit} {rs rs' : RegFile} {ix ix' : Ix} {wd : List Register} {ws ws1 : PState}
    {τ : Trace} {ots : Option Nat} {pr pr' : GSet Nat} (ih : WIH (GF := GF) cpu γ w F sc Q rs' ix' wd m')
    (hw0 : ∀ la, ∃ res, wkX F la sc rs ix wd m = some res) (hob : WObl F sc w Q rs ix wd m ws τ)
    (hm : memStep w.img w.M w.h pr ws LSilent ots ws1 pr') (hΨ : guarded F Q τ)
    (hw : ∀ la, wkX F la sc rs ix wd m = wkX F la sc rs' ix' wd m') :
    WK (GF := GF) cpu γ w F sc Q rs ix wd m ws τ ⊢ |={⊤}=> ⌜guarded F Q (τ ++ [(LSilent, ots)])⌝ ∗
      (hartSt γ ws1 (τ ++ [(LSilent, ots)]) -∗ wpH γ w (guarded F Q) ⟨cpu, m', rs', none, ix'⟩) :=
  walk_step ih hw0 hob hm hΨ [] [] [] id (fun la => by rw [xwrap_nil]; exact hw la) trivial

/-- A doomed step: an unfaithful fetch makes the guarded invariant vacuous from now on (`wp_doom`). -/
theorem walk_doom {s' : HState} {ws1 : PState} {τ : Trace} {l : PLabel} {ots : Option Nat}
    (hfl : ¬ fetchOk F l) :
    ⊢@{IProp GF} |={⊤}=> ⌜guarded F Q (τ ++ [(l, ots)])⌝ ∗
      (hartSt γ ws1 (τ ++ [(l, ots)]) -∗ wpH γ w (guarded F Q) s') := by
  have hD : ¬ fetchesOk F (τ ++ [(l, ots)]) := fun h => hfl (h _ (List.mem_append_right _ (List.mem_singleton_self _)))
  iintro
  imodintro
  isplitr
  · ipureintro; exact fun h => absurd h hD
  iintro Hst
  iapply (wp_doom (γ := γ) (w := w) (Ψ := guarded F Q) (D := fun τ => ¬ fetchesOk F τ)
    (fun τ e hd hf => hd (fetchesOk_append.1 hf).1) (fun τ hd hf => absurd hf hd))
  · ipureintro; exact hD
  · iexact Hst

end step

/-! ## 3. `wp_walk` -/

/-- **`wp_walk`** (plan P2): the hart wp at a node `m` of a Sail computation whose walk succeeds for every load-answer
stream, from its obligation and its continuation.  One `wpH_lift` per event, by induction on `m`. -/
theorem wp_walk (cpu : CPU) (γ : GName) (w : HW) (F : Image) (sc : Bool) (Q : Trace → Prop) :
    ∀ (m : SailM Unit) (rs : RegFile) (ix : Ix) (wd : List Register), WIH (GF := GF) cpu γ w F sc Q rs ix wd m := by
  intro m
  induction m with
  | pure u =>
    intro rs ix wd ws τ _ _
    iintro ⟨Hst, Hk⟩
    unfold WK
    ihave H := Hk $$ %(fun _ _ => 0) %(u, ([] : List Tm), rs, ix, ([] : List Register), ([] : List Register),
      (fun _ _ => 0 : LAns)) %([] : Trace) %ws %rfl %trivial %(.nil _)
    rw [List.append_nil]
    iapply H
    iexact Hst
  | impure call k ih =>
    intro rs ix wd ws τ hw0 hob
    have nope : ∀ {X : Prop}, (∀ la, wkX F la sc rs ix wd (.impure call k) = none) → X := fun hn => by
      obtain ⟨res, h⟩ := hw0 (fun _ _ => 0); rw [hn] at h; cases h
    iintro ⟨Hst, Hk⟩
    iapply wpH_lift
    iframe Hst
    inext
    iintro %l %ots %s' %ws1 %pr %pr' %d %d' %hp %hm %hΨ
    cases call with
    | error e => exact nope (fun la => rfl)
    | ok o =>
      cases o with
      | regRead r =>
        obtain ⟨rfl, rfl⟩ := pstepV2_regRead hp
        iapply (walk_step (ih _ _ _ _) hw0 hob hm hΨ _ [] _ id (fun la => rfl) (okL_labTm _))
        iexact Hk
      | regWrite r v =>
        obtain ⟨rfl, rfl⟩ := pstepV2_regWrite hp
        iapply (walk_step (ih _ _ _ _) hw0 hob hm hΨ _ [r] [] id (fun la => rfl) (okL_labTm _))
        iexact Hk
      | instrAnnounce n v =>
        obtain ⟨rfl, rfl⟩ := pstepV2_instrAnnounce hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | branchAnnounce n a =>
        obtain ⟨rfl, rfl⟩ := pstepV2_branchAnnounce hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | cycleCount =>
        obtain ⟨rfl, rfl⟩ := pstepV2_cycleCount hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | message str =>
        obtain ⟨rfl, rfl⟩ := pstepV2_message hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | cacheOp c =>
        obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | tlbi c =>
        obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | translationStart c =>
        obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | translationEnd c =>
        obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | returnException c =>
        obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | takeException c =>
        obtain ⟨_, h⟩ := pstepV2_node hp
        simp only [hnodeStep] at h
        obtain ⟨rfl, _, rfl⟩ := h
        iapply (walk_sil (ih _ _ _ _) hw0 hob hm hΨ (fun la => rfl))
        iexact Hk
      | getCycleCount => exact nope (fun la => rfl)
      | choose c => exact nope (fun la => rfl)
      | readRam a b c => exact nope (fun la => rfl)
      | writeRam a b c v => exact nope (fun la => rfl)
      | barrier b =>
        cases hb : ebarPark b with
        | some f => exact nope (fun la => by simp only [wkX, hb])
        | none =>
          obtain ⟨rfl, hp'⟩ := pstepV2_barrier hp
          rw [hb] at hp'
          subst hp'
          iapply (walk_step (ih _ _ _ _) hw0 hob hm hΨ _ [] [] id (fun la => by simp only [wkX, hb]; try rfl)
            (okL_labTm _))
          iexact Hk
      | memRead n va req =>
        cases hdev : devAddr req.pa with
        | true => exact nope (fun la => by simp only [wkX, hdev, ↓reduceIte])
        | false =>
        obtain ⟨_, hr⟩ := inv_memRead hdev hp
        unfold ramRead at hr
        obtain ⟨httw, hr⟩ := hr
        cases hif : akIfetch req.access_kind with
        | true =>
          rw [if_pos hif] at hr
          obtain ⟨wv, tvs, hans, rfl, rfl⟩ := hr
          cases hiw : imgWord F (paZ req.pa) n with
          | none => exact nope (fun la => by simp only [wkX, hdev, httw, hif, hiw, Bool.false_eq_true, ↓reduceIte])
          | some wF =>
            by_cases hfl : fetchOk F (LIFetch (paZ req.pa) tvs)
            · have hww : wv = wF := by
                apply bv_eq_of_nthByte
                intro j hj
                have hFj := nthByte_imgWord F _ n wF hiw j hj
                have hjl : j < tvs.length := by rw [hans.1]; exact hj
                have := hfl j hjl (by rw [hFj]; rfl)
                rw [hFj] at this
                rw [← answers_nthByte hans j hj]
                exact (Option.some.inj this).symm
              subst hww
              iapply (walk_step (ih _ _ _ _) hw0 hob hm hΨ [.rd n wv (fun tvs => LIFetch (paZ req.pa) tvs)] [] [] id
                (fun la => by simp only [wkX, hdev, httw, hif, hiw, Bool.false_eq_true, ↓reduceIte]; try rfl)
                (by rw [labL_ns rfl]; exact ⟨⟨tvs, hans, rfl⟩, trivial⟩))
              iexact Hk
            · iapply (walk_doom hfl)
        | false =>
          rw [if_neg (by rw [hif]; simp)] at hr
          cases hex : akExcl req.access_kind with
          | true => exact nope (fun la => by simp only [wkX, hdev, httw, hif, hex, Bool.false_eq_true, ↓reduceIte])
          | false =>
          rw [if_neg (by rw [hex]; simp)] at hr
          cases hspl : splittable ix.bits n with
          | true => exact nope (fun la => by
              simp only [wkX, hdev, httw, hif, hex, hspl, Bool.false_eq_true, ↓reduceIte])
          | false =>
          cases hra : ix.racc.isEmpty with
          | false => exact nope (fun la => by
              simp only [wkX, hdev, httw, hif, hex, hspl, hra, Bool.false_eq_true, ↓reduceIte])
          | true =>
          have hrn : ix.racc = [] := List.isEmpty_iff.1 hra
          obtain ⟨tvs, _, _, hsp, rfl, hr2⟩ := hr
          have htl : tvs.length = n := hsp.resolve_left (by rw [hspl]; simp)
          rw [hrn, List.length_nil, Nat.zero_add, if_pos htl] at hr2
          obtain ⟨wv, hans, rfl⟩ := hr2
          rw [List.map_nil, List.nil_append] at hans
          iapply (walk_step (ih _ _ _ _) hw0 hob hm hΨ
            [.rd n wv (fun tvs => LLoad (akAcq req.access_kind) (akStrong req.access_kind)
              (paZ req.pa + ix.racc.length) tvs (Weak.depsAddr (v2Roles ix.bits)))] [] []
            (LAns.cons (fun j => MachCSL.nthByte wv j))
            (fun la => by
              simp only [wkX, hdev, httw, hif, hex, hspl, hra, Bool.false_eq_true, ↓reduceIte, LAns.cons_zero,
                SailS0.LAns.tl_cons, wordOf_nthByte]
              try rfl)
            (by rw [labL_ns rfl, hrn]; exact ⟨⟨tvs, hans, rfl⟩, trivial⟩))
          iexact Hk
      | memWrite n va req =>
        cases hv : req.value with
        | none => exact nope (fun la => by simp only [wkX, hv])
        | some v =>
        cases hdev : devAddr req.pa with
        | true => exact nope (fun la => by simp only [wkX, hv, hdev, ↓reduceIte])
        | false =>
        obtain ⟨_, hr⟩ := inv_memWrite hv hdev hp
        simp only [ramWrite] at hr
        obtain ⟨hn0, hr⟩ := hr
        cases hex : akExcl req.access_kind with
        | true => exact nope (fun la => by simp only [wkX, hv, hdev, hn0, hex, Bool.false_eq_true, ↓reduceIte])
        | false =>
        rw [if_neg (by rw [hex]; simp)] at hr
        cases hspl : splittable ix.bits n with
        | true => exact nope (fun la => by
            simp only [wkX, hv, hdev, hn0, hex, hspl, Bool.false_eq_true, ↓reduceIte])
        | false =>
        by_cases hwo : ix.woff = 0
        · obtain ⟨c, _, _, hsp, rfl, hr2⟩ := hr
          have hc : c = n := hsp.resolve_left (by rw [hspl]; simp)
          subst hc
          rw [if_pos (by omega)] at hr2
          subst hr2
          iapply (walk_step (ih _ _ _ _) hw0 hob hm hΨ [.lab (LStore (akStrong req.access_kind)
              (akRel req.access_kind) (paZ req.pa + ix.woff) (((Weak.WeakInterpProj.wbytes c v).drop ix.woff).take c)
              (Weak.depsAddr (v2Roles ix.bits)) (Weak.depsVsrc (v2Roles ix.bits)))] [] [] id
            (fun la => by simp only [wkX, hv, hdev, hn0, hex, hspl, hwo, Bool.false_eq_true, ↓reduceIte]; try rfl)
            (by rw [labL_ns rfl]; exact ⟨rfl, trivial⟩))
          iexact Hk
        · exact nope (fun la => by simp only [wkX, hv, hdev, hn0, hex, hspl, hwo, Bool.false_eq_true, ↓reduceIte])

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.wp_walk
