/-
Weak/Prom: **S-2, `wp_walk` — THE PER-INSTRUCTION RULE of the base logic, following THE walker `wkX`** (plan
`S2_plan.md` rev 3, P2 [R1]; plan of record rev 2 §1.2: `wkX` is the only walker, `WObl`/`WK`/`wp_walk` are over it).

The hart state IS `HState` (Emit.lean), no front end and no LP view (plan [R1]).  `wp_walk` follows the walk event
by event: by induction on the residual Sail computation `m`, ONE `wpH_lift` per event: the emission step IS a walk step
(SailS0WalkRun.lean `walk_inv_step`, the pure per-`Outcome` inversion), or an unfaithful fetch dooms the trace.  The trace
invariant is the GUARDED one, `guarded F Q` (SailLAdeq.lean): a fetch whose bytes differ from the image `F` dooms the
trace (`wp_doom`), so the rule needs the faithful branch only.  The walk's SC OUTCOME `sc` is an answer like the
load answers: the obligation, the continuation and the walk's success are over EVERY `sc` (an SC write steps to the
walk at the outcome the machine took; after it the outcome is irrelevant, `wkX_sc_irrel`).  The exclusive accesses
(LR, the AMO halves, the SC write with either answer) are steps of the walk (lane A1b).

* `mrun img M h ws tr ws'`: the memory half of a sequence of steps (each `memStep` for SOME promise sets: the logic
  does not track promises).
* `WObl` — the client's obligation: `Q` of every walk-consistent extension of the trace (`pfxL` of the walk's
  templates, at any SC outcome and stream), given `Q` of the trace (and its faithful fetches).
* `WK` — the client's continuation: at the walk's end (`.pure ()`, the walk's register file and channel), for every
  SC outcome `sc`, load-answer stream `la`, every label sequence that instantiates ALL the templates (`okL`) and its
  memory run.
* `walk_park` (lane A6): a barrier with a parked half (FENCE.TSO) is TWO `wpH_lift`s, the barrier's and the parked
  half's (SailS0WalkRun.lean `walk_inv_park`, `pstepV2P_park`), then the walk at the successor.
* **`wp_walk`**: `hartSt γ ws τ ∗ WK … ⊢ wpH γ w (guarded F Q) ⟨cpu, m, rs, none, ix⟩`, given that the walk succeeds
  for every SC outcome and stream, and `WObl`.  It holds at every reservation policy (the world's `w.Pr`, item 2).
  BRIDGE NOTE (item 2, until its lane K): the walker inversions `walk_inv_step`/`walk_inv_park` are still stated at the
  model's own hook, so `wp_walk` hands them its step through the bridge `SailS0.pstepV2_of_P` (K restates them at the
  policy and drops the bridge).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLAdeq
import Weak.Prom.SailS0WalkRun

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
  inv_sil bv_eq_of_nthByte nthByte_imgWord answers_nthByte wordOf_nthByte amoBusy wkX_sc_irrel answers_snd
  walk_inv_step walk_inv_park parkedNode pfxL_of_okL not_sailErr_of_walk pstepV2P_park pstepV2_of_P)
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

/-- **THE OBLIGATION** of a walk: `Q` of every walk-consistent extension of the trace (any SC outcome, any stream). -/
def WObl (F : Image) (w : HW) (Q : Trace → Prop) (rs : RegFile) (ix : Ix) (wd : List Register)
    (m : SailM Unit) (ws : PState) (τ : Trace) : Prop :=
  ∀ sc la res tr ws', wkX F la sc rs ix wd m = some res → pfxL res.2.1 (nsl tr) → mrun w.img w.M w.h ws tr ws' →
    fetchesOk F τ → Q τ → Q (τ ++ tr)

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **THE CONTINUATION** of a walk: at its end, for every SC outcome, stream and complete instance of its templates. -/
def WK (cpu : CPU) (γ : GName) (w : HW) (F : Image) (Q : Trace → Prop) (rs : RegFile) (ix : Ix)
    (wd : List Register) (m : SailM Unit) (ws : PState) (τ : Trace) : IProp GF :=
  iprop(∀ sc la res tr ws', ⌜wkX F la sc rs ix wd m = some res⌝ -∗ ⌜okL res.2.1 (nsl tr)⌝ -∗
    ⌜mrun w.img w.M w.h ws tr ws'⌝ -∗ hartSt γ ws' (τ ++ tr) -∗
    wpH γ w (guarded F Q) ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩)

/-! ## 2. One step of the walk -/

section step

variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {Q : Trace → Prop}

/-- The induction hypothesis of `wp_walk` at a node. -/
def WIH (cpu : CPU) (γ : GName) (w : HW) (F : Image) (Q : Trace → Prop) (rs : RegFile) (ix : Ix)
    (wd : List Register) (m : SailM Unit) : Prop :=
  ∀ (ws : PState) (τ : Trace), (∀ sc la, ∃ res, wkX F la sc rs ix wd m = some res) → WObl F w Q rs ix wd m ws τ →
    hartSt γ ws τ ∗ WK (GF := GF) cpu γ w F Q rs ix wd m ws τ ⊢ wpH γ w (guarded F Q) ⟨cpu, m, rs, none, ix⟩

/-- **ONE STEP AND THE REST**: the walk at the node is `xwrap ts wr rd` of the walk at the successor (the SC outcome
moved by `gs`, the stream by `g`), the step's label is an instance of `ts`. -/
theorem walk_step {m m' : SailM Unit} {rs rs' : RegFile} {ix ix' : Ix} {wd wd' : List Register} {ws ws1 : PState}
    {τ : Trace} {l : PLabel} {ots : Option Nat} {pr pr' : GSet Nat}
    (ih : WIH (GF := GF) cpu γ w F Q rs' ix' wd' m')
    (hw0 : ∀ sc la, ∃ res, wkX F la sc rs ix wd m = some res) (hob : WObl F w Q rs ix wd m ws τ)
    (hm : memStep w.img w.M w.h pr ws l ots ws1 pr') (hΨ : guarded F Q τ) (ts : List Tm)
    (wr rd : List Register) (gs : Bool → Bool) (g : LAns → LAns)
    (hw : ∀ sc la, wkX F (g la) (gs sc) rs ix wd m = xwrap ts wr rd (wkX F la sc rs' ix' wd' m'))
    (hok : okL ts (labL l)) :
    WK (GF := GF) cpu γ w F Q rs ix wd m ws τ ⊢ |={⊤}=> ⌜guarded F Q (τ ++ [(l, ots)])⌝ ∗
      (hartSt γ ws1 (τ ++ [(l, ots)]) -∗ wpH γ w (guarded F Q) ⟨cpu, m', rs', none, ix'⟩) := by
  have hw' : ∀ sc la, ∃ res, wkX F la sc rs' ix' wd' m' = some res := by
    intro sc la
    obtain ⟨res, e⟩ := hw0 (gs sc) (g la)
    rw [hw] at e
    obtain ⟨x, t, f, i, w', r, l', h1, _⟩ := xwrap_eq_some e
    exact ⟨_, h1⟩
  have hroot : ∀ sc la (res : XRes Unit), wkX F la sc rs' ix' wd' m' = some res →
      wkX F (g la) (gs sc) rs ix wd m = some (res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1, wr ++ res.2.2.2.2.1,
        rd ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) :=
    fun sc la res he => by rw [hw, he]; exact xwrap_some ..
  have happ : ∀ tr : Trace, τ ++ (l, ots) :: tr = (τ ++ [(l, ots)]) ++ tr := fun tr => by simp
  have hob' : WObl F w Q rs' ix' wd' m' ws1 (τ ++ [(l, ots)]) := by
    intro sc la res tr ws' he hp hmr hf _
    have hfτ := (fetchesOk_append.1 hf).1
    have := hob (gs sc) (g la) _ ((l, ots) :: tr) ws' (hroot sc la res he)
      (show pfxL (ts ++ res.2.1) (labL l ++ nsl tr) from pfxL_append hok hp) (.cons _ _ _ _ _ _ _ _ hm hmr) hfτ
      (hΨ hfτ)
    rwa [happ] at this
  iintro Hk
  imodintro
  isplitr
  · ipureintro
    intro hf
    have hfτ := (fetchesOk_append.1 hf).1
    obtain ⟨r', e⟩ := hw' false (fun _ _ => 0)
    have := hob _ _ _ [(l, ots)] ws1 (hroot _ _ _ e)
      (show pfxL (ts ++ r'.2.1) (labL l ++ nsl []) from pfxL_append hok (pfxL_nil _))
      (.cons _ _ _ _ _ _ _ _ hm (.nil _)) hfτ (hΨ hfτ)
    exact this
  iintro Hst
  iapply (ih ws1 (τ ++ [(l, ots)]) hw' hob')
  iframe Hst
  unfold WK
  iintro %sc %la %res %tr %ws' %he %hok' %hmr Hst'
  ihave H := Hk $$ %(gs sc) %(g la) %(res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1, wr ++ res.2.2.2.2.1,
    rd ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) %((l, ots) :: tr) %ws' %(hroot sc la res he)
    %(show okL (ts ++ res.2.1) (labL l ++ nsl tr) from okL_append hok hok') %(.cons _ _ _ _ _ _ _ _ hm hmr)
  iapply H
  rw [happ tr]
  iexact Hst'

/-- One SILENT step and the rest. -/
theorem walk_sil {m m' : SailM Unit} {rs rs' : RegFile} {ix ix' : Ix} {wd : List Register} {ws ws1 : PState}
    {τ : Trace} {ots : Option Nat} {pr pr' : GSet Nat} (ih : WIH (GF := GF) cpu γ w F Q rs' ix' wd m')
    (hw0 : ∀ sc la, ∃ res, wkX F la sc rs ix wd m = some res) (hob : WObl F w Q rs ix wd m ws τ)
    (hm : memStep w.img w.M w.h pr ws LSilent ots ws1 pr') (hΨ : guarded F Q τ)
    (hw : ∀ sc la, wkX F la sc rs ix wd m = wkX F la sc rs' ix' wd m') :
    WK (GF := GF) cpu γ w F Q rs ix wd m ws τ ⊢ |={⊤}=> ⌜guarded F Q (τ ++ [(LSilent, ots)])⌝ ∗
      (hartSt γ ws1 (τ ++ [(LSilent, ots)]) -∗ wpH γ w (guarded F Q) ⟨cpu, m', rs', none, ix'⟩) :=
  walk_step ih hw0 hob hm hΨ [] [] [] id id (fun sc la => by rw [xwrap_nil]; exact hw sc la) trivial

/-- **A BARRIER WITH A PARKED HALF AND THE REST** (FENCE.TSO, lane A6): the barrier's step to the parked state, the
parked state's only step (the half, SailS0 `pstepV2P_park`), then the walk at the successor; both labels instantiate
`ts`. -/
theorem walk_park {m m' : SailM Unit} {rs : RegFile} {ix : Ix} {wd : List Register} {ws ws1 : PState}
    {τ : Trace} {l : PLabel} {ots : Option Nat} {pr pr' : GSet Nat} {p1 p2 p3 p4 : Bool}
    (ih : WIH (GF := GF) cpu γ w F Q rs ix wd m')
    (hw0 : ∀ sc la, ∃ res, wkX F la sc rs ix wd m = some res) (hob : WObl F w Q rs ix wd m ws τ)
    (hm : memStep w.img w.M w.h pr ws l ots ws1 pr') (hΨ : guarded F Q τ) (ts : List Tm)
    (hw : ∀ sc la, wkX F la sc rs ix wd m = xwrap ts [] [] (wkX F la sc rs ix wd m'))
    (hok : okL ts (labL l ++ [LFence p1 p2 p3 p4])) :
    WK (GF := GF) cpu γ w F Q rs ix wd m ws τ ⊢ |={⊤}=> ⌜guarded F Q (τ ++ [(l, ots)])⌝ ∗
      (hartSt γ ws1 (τ ++ [(l, ots)]) -∗ wpH γ w (guarded F Q) ⟨cpu, m', rs, some (p1, p2, p3, p4), ix⟩) := by
  have hw' : ∀ sc la, ∃ res, wkX F la sc rs ix wd m' = some res := by
    intro sc la
    obtain ⟨res, e⟩ := hw0 sc la
    rw [hw] at e
    obtain ⟨x, t, f, i, w', r, l', h1, _⟩ := xwrap_eq_some e
    exact ⟨_, h1⟩
  have hroot : ∀ sc la (res : XRes Unit), wkX F la sc rs ix wd m' = some res →
      wkX F la sc rs ix wd m = some (res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1, [] ++ res.2.2.2.2.1,
        [] ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) :=
    fun sc la res he => by rw [hw, he]; exact xwrap_some ..
  have hg : ∀ tr ws' B, okL ts (nsl tr ++ B) → mrun w.img w.M w.h ws tr ws' → guarded F Q (τ ++ tr) := by
    intro tr ws' B hok' hmr hf
    have hfτ := (fetchesOk_append.1 hf).1
    obtain ⟨r', e⟩ := hw' false (fun _ _ => 0)
    exact hob _ _ _ tr ws' (hroot _ _ _ e) (pfxL_of_okL _ hok') hmr hfτ (hΨ hfτ)
  iintro Hk
  imodintro
  isplitr
  · ipureintro
    exact hg [(l, ots)] ws1 [LFence p1 p2 p3 p4] (by show okL ts ((labL l ++ []) ++ _); rw [List.append_nil]; exact hok)
      (.cons _ _ _ _ _ _ _ _ hm (.nil _))
  iintro Hst
  have hne : ¬ HL.sailErr ⟨cpu, m', rs, some (p1, p2, p3, p4), ix⟩ :=
    not_sailErr_of_walk (hw' false fun _ _ => 0) _ rfl
  iapply (wpH_lift hne)
  iframe Hst
  inext
  iintro %l2 %ots2 %s2 %ws2 %pr2 %pr2' %d %d' %hp2 %hm2 %_
  obtain ⟨hl2, rfl⟩ := pstepV2P_park hp2
  subst hl2
  have hmr : mrun w.img w.M w.h ws [(l, ots), (LFence p1 p2 p3 p4, ots2)] ws2 :=
    .cons _ _ _ _ _ _ _ _ hm (.cons _ _ _ _ _ _ _ _ hm2 (.nil _))
  have hok2 : okL ts (nsl [(l, ots), (LFence p1 p2 p3 p4, ots2)]) := by
    show okL ts (labL l ++ (labL (LFence p1 p2 p3 p4) ++ []))
    rw [List.append_nil, labL_ns (l := LFence p1 p2 p3 p4) rfl]; exact hok
  have htr : ∀ tr : Trace, τ ++ [(l, ots)] ++ [(LFence p1 p2 p3 p4, ots2)] ++ tr =
      τ ++ ([(l, ots), (LFence p1 p2 p3 p4, ots2)] ++ tr) := fun tr => by simp
  imodintro
  isplitr
  · ipureintro
    have := hg _ ws2 [] (by rw [List.append_nil]; exact hok2) hmr
    rwa [← List.append_nil (_ ++ [_]), htr]
  iintro Hst
  have hob' : WObl F w Q rs ix wd m' ws2 (τ ++ [(l, ots)] ++ [(LFence p1 p2 p3 p4, ots2)]) := by
    intro sc la res tr ws' he hp hmr' hf _
    rw [htr]
    have hfτ := (fetchesOk_append.1 (fetchesOk_append.1 hf).1).1
    exact hob sc la _ _ ws' (hroot sc la res he)
      (by rw [SailS0.nsl_append]; exact pfxL_append hok2 hp) (mrun_append hmr hmr') hfτ (hΨ hfτ)
  iapply (ih ws2 _ hw' hob')
  iframe Hst
  unfold WK
  iintro %sc %la %res %tr %ws' %he %hok' %hmr' Hst'
  ihave H := Hk $$ %sc %la %(res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1, [] ++ res.2.2.2.2.1,
    [] ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) %([(l, ots), (LFence p1 p2 p3 p4, ots2)] ++ tr) %ws'
    %(hroot sc la res he) %(by rw [SailS0.nsl_append]; exact okL_append hok2 hok') %(mrun_append hmr hmr')
  iapply H
  rw [htr tr]
  iexact Hst'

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

/-- **`wp_walk`** (plan P2): the hart wp at a node `m` of a Sail computation whose walk succeeds for every SC outcome
and load-answer stream, from its obligation and its continuation.  One `wpH_lift` per event, by induction on `m`. -/
theorem wp_walk (cpu : CPU) (γ : GName) (w : HW) (F : Image) (Q : Trace → Prop) :
    ∀ (m : SailM Unit) (rs : RegFile) (ix : Ix) (wd : List Register), WIH (GF := GF) cpu γ w F Q rs ix wd m := by
  intro m
  induction m with
  | pure u =>
    intro rs ix wd ws τ _ _
    iintro ⟨Hst, Hk⟩
    unfold WK
    ihave H := Hk $$ %false %(fun _ _ => 0) %(u, ([] : List Tm), rs, ix, ([] : List Register), ([] : List Register),
      (fun _ _ => 0 : LAns)) %([] : Trace) %ws %rfl %trivial %(.nil _)
    rw [List.append_nil]
    iapply H
    iexact Hst
  | impure call k ih =>
    intro rs ix wd ws τ hw0 hob
    iintro ⟨Hst, Hk⟩
    have hne : ¬ HL.sailErr ⟨cpu, FreeM.impure call k, rs, none, ix⟩ :=
      not_sailErr_of_walk (hw0 false fun _ _ => 0) _ rfl
    iapply (wpH_lift hne)
    iframe Hst
    inext
    iintro %l %ots %s' %ws1 %pr %pr' %d %d' %hp %hm %hΨ
    cases hpk : parkedNode (FreeM.impure call k) with
    | true =>
      -- A BARRIER WITH A PARKED HALF: two steps (SailS0WalkRun.lean `walk_inv_park`; lane A6)
      obtain ⟨a, p1, p2, p3, p4, ts, rfl, hok, hw⟩ := walk_inv_park hw0 (pstepV2_of_P hp) hpk
      iapply (walk_park (ih a rs ix wd) hw0 hob hm hΨ ts hw hok)
      iexact Hk
    | false =>
    by_cases hfl : fetchOk F l
    · -- ONE EMISSION STEP IS ONE WALK STEP (SailS0WalkRun.lean `walk_inv_step`)
      obtain ⟨a, rs', ix', wd', ts, wr, rd, gs, g, rfl, hok, hw⟩ := walk_inv_step hw0 (pstepV2_of_P hp) hfl hpk
      iapply (walk_step (ih a rs' ix' wd') hw0 hob hm hΨ ts wr rd gs g hw hok)
      iexact Hk
    · iapply (walk_doom hfl)

end Weak.Prom.SailL
