/-
Weak/Logic: **THE RULES' INVARIANT WITH LABELS, `ΨN`**, and the rules and leaves over it.  `ΨN F R` is
`guarded F (fun τ => R (memEvS τ) (nsl τ))`: `R` of the MEMORY ENTRIES and of the NON-SILENT LABELS of the trace,
guarded by faithful fetches.  It sees what `memEvS` drops (the fetches, `LInstr`, `LCtrl`, `LRegW`), so a row can
state a fact about the control flow of a hart (mpCheck's reader at its taken `bne`, Litmus/Proof/MpCheck.lean).
`ΨR F R` (Logic/Rules.lean) is `ΨN F (fun ev _ => R ev)`; the ΨR rules and leaves are untouched.
* `nsl_at` (cut a trace at a non-silent label), `pfxL_labs_pfx` (a prefix of a label list's templates is a prefix
  of the list).
* `wp_KN` — ONE CLASS STEP at the clean channel (`wp_K`'s, Logic/Rules.lean): the boundary is taken INLINE with
  `wpH_lift`, whose continuation hands over `ΨN F R τ`, then `wp_walk`.  (`wp_bnd`'s continuation carries no
  invariant, and `nsl` has no `memEvS_quiet`: the obligation's premise `R (memEvS τ) (nsl τ)` is had only from
  `wpH_lift`.)  The obligation is `R` of every walk-consistent prefix of the instruction's labels.
* `wp_KqN` (fetch, then deterministic labels: fence, branch, jump), `wp_KldN` (fetch, `LCtrl []`, a plain load,
  its deterministic labels) and `wp_KstN` (fetch, `LCtrl []`, a plain store): `wp_Kq`/`wp_Kld`/`wp_Kst` over
  `wp_KN`.  The obligations are over every PREFIX of the instruction's non-silent labels (a quiet label now changes
  the invariant's argument); the continuation is told the trace's exact non-silent labels.
* the leaves `wp_lwN`, `wp_swN`, `wp_fenceN`, `wp_btypeN`, `wp_jalN` (Logic/Leaf.lean's with the obligations of
  `wp_KqN`/`wp_KldN`/`wp_KstN` and the labels in the continuation), the end idiom `wp_spinN` (Löb) and `wp_spinPN` (at a
  program's `endPC`), under a uniform closure of `R` by the labels of `j .`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Logic.View

namespace Weak.Logic

open Weak.Emit Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum Trace)
open Weak.Emit (paZ bndClean)
open Weak.Walk (Tm LAns walk nsl okL pfxL labL isSil fetchTm tickTm wordOf imgWord agree mPin wrX step_bndClean
    pfxL_nil)
open Weak.Instr (ixL InstrStep KPre KAddr jTgt bTgt bCond fenceLs fenceLs_fence ldVal fence_class jal_class
    load_class btype_class store_class memA stBytes)
open Weak.Program (Program enc)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The invariant, cutting at a label -/

/-- **THE RULES' INVARIANT WITH LABELS**: `R` of the memory entries AND of the non-silent labels, guarded by faithful
fetches.  (`ΨR F R` is `ΨN F (fun ev _ => R ev)` by `rfl`.) -/
abbrev ΨN (F : Image) (R : Trace → List PLabel → Prop) : Trace → Prop :=
  guarded F (fun τ => R (memEvS τ) (Walk.nsl τ))

/-- Cut a trace at a non-silent label (`nsl_cut`, Logic/Rules.lean, at one label). -/
theorem nsl_at {tr : Trace} {ls1 ls2 : List PLabel} {l : PLabel} (h : Walk.nsl tr = ls1 ++ l :: ls2) :
    ∃ tr1 o tr2, tr = tr1 ++ (l, o) :: tr2 ∧ Walk.nsl tr1 = ls1 ∧ Walk.nsl tr2 = ls2 := by
  induction tr generalizing ls1 with
  | nil => cases ls1 <;> simp [nsl] at h
  | cons e tr ih =>
    obtain ⟨l0, o0⟩ := e
    cases hs : isSil l0 with
    | true =>
      have h' : nsl tr = ls1 ++ l :: ls2 := by simpa [nsl, labL, hs] using h
      obtain ⟨tr1, o, tr2, rfl, h1, h2⟩ := ih h'
      exact ⟨(l0, o0) :: tr1, o, tr2, rfl, by simp [nsl, labL, hs, h1], h2⟩
    | false =>
      have h' : l0 :: nsl tr = ls1 ++ l :: ls2 := by simpa [nsl, labL, hs] using h
      cases ls1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h'
        obtain ⟨rfl, h'⟩ := h'
        exact ⟨[], o0, tr, rfl, rfl, h'⟩
      | cons l1 ls1 =>
        simp only [List.cons_append, List.cons.injEq] at h'
        obtain ⟨rfl, h'⟩ := h'
        obtain ⟨tr1, o, tr2, rfl, h1, h2⟩ := ih h'
        exact ⟨(l0, o0) :: tr1, o, tr2, rfl, by simp [nsl, labL, hs, h1], h2⟩

/-- A label-template prefix is a list prefix (sharpens `pfxL_labs`, Logic/Rules.lean). -/
theorem pfxL_labs_pfx : ∀ {ls ls' : List PLabel}, Walk.pfxL (ls.map Walk.Tm.lab) ls' → ls' <+: ls
  | _, [], _ => List.nil_prefix
  | _ :: _, _ :: _, h => by
    have e := h.1
    subst e
    exact (List.prefix_cons_inj _).2 (pfxL_labs_pfx h.2)
  | [], _ :: _, h => h.elim

/-- A prefix of a fetch's then fixed labels' templates is a prefix of the fetch's label then those labels. -/
theorem pfxL_fetch {pc : Int} {wd : BitVec 32} {L ls : List PLabel} (h : pfxL (fetchTm pc wd :: L.map Tm.lab) ls) :
    ∃ tvs, ls <+: LIFetch pc tvs :: L := by
  match ls, h with
  | [], _ => exact ⟨[], List.nil_prefix⟩
  | _ :: _, h =>
    obtain ⟨tvs, _, e⟩ := h.1
    subst e
    exact ⟨tvs, (List.prefix_cons_inj _).2 (pfxL_labs_pfx h.2)⟩

/-- `LInstr` is no memory entry. -/
theorem memEvS_instr (τ tr : Trace) : memEvS (τ ++ (LInstr, none) :: tr) = memEvS τ ++ memEvS tr := by
  rw [memEvS_append]; rfl

/-- `LInstr` is a non-silent label. -/
theorem nsl_instr (τ tr : Trace) : nsl (τ ++ (LInstr, none) :: tr) = nsl τ ++ LInstr :: nsl tr := by
  rw [Walk.nsl_append]; rfl

section cut

variable {img : Image} {M : List PMsg} {h : Nat}

/-- THE FRONT of every class (`front_run`, Logic/Rules.lean) at the fetch's answer of the labels. -/
theorem front_run_at {ws ws' : PState} {tr : Trace} {pc : Int} {tvs : List (Nat × BitVec 8)}
    (hn : nsl tr = [LIFetch pc tvs, LCtrl []]) (hr : mrun img M h ws tr ws') :
    ∃ vf, ws' = qpost (fpost ws pc tvs vf) (LCtrl []) ∧ memEvS tr = [] := by
  obtain ⟨tr', h1, h2, h3⟩ := mrun_labs hr hn
  match tr', h1, h2 with
  | [(_, o1), (_, o2)], .cons _ _ _ _ _ _ _ _ hm1 (.cons _ _ _ _ _ _ _ _ hm2 (.nil _)), rfl =>
    obtain ⟨_, vf, rfl⟩ := memStep_fetch hm1
    obtain ⟨_, rfl⟩ := memStep_qdet rfl hm2
    exact ⟨vf, rfl, by rw [← h3]; rfl⟩

/-- THE CUT of a class with one memory template `T` after the front (`cls_cut`, Logic/Rules.lean), with the
non-silent labels: a prefix of the front, or the front at the fetch's answer `tvs`, `T`'s instance and a prefix of
the deterministic labels. -/
theorem cls_cut_nsl {ws ws' : PState} {tr : Trace} {pc : Int} {wd : BitVec 32} {T : Tm} {Lq : List PLabel}
    (hT : ∀ l, T.ok l → isMemL l = true) (hLq : ∀ l ∈ Lq, qdet l = true)
    (hp : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ T :: Lq.map Tm.lab) (nsl tr))
    (hr : mrun img M h (qpost ws LInstr) tr ws') :
    (memEvS tr = [] ∧ ∃ tvs, nsl tr <+: [LIFetch pc tvs, LCtrl []]) ∨
    ∃ tvs vf l o pr pr' ws1 ls, T.ok l ∧ memStep img M h pr (fr ws pc tvs vf) l o ws1 pr' ∧
      ws' = qWs ws1 ls ∧ memEvS tr = [(l, o)] ∧ nsl tr = LIFetch pc tvs :: LCtrl [] :: l :: ls ∧ ls <+: Lq := by
  rcases pfxL_split hp with h1 | ⟨ls1, ls2, hn, hok1, hp2⟩
  · exact .inl ⟨front_pfx h1, pfxL_fetch (L := [LCtrl []]) h1⟩
  obtain ⟨tr1, tr2, rfl, e1, e2⟩ := nsl_cut hn
  obtain ⟨wsm, hr1, hr2⟩ := mrun_split hr
  rw [← e1] at hok1
  obtain ⟨tvs, hn1⟩ : ∃ tvs, nsl tr1 = [LIFetch pc tvs, LCtrl []] := by
    match nsl tr1, hok1 with
    | [_, _], hok => obtain ⟨⟨tvs, _, rfl⟩, rfl, _⟩ := hok; exact ⟨tvs, rfl⟩
  obtain ⟨vf, rfl, hev1⟩ := front_run_at hn1 hr1
  match ls2, hp2, e2 with
  | [], _, e2 =>
    refine .inl ⟨by rw [memEvS_append, hev1, memEvS_nil (by rw [e2]; intro l hl; cases hl)]; rfl, tvs, ?_⟩
    rw [Walk.nsl_append, hn1, e2, List.append_nil]
    exact List.prefix_refl _
  | l :: ls, hp2, e2 =>
    have hq : ∀ x ∈ ls, qdet x = true := fun x hx => hLq _ (pfxL_labs hp2.2 x hx)
    obtain ⟨o, pr, pr', ws1, hm, hws, hev2⟩ := mem_cut (hT l hp2.1) e2 hq hr2
    exact .inr ⟨tvs, vf, l, o, pr, pr', ws1, ls, hp2.1, hm, hws, by rw [memEvS_append, hev1, hev2]; rfl,
      by rw [Walk.nsl_append, hn1, e2]; rfl, pfxL_labs_pfx hp2.2⟩

end cut

/-! ## 2. ONE class step, the boundary inline; the three instruction shapes -/

section rules

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → List PLabel → Prop}

/-- **One class step at the clean channel** (`wp_K` over `wp_KG`, Logic/Rules.lean) with the boundary taken
INLINE: `hob`'s premise `R (memEvS τ) (nsl τ)` is `wpH_lift`'s `⌜ΨN F R τ⌝` at a faithful prefix.  Used by both
`wp_KqN` and `wp_KldN`. -/
theorem wp_KN {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32}
    {tm : LAns → List Walk.Tm} {pc' : BitVec 64} {fC : LAns → RegFile} (hc : Emit.bndClean ix)
    (hK : ∀ tick la, Instr.InstrStep w.Pr F mt tick la f wd (tm la) pc' (fC la))
    (hob : ∀ tick la tr ws', Walk.pfxL (tm la ++ Walk.tickTm tick) (Walk.nsl tr) →
      mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) (Walk.nsl τ) →
        R (memEvS τ ++ memEvS tr) (Walk.nsl τ ++ LInstr :: Walk.nsl tr)) :
    hartSt γ ws τ ∗ ▷ (∀ tick la g tr ws', ⌜KEnd mt tick g pc' (fC la) wd⌝ -∗
        ⌜Walk.okL (tm la ++ Walk.tickTm tick) (Walk.nsl tr)⌝ -∗ ⌜mrun w.img w.M w.h (qpost ws LInstr) tr ws'⌝ -∗
        hartSt γ ws' (τ ++ (LInstr, none) :: tr) -∗ wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, Instr.ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wpH_lift (s := ⟨cpu, .pure (), f, none, ix⟩) sailErr_pure)
  iframe Hst
  inext
  iintro %l %ots %s' %ws1 %pr %pr' %d %d' %hp %hm %hΨ
  obtain ⟨rfl, tick, rfl⟩ := step_bndClean hc hp
  obtain ⟨rfl, rfl⟩ := memStep_qdet rfl hm
  have hw0 : ∀ sc la, ∃ res, walk F la sc f ixNone [] (riscvStepP w.Pr tick) = some res := fun sc la => by
    obtain ⟨g, W, wd', la', e, _⟩ := (hK tick la).1 sc; exact ⟨_, e⟩
  have hob' : WObl F w (fun τ => R (memEvS τ) (nsl τ)) f ixNone [] (riscvStepP w.Pr tick) (qpost ws LInstr)
      (τ ++ [(LInstr, none)]) := by
    intro sc la res tr ws' he hp' hmr hf _
    obtain ⟨g, W, wd', la', e, _⟩ := (hK tick la).1 sc
    rw [e] at he; cases he
    -- as wp_KG, but `R` of `τ` comes from `hΨ`, not from `Q (τ ++ [LInstr])`
    have hR := hob tick la tr ws' hp' hmr (hΨ (fetchesOk_append.1 hf).1)
    show R (memEvS (τ ++ [(LInstr, none)] ++ tr)) (nsl (τ ++ [(LInstr, none)] ++ tr))
    rw [List.append_assoc, List.singleton_append, memEvS_instr, nsl_instr]
    exact hR
  imodintro
  isplitr
  · ipureintro
    intro hf
    have hR := hob tick (fun _ _ => 0) [] _ (pfxL_nil _) (.nil _) (hΨ (fetchesOk_append.1 hf).1)
    show R (memEvS (τ ++ [(LInstr, none)])) (nsl (τ ++ [(LInstr, none)]))
    rw [memEvS_instr, nsl_instr]
    exact hR
  iintro Hst
  iapply (wp_walk cpu γ w F (fun τ => R (memEvS τ) (nsl τ)) (riscvStepP w.Pr tick) f ixNone [] (qpost ws LInstr)
    (τ ++ [(LInstr, none)]) hw0 hob')
  iframe Hst
  unfold WK
  iintro %sc %la %res %tr %ws' %he %hok %hmr Hst
  obtain ⟨g, W, wd', la', e, hpc, hag, hfr⟩ := (hK tick la).1 sc
  rw [e] at he; cases he
  ihave H := Hk $$ %tick %la %g %tr %ws' %⟨hpc, hag, hfr, (hK tick la).2⟩ %hok %hmr
  iapply H
  rw [show τ ++ (LInstr, none) :: tr = τ ++ [(LInstr, none)] ++ tr by simp]
  iexact Hst

/-- **A QUIET INSTRUCTION** (`wp_Kq`, Logic/Rules.lean, over `wp_KN`): fence, branch, jump.  The obligation is `R`
after every prefix of the instruction's non-silent labels (no memory entry); the continuation is told them. -/
theorem wp_KqN {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {L : List PLabel}
    {pc' : BitVec 64} {fC : RegFile} (hc : Emit.bndClean ix)
    (hK : ∀ tick la, Instr.InstrStep w.Pr F mt tick la f wd (Walk.fetchTm (paZ (f .PC)) wd :: L.map Walk.Tm.lab) pc' fC)
    (hL : ∀ l ∈ L, qdet l = true)
    (hob : ∀ tick tvs (ls : List PLabel), ls <+: LIFetch (paZ (f .PC)) tvs :: (L ++ tickL tick) →
      R (memEvS τ) (Walk.nsl τ) → R (memEvS τ) (Walk.nsl τ ++ LInstr :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g pc' fC wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜Walk.nsl tr = Walk.nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: (L ++ tickL tick)⌝ -∗
        ⌜ws' = qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) (L ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, Instr.ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hnm : ∀ (ls : List PLabel) (tick : Bool),
      pfxL (fetchTm (paZ (f .PC)) wd :: (L ++ tickL tick).map Tm.lab) ls → ∀ l ∈ ls, isMemL l = false := by
    intro ls tick hp l hl
    refine Walk.pfxL_all (Q := fun l => isMemL l = false) hp ?_ l hl
    intro T hT l' hl'
    rcases List.mem_cons.1 hT with rfl | hT
    · obtain ⟨tvs, _, rfl⟩ := hl'; rfl
    · obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hT
      cases hl'
      rcases List.mem_append.1 h0 with h0 | h0
      · exact qdet_mem (hL _ h0)
      · exact qdet_mem (qdet_tick tick _ h0)
  have hob' : ∀ (tick : Bool) (la : LAns) (tr : Trace) (ws' : PState),
      pfxL ((fetchTm (paZ (f .PC)) wd :: L.map Tm.lab) ++ tickTm tick) (nsl tr) →
      mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) (nsl τ) →
      R (memEvS τ ++ memEvS tr) (nsl τ ++ LInstr :: nsl tr) := by
    intro tick la tr ws' hp _ hR
    rw [tickTm_eq, List.cons_append, ← List.map_append] at hp
    obtain ⟨tvs, hpre⟩ := pfxL_fetch hp
    rw [memEvS_nil (hnm _ tick hp), List.append_nil]
    exact hob tick tvs _ hpre hR
  iintro ⟨Hst, Hk⟩
  iapply (wp_KN (tm := fun _ => fetchTm (paZ (f .PC)) wd :: L.map Tm.lab) (fC := fun _ => fC) hc hK hob')
  iframe Hst
  inext
  iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
  rw [tickTm_eq, List.cons_append, ← List.map_append] at hok
  obtain ⟨l1, ls, hl, ⟨tvs, _, rfl⟩, hls⟩ : ∃ l1 ls, nsl tr = l1 :: ls ∧ (fetchTm (paZ (f .PC)) wd).ok l1 ∧
      okL ((L ++ tickL tick).map Tm.lab) ls := by
    match e : nsl tr, hok with
    | l1 :: ls, hok => exact ⟨l1, ls, rfl, hok.1, hok.2⟩
  have hls' := okL_labs hls
  obtain ⟨tr1, tr2, rfl, h1, h2⟩ := nsl_cut (ls1 := [LIFetch (paZ (f .PC)) tvs]) (ls2 := ls) (by rw [hl]; rfl)
  obtain ⟨wsm, hr1, hr2⟩ := mrun_split hmr
  obtain ⟨tr1', hr1', hm1, he1⟩ := mrun_labs hr1 h1
  match tr1', hr1', hm1 with
  | [(_, o1)], .cons _ _ _ _ _ _ _ _ hf (.nil _), rfl =>
  obtain ⟨_, vf, rfl⟩ := memStep_fetch hf
  obtain ⟨hws, hev⟩ := mrun_qdetL hr2 (h2.trans hls') (fun l hl => by
    rcases List.mem_append.1 hl with h | h
    · exact hL _ h
    · exact qdet_tick tick _ h)
  have hmem : memEvS (τ ++ (LInstr, none) :: (tr1 ++ tr2)) = memEvS τ := by
    rw [memEvS_append, ← List.cons_append, memEvS_append, hev,
      show memEvS ((LInstr, none) :: tr1) = memEvS tr1 from rfl, ← he1]
    simp [memEvS, isMemL]
  have hnsl : nsl (τ ++ (LInstr, none) :: (tr1 ++ tr2)) =
      nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: (L ++ tickL tick) := by
    rw [nsl_instr, hl, hls']
  ihave H := Hk $$ %tick %tvs %vf %g %(τ ++ (LInstr, none) :: (tr1 ++ tr2)) %ws' %hend %hmem %hnsl %hws
  iapply H
  iexact Hst

/-- **A PLAIN LOAD** (`wp_Krd` + `wp_Kld`, Logic/Rules.lean, over `wp_KN`; the cut is `cls_cut`'s with its
non-silent labels, `cls_cut_nsl`).  `hob0`: `R` after every prefix of the front (no memory entry yet); `hob1`: `R`
with the load entry after the front, the load and every prefix of its deterministic labels. -/
theorem wp_KldN {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {n : Nat} {a : Int}
    {asrc : List Dsrc} {Lw : List PLabel} {pc' : BitVec 64} {fC : LAns → RegFile} (hc : Emit.bndClean ix)
    (hK : ∀ tick la, Instr.InstrStep w.Pr F mt tick la f wd
      ([Walk.fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (Walk.wordOf (la 0) n)
        (fun tvs => LLoad false false a tvs asrc)] ++ Lw.map Walk.Tm.lab) pc' (fC la))
    (hLw : ∀ l ∈ Lw, qdet l = true)
    (hob0 : ∀ tvs (ls : List PLabel), ls <+: [LIFetch (paZ (f .PC)) tvs, LCtrl []] →
      R (memEvS τ) (Walk.nsl τ) → R (memEvS τ) (Walk.nsl τ ++ LInstr :: ls))
    (hob1 : ∀ tick tvs vf ltvs vi (ls : List PLabel), ltvs.length = n →
      LdOk w (fr ws (paZ (f .PC)) tvs vf) a ltvs asrc vi → ls <+: Lw ++ tickL tick → R (memEvS τ) (Walk.nsl τ) →
      R (memEvS τ ++ [(LLoad false false a ltvs asrc, none)])
        (Walk.nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] :: LLoad false false a ltvs asrc :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick la tvs vf ltvs vi g tr ws', ⌜Emit.answers n (Walk.wordOf (la 0) n) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) a ltvs asrc vi⌝ -∗ ⌜KEnd mt tick g pc' (fC la) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(LLoad false false a ltvs asrc, none)]⌝ -∗
        ⌜Walk.nsl tr = Walk.nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] ::
          LLoad false false a ltvs asrc :: (Lw ++ tickL tick)⌝ -∗
        ⌜ws' = qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) a ltvs asrc vi) (Lw ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, Instr.ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hshape : ∀ tick (la : LAns), ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []),
      .rd n (wordOf (la 0) n) (fun tvs => LLoad false false a tvs asrc)] ++ Lw.map Tm.lab) ++ tickTm tick =
      [fetchTm (paZ (f .PC)) wd, .lab (LCtrl [])] ++ .rd n (wordOf (la 0) n) (fun tvs => LLoad false false a tvs asrc) ::
        (Lw ++ tickL tick).map Tm.lab := fun tick la => by
    rw [tickTm_eq, List.map_append]; simp
  have hT : ∀ (la : LAns) l, Tm.ok (.rd n (wordOf (la 0) n) (fun tvs => LLoad false false a tvs asrc)) l →
      isMemL l = true := fun la l ⟨_, _, e⟩ => by subst e; rfl
  have hq : ∀ tick, ∀ l ∈ Lw ++ tickL tick, qdet l = true := fun tick l hl => by
    rcases List.mem_append.1 hl with h | h
    · exact hLw _ h
    · exact qdet_tick tick _ h
  have hob' : ∀ (tick : Bool) (la : LAns) (tr : Trace) (ws' : PState),
      pfxL (([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (wordOf (la 0) n)
        (fun tvs => LLoad false false a tvs asrc)] ++ Lw.map Tm.lab) ++ tickTm tick) (nsl tr) →
      mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) (nsl τ) →
      R (memEvS τ ++ memEvS tr) (nsl τ ++ LInstr :: nsl tr) := by
    intro tick la tr ws' hp hmr hR
    rw [hshape] at hp
    rcases cls_cut_nsl (hT la) (hq tick) hp hmr with ⟨h0, tvs, hpre⟩ |
      ⟨tvs, vf, l, o, pr, pr', ws1, ls, ⟨ltvs, hans, hl⟩, hm, _, hev, hn, hls⟩
    · rw [h0, List.append_nil]; exact hob0 tvs _ hpre hR
    · subst hl
      obtain ⟨rfl, vi, hld, _⟩ := memStep_ld hm
      rw [hev, hn]
      exact hob1 tick tvs vf ltvs vi ls hans.1 hld hls hR
  iintro ⟨Hst, Hk⟩
  iapply (wp_KN hc hK hob')
  iframe Hst
  inext
  iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
  rw [hshape] at hok
  rcases cls_cut_nsl (hT la) (hq tick) (Walk.okL_pfxL hok) hmr with ⟨h0, _⟩ |
    ⟨tvs, vf, l, o, pr, pr', ws1, ls, ⟨ltvs, hans, hl⟩, hm, hws, hev, hn, _⟩
  · exfalso
    obtain ⟨l, hl, ⟨ltvs, _, rfl⟩⟩ := Walk.okL_ex hok (.rd n (wordOf (la 0) n)
      (fun tvs => LLoad false false a tvs asrc)) (by simp)
    obtain ⟨o, ho⟩ := Walk.mem_nsl hl
    have : (LLoad false false a ltvs asrc, o) ∈ memEvS tr := List.mem_filter.2 ⟨ho, rfl⟩
    rw [h0] at this; cases this
  · subst hl
    obtain ⟨rfl, vi, hld, rfl⟩ := memStep_ld hm
    have hls : ls = Lw ++ tickL tick := by
      rw [hn] at hok; exact okL_labs hok.2.2.2
    subst hls
    have hmem : memEvS (τ ++ (LInstr, none) :: tr) = memEvS τ ++ [(LLoad false false a ltvs asrc, none)] := by
      rw [memEvS_instr, hev]
    have hnsl : nsl (τ ++ (LInstr, none) :: tr) = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] ::
        LLoad false false a ltvs asrc :: (Lw ++ tickL tick) := by
      rw [nsl_instr, hn]
    ihave H := Hk $$ %tick %la %tvs %vf %ltvs %vi %g %(τ ++ (LInstr, none) :: tr) %ws' %hans %hld %hend %hmem %hnsl
      %hws
    iapply H
    iexact Hst

/-- **A PLAIN STORE** (`wp_Kst`, Logic/Rules.lean, over `wp_KN`; the cut is `cls_cut_nsl` with the store as the
memory template).  `hob0`: `R` after every prefix of the front (no memory entry yet); `hob1`: `R` with the store
entry after the front, the store and every prefix of the tick's labels. -/
theorem wp_KstN {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {a : Int}
    {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {pc' : BitVec 64} (hc : Emit.bndClean ix)
    (hK : ∀ tick la, Instr.InstrStep w.Pr F mt tick la f wd
      [Walk.fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)] pc' f)
    (hob0 : ∀ tvs (ls : List PLabel), ls <+: [LIFetch (paZ (f .PC)) tvs, LCtrl []] →
      R (memEvS τ) (Walk.nsl τ) → R (memEvS τ) (Walk.nsl τ ++ LInstr :: ls))
    (hob1 : ∀ tick tvs vf ts (ls : List PLabel), StOk w (fr ws (paZ (f .PC)) tvs vf) a dat asrc vsrc ts →
      ls <+: tickL tick → R (memEvS τ) (Walk.nsl τ) →
      R (memEvS τ ++ [(LStore false false a dat asrc vsrc, some ts)])
        (Walk.nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] :: LStore false false a dat asrc vsrc :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) a dat asrc vsrc ts⌝ -∗
        ⌜KEnd mt tick g pc' f wd⌝ -∗ ⌜memEvS tr = memEvS τ ++ [(LStore false false a dat asrc vsrc, some ts)]⌝ -∗
        ⌜Walk.nsl tr = Walk.nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] ::
          LStore false false a dat asrc vsrc :: tickL tick⌝ -∗
        ⌜ws' = qWs (stPost (fr ws (paZ (f .PC)) tvs vf) a dat.length asrc vsrc ts) (tickL tick)⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, Instr.ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hshape : ∀ tick, [fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)] ++
      tickTm tick = [fetchTm (paZ (f .PC)) wd, .lab (LCtrl [])] ++
        .lab (LStore false false a dat asrc vsrc) :: (tickL tick).map Tm.lab := fun tick => by rw [tickTm_eq]; rfl
  have hT : ∀ l, Tm.ok (.lab (LStore false false a dat asrc vsrc)) l → isMemL l = true := fun l hl => by
    cases hl; rfl
  have hob' : ∀ (tick : Bool) (la : LAns) (tr : Trace) (ws' : PState),
      pfxL ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)] ++ tickTm tick)
        (nsl tr) → mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) (nsl τ) →
      R (memEvS τ ++ memEvS tr) (nsl τ ++ LInstr :: nsl tr) := by
    intro tick la tr ws' hp hmr hR
    rw [hshape] at hp
    rcases cls_cut_nsl hT (qdet_tick tick) hp hmr with ⟨h0, tvs, hpre⟩ |
      ⟨tvs, vf, l, o, pr, pr', ws1, ls, hTl, hm, _, hev, hn, hls⟩
    · rw [h0, List.append_nil]; exact hob0 tvs _ hpre hR
    · cases hTl
      obtain ⟨ts, rfl, hst, _⟩ := memStep_st hm
      rw [hev, hn]
      exact hob1 tick tvs vf ts ls hst hls hR
  iintro ⟨Hst, Hk⟩
  iapply (wp_KN (tm := fun _ => [fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)])
    (fC := fun _ => f) hc hK hob')
  iframe Hst
  inext
  iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
  rw [hshape] at hok
  rcases cls_cut_nsl hT (qdet_tick tick) (Walk.okL_pfxL hok) hmr with ⟨h0, _⟩ |
    ⟨tvs, vf, l, o, pr, pr', ws1, ls, hTl, hm, hws, hev, hn, _⟩
  · exfalso
    obtain ⟨l, hl, hTl⟩ := Walk.okL_ex hok (.lab (LStore false false a dat asrc vsrc)) (by simp)
    cases hTl
    obtain ⟨o, ho⟩ := Walk.mem_nsl hl
    have : (LStore false false a dat asrc vsrc, o) ∈ memEvS tr := List.mem_filter.2 ⟨ho, rfl⟩
    rw [h0] at this; cases this
  · cases hTl
    obtain ⟨ts, rfl, hst, rfl⟩ := memStep_st hm
    have hls : ls = tickL tick := by
      rw [hn] at hok; exact okL_labs hok.2.2.2
    subst hls
    have hmem : memEvS (τ ++ (LInstr, none) :: tr) =
        memEvS τ ++ [(LStore false false a dat asrc vsrc, some ts)] := by
      rw [memEvS_instr, hev]
    have hnsl : nsl (τ ++ (LInstr, none) :: tr) = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] ::
        LStore false false a dat asrc vsrc :: tickL tick := by
      rw [nsl_instr, hn]
    ihave H := Hk $$ %tick %tvs %vf %ts %g %(τ ++ (LInstr, none) :: tr) %ws' %hst %hend %hmem %hnsl %hws
    iapply H
    iexact Hst

end rules

/-! ## 3. The leaves -/

section leaf

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → List PLabel → Prop}
variable {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace}

/-- **`lw rd, imm(rs1)`** (`wp_lw`, Logic/Leaf.lean, over `wp_KldN`): `rd` gets the sign-extended word of the
answer. -/
theorem wp_lwN {imm : BitVec 12} {rs1 rd : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 4)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4)
    (hob0 : ∀ tvs (ls : List PLabel), ls <+: [LIFetch (paZ (f .PC)) tvs, LCtrl []] →
      R (memEvS τ) (nsl τ) → R (memEvS τ) (nsl τ ++ LInstr :: ls))
    (hob1 : ∀ tick tvs vf ltvs vi (ls : List PLabel), ltvs.length = 4 → LdOk w (fr ws (paZ (f .PC)) tvs vf)
      (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat) vi → ls <+: ldW rd ++ tickL tick →
      R (memEvS τ) (nsl τ) →
      R (memEvS τ ++ [(ldLab f imm rs1 ltvs, none)])
        (nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] :: ldLab f imm rs1 ltvs :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws', ⌜answers 4 (wordOf (la 0) 4) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal true 4 (la 0))) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(ldLab f imm rs1 ltvs, none)]⌝ -∗
        ⌜nsl tr = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] :: ldLab f imm rs1 ltvs ::
          (ldW rd ++ tickL tick)⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi) (ldW rd ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_KldN hc (fun tick la => by
      rw [← ldTm_eq]; exact load_class w.Pr F mt tick la f (LdW.int (u := false) (n := 4) (by decide)) he hp ha)
    (ldW_qdet rd) hob0 hob1

/-- **`sw rs2, imm(rs1)`** (`wp_sw`, Logic/Leaf.lean, over `wp_KstN`): the store of the word of `rs2`. -/
theorem wp_swN {imm : BitVec 12} {rs2 rs1 : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 4)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (memA f imm rs1) 4)
    (hob0 : ∀ tvs (ls : List PLabel), ls <+: [LIFetch (paZ (f .PC)) tvs, LCtrl []] →
      R (memEvS τ) (nsl τ) → R (memEvS τ) (nsl τ ++ LInstr :: ls))
    (hob1 : ∀ tick tvs vf ts (ls : List PLabel), StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
      (stBytes 4 (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts → ls <+: tickL tick →
      R (memEvS τ) (nsl τ) →
      R (memEvS τ ++ [(stLab f 4 imm rs2 rs1, some ts)])
        (nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] :: stLab f 4 imm rs2 rs1 :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
          (stBytes 4 (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(stLab f 4 imm rs2 rs1, some ts)]⌝ -∗
        ⌜nsl tr = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: LCtrl [] :: stLab f 4 imm rs2 rs1 :: tickL tick⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 4 (uxaXget f rs2)).length
          (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_KstN hc (fun tick la => store_class (n := 4) w.Pr F mt tick la f (by decide) he hp ha) hob0 hob1

/-- **A FENCE** `pred, succ` (`wp_fence`, Logic/Leaf.lean, over `wp_KqN`): its labels `LCtrl [] :: fenceLs pred
succ`. -/
theorem wp_fenceN {wd : BitVec 32} {pred succ : BitVec 4} (hc : bndClean ix)
    (he : enc (.FENCE (0#4, pred, succ, .Regidx 0#5, .Regidx 0#5)) = some wd) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4)
    (hp : KPre F mt f wd)
    (hob : ∀ tick tvs (ls : List PLabel),
      ls <+: LIFetch (paZ (f .PC)) tvs :: ((LCtrl [] :: fenceLs pred succ) ++ tickL tick) →
      R (memEvS τ) (nsl τ) → R (memEvS τ) (nsl τ ++ LInstr :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜nsl tr = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: ((LCtrl [] :: fenceLs pred succ) ++ tickL tick)⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ((LCtrl [] :: fenceLs pred succ) ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_KqN hc (fun tick la => fence_class w.Pr F mt tick la f he hnp hp) (by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · rfl
    · obtain ⟨pr, pw, sr, sw, rfl⟩ := fenceLs_fence l hl; rfl) hob

/-- **A BRANCH** at its encoding (`wp_btype`, Logic/Leaf.lean, over `wp_KqN`): taken iff `bCond op x[rs1] x[rs2]`. -/
theorem wp_btypeN {wd : BitVec 32} {off : BitVec 12} {rs2 rs1 : BitVec 5} {op : bop} (hc : bndClean ix)
    (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, op)) = some wd) (hp : KPre F mt f wd)
    (hob : ∀ tick tvs (ls : List PLabel), ls <+: LIFetch (paZ (f .PC)) tvs ::
        (brL rs1 rs2 (bCond op (uxaXget f rs1) (uxaXget f rs2)) ++ tickL tick) →
      R (memEvS τ) (nsl τ) → R (memEvS τ) (nsl τ ++ LInstr :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (if bCond op (uxaXget f rs1) (uxaXget f rs2) then
          bTgt (f .PC) off else f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜nsl tr = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs ::
          (brL rs1 rs2 (bCond op (uxaXget f rs1) (uxaXget f rs2)) ++ tickL tick)⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf)
          (brL rs1 rs2 (bCond op (uxaXget f rs1) (uxaXget f rs2)) ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_KqN hc (fun tick la => by rw [← brTm_eq]; exact btype_class w.Pr F mt tick la f he hp)
    (by intro l hl; unfold brL at hl; split at hl <;> simp at hl <;> rcases hl with rfl | rfl <;> rfl) hob

/-- **`jal x0, off`** (`wp_jal`, Logic/Leaf.lean, over `wp_KqN`; `j .` is `off = 0`). -/
theorem wp_jalN {off : BitVec 20} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.JAL (off ++ 0#1, .Regidx 0#5)) = some wd) (hp : KPre F mt f wd)
    (hob : ∀ tick tvs (ls : List PLabel), ls <+: LIFetch (paZ (f .PC)) tvs :: ([LCtrl [], LCtrl []] ++ tickL tick) →
      R (memEvS τ) (nsl τ) → R (memEvS τ) (nsl τ ++ LInstr :: ls)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (jTgt (f .PC) off) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜nsl tr = nsl τ ++ LInstr :: LIFetch (paZ (f .PC)) tvs :: ([LCtrl [], LCtrl []] ++ tickL tick)⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ([LCtrl [], LCtrl []] ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_KqN hc (fun tick la => jal_class w.Pr F mt tick la f he hp) (by simp [qdet]) hob

end leaf

/-! ## 4. The end idiom -/

section spin

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {R : Trace → List PLabel → Prop}

/-- **THE END IDIOM** `j .` at `pc` (`wp_spin`, Logic/View.lean, over `wp_jalN`): the hart loops forever, with no
memory entry (Löb), under `R`'s closure by every prefix of one iteration's non-silent labels. -/
theorem wp_spinN {F : Image} {pc : BitVec 64} (hal : pc.toNat % 4 = 0) (hlo : 0x80000000 ≤ pc.toNat)
    (hhi : pc.toNat + 4 ≤ 0x88000000) (hw : imgWord F (paZ pc) 4 = some 0x6f#32)
    (hR : ∀ ev ls tick tvs ls', R ev ls →
      ls' <+: LInstr :: LIFetch (paZ pc) tvs :: ([LCtrl [], LCtrl []] ++ tickL tick) → R ev (ls ++ ls')) :
    ⊢@{IProp GF} ∀ (mt : Bool) (f : RegFile) (ix : Ix) (ws : PState) (τ : Trace),
      ⌜agree (mPin mt) f ∧ f .PC = pc ∧ bndClean ix⌝ -∗ hartSt γ ws τ -∗
        wpH γ w (ΨN F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iloeb as IH
  iintro %mt %f %ix %ws %τ %hs Hst
  obtain ⟨hag, hpc, hc⟩ := hs
  iapply (wp_jalN (off := 0) hc
    (by rw [show ((0 : BitVec 20) ++ 0#1 : BitVec 21) = 0#21 by decide]; exact Program.enc_jSelf)
    ⟨hag, by rw [hpc]; exact hal, by rw [hpc]; exact hlo, by rw [hpc]; exact hhi, by rw [hpc]; exact hw⟩
    (fun tick tvs ls hls hRτ => by
      rw [hpc] at hls
      exact hR _ _ tick tvs (LInstr :: ls) hRτ ((List.prefix_cons_inj _).2 hls)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %g %tr %ws' %hend %_ %_ %_ Hst
  obtain ⟨hpc', hag', _, hc'⟩ := hend
  iapply IH
  · ipureintro
    exact ⟨hag', by rw [hpc', hpc]; simp [jTgt], hc'⟩
  · iexact Hst

/-- **THE END IDIOM OF A PROGRAM** (`wp_spinP`, Logic/View.lean, over `wp_spinN`): hart `h` at its `endPC` loops
forever over the text image, with no memory entry. -/
theorem wp_spinPN {P : Program} (hP : P.wf) {h : Nat} (hh : h < P.harts.length)
    (hR : ∀ ev ls tick tvs ls', R ev ls →
      ls' <+: LInstr :: LIFetch (paZ (BitVec.ofNat 64 (P.endPC h))) tvs :: ([LCtrl [], LCtrl []] ++ tickL tick) →
      R ev (ls ++ ls')) :
    ⊢@{IProp GF} ∀ (mt : Bool) (f : RegFile) (ix : Ix) (ws : PState) (τ : Trace),
      ⌜agree (mPin mt) f ∧ f .PC = BitVec.ofNat 64 (P.endPC h) ∧ bndClean ix⌝ -∗ hartSt γ ws τ -∗
        wpH γ w (ΨN P.txt R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro %mt %f %ix %ws %τ %hs Hst
  obtain ⟨hag, hpc, hc⟩ := hs
  obtain ⟨_, h1, h2, h3, h4⟩ := kpreT hP hh (k := (P.prog h).length) (by simp [Program.code]) Program.enc_jSelf' hag
    (by rw [hpc]; rfl)
  rw [hpc] at h1 h2 h3 h4
  iapply (wp_spinN h1 h2 h3 h4 hR)
  · ipureintro; exact ⟨hag, hpc, hc⟩
  · iexact Hst

end spin

end Weak.Logic
