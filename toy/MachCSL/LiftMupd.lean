/-
MachCSL: Lantana's owned lifting lemma with a base model update in front of the step (lane
`mach-toy`, task M2b).

Lantana's step of a thread (`Lantana.lwp.step`) opens the state interpretation and then has a base
model update `|=[n]=>m` at the step's position, before it says that the thread can step.  Its
lifting lemmas drop that update: the callback of `lwp_lift_step_or_crashed_later_owned` has a
fancy update only.  A hart's base lemma needs it (`MachCSL.wpHartAt_lift_gen`): in front of the
step it allocates a fairness witness of the hart's progress assumption at the count its entry in
the ledger holds, which is a model update, and the step then pays a blocked retry from that
witness's credit, which needs the entry as the update left it, at the same opening of the state
interpretation.

So this file copies the four lemmas of the chain, `lwp_lift_step_gen_si_late`,
`lwp_lift_step_gen_later`, `lwp_lift_step_or_crashed_later` (`Lantana/ProgramLogic/Lifting.lean`)
and `lwp_lift_step_or_crashed_later_owned` (`Lantana/ProgramLogic/OwnedActions.lean`, with its
two private helpers), each with `_mupd` added to its name.  Each callback takes the position `n`
and has `|=[n]=>m` after the opening of the state interpretation; the proofs are Lantana's, with
the update eliminated where the original introduces it.  They belong in Lantana, beside the
originals.

Only the overlay has this file.
-/
import Lantana.ProgramLogic.OwnedActions

noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Ordinals Ordinal
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (CounterMove GrantsOnly)

section LiftMupd

variable {Expr State Event Val Ectx : Type} {GF : BundledGFunctors}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [ModelGS Idx GF]
  [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF]

variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr} {Φ : Val → IProp GF}

/-- `lwp_lift_step_gen_si` with the bill, the witnesses and the counts presented after the step,
and the state interpretation asked back once they and the forked threads' pieces have come back,
before the model update inside the physical round; the weakest preconditions come under a model
update that restores the mask.
The copy of Lantana's lemma of the same name without `_mupd`, whose callback has a base model
update at the step's position `n` in front of the step. -/
theorem lwp_lift_step_gen_si_late_mupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              alc iprop(|={∅}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                |={∅}=>m (Th.nodes (tp.length + efs.length) (fun j =>
                    ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                  (Th.nodes (tp.length + efs.length) (fun j =>
                      Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) -∗
                    |={∅,E}=>m (lWP e₂ @ s; i; E {{ Φ }} ∗
                      [∗list] j ↦ ef ∈ efs,
                        lWP ef @ s; (tp.length + j); ⊤
                          {{ lwp.liftTerm (tp.length + j) L.forkPost }})))))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  rw [lwp_unfold.to_eq]
  simp only [lwp.pre, he]
  unfold lwp.step
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨%hh, Ha, Hs⟩, HT⟩
  have hne : h ≠ [] := fun he => by simp [he] at hh
  imod H $$ %K %n %σ₁ %(histEvents h) %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  iapply fupd_mprog
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imod histAuth_append h [(σ₂, tp.set i (fill K e₂) ++ efs, es')] $$ Ha with Ha
  imodintro
  ihave H : thCarriers i G' -∗ Wit.creds R -∗
      Fair.counts (fun f => (c f).map (· +
        (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
      Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) Rf
        ={∅}=∗
      mphys n (n + 1) tp.length (tp.length + efs.length) (Cfg.Crashed (tp, σ₁))
        (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
        (|=[n + 1]=>m |={∅,E}=>
          historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es')]) (n + 1) σ₂
            (tp.set i (fill K e₂) ++ efs) ∗
          lWP e₂ @ s; i; E {{ Φ }} ∗
          [∗list] j ↦ ef ∈ efs,
            lWP ef @ s; (tp.length + j); ⊤ {{ lwp.liftTerm (tp.length + j) L.forkPost }})
      $$ [H Ha HT]
  · iintro HG HW Hc HRf
    imodintro
    iapply step_physical n (n + 1) tp.length (tp.length + efs.length) _ _ _ (Nat.le_succ n)
      (Nat.le_add_right _ _) (fun _ hj => Cfg.not_crashed_of_le hj)
    iintro Hforks
    ihave Hforks := (bigSepL_range'_sub (Ψ := fun j => iprop(thActive j ∗ thKids j ∅ ∗
      thCarriers j ∅)) tp.length efs.length).mp $$ Hforks
    ispecialize H $$ HG HW Hc HRf Hforks
    imodintro
    iapply alc_wand $$ [Ha HT] H
    iintro H
    imod H with ⟨Hs, H⟩
    ihave HH : historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es')]) (n + 1) σ₂
        (tp.set i (fill K e₂) ++ efs) $$ [Ha HT Hs]
    · iunfold historyTInterp, historyInterp
      rw [histEvents_append_singleton hne]
      iframe Ha HT Hs
      ipureintro
      simp [hh.1]
    imod mupd_elim $$ H HH with H
    imod H with H
    imod H with ⟨HH, Hin, Hout⟩
    imodintro
    iframe Hin
    iintro Hout'
    ispecialize Hout $$ Hout'
    iapply fupd_mupdBase_elim
    iapply mupd_elim $$ Hout HH
  icases HF with (⟨HF, %hG⟩ | %⟨hcr, hG⟩)
  · subst hG
    iapply step_progress n tp.length _ _ i G' R Rf c _ hc $$ HG HF HR Hc HRf H
  · subst hG
    iapply step_progress_crashed n tp.length _ _ hcr G R Rf c _ hc $$ HG HR Hc HRf H

/-- `lwp_lift_step_gen_si_late` in the shape of Iris-Lean's `wp_lift_step`: once the bill has come
back, a later, then `£ 1` and a fancy update back to `E` that returns the state interpretation,
the nodes of the threads the step crashes, and the continuation, which receives the nodes of the
threads it recovers.
The copy of Lantana's lemma of the same name without `_mupd`, whose callback has a base model
update at the step's position `n` in front of the step. -/
theorem lwp_lift_step_gen_later_mupd (he : toVal e₁ = none) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              ▷ (£ 1 ={∅,E}=∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                Th.nodes (tp.length + efs.length) (fun j =>
                  ¬Cfg.Crashed (tp, σ₁) j ∧ Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j) ∗
                (Th.nodes (tp.length + efs.length) (fun j =>
                    Cfg.Crashed (tp, σ₁) j ∧ ¬Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂) j)
                  ={E}=∗ lWP e₂ @ s; i; E {{ Φ }} ∗
                    [∗list] j ↦ ef ∈ efs,
                      lWP ef @ s; (tp.length + j); ⊤
                        {{ lwp.liftTerm (tp.length + j) L.forkPost }})))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_si_late_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  iapply (alc_credits (Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro Hcred
  imod H $$ Hcred with ⟨Hs, Hout, Hin⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iframe Hs
  iapply mupd_intro
  iframe Hout
  iintro Hin'
  iapply mupd_fupd_left
  imod Hclose
  imod Hin $$ Hin' with H
  imodintro
  iapply mupd_intro $$ H

/-- `lwp_lift_step_gen_later` for a step that keeps the statuses: no node goes in or comes out,
and the thread pays its bill or, crashed, steps for free and gets its bill back empty.
The copy of Lantana's lemma of the same name without `_mupd`, whose callback has a base model
update at the step's position `n` in front of the step. -/
theorem lwp_lift_step_or_crashed_later_mupd (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
              ⌜GrantsOnly (fun f => (c f).isSome)
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))⌝ ∗
              Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.counts (fun f => (c f).map (· +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants)) -∗
              Fair.outcomes (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
                Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              ▷ (£ 1 ={∅,E}=∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                lWP e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP ef @ s; (tp.length + j); ⊤ {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_gen_later_mupd he
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, %R, %Rf, %c, %hc, HR, Hc, HRf, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iexists R, Rf, c
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hc
  iintro HG HW Hc HRf Hforks
  ispecialize H $$ HG HW Hc HRf Hforks
  inext
  iintro Hcred
  imod H $$ Hcred with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply Th.nodes_unchanged _ (hkeep K tp σ₁ es' e₂ σ₂ efs hK hi hstep)
  imodintro
  iexact H

end LiftMupd

section LiftMupdOwned

open Fairness.OwnedActions (owner action)

variable {Expr State Event Val Ectx : Type} {GF : BundledGFunctors}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [ModelGS Idx GF]
variable [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State]
  [L : LantanaGS Expr State Event Val GF] [TemporalInterp Expr State Event GF]

variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr} {Φ : Val → IProp GF}


omit [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State] in
open Classical in
/-- The counts of a part handed in to a step come back with the grants of the step added. -/
private theorem counts_map_grants_mupd (S : Idx → Prop) (c : Idx → Nat) (mv : Idx → CounterMove) :
    Fair.counts (fun f => (if S f then some (c f) else none).map (· + (mv f).grants))
      ⊢@{IProp GF} Fair.countsOn S (fun f => c f + (mv f).grants) := by
  unfold Fair.countsOn
  refine Fair.counts_congr fun f => ?_
  by_cases h : S f
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

omit L [TemporalInterp Expr State Event GF] in
/-- The counts of a part that contains every assumption thread `i` owns that is enabled at
`(tp, σ₁)`, handed in with the layers, the witnesses and the continuation to a step of `i` from
there, in the form of the general lifting lemmas. -/
private theorem hand_in_countsOn_mupd {tp : ThreadPool Expr} {σ₁ : State} {mv : Idx → CounterMove}
    (hmv : GrantsOnly (fun f => owner f = i ∧ (action f).enabled (tp, σ₁)) mv) (A Y X : IProp GF) :
    (∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
        ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
        Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
        (A -∗ Wit.creds R -∗ Fair.countsOn S (fun f => c f + (mv f).grants) -∗
          Fair.outcomes mv Rf -∗ Y -∗ X)) ⊢
      ∃ (R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat),
        ⌜GrantsOnly (fun f => (c f).isSome) mv⌝ ∗
        Wit.layers R ∗ Fair.counts c ∗ Fair.witnesses Rf ∗
        (A -∗ Wit.creds R -∗ Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗
          Fair.outcomes mv Rf -∗ Y -∗ X) := by
  iintro ⟨%R, %Rf, %S, %c, %hS, HR, Hc, HRf, H⟩
  iunfold Fair.countsOn at Hc
  iexists R, Rf, _
  iframe HR Hc HRf
  isplitr
  · ipureintro
    exact hmv.mono fun f hf => by
      rw [ite_eq_left (hS f hf.1 hf.2)]
      rfl
  iintro HA HW Hc HRf HY
  iapply H $$ HA HW [Hc] HRf HY
  iapply counts_map_grants_mupd $$ Hc

/-- `lwp_lift_step_gen_later_owned` for a step that keeps the statuses: no node goes in or comes
out, and the thread pays its bill or, crashed, steps for free and gets its bill back empty.
The copy of Lantana's lemma of the same name without `_mupd`, whose callback has a base model
update at the step's position `n` in front of the step. -/
theorem lwp_lift_step_or_crashed_later_owned_mupd (he : toVal e₁ = none)
    (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (n : Nat) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      stateInterp σ₁ es tp ={E,∅}=∗ |=[n]=>m (
        ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
        ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
          ⌜primStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
          ∃ G G', thCarriers i G ∗
            (Obl.fuels G 1 ∗ ⌜G' = G⌝ ∨ ⌜Cfg.Crashed (tp, σ₁) i ∧ G' = ∅⌝) ∗
            ∃ (R : OblIds) (Rf : FairWitIds) (S : Idx → Prop) (c : Idx → Nat),
              ⌜∀ f, owner f = i → (action f).enabled (tp, σ₁) → S f⌝ ∗
              Wit.layers R ∗ Fair.countsOn S c ∗ Fair.witnesses Rf ∗
            (thCarriers i G' -∗ Wit.creds R -∗
              Fair.countsOn S (fun f => c f +
                (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂) f).grants) -∗
              Fair.outcomes (Fairness.Assumptions.move (Idx := Idx) (tp, σ₁)
                (tp.set i (fill K e₂) ++ efs, σ₂)) Rf -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              ▷ (£ 1 ={∅,E}=∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                lWP e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP ef @ s; (tp.length + j); ⊤ {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_or_crashed_later_mupd he hkeep
  iintro %K %n %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ₁ %es %tp %hK %hi Hs with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%G, %G', HG, HF, H⟩
  imodintro
  iexists G, G'
  iframe HG HF
  iapply hand_in_countsOn_mupd (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ i (fill K e₂) efs) $$ H

end LiftMupdOwned

end Lantana
