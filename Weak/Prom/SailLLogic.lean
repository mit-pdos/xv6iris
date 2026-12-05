/-
Weak/Prom: **S-2, THE ONE BASE LOGIC over machine v2 + Sail** (plan `~/dev/weak-orch/promising/S2_plan.md` rev 3, P3;
owner rulings [OWN.P26] "ONE base logic = Mini's minimal A0-shaped logic, retargeted to machine v2 + Emit", [OWN.P21],
[OWN.P24] "minimize and simplify the promising machine (machine v2) … needs to be built on sail").

Mini's logic (its `Logic.lean`, on the jj bookmark `weak-archive`) COPIED over the real program half `pstepV2P Pr`
(Emit.lean) at the world's reservation policy `Pr` and the memory half `memStep` (Machine.lean); no existing file is
edited (plan §5 Q1).  The differences from Mini, all simplifications:
* the hart's world is `HW := {Pr, img, M, h}` (the reservation policy, the SC's platform hook, item 2; image, final
  log = the prophecy, hart index) and its expression is `HE.run w s` with `s : HState` the hart's Sail state
  (Emit.lean:279); every rule stated over `{w : HW}` holds at every policy;
* THE STOP (item 1): no `mDone` (plan [R2]: Sail harts never finish), but the logic may STOP a running hart wherever
  it is (`hstep.stop`, a logic-only step to the value `HE.stop s τ`; no machine event corresponds to it).  The value
  is the Sail state and the trace, `Val := HState × Trace`, and the wp's postcondition is THE STOP CONDITION
  `notErr Ψ τ s` (`stopPost`): the hart is at no Sail error node unless its invariant is already vacuous there
  (`doomed`).  The stop is possible at EVERY state, so the wp at an error node is false unless doomed; no step leaves
  an error node (the node dispatch has none, Emit.lean `hnodeStepP`, and a parked FENCE.TSO half's step keeps the
  node, Emit.lean `hstepP`'s parked arm: `HL.sailErr_stable`).  Adequacy appends the stop once, after a hart's whole
  solo run (SailLAdeq.lean `hart_stop`);
* `hstep.lab` takes the fabric values `d d'` and the promise sets `pr pr'` as CONSTRUCTOR ARGUMENTS
  (plan [R2], as U-base's deleted CoreWp.lean:70–74), so a solo run over `anyFab (pstepV2P Pr)` (Run.lean) is a
  thread run;
* the language state is `HSt := PState × Trace`: the hart's memory state and trace (promises untracked: the
  partition is a machine fact, Run.lean `validRun_partition`).
`wpH_liftN` is the ONE lifting lemma (the client proves the stop condition of the current state, then handles every
step); `wpH_lift` is its instance at a state that is no Sail error node; `wp_doom` (plan P3, Löb) is the rule for a
doomed trace.  The error-node facts (`HL.sailErr_pure`, `HL.sailErr_stable`: error nodes are absorbing,
`HL.sailErr_soloSteps`) live here, not in PInv.lean, so the class lemmas below PInv are not rebuilt.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Solo
import Iris.ProgramLogic.Lifting
import Iris.Instances.Lib.GhostVar

/-! ## 0. Sail error nodes (item 1; namespace `HL`, beside PInv.lean's `sailErr`) -/

namespace Weak.Prom.HL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image)
open Weak.Prom
open PLabel
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D

/-- A node at a value is no error node. -/
theorem sailErr_pure {cpu : CPU} {u : Unit} {rs : RegFile} {fn : Option (Bool × Bool × Bool × Bool)} {ix : Ix} :
    ¬ sailErr ⟨cpu, .pure u, rs, fn, ix⟩ := by
  rintro ⟨_, _, h⟩; cases h

/-- Error nodes are ABSORBING at every platform: the node dispatch has no `.error` arm (Emit.lean `hnodeStepP`) and
the parked half keeps `m`. -/
theorem sailErr_stable {P : BitVec 64 → Bool} {s s' : HState} {d d' : DevStates} {l : PLabel} (he : sailErr s)
    (hp : pstepV2P P s d l s' d') : sailErr s' := by
  obtain ⟨cpu, m, rs, fn, ix⟩ := s
  obtain ⟨e, k, hm⟩ := he
  simp only at hm; subst hm
  obtain ⟨-, hp⟩ := hp
  cases fn with
  | some f =>
    obtain ⟨p1, p2, p3, p4⟩ := f
    simp only [hstepP] at hp
    obtain ⟨-, -, rfl⟩ := hp
    exact ⟨e, k, rfl⟩
  | none =>
    simp only [hstepP] at hp
    obtain ⟨h, -⟩ := hp
    simp only [hnodeStepP] at h

/-- …and absorbing along a solo run. -/
theorem sailErr_soloSteps {P : BitVec 64 → Bool} {img : Image} {M : List PMsg} {i : Nat} :
    ∀ {x y : HState × PState × GSet Nat} {tr : PF.Trace},
      soloSteps (PF.anyFab (pstepV2P P)) img M i x tr y → sailErr x.1 → sailErr y.1 := by
  intro x y tr hs
  induction hs with
  | refl x => exact id
  | step x l ots p' ws' prom' tr y hp _ _ ih =>
    intro he; obtain ⟨d, d', hp⟩ := hp; exact ih (sailErr_stable he hp)

end Weak.Prom.HL

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The hart language -/

/-- THE HART'S WORLD: the reservation policy (the SC's platform hook, Emit `pstepV2P`), the image, the final log
(the prophecy `M`), the hart index. -/
structure HW where
  Pr : BitVec 64 → Bool
  img : Image
  M : List PMsg
  h : Nat

/-- The thread expression: a running hart, or a hart the logic STOPPED at Sail state `s` after trace `τ` (a value,
reached only by the logic's cut `hstep.stop`; no machine event corresponds to it). -/
inductive HE where
  | run (w : HW) (s : HState)
  | stop (s : HState) (τ : Trace)

/-- The language state: the hart's exact memory state and its trace. -/
abbrev HSt : Type := PState × Trace

/-- ONE HART STEP: one `pstepV2P w.Pr` step (at the world's reservation policy; any fabric values `d d'`) with the
memory half against the final log (any promise sets `pr pr'`), appending the trace entry; or THE STOP. -/
inductive hstep : HE × HSt → List Unit → HE × HSt × List HE → Prop
  | lab (w : HW) (s : HState) (ws : PState) (τ : Trace) (l : PLabel) (ots : Option Nat) (s' : HState) (ws' : PState)
      (pr pr' : GSet Nat) (d d' : DevStates) :
      pstepV2P w.Pr s d l s' d' → memStep w.img w.M w.h pr ws l ots ws' pr' →
      hstep (.run w s, (ws, τ)) [] (.run w s', (ws', τ ++ [(l, ots)]), [])
  /-- THE STOP (logic only): a running hart may stop wherever it is.  `solo_nsteps` never builds it; adequacy appends
  it once, at a hart's final state (`hart_stop`). -/
  | stop (w : HW) (s : HState) (ws : PState) (τ : Trace) :
      hstep (.run w s, (ws, τ)) [] (.stop s τ, (ws, τ), [])

instance : PrimStep HE HSt (List Unit) := ⟨hstep⟩

instance : ToVal HE (HState × Trace) where
  toVal
    | .run _ _ => none
    | .stop s τ => some (s, τ)
  ofVal v := .stop v.1 v.2
  coe_of_toVal_eq_some {e v} h := by cases e <;> cases h <;> rfl
  toVal_coe _ := rfl

instance : Language HE HSt Unit (HState × Trace) where
  val_stuck h := by change hstep _ _ _ at h; cases h <;> rfl

/-- `Ψ` is VACUOUS after `τ`: every extension satisfies it (a DOOMED trace, `wp_doom`). -/
def doomed (Ψ : Trace → Prop) (τ : Trace) : Prop := ∀ τ' : Trace, Ψ (τ ++ τ')

/-- THE STOP CONDITION: the hart is at no Sail error node, unless its invariant is already vacuous. -/
def notErr (Ψ : Trace → Prop) (τ : Trace) (s : HState) : Prop := ¬ HL.sailErr s ∨ doomed Ψ τ

/-- The hart wp's postcondition (one named function, so `hart_adequate`'s `Φs` match `wpH` syntactically). -/
def stopPost {GF : BundledGFunctors} (Ψ : Trace → Prop) (v : HState × Trace) : IProp GF :=
  iprop(⌜notErr Ψ v.2 v.1⌝)

/-- Persistence under one entry gives persistence under any extension. -/
theorem escape_append {E : Trace → Prop} (hEp : ∀ τ e, E τ → E (τ ++ [e])) : ∀ (τ' τ : Trace), E τ → E (τ ++ τ')
  | [], τ, h => by simpa using h
  | e :: τ', τ, h => by simpa using escape_append hEp τ' (τ ++ [e]) (hEp τ e h)

/-! ## 2. Resources, state interpretation, wp -/

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt]

/-- `hartSt γ ws τ`: the hart's exact memory state and trace (one half). -/
def hartSt (γ : GName) (ws : PState) (τ : Trace) : IProp GF := ghost_var γ (.own (1 : Qp).half) ((ws, τ) : HSt)

/-- The state interpretation of hart `γ`'s thread: the other half and the trace invariant. -/
def hartInterp (γ : GName) (Ψ : Trace → Prop) (σ : HSt) : IProp GF :=
  iprop(ghost_var γ (.own (1 : Qp).half) σ ∗ ⌜Ψ σ.2⌝)

/-- The iris-lean `IrisGS` of one hart's thread: one `▷` and `£ 1` per step. -/
@[reducible] def hartGS [InvGS_gen hlc GF] (γ : GName) (Ψ : Trace → Prop) : IrisGS_gen hlc HE GF where
  toStateInterp := ⟨fun σ _ _ _ => hartInterp γ Ψ σ⟩
  invGS := inferInstance
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := by iintro $

theorem stateI_eq [InvGS_gen hlc GF] (γ : GName) (Ψ : Trace → Prop) (σ : HSt) (ns : Nat) (obs : List Unit)
    (nt : Nat) : @stateInterp HSt Unit GF (hartGS (hlc := hlc) γ Ψ).toStateInterp σ ns obs nt = hartInterp γ Ψ σ :=
  rfl

/-- **`wpH γ w Ψ s`**: the hart wp at Sail state `s`.  Wherever the hart stops it is at no Sail error node unless `Ψ`
is vacuous there (`doomed`).  The stop is possible at every state, so the wp at an error node is FALSE unless doomed
(and no step leaves an error node: `HL.sailErr_stable`). -/
def wpH [InvGS_gen hlc GF] (γ : GName) (w : HW) (Ψ : Trace → Prop) (s : HState) : IProp GF :=
  letI : IrisGS_gen hlc HE GF := hartGS γ Ψ
  WP (HE.run w s) @ Stuckness.MaybeStuck; ⊤ {{ stopPost Ψ }}

/-- **`wp Pr img M h Ψ s`**: hart `h`, run at the reservation policy `Pr` against the final log `M` over the image
`img` from Sail state `s`, the initial memory state `psInit` and the empty trace, keeps `Ψ` of its trace at every
step. -/
def wp [InvGS_gen hlc GF] (Pr : BitVec 64 → Bool) (img : Image) (M : List PMsg) (h : Nat) (Ψ : Trace → Prop)
    (s : HState) : IProp GF :=
  iprop(∀ (γ : GName), hartSt γ psInit [] -∗ wpH γ ⟨Pr, img, M, h⟩ Ψ s)

/-! ## 3. The lifting lemma -/

section lift

variable [InvGS_gen hlc GF]

/-- **THE LIFTING LEMMA, general form** (item 1): the client proves the stop condition of the CURRENT state, then,
from `hartSt`, the hart may take any step `pstepV2P w.Pr` and the memory half allow (one `▷`); the client is handed the
trace invariant of the current trace, proves it of the new trace and continues from the new `hartSt`. -/
theorem wpH_liftN {γ : GName} {w : HW} {Ψ : Trace → Prop} {s : HState} {ws : PState} {τ : Trace}
    (hne : notErr Ψ τ s) :
    hartSt γ ws τ ∗
    ▷ (∀ l ots s' ws' pr pr' d d', ⌜pstepV2P w.Pr s d l s' d'⌝ -∗ ⌜memStep w.img w.M w.h pr ws l ots ws' pr'⌝ -∗
          ⌜Ψ τ⌝ -∗ |={⊤}=> ⌜Ψ (τ ++ [(l, ots)])⌝ ∗ (hartSt γ ws' (τ ++ [(l, ots)]) -∗ wpH γ w Ψ s'))
    ⊢ wpH (GF := GF) γ w Ψ s := by
  letI : IrisGS_gen hlc HE GF := hartGS γ Ψ
  show _ ⊢ WP (HE.run w s) @ Stuckness.MaybeStuck; ⊤ {{ stopPost Ψ }}
  iintro ⟨Hst, Hk⟩
  iapply wp_lift_step (rfl : toVal (HE.run w s : HE) = none)
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  rw [stateI_eq]
  unfold hartInterp
  icases Hσ with ⟨Hγ, %Hf⟩
  unfold hartSt
  ihave %Heq := ghost_var_agree γ _ _ _ _ $$ Hγ Hst
  subst Heq
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro; trivial
  inext
  iintro %e₂ %σ₂ %eₜ %Hstep _
  change hstep _ _ _ at Hstep
  cases Hstep with
  | lab _ _ _ _ l ots s' ws' pr pr' d d' hn hm =>
    imod Hclose
    imod Hk $$ %l %ots %s' %ws' %pr %pr' %d %d' %hn %hm %Hf with ⟨%Hok, Hk⟩
    imod ghost_var_update_halves ((ws', τ ++ [(l, ots)]) : HSt) γ _ _ $$ Hγ Hst with ⟨Hγ, Hst⟩
    imodintro
    rw [stateI_eq]
    unfold hartInterp
    isplitl [Hγ]
    · iframe Hγ
      ipureintro
      exact Hok
    isplitl [Hk Hst]
    · dsimp only [wpH]
      iapply Hk
      iexact Hst
    · exact BigSepL.bigSepL_nil_intro
  | stop _ _ _ _ =>
    imod Hclose
    imodintro
    rw [stateI_eq]
    unfold hartInterp
    isplitl [Hγ]
    · iframe Hγ
      ipureintro
      exact Hf
    isplitl []
    · iapply (wp_value' (v := ((s, τ) : HState × Trace)))
      dsimp only [stopPost]
      ipureintro
      exact hne
    · iclear Hst Hk
      exact BigSepL.bigSepL_nil_intro

/-- **THE LIFTING LEMMA**: at a state that is no Sail error node, from `hartSt`, the hart may take any step
`pstepV2P w.Pr` and the memory half allow (one `▷`); the client is handed the trace invariant of the current trace,
proves it of the new trace and continues from the new `hartSt` (`wpH_liftN` at `Or.inl`). -/
theorem wpH_lift {γ : GName} {w : HW} {Ψ : Trace → Prop} {s : HState} {ws : PState} {τ : Trace}
    (hne : ¬ HL.sailErr s) :
    hartSt γ ws τ ∗
    ▷ (∀ l ots s' ws' pr pr' d d', ⌜pstepV2P w.Pr s d l s' d'⌝ -∗ ⌜memStep w.img w.M w.h pr ws l ots ws' pr'⌝ -∗
          ⌜Ψ τ⌝ -∗ |={⊤}=> ⌜Ψ (τ ++ [(l, ots)])⌝ ∗ (hartSt γ ws' (τ ++ [(l, ots)]) -∗ wpH γ w Ψ s'))
    ⊢ wpH (GF := GF) γ w Ψ s :=
  wpH_liftN (Or.inl hne)

/-- **DOOM** (plan P3 `wp_doom`): a trace property `D` that every extension keeps and that implies `Ψ` makes `wpH`
hold of ANY state (Löb; at every state `Ψ` is vacuous, `doomed`, so the stop condition holds).  Used with
`D := ¬ fetchesOk F` (an unfaithful fetch makes the guarded `Ψ` vacuous). -/
theorem wp_doom {γ : GName} {w : HW} {Ψ D : Trace → Prop} (hD : ∀ τ e, D τ → D (τ ++ [e])) (hΨ : ∀ τ, D τ → Ψ τ) :
    ⊢@{IProp GF} ∀ (s : HState) (ws : PState) (τ : Trace), ⌜D τ⌝ -∗ hartSt γ ws τ -∗ wpH γ w Ψ s := by
  iloeb as IH
  iintro %s %ws %τ %hd Hst
  iapply (wpH_liftN (Ψ := Ψ) (s := s) (τ := τ) (Or.inr fun τ' => hΨ _ (escape_append hD τ' τ hd)))
  iframe Hst
  inext
  iintro %l %ots %s' %ws' %pr %pr' %d %d' %_ %_ %_
  imodintro
  isplitr
  · ipureintro; exact hΨ _ (hD τ (l, ots) hd)
  iintro Hst
  iapply IH
  · ipureintro; exact hD τ (l, ots) hd
  · iexact Hst

end lift

end Weak.Prom.SailL
