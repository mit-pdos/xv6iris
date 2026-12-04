/-
Weak/Prom: **S-2, THE ONE BASE LOGIC over machine v2 + Sail** (plan `~/dev/weak-orch/promising/S2_plan.md` rev 3, P3;
owner rulings [OWN.P26] "ONE base logic = Mini's minimal A0-shaped logic, retargeted to machine v2 + Emit", [OWN.P21],
[OWN.P24] "minimize and simplify the promising machine (machine v2) … needs to be built on sail").

Mini's logic (its `Logic.lean`, on the jj bookmark `weak-archive`) COPIED over the real program half `pstepV2` (Emit.lean) and the memory half
`memStep` (Machine.lean); no existing file is edited (plan §5 Q1).  The differences from Mini, all simplifications:
* the hart's world is `HW := {img, M, h}` (image, final log = the prophecy, hart index) and its expression is
  `HE.run w s` with `s : HState` the hart's Sail state (Emit.lean:279);
* NO value / postcondition / `mDone` (plan [R2]: Sail harts never finish; `V := Empty`, `toVal` always `none`);
* `hstep.lab` takes the fabric values `d d'` and the promise sets `pr pr'` as CONSTRUCTOR ARGUMENTS
  (plan [R2], as U-base's deleted CoreWp.lean:70–74), so a solo run over `anyFab pstepV2` (Run.lean) is a thread run;
* the language state is `HSt := PState × Trace`: the hart's memory state and trace (promises untracked: the
  partition is a machine fact, Run.lean `validRun_partition`).
`wpH_lift` is the ONE lifting lemma; `wp_doom` (plan P3, Löb) is the rule for a doomed trace.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Solo
import Iris.ProgramLogic.Lifting
import Iris.Instances.Lib.GhostVar

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The hart language -/

/-- THE HART'S WORLD: the image, the final log (the prophecy `M`), the hart index. -/
structure HW where
  img : Image
  M : List PMsg
  h : Nat

/-- The thread expression: a running hart (Sail harts never finish). -/
inductive HE where
  | run (w : HW) (s : HState)

/-- The language state: the hart's exact memory state and its trace. -/
abbrev HSt : Type := PState × Trace

/-- ONE HART STEP: one `pstepV2` step (any fabric values `d d'`) with the memory half against the final log (any
promise sets `pr pr'`), appending the trace entry. -/
inductive hstep : HE × HSt → List Unit → HE × HSt × List HE → Prop
  | lab (w : HW) (s : HState) (ws : PState) (τ : Trace) (l : PLabel) (ots : Option Nat) (s' : HState) (ws' : PState)
      (pr pr' : GSet Nat) (d d' : DevStates) :
      pstepV2 s d l s' d' → memStep w.img w.M w.h pr ws l ots ws' pr' →
      hstep (.run w s, (ws, τ)) [] (.run w s', (ws', τ ++ [(l, ots)]), [])

instance : PrimStep HE HSt (List Unit) := ⟨hstep⟩

instance : ToVal HE Empty where
  toVal _ := none
  ofVal v := v.elim
  coe_of_toVal_eq_some h := by cases h
  toVal_coe v := v.elim

instance : Language HE HSt Unit Empty where
  val_stuck _ := rfl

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

/-- **`wpH γ w Ψ s`**: the hart wp at Sail state `s` (iris-lean's `WP` of the thread; no postcondition). -/
def wpH [InvGS_gen hlc GF] (γ : GName) (w : HW) (Ψ : Trace → Prop) (s : HState) : IProp GF :=
  letI : IrisGS_gen hlc HE GF := hartGS γ Ψ
  WP (HE.run w s) @ Stuckness.MaybeStuck; ⊤ {{ fun _ => iprop(True) }}

/-- **`wp img M h Ψ s`**: hart `h`, run against the final log `M` over the image `img` from Sail state `s`, the
initial memory state `psInit` and the empty trace, keeps `Ψ` of its trace at every step. -/
def wp [InvGS_gen hlc GF] (img : Image) (M : List PMsg) (h : Nat) (Ψ : Trace → Prop) (s : HState) : IProp GF :=
  iprop(∀ (γ : GName), hartSt γ psInit [] -∗ wpH γ ⟨img, M, h⟩ Ψ s)

/-! ## 3. The lifting lemma -/

section lift

variable [InvGS_gen hlc GF]

/-- **THE LIFTING LEMMA**: from `hartSt`, the hart may take any step `pstepV2` and the memory half allow (one `▷`);
the client is handed the trace invariant of the current trace, proves it of the new trace and continues from the
new `hartSt`. -/
theorem wpH_lift {γ : GName} {w : HW} {Ψ : Trace → Prop} {s : HState} {ws : PState} {τ : Trace} :
    hartSt γ ws τ ∗
    ▷ (∀ l ots s' ws' pr pr' d d', ⌜pstepV2 s d l s' d'⌝ -∗ ⌜memStep w.img w.M w.h pr ws l ots ws' pr'⌝ -∗
          ⌜Ψ τ⌝ -∗ |={⊤}=> ⌜Ψ (τ ++ [(l, ots)])⌝ ∗ (hartSt γ ws' (τ ++ [(l, ots)]) -∗ wpH γ w Ψ s'))
    ⊢ wpH (GF := GF) γ w Ψ s := by
  letI : IrisGS_gen hlc HE GF := hartGS γ Ψ
  show _ ⊢ WP (HE.run w s) @ Stuckness.MaybeStuck; ⊤ {{ _ }}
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

/-- **DOOM** (plan P3 `wp_doom`): a trace property `D` that every extension keeps and that implies `Ψ` makes `wpH`
hold of ANY state (Löb).  Used with `D := ¬ fetchesOk F` (an unfaithful fetch makes the guarded `Ψ` vacuous). -/
theorem wp_doom {γ : GName} {w : HW} {Ψ D : Trace → Prop} (hD : ∀ τ e, D τ → D (τ ++ [e])) (hΨ : ∀ τ, D τ → Ψ τ) :
    ⊢@{IProp GF} ∀ (s : HState) (ws : PState) (τ : Trace), ⌜D τ⌝ -∗ hartSt γ ws τ -∗ wpH γ w Ψ s := by
  iloeb as IH
  iintro %s %ws %τ %hd Hst
  iapply wpH_lift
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
