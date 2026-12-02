/-
MachCSL: adequacy of the power thread, on Lantana's adequacy theorem.

Lantana's `lwp_adequacy_temporal_notStuck_si_late` applied to the one-thread pool `[Expr.power]`,
over the power thread's rule (`powerRule`, `MachCSL/Power.lean`).  The conclusion is about runs:
on every run that satisfies the bundle of hypotheses of MachCSL's liveness theorems
(`Fairness.Hyps`: a behaviour from the power thread alone, with the generation 0 and the power
off, fairly scheduled, every declared action strongly fair), the client's trace property holds
and no thread is ever stuck.

Three stages, as in the main tree.

1. `powerAdequacy`, at the statement `PowerAdequacy`: the part that is Lantana's own.  It is
   stated over any fixed record `F` and any group `Grp` of the client that the client builds
   over Lantana's model and temporal layer (`MachFixedGS.withLantana`), with what adequacy asks
   of it at the run's initial state (`powerAdeqBirth`): the power interpretation, the trace
   conjunct, the authority of the records of the bills, the whole power mirror, and, given the
   eras' always formula, a global formula that guarantees the trace specification and gives the
   power thread's weakest precondition.  The proof builds the initial ledger (`ledger_init`) and
   allocates the eras' always formula with the power off (`guar_erasContent`).
2. `bootFixedGS` and `riscvPowerAdequacy`: the record literal filled from `MachGpreS`, the fixed
   ghosts allocated at the initial machine, the client's slots and hooks, as in the main tree,
   with the client's group, the trace specification and the global formula in place of the main
   tree's final observation.  The boot hook is the one with the client's first promises
   (`BootHook`).  `riscvPowerAdequacy_noPromise` is the form for a client that makes no promise
   and claims nothing of its trace, with the main tree's boot premise; its conclusion is that no
   thread is ever stuck.
3. The trace hook's helpers of the main tree (`powerInterp_mmOk`, `obsPredAt`, `obsLedgerAt` and
   their lemmas, `backId`, `powerHook_emp` and their neighbours), with their statements.

THE OVERLAY'S COPY (lane `mach-toy`, task P1b).  The main tree's file applies Iris-Lean's
`wp_strong_adequacy_gen` over `wp_power`; its record has the run's whole trace (`obsTotal`) and
the invariant world as fields, and its conclusion is a final observation `phi` of the last state
of a finite run.  Here Lantana's events so far replace the whole trace, Lantana's model carries
the invariant world, and the conclusion is the core's.
-/
import MachCSL.Power
import MachCSL.Liveness.Hyps
import Lantana.Trace.Adequacy.Safety

noncomputable section

namespace MachCSL

open Iris Iris.BI Iris.ProofMode Iris.Std Std
open Lantana
open scoped Lantana.Measure Lantana.TrSpec Lantana.TrProp

variable {GF : BundledGFunctors.{0}}

/-! ## The start of a run -/

section start
variable [MachFixedGS GF]

/-- **The ledger of the initial pool** `[Expr.power]`, from the authority of the records of the
bills with no record, the power thread's empty bill and the counts of every declared assumption
at zero: the power thread's record is made and both its halves go to its entry; the counts of
the threads not yet forked stay; the power thread's own are dropped, as it owns no assumption.
It belongs beside `ledger_append` in `MachCSL/Ledger.lean`; it is here so that the change does
not rebuild every module above the ledger. -/
theorem ledger_init :
    billsAuth (GF := GF) ∅ ∗ thCarriers 0 ∅ ∗ Fair.counts (fun _ : Fairness.Idx => some 0)
      ⊢@{IProp GF} |==> ledger [Expr.power] := by
  iintro ⟨Ha, HB, Hc⟩
  imod billIs_alloc ∅ 0 ∅ (get?_empty 0) $$ Ha with ⟨Ha, Hb, Hb'⟩
  imodintro
  unfold ledger
  rw [List.length_singleton]
  icases (Fair.countsOn_true (GF := GF) (fun _ : Fairness.Idx => 0)).2 $$ Hc with Hc
  icases (Fair.countsOn_union (GF := GF) (S := fun _ => True)
    (S₁ := fun f : Fairness.Idx => f.owner = 0) (S₂ := fun f : Fairness.Idx => 1 ≤ f.owner)
    (fun _ => 0)
    (fun f => show True ↔ f.owner = 0 ∨ 1 ≤ f.owner from
      ⟨fun _ => Nat.eq_zero_or_pos _, fun _ => trivial⟩)
    (fun f (h₁ : f.owner = 0) (h₂ : 1 ≤ f.owner) => by
      rw [h₁] at h₂
      exact Nat.not_succ_le_zero 0 h₂)).1 $$ Hc with ⟨-, Hc⟩
  iframe Hc
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (show 0 ≠ j by omega), get?_empty]
  iapply BigSepL.bigSepL_singleton.mpr
  iexists ∅
  rw [ledgerEntry_power]
  iframe Hb HB Hb'

/-- No thread of the initial pool has a generation. -/
theorem PoolGens.init (g : GState) : PoolGens g [Expr.power] := by
  intro j e n hj hn
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    cases hn
  | succ j => simp at hj

end start

section group
variable [MachFixedGS GF] [MachGroupGS GF]

/-- **The guarantee of the eras' always formula**: its content guarantees its reading.  With the
power off, the power mirror's quarter pins the state's power bit; with it on at generation `n`,
the quarter pins the generation and the power bit, and the record of era `n`'s registry
guarantees, always, the reading of era `n`'s group. -/
theorem guar_erasContent :
    ⊢@{IProp GF} erasContent ⊨ₜ erasReading (MachGroupGS.readings (GF := GF)) := by
  have hpin : ∀ (n : Nat) (on : Bool) (σ : GState) (es : List Obs) (tp : ThreadPool Expr),
      Lantana.stateInterp σ es tp ∗ powerVar (GF := GF) (1 : Qp).half.half n on ⊢
        ⌜σ.gen = n ∧ σ.pow = on⌝ := by
    intro n on σ es tp
    rw [stateInterp_eq]
    iintro ⟨⟨-, -, -, Hgi⟩, Hpv⟩
    icases eraGroupInterp_pin $$ [Hpv Hgi] with ⟨%h, -, -⟩
    · iframe Hpv Hgi
    ipureintro
    exact h
  unfold erasContent erasReading
  iapply guar_exists_ghost
  iintro %n
  iapply guar_exists_ghost
  iintro %on
  cases on
  · have h1 : ⊢@{IProp GF} iprop(powerVar (1 : Qp).half.half n false ∗ erasCase n false) ⊨ₜ
        TrSpec.state (fun (σ : GState) _ => σ.pow = false) :=
      guar_state _ _ fun σ es tp => by
        iintro ⟨Hs, Hpv, -⟩
        ihave %h := hpin n false σ es tp $$ [Hs Hpv]
        · iframe Hs Hpv
        ipureintro
        exact h.2
    iapply guar_weaken (G := TrSpec.state (fun (σ : GState) _ => σ.pow = false))
      (fun _ => or_intro_l)
    iapply h1
  · have h1 : ⊢@{IProp GF} powerVar (1 : Qp).half.half n true ⊨ₜ
        TrSpec.state (fun (σ : GState) _ => σ.gen = n ∧ σ.pow = true) :=
      guar_state _ _ fun σ es tp => hpin n true σ es tp
    have h2 : ⊢@{IProp GF} erasCase n true ⊨ₜ □ₛ ((MachGroupGS.readings (GF := GF)).era n).spec := by
      unfold erasCase
      iapply guar_exists_ghost
      iintro %E
      iapply guar_mono (P := CrashRegistry.registry (eraSpec (GF := GF) n) E.regNames)
      · imodintro
        iintro ⟨-, H⟩
        iexact H
      exact guar_alwaysIGuar
    iapply guar_weaken (G := TrSpec.state (fun (σ : GState) _ => σ.gen = n ∧ σ.pow = true) ∧ₛ
        □ₛ ((MachGroupGS.readings (GF := GF)).era n).spec)
      (fun τ => (exists_intro (Ψ := fun g' => (TrSpec.state (Expr := Expr) (GF := GF)
          (fun (σ : GState) _ => σ.gen = g' ∧ σ.pow = true) ∧ₛ
          □ₛ ((MachGroupGS.readings (GF := GF)).era g').spec).internal τ) n).trans or_intro_r)
    iapply guar_sep $$ [] []
    · iapply h1
    · iapply h2

end group

/-! ## Stage 1: the core -/

/-- The fixed record `F` with Lantana's model and temporal layer replaced by `M` and `T`.  The
core quantifies over the record existentially, so it forces the record to be built over the
allocation's instances, as the main tree's `MachFixedGS.withInv` does.  A record built as a
literal over `M` and `T` is convertible with this. -/
@[reducible] def MachFixedGS.withLantana (F : MachFixedGS GF) (M : ModelGS Fairness.Idx GF)
    (T : TemporalGS Expr GState Obs GF) : MachFixedGS GF :=
  { F with modelGS := M, temporalGS := T }

section group
variable [MachFixedGS GF] [MachGroupGS GF]

/-- What the core asks of the client at its records, from the initial state `g` (generation 0,
power off) and for the trace specification `G`: the power interpretation at `g`, the trace
conjunct at no events, the authority of the records of the bills with no record, and the whole
power mirror at `(0, off)`; and, given the eras' always formula and the power thread's quarter of
the mirror, a model update to a global formula `P` that guarantees `G` and gives the power
thread's weakest precondition. -/
def powerAdeqBirth (g : GState) (G : TrSpec Expr GState Obs GF) : IProp GF :=
  iprop(powerInterp g ∗ obsInterp g [] ∗ billsAuth ∅ ∗ powerVar 1 0 false ∗
    (erasAlways -∗ powerVar (1 : Qp).half.half 0 false -∗
      |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗ (P -∗ |={⊤}=>m wpPower 0)))

end group

/-- **Adequacy**, the statement.  Let `G` be a trace specification whose external reading implies
the trace property `R`, and `τ` a run that satisfies the bundle of hypotheses of MachCSL's
liveness theorems (`Fairness.Hyps`).  Suppose that, for every allocation of Lantana's model and
temporal layer, the client builds its records and `powerAdeqBirth` at the run's initial state.
Then `τ` satisfies `R` and no thread is ever stuck on it. -/
def PowerAdequacy [MachGpreS GF] : Prop :=
  ∀ (G : TrSpec Expr GState Obs GF) (R : TrProp (EventCfg Expr GState Obs)), G.external ⊆ R →
  ∀ τ : Trace (EventCfg Expr GState Obs), Fairness.Hyps τ →
    (∀ [M : ModelGS Fairness.Idx GF] [T : TemporalGS Expr GState Obs GF],
      ⊢@{IProp GF} |={⊤}=> ∃ (F : MachFixedGS GF) (Grp : @MachGroupGS GF (F.withLantana M T)),
        @powerAdeqBirth GF (F.withLantana M T) Grp (τ.seq 0).cfg.2 G) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr GState Obs => c.cfg.NotStuck) τ

/-- **Adequacy**, one theorem from Lantana's `lwp_adequacy_temporal_notStuck_si_late`.  Lantana's
adequacy hands the power thread's empty bill and the counts of every declared assumption at
zero.  The initial state interpretation is the client's power interpretation and trace conjunct,
the ledger of the pool `[Expr.power]` (`ledger_init`), and the part for the eras' groups (the
pool has no thread of any generation; half of the power mirror).  Then, in the model update, the
eras' always formula is allocated with the power off and a quarter of the mirror, and the
client's update gives the global formula and the power thread's weakest precondition.  It
replaces `powerAdequacyCore`. -/
theorem powerAdequacy [MachGpreS GF] : PowerAdequacy (GF := GF) := by
  intro G R hGR τ hh Hb
  obtain ⟨hpos, -, hgen0, hpow0⟩ := hh.init
  obtain ⟨hsched, hhold⟩ := hh.adequacy
  refine lwp_adequacy_temporal_notStuck_si_late (Ectx := Unit) (GF := GF) (Idx := Fairness.Idx)
    (τ.seq 0).cfg.2 [Expr.power] G R hGR τ hh.run hsched hhold hpos hh.init_cfg
    (List.cons_ne_nil _ _) fun {M T} => ⟨Ordinals.Ordinal.ofNat 0, ?_⟩
  iintro - HT Hcnt
  imod (Hb (M := M) (T := T)) with ⟨%F, %Grp, Hbirth⟩
  letI : MachFixedGS GF := F.withLantana M T
  letI : MachGroupGS GF := Grp
  iunfold powerAdeqBirth at Hbirth
  icases Hbirth with ⟨Hpi, Hoi, Hba, Hpv, Hk⟩
  rw [show List.range [Expr.power].length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
  imod ledger_init $$ [Hba HB Hcnt] with Hl
  · iframe Hba HB Hcnt
  icases powerVar_split 0 false $$ Hpv with ⟨Hpv2, Hpvt, Hpve⟩
  ihave Hs : Lantana.stateInterp (GF := GF) (τ.seq 0).cfg.2 [] [Expr.power] $$ [Hpi Hoi Hl Hpv2]
  · rw [stateInterp_eq]
    iframe Hpi Hoi Hl
    rw [eraGroupInterp_false hpow0, hgen0]
    iframe Hpv2
    ipureintro
    exact PoolGens.init _
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplitl [Hs]
  · iexact Hs
  -- the eras' always formula, with the power off
  imod (alwaysIGuar_alloc (N := erasN) (P := erasContent (GF := GF))
      (G := erasReading (MachGroupGS.readings (GF := GF))) (E := ⊤)) $$ [] [Hpve] with #Hea
  · inext
    iapply guar_erasContent
  · inext
    iunfold erasContent
    iexists 0, false
    iframe Hpve
    iunfold erasCase
    itrivial
  ihave #Hea' : erasAlways (GF := GF) $$ [Hea]
  · iunfold erasAlways
    iexact Hea
  imod Hk $$ Hea' Hpvt with ⟨%P, #HGP, HP, Hwp⟩
  imodintro
  iexists P
  iframe HGP HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iunfold wpPower at Hwp
  iapply lwp_mono (fun v => nomatch v) $$ Hwp

end MachCSL
