/-
MachCSL: the steps of a hart that attempt a declared assumption, at exact counts, with a
fairness witness (lane `mach-toy`, task D2, questions Q3 and Q6; task M2b).

`swp` and every rule stated with it are uniform in the counts (`MachCSL.Wp`).  A wait on a
fairness witness cannot be: a refused attempt gives the witness a credit only where the proof
holds the attempted assumption's exact count (`Fair.countsOn_outcome_drop`).  This rule is the
step of a hart at exact counts `c`, proved from the base lemma, as ToyMach's
`wpHartAt_load_wit_acc` is (`Lantana/ToyMach/RulesAt.lean`).

* `wpHartAt_load_wit`: a plain RAM load, with a witness of `fresh i t a` for a byte `a` of the
  footprint and a store `t` that exists.  The step lands below, so the ledger pays it at any
  bill.  The continuation gets the view `tv` the load read at, the machine after the load,
  whose floors of the footprint are `tv`, and the counts after the step.  The load grants the
  assumption when `t ≤ tv`; otherwise it is refused, the witness gets a credit, and the count
  of `fresh i t a` is unchanged.  This is what question Q6 asks of the load: the grant is
  stated over the step, by the view read at.

Task D2 had a second rule, `wpHartAt_store_wit`, a RAM store with a witness of `hart i` and a
large unit of each obligation as the payment of a blocked retry.  Since task M2b the ledger pays
every blocked retry from its own witness of `hart i` (`MachCSL.wpHartAt_lift_gen`), whose count
the ledger holds (`thOwns`), so the rule is gone: a store is an `swp` rule at every bill.

It is not an `swp` rule.  Under a cycle, a step at exact counts needs the counts exact from
the cycle boundary to the step, and the rules between them are uniform: that is the gap the
design note (`claude-notes/projects/liveness/mach-toy/briefs/D2-design.md`) describes.
-/
import MachCSL.Wp

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- A memory read of a plain access kind is never blocked. -/
theorem not_blockedStep_plain {cpu : CPU} {req : MemRequest} (hp : akPlain req.accessKind = true)
    {σ σ' : MState} : ¬ blockedStep cpu (.memRead req) σ σ' := by
  intro hb
  have hx : akExcl req.accessKind = true := hb.1
  have hp' : akIfetch req.accessKind = false ∧ akExcl req.accessKind = false := by
    simpa [akPlain] using hp
  rw [hp'.2] at hx
  exact absurd hx (by decide)

/-- **A plain RAM load with a wait**, at exact counts `c` and any bill `B`, with a fairness
witness of `fresh i t a` allocated at its count `e`.  The caller shows, at the machine it is
handed, that store `t` exists and that the load can be answered.  For the view `tv` the load
reads at, the continuation gets the answer `v`, the machine after the load, `£ 1`, and the
outcome: `t ≤ tv`, the load is granted; or `tv < t`, it is refused, the count of
`fresh i t a` after the step is still `e`, and the witness has a credit.  It owes the hart's
weakest precondition at the counts after the step. -/
theorem wpHartAt_load_wit (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (req : MemRequest) (k : InstructionEffect.ret (.memRead req) → SailM Unit)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {t : Nat} {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j)
    {e : Nat} {kw : FairWitId} (he : c (.fresh i t a) = e) :
    Fair.wit kw (.fresh i t a) e ⊢@{IProp GF}
      (∀ σ, machInterp σ ={⊤,∅}=∗
        ⌜t ≤ σ.top ∧ ∃ v σ', evStep cpu (.memRead req) σ v σ'⌝ ∗
        ▷ ∀ (v : InstructionEffect.ret (.memRead req)) (tv : Nat) (c' : Fairness.Idx → Nat),
          ⌜evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv) ∧ tv ≤ σ.top⌝ -∗
          £ 1 -∗ (⌜t ≤ tv⌝ ∨ ⌜tv < t ∧ c' (.fresh i t a) = e⌝ ∗ Fair.cred kw 1) ={∅,⊤}=∗
            machInterp (σ.afterLoad cpu req.pa req.size tv) ∗ wpHartAt i c' B cpu (k v)) -∗
      wpHartAt i c B cpu (.impure (.inl (.ok (.memRead req))) k) := by
  iintro #Hw H
  iapply wpHartAt_lift_gen
  iintro %tp %g %h %hi %⟨_, hl⟩ #- ⟨Hσ, Ha⟩
  imod H $$ %g.m Hσ with ⟨%⟨htop, v₀, σ₀, hev₀⟩, H⟩
  imodintro
  iright
  isplitr
  · ipureintro
    exact ⟨k v₀, σ₀, Or.inl ⟨v₀, rfl, hev₀⟩⟩
  iintro %m' %σ' %hs
  have hps := primStep_hart_live hl hs
  obtain ⟨tv, htv, hσ', hmoves⟩ := Fairness.loadMoves_move hi hl hp hr hps
  rw [List.append_nil] at hmoves
  change σ' = g.m.afterLoad cpu req.pa req.size tv at hσ'
  subst hσ'
  have hs' := hs
  unfold hartStep at hs'
  rcases hs' with ⟨v, rfl, hev⟩ | ⟨hb, -⟩
  case inr => exact absurd hb (not_blockedStep_plain hp)
  imodintro
  isplitr
  · ileft
    ipureintro
    exact nofun
  iexists ∅, {kw}
  isplitr
  · ipureintro
    exact fun h => absurd h (SailBelow.ne (SailBelow.event _ k v))
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  rw [← hmv] at hmoves
  have e0 : hartObsM cpu (.impure (.inl (.ok (.memRead req))) k) g.m = [] := rfl
  rw [e0, List.append_nil]
  by_cases htt : t ≤ tv
  · inext
    iintro Hcr
    imod H $$ %v %tv %(fun f => c f + (mv f).grants) %⟨hev, htv⟩ Hcr [] with ⟨Hσ', Hwp⟩
    · ileft
      ipureintro
      exact htt
    imodintro
    iframe Hσ' Ha Hc Hwp
  · have hlt : tv < t := Nat.lt_of_not_le htt
    have hdrop : mv (.fresh i t a) = .drop := hmoves.fresh_eq_drop t a ha htop hlt
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.fresh i t a) e
    rw [hdrop] at hO
    ihave HO := hO $$ Hw HO
    have hce : (fun f => c f + (mv f).grants) (Fairness.Idx.fresh i t a) = e := by
      show c (.fresh i t a) + (mv (.fresh i t a)).grants = e
      rw [hdrop]
      exact he
    icases Fair.countsOn_outcome_drop (S := thOwns i)
      (c := fun f => c f + (mv f).grants) (f := .fresh i t a) ⟨rfl, nofun⟩ hce kw $$ [Hc HO]
      with ⟨Hc, Hcr'⟩
    · iframe Hc HO
    inext
    iintro Hcr
    imod H $$ %v %tv %(fun f => c f + (mv f).grants) %⟨hev, htv⟩ Hcr [Hcr'] with ⟨Hσ', Hwp⟩
    · iright
      iframe Hcr'
      ipureintro
      exact ⟨hlt, hce⟩
    imodintro
    iframe Hσ' Ha Hc Hwp

end MachCSL
