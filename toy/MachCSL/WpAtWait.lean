/-
MachCSL: the steps of a hart that attempt a declared assumption, at exact counts, with a
fairness witness (lane `mach-toy`, task D2, questions Q3 and Q6).

`swp` and every rule stated with it are uniform in the counts (`MachCSL.Wp`).  A wait on a
fairness witness cannot be: a refused attempt gives the witness a credit only where the proof
holds the attempted assumption's exact count (`Fair.countsOn_outcome_drop`).  These two rules
are the steps of a hart at exact counts `c`, proved from the base lemma, as ToyMach's
`wpHartAt_load_wit_acc` and `wpHartAt_store_wit_acc` are (`Lantana/ToyMach/RulesAt.lean`).

* `wpHartAt_load_wit`: a plain RAM load, with a witness of `fresh i t a` for a byte `a` of the
  footprint and a store `t` that exists.  The step lands below, so the ledger pays it at any
  bill.  The continuation gets the view `tv` the load read at, the machine after the load,
  whose floors of the footprint are `tv`, and the counts after the step.  The load grants the
  assumption when `t ≤ tv`; otherwise it is refused, the witness gets a credit, and the count
  of `fresh i t a` is unchanged.  This is what question Q6 asks of the load: the grant is
  stated over the step, by the view read at.
* `wpHartAt_store_wit`: a RAM store, with a witness of `hart i` and a large unit of each
  obligation of the bill as the payment of a blocked retry.  If no other hart's reservation
  blocks it, the store lands below, the ledger pays it and the payment comes back, and
  `hart i` is granted; otherwise it is retried in place, the payment is spent, the witness gets
  a credit, and the counts do not change.

Neither is an `swp` rule.  Under a cycle, a step at exact counts needs the counts exact from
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
  iintro %tp %g %h %hi %⟨_, hl⟩ ⟨Hσ, Ha⟩
  imod H $$ %g.m Hσ with ⟨%⟨htop, v₀, σ₀, hev₀⟩, H⟩
  imodintro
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
    exact SailBelow.event _ k v
  iexists ∅, {kw}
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
    icases Fair.countsOn_outcome_drop (S := fun f : Fairness.Idx => f.owner = i)
      (c := fun f => c f + (mv f).grants) (f := .fresh i t a) rfl hce kw $$ [Hc HO]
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

/-- A move that grants nothing but `f`, and refuses `f`, grants nothing. -/
theorem grants_eq_zero_of_sole {mv : Fairness.Idx → Lantana.Fairness.FairnessAssumption.CounterMove}
    {f : Fairness.Idx} (hg : Lantana.Fairness.FairnessAssumption.GrantsOnly (· = f) mv)
    (hf : mv f = .drop) (f' : Fairness.Idx) : (mv f').grants = 0 := by
  cases h : mv f' with
  | reset =>
    obtain rfl := hg f' h
    rw [hf] at h
    cases h
  | drop => rfl
  | stay => rfl

/-- **A RAM store with a fairness witness and a reserve**, at exact counts `c` and the bill `B`:
a witness of `hart i` allocated at its count `e`, and a large unit of each obligation of `B`.
The caller shows, at the machine it is handed, that the hart can step.  If the store is answered,
it lands below, the ledger pays it, the payment comes back, and the counts after the step differ
from `c` at `hart i` at most.  If another hart's reservation blocks it, the hart retries in
place, the payment is spent, the witness gets a credit, and the counts are `c`. -/
theorem wpHartAt_store_wit (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (req : MemRequest) (w : BitVec (8 * req.size)) (tg : BitVec req.numTag)
    (k : InstructionEffect.ret (.memWrite req w tg) → SailM Unit) (hr : ramBytes req.pa req.size)
    {e : Nat} {kw : FairWitId} (he : c (.hart i) = e) :
    Fair.wit kw (.hart i) e ⊢@{IProp GF} Obl.fuels B ℵ -∗
      (∀ σ, machInterp σ ={⊤,∅}=∗
        ⌜(∃ v σ', evStep cpu (.memWrite req w tg) σ v σ') ∨
          (∃ σ', blockedStep cpu (.memWrite req w tg) σ σ')⌝ ∗
        ▷ ∀ σ',
          (∀ (v : InstructionEffect.ret (.memWrite req w tg)) (c' : Fairness.Idx → Nat),
            ⌜evStep cpu (.memWrite req w tg) σ v σ' ∧ ∀ f, f ≠ .hart i → c' f = c f⌝ -∗
            £ 1 -∗ Obl.fuels B ℵ ={∅,⊤}=∗ machInterp σ' ∗ wpHartAt i c' B cpu (k v)) ∧
          (⌜blockedStep cpu (.memWrite req w tg) σ σ'⌝ -∗ £ 1 -∗ Fair.cred kw 1 ={∅,⊤}=∗
            machInterp σ' ∗ wpHartAt i c B cpu (.impure (.inl (.ok (.memWrite req w tg))) k))) -∗
      wpHartAt i c B cpu (.impure (.inl (.ok (.memWrite req w tg))) k) := by
  iintro #Hw Hf H
  iapply wpHartAt_lift_gen
  iintro %tp %g %h %hi %⟨_, hl⟩ ⟨Hσ, Ha⟩
  imod H $$ %g.m Hσ with ⟨%Hred, H⟩
  imodintro
  isplitr
  · ipureintro
    rcases Hred with ⟨v, σ', hs⟩ | ⟨σ', hb⟩
    · exact ⟨k v, σ', Or.inl ⟨v, rfl, hs⟩⟩
    · exact ⟨_, σ', Or.inr ⟨hb, rfl⟩⟩
  iintro %m' %σ' %hs
  have hps := primStep_hart_live hl hs
  have hpend : Fairness.Hart.pending i (tp, g) cpu req.pa req.size :=
    ⟨.memWrite req w tg, k, ⟨genId (GF := GF), hi, hl⟩, hr, rfl, rfl⟩
  have hmoves := Fairness.accessMoves_move hi hpend hps
  rw [List.append_nil] at hmoves
  have e0 : hartObsM cpu (.impure (.inl (.ok (.memWrite req w tg))) k) g.m = [] := rfl
  have hs' := hs
  unfold hartStep at hs'
  rcases hs' with ⟨v, rfl, hev⟩ | ⟨hb, rfl⟩
  · -- answered: below, the ledger pays, the reserve comes back
    imodintro
    isplitr
    · ileft
      ipureintro
      exact SailBelow.event _ k v
    iexists ∅, ∅
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro %mv %hmv - - Hc
    rw [← hmv] at hmoves
    rw [e0, List.append_nil]
    have hc' : ∀ f, f ≠ .hart i → c f + (mv f).grants = c f := by
      intro f hf
      cases hmf : mv f with
      | reset => exact absurd (hmoves.grantsOnly f hmf) hf
      | drop => rfl
      | stay => rfl
    inext
    iintro Hcr
    ispecialize H $$ %σ'
    ihave H := BI.and_elim_l $$ H
    imod H $$ %v %(fun f => c f + (mv f).grants) %⟨hev, hc'⟩ Hcr Hf with ⟨Hσ', Hwp⟩
    imodintro
    iframe Hσ' Ha Hc Hwp
  · -- blocked: retried in place, paid by the reserve, refunded by the credit
    have hblk : Fairness.Hart.blocked g.m cpu req.pa req.size := hb.1
    imodintro
    isplitl [Hf]
    · iright
      iexact Hf
    iexists ∅, {kw}
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_singleton $$ Hw
    iintro %mv %hmv - HO Hc
    rw [← hmv] at hmoves
    rw [e0, List.append_nil]
    have hdrop : mv (.hart i) = .drop := hmoves.eq_drop (fun h => h hblk)
    have hzero := grants_eq_zero_of_sole hmoves.grantsOnly hdrop
    have hcs : (fun f => c f + (mv f).grants) = c := by
      funext f
      rw [hzero f, Nat.add_zero]
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.hart i) e
    rw [hdrop] at hO
    ihave HO := hO $$ Hw HO
    rw [hcs]
    icases Fair.countsOn_outcome_drop (S := fun f : Fairness.Idx => f.owner = i)
      (c := c) (f := .hart i) rfl he kw $$ [Hc HO] with ⟨Hc, Hcr'⟩
    · iframe Hc HO
    inext
    iintro Hcr
    ispecialize H $$ %σ'
    ihave H := BI.and_elim_r $$ H
    imod H $$ %hb Hcr Hcr' with ⟨Hσ', Hwp⟩
    imodintro
    iframe Hσ' Ha Hc Hwp

end MachCSL
