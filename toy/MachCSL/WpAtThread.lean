/-
MachCSL: a plain load that names a fairness witness of its own thread (lane `mach-toy`, tasks
M2a and M2b).

A witness of `fresh i t a` names the thread `i`.  Since task M2b the ambient instance carries
the thread (`threadId`), and `swp` is at that thread, so a rule stated with `swp` can name a
witness of `fresh threadId t a`: `swp_memRead_wit`, a plain RAM load that names the witness and
hands its continuation the outcome.

Task M2a had `swpAt i B`, `swp` at one thread and bill, with its laws and the stage
specifications at a thread, because `swp` then held at every thread.  With the thread in the
instance, `swp` is already at one thread and every bill, so `swpAt` and the stage
specifications at a thread are gone: every stage specification of the main tree is at the
instance's thread, and the symbolic execution (`swp_run`) runs on it as it is.

Uniform in the counts, the outcome of a refused attempt is a credit or a past grant,
`Fair.cred kw 1 ∨ Fair.granted (fresh i t a) (e + 1)`; at exact counts the second case is
excluded (`wpHartAt_load_wit`), and the floor receipts of the next task exclude it here.
-/
import MachCSL.WpCycleDefs
import MachCSL.WpAtWait

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

variable {cpu : CPU}

/-- **A plain RAM load with a fairness witness** of `fresh i t a` for the ambient thread `i`,
allocated at the count `e`, uniform in the counts, at any bill.  The caller shows, at the machine it is
handed, that store `t` exists and that the load can be answered.  For the view `tv` the load
reads at, the continuation gets the answer `v`, the machine after the load, `£ 1`, and the
outcome: `t ≤ tv`, the load is granted; or `tv < t`, it is refused, and the witness has a
credit, or the assumption was granted before (`Fair.granted (fresh i t a) (e + 1)`).  At exact
counts the second case is excluded (`wpHartAt_load_wit`); floor receipts for the grants of
`fresh` in the hart's weakest precondition would exclude it here. -/
theorem swp_memRead_wit {X : Type} (req : MemRequest)
    (k : InstructionEffect.ret (.memRead req) → SailM X) (Φ : X → IProp GF)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {t : Nat} {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j)
    {e : Nat} {kw : FairWitId} :
    Fair.wit kw (.fresh (threadId (GF := GF)) t a) e ⊢@{IProp GF}
      (∀ σ, machInterp σ ={⊤,∅}=∗
        ⌜t ≤ σ.top ∧ ∃ v σ', evStep cpu (.memRead req) σ v σ'⌝ ∗
        ▷ ∀ (v : InstructionEffect.ret (.memRead req)) (tv : Nat),
          ⌜evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv) ∧ tv ≤ σ.top⌝ -∗
          £ 1 -∗
          (⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ (Fair.cred kw 1 ∨ Fair.granted (.fresh (threadId (GF := GF)) t a) (e + 1)))
            ={∅,⊤}=∗
            machInterp (σ.afterLoad cpu req.pa req.size tv) ∗ swp cpu (k v) Φ) -∗
      swp cpu (.impure (.inl (.ok (.memRead req))) k) Φ := by
  iintro #Hw H
  unfold swp
  iintro %B %C %hC Hcont
  rw [hC.1]
  iunfold wpHartIn
  iintro %c
  iapply wpHartAt_lift_gen
  iintro %tp %g %h %hi %⟨_, hl⟩ ⟨Hσ, Ha⟩
  imod H $$ %g.m Hσ with ⟨%⟨htop, v₀, σ₀, hev₀⟩, H⟩
  imodintro
  isplitr
  · ipureintro
    exact ⟨C (k v₀), σ₀, Or.inl ⟨v₀, rfl, hev₀⟩⟩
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
    exact fun h => absurd h (SailBelow.ne (SailBelow.event _ (fun v => C (k v)) v))
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  rw [← hmv] at hmoves
  have e0 : hartObsM cpu (.impure (.inl (.ok (.memRead req))) (fun v => C (k v))) g.m = [] := rfl
  rw [e0, List.append_nil]
  by_cases htt : t ≤ tv
  · inext
    iintro Hcr
    imod H $$ %v %tv %⟨hev, htv⟩ Hcr [] with ⟨Hσ', Hswp⟩
    · ileft
      ipureintro
      exact htt
    imodintro
    iframe Hσ' Ha Hc
    ihave Hwp := Hswp $$ %B %C %hC Hcont
    iunfold wpHartIn at Hwp
    iapply Hwp
  · have hlt : tv < t := Nat.lt_of_not_le htt
    have hdrop : mv (.fresh (threadId (GF := GF)) t a) = .drop := hmoves.fresh_eq_drop t a ha htop hlt
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.fresh (threadId (GF := GF)) t a) e
    rw [hdrop] at hO
    ihave HO := hO $$ Hw HO
    inext
    iintro Hcr
    imod H $$ %v %tv %⟨hev, htv⟩ Hcr [HO] with ⟨Hσ', Hswp⟩
    · iright
      iframe HO
      ipureintro
      exact hlt
    imodintro
    iframe Hσ' Ha Hc
    ihave Hwp := Hswp $$ %B %C %hC Hcont
    iunfold wpHartIn at Hwp
    iapply Hwp

end MachCSL
