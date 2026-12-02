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

Uniform in the counts, the outcome of a refused attempt could be a credit or a past grant,
`Fair.cred kw 1 ∨ Fair.granted (fresh i t a) (e + 1)`.  At exact counts the second case is
excluded (`wpHartAt_load_wit`).  Here the receipts of the hart's floor exclude it: the base
keeps one for every grant of `fresh` (task M2f), and a load reads at or past its floor, so a
refused attempt gives the credit alone.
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

/-! ## Facts of the model and the logic for the wait -/

/-- The machine after a plain load names the view the load read at: the hart's coherence floor
of each byte of the footprint is that view. -/
theorem MState.afterLoad_view_eq {σ : MState} {cpu : CPU} {pa a : PAddr} {n tv tv' : Nat}
    (ha : ∃ j, j < n ∧ a = pa + BitVec.ofNat 64 j)
    (h : σ.afterLoad cpu pa n tv = σ.afterLoad cpu pa n tv') : tv = tv' := by
  have := congrArg (fun s : MState => (s.hr cpu).coh a) h
  simpa [MState.afterLoad, updCpu, HRead.afterLoad, ha] using this

/-- A plain load of RAM reads at a view at or past the hart's coherence floor of each byte of its
footprint. -/
theorem evStep_load_coh {σ : MState} {cpu : CPU} {req : MemRequest}
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {v : InstructionEffect.ret (.memRead req)} {tv : Nat}
    (hev : evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv)) :
    (σ.hr cpu).cohOk req.pa req.size tv := by
  have hp' : akIfetch req.accessKind = false ∧ akExcl req.accessKind = false := by
    unfold akPlain at hp
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
    exact hp
  rcases hev with ⟨hdev, _, _, hdr, -, -⟩ | ⟨-, hif, -⟩ |
    ⟨-, -, tvn, _, -, -, hcoh, -, -, hσ⟩ | ⟨-, hex, -⟩
  · exact absurd hdev (not_devBytes_of_ramBytes hr (devRead_pos hdr))
  · rw [hp'.1] at hif
    exact absurd hif (by decide)
  · intro j hj
    rw [MState.afterLoad_view_eq ⟨j, hj, rfl⟩ hσ]
    exact hcoh j hj
  · rw [hp'.2] at hex
    exact absurd hex (by decide)

variable {GF : BundledGFunctors.{0}} [MachGS GF]

variable {cpu : CPU}

/-- A receipt of a hart's floor of a RAM byte is under the floor, at the machine the ambient era's
interpretation is at. -/
theorem machInterp_floorLb (σ : MState) (cpu : CPU) (a : PAddr) (t : Nat) (ha : inRam a 1) :
    machInterp (GF := GF) σ ∗ floorLb cpu a t ⊢ ⌜t ≤ (σ.hr cpu).coh a⌝ := by
  unfold machInterp
  iintro ⟨⟨-, -, Hmm, -⟩, Hf⟩
  iapply memModel_floorLb _ σ cpu a t ha $$ [Hmm Hf]
  iframe Hmm Hf

/-- The counts of a part bound every grant of an assumption of the part. -/
theorem countsOn_granted_le {S : Fairness.Idx → Prop} {c : Fairness.Idx → Nat} {f : Fairness.Idx}
    (hf : S f) (e' : Nat) :
    Fair.countsOn (GF := GF) S c ∗ Fair.granted f e' ⊢ ⌜e' ≤ c f⌝ := by
  classical
  unfold Fair.countsOn
  exact Fair.counts_granted_le (ite_eq_left hf)

/-- **A plain RAM load with a fairness witness** of `fresh i t a` for the ambient thread `i`,
allocated at the count `e`, uniform in the counts, at any bill.  The caller shows, at the machine
it is handed, that store `t` exists and that the load can be answered.  For the view `tv` the
load reads at, the continuation gets the answer `v`, the machine after the load, `£ 1`, and the
outcome: `t ≤ tv`, the load is granted; or `tv < t`, it is refused, and the witness has a
credit.  A refused load cannot find the witness stale (task M2f).  A grant of `fresh i t a`
before this load would mean that the counts record one, so the base's receipt says that the
hart's floor of `a` is at or past `t`, and a load reads at or past its floor. -/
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
          (⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ Fair.cred kw 1) ={∅,⊤}=∗
            machInterp (σ.afterLoad cpu req.pa req.size tv) ∗ swp cpu (k v) Φ) -∗
      swp cpu (.impure (.inl (.ok (.memRead req))) k) Φ := by
  iintro #Hw H
  unfold swp
  iintro %B %C %hC Hcont
  rw [hC.1]
  iunfold wpHartIn
  iintro %c
  iapply wpHartAt_lift_gen
  iintro %tp %g %h %hi %⟨_, hl⟩ #Hr ⟨Hσ, Ha⟩
  -- the receipt for `(t, a)`, if the counts record a grant, bounds the hart's floor of `a`
  have hram : inRam a 1 := by
    obtain ⟨j, hj, rfl⟩ := ha
    exact hr j hj
  ihave %hfl : ⌜1 ≤ c (.fresh (threadId (GF := GF)) t a) → t ≤ (g.m.hr cpu).coh a⌝ $$ [Hσ]
  · by_cases h1 : 1 ≤ c (.fresh (threadId (GF := GF)) t a)
    · iunfold freshRcpts, freshRcptsAt at Hr
      ihave #Hf := Hr $$ %t %a %h1
      ihave %hle := machInterp_floorLb g.m cpu a t hram $$ [Hσ Hf]
      · iframe Hσ Hf
      ipureintro
      exact fun _ => hle
    · ipureintro
      exact fun h => absurd h h1
  imod H $$ %g.m Hσ with ⟨%⟨htop, v₀, σ₀, hev₀⟩, H⟩
  imodintro
  iright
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
    -- a stale witness: the counts record a grant, so the load read at or past `t`
    icases HO with (HO | #Hg)
    rotate_left
    · ihave %hge := countsOn_granted_le (S := thOwns (threadId (GF := GF)))
        (c := fun f => c f + (mv f).grants) (f := .fresh (threadId (GF := GF)) t a)
        ⟨rfl, nofun⟩ (e + 1) $$ [Hc Hg]
      · iframe Hc Hg
      have hge' : e + 1 ≤ c (.fresh (threadId (GF := GF)) t a) +
          (mv (.fresh (threadId (GF := GF)) t a)).grants := hge
      rw [hdrop] at hge'
      have h0 : (Lantana.Fairness.FairnessAssumption.CounterMove.drop).grants = 0 := rfl
      have hc1 : 1 ≤ c (.fresh (threadId (GF := GF)) t a) := by omega
      obtain ⟨j, hj, ha'⟩ := ha
      have hcoh := evStep_load_coh hp hr hev j hj
      rw [← ha'] at hcoh
      exact absurd (Nat.le_trans (hfl hc1) hcoh) (Nat.not_le_of_lt hlt)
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
