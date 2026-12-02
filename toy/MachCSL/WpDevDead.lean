/-
MachCSL on Lantana: one step of a local device task at a bill, whose accessor may answer that the
era is over (lane `mach-toy`, task M3a).

A client that keeps part of a device's mirror in its era's crash registry must open the registry
at every step that moves the device's state.  The registry may answer that the group has crashed,
with `genDead gen`.  That answer cannot occur at a step of a live thread, but only the generation's
authority, which the state interpretation holds, refutes it.  The base lemma `wpDevAt_lift_gen`
does not lend that authority, so this file proves a rule from the lower lemma `lwp_dev_step`, as a
variant: its client's accessor may answer `genDead gen`, and the rule refutes it.

The rule (`wpDevAt_localD`) is stated for any local device and any program whose head is a local
step: the restart of the root's body, a choice, or a guarded update of the device's state
(`LocalHead`).  At such a step the client's accessor gives the device's half of its mirror, which
the rule agrees with the machine and moves; the client says who pays the step, names obligation
and fairness witnesses, and gets their credits and outcomes with the facts of the step's moves
(`DevMoves`).  A step that lands below is paid by the ledger, and any other by a large unit of
each obligation of the bill.

Two companions unfold the weakest precondition as `wpDevAt_bill` does: a model update in front
of the next step (`wpDevAt_mupdD`) and a fairness witness allocated at its count
(`wpDevAt_wit_allocD`).

When the line of stage M2 changes `wpDevAt_lift_gen`, the dead case can be folded into it: its
callback may answer `genDead genId`, and its live branch refutes it with the generation's
authority, which it already destructures.  This rule then becomes a wrapper of the base lemma.

Only the overlay has this file.
-/
import MachCSL.WpDev

noncomputable section

namespace MachCSL

open Iris Iris.BI Iris.ProofMode Std
open Lantana
open scoped Lantana.Measure

/-! ## The local steps -/

/-- A program whose head is a local step: the root's restart of its body, a choice, or a guarded
update of the device's state. -/
def LocalHead {d : DevId} (tid : TaskId) (m : DevProg d) : Prop :=
  (tid = rootTask ∧ m = .pure ()) ∨ (∃ k : Nat → DevProg d, m = .op .choose k) ∨
    (∃ (g : DevSt d → Option (DevSt d × List DevObs)) (k : Unit → DevProg d), m = .op (.step g) k)

/-- One local step at the device's state `s`, emitting the device events `os`, to the program
`m'` and the state `s'`.  A guarded update whose answers are all unfaithful to their events is
retried in place. -/
def LocalStep (d : DevId) (tid : TaskId) (m : DevProg d) (s : DevSt d) (os : List DevObs)
    (m' : DevProg d) (s' : DevSt d) : Prop :=
  (tid = rootTask ∧ m = .pure () ∧ m' = (devSig d).body ∧ s' = s ∧ os = []) ∨
  (∃ k : Nat → DevProg d, m = .op .choose k ∧ ∃ v, m' = k v ∧ s' = s ∧ os = []) ∨
  (∃ (g : DevSt d → Option (DevSt d × List DevObs)) (k : Unit → DevProg d), m = .op (.step g) k ∧
    ((g s = some (s', os) ∧ devObsOk d s s' os ∧ m' = k ()) ∨
     ((∀ s'' os', g s = some (s'', os') → ¬ devObsOk d s s'' os') ∧ m' = m ∧ s' = s ∧ os = [])))

/-- What the moves of a step say: at a choice of the root, the choice's moves at the answer
taken (`Fairness.ChooseMoves`); at any other step, nothing is granted. -/
def DevMoves (i : ThreadId) (d : DevId) (tid : TaskId) (m m' : DevProg d)
    (mv : Fairness.Idx → Lantana.Fairness.FairnessAssumption.CounterMove) : Prop :=
  (∀ k : Nat → DevProg d, m = .op .choose k → tid = rootTask →
    ∃ v, m' = k v ∧ Fairness.ChooseMoves i d k v mv) ∧
  ((tid = rootTask → ∀ k : Nat → DevProg d, m ≠ .op .choose k) → ∀ f, mv f ≠ .reset)

/-- The history's facts a device step may use: the power is on, the history is this era's, and
the open era's events are the machine's ports at a device state whose `d`'s part is `s`. -/
def ObsFacts (gen : Nat) (h : List Obs) (d : DevId) (s : DevSt d) : Prop :=
  traceShape h true ∧ obsBoots h = gen + 1 ∧
    ∃ ds : DevStates, ds.st d = s ∧ (∀ j, obsWire j (openSeg h) = ds.wire j) ∧
      (∀ j, obsIns j (openSeg h) = ds.recvd j)

theorem localHead_nofork {d : DevId} {tid : TaskId} {m : DevProg d} (hm : LocalHead tid m) :
    ∀ t k, m ≠ .op (.fork t) k := by
  rintro t k rfl
  rcases hm with ⟨-, h⟩ | ⟨k', h⟩ | ⟨g, k', h⟩ <;> cases h

/-- A machine step of a local head is a local step of the device's state, with no fork. -/
theorem localStep_of_devStep {gen : Nat} {d : DevId} {tid : TaskId} {m : DevProg d}
    (hm : LocalHead tid m) {σ : MState} {obs : List Obs} {m' : DevProg d} {σ' : MState}
    {efs : List Expr} (hs : devStep gen d tid m σ obs m' σ' efs) :
    efs = [] ∧ ∃ os s', obs = os.map Obs.dev ∧ σ' = σ.setDev d s' ∧
      LocalStep d tid m (σ.devs.st d) os m' s' := by
  have hself : σ.setDev d (σ.devs.st d) = σ := by simp [MState.setDev, DevStates.set_self]
  rcases hm with ⟨rfl, rfl⟩ | ⟨k, rfl⟩ | ⟨g, k, rfl⟩
  · obtain ⟨rfl, rfl, ⟨-, hm', hσ⟩ | ⟨hne, -⟩⟩ := hs
    · exact ⟨rfl, [], σ.devs.st d, rfl, by rw [hσ, hself],
        Or.inl ⟨rfl, rfl, hm', rfl, rfl⟩⟩
    · exact absurd rfl hne
  · rcases hs with ⟨v, hm', hσ, rfl, rfl⟩ | ⟨hb, -⟩
    · exact ⟨rfl, [], σ.devs.st d, rfl, by rw [hσ, hself],
        Or.inr (Or.inl ⟨k, rfl, v, hm', rfl, rfl⟩)⟩
    · exact hb.elim
  · rcases hs with ⟨v, hm', s', os, hg, hok, hσ, rfl, rfl⟩ | ⟨hb, hm', hσ, rfl, rfl⟩
    · exact ⟨rfl, os, s', rfl, hσ, Or.inr (Or.inr ⟨g, k, rfl, Or.inl ⟨hg, hok, hm'⟩⟩)⟩
    · exact ⟨rfl, [], σ.devs.st d, rfl, by rw [hσ, hself],
        Or.inr (Or.inr ⟨g, k, rfl, Or.inr ⟨hb, hm', rfl, rfl⟩⟩)⟩

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The rule -/

/-- **One local step of a device task at a bill, with the dead case**, at thread `i`, the exact
counts `c` and the bill `B`.  The client's accessor, handed the machine's half of the history,
answers that the era is over or gives the device's half of its mirror at a state `s`.  The rule
refutes the first with the generation's authority, agrees `s` with the machine, and for the step
taken hands the client the local step, the history's facts and, once the client has said who
pays and named its witnesses, the facts of the step's moves, the credits, the outcomes and the
counts after the step, which it gives back.  After
a later the client gets the mirror at the new state and gives back the history extended by the
step's events and the weakest precondition at the counts after the step. -/
theorem wpDevAt_localD (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    [hd : DevDiskInert d] (tid : TaskId) (m : DevProg d) (hm : LocalHead tid m) :
    (∀ h : List Obs, obsAuth h ={⊤,∅}=∗
      genDead (genId (GF := GF)) ∨
      ∃ s : DevSt d, devFrag d s ∗
        ∀ (os : List DevObs) (m' : DevProg d) (s' : DevSt d),
          ⌜LocalStep d tid m s os m' s' ∧ ObsFacts (genId (GF := GF)) h d s⌝ ={∅}=∗
          (⌜DevBelow m' m⌝ ∨ Obl.fuels B ℵ) ∗ ∃ (R : OblIds) (Rf : FairWitIds),
            Wit.layers R ∗ Fair.witnesses Rf ∗
            ∀ mv, ⌜DevMoves i d tid m m' mv⌝ -∗ Wit.creds R -∗ Fair.outcomes mv Rf -∗
              Fair.countsOn (fun f : Fairness.Idx => f.owner = i) (fun f => c f + (mv f).grants) -∗
              ▷ (£ 1 -∗ devFrag d s' ={∅,⊤}=∗ obsAuth (h ++ os.map Obs.dev) ∗
                Fair.countsOn (fun f : Fairness.Idx => f.owner = i)
                  (fun f => c f + (mv f).grants) ∗
                wpDevAt i (fun f => c f + (mv f).grants) B d tid m'))
    ⊢@{IProp GF} wpDevAt i c B d tid m := by
  have hnf := localHead_nofork hm
  iintro H
  iunfold wpDevAt
  iintro #Hcert Hc Hb
  ihave #Hparts := genCert_parts $$ Hcert
  icases Hparts with ⟨Hborn, Hstarted, Hreg⟩
  iapply lwp_dev_step $$ Hc Hb
  iintro %tp %g %es %hi Hσ Hobs Hent
  unfold powerInterp
  icases Hσ with ⟨Hgen, Hstart, ⟨%R, HR, %Hok, Hcur⟩, Hdisk⟩
  ihave %Hb' := genAuth_born _ _ $$ Hgen Hborn
  ihave %Hs' := startAuth_started _ _ $$ Hstart Hstarted
  by_cases hge : g.gen = genId (GF := GF)
  · -- current generation: the started certificate says the power is on
    have hpow : g.pow = true := by
      cases h : g.pow
      · simp [startCount, h] at Hs'; omega
      · rfl
    have hl : threadLive g (genId (GF := GF)) := ⟨hpow, hge⟩
    rw [eraCur_true hpow]
    icases Hcur with ⟨%E, %HE, Hera⟩
    ihave %HRg := eraRegistered_lookup _ _ _ $$ HR Hreg
    have HRg' : get? R g.gen = some (MachGS.era (GF := GF)) := by
      rw [hge]; exact HRg
    have hEq : E = MachGS.era (GF := GF) := by
      rw [HE] at HRg'
      exact Option.some.inj HRg'
    subst hEq
    rw [eraInterp_ambient]
    iunfold obsInterp at Hobs
    icases Hobs with ⟨%hwf, Ha⟩
    -- the client's accessor: the dead case is refuted by the generation's authority
    imod H $$ %es Ha with (#Hdead | ⟨%s, Hfrag, H⟩)
    · ihave %hlt := genAuth_dead _ _ $$ Hgen Hdead
      omega
    icases machInterp_acc_dev g.m d $$ Hera with ⟨Hauth, Hσclose⟩
    ihave %hs := devAgreeAt _ d (g.m.devs.st d) s $$ [Hauth Hfrag]
    · iframe Hauth Hfrag
    subst hs
    have hfacts : ObsFacts (genId (GF := GF)) es d (g.m.devs.st d) := by
      obtain ⟨hsh, hbt, hwire, hrecv⟩ := hwf
      rw [hpow] at hsh hbt
      exact ⟨hsh, by rw [hbt, hge]; rfl, g.m.devs, rfl, hwire hpow, hrecv hpow⟩
    have hsc : startCount g = genId (GF := GF) + 1 := by
      simp [startCount, hpow, hge]
    imodintro
    isplitr
    · ipureintro
      obtain ⟨obs₀, m', σ', efs, hs⟩ := devStep_total (genId (GF := GF)) d tid m g.m
      obtain rfl := devStep_nofork hnf hs
      exact ⟨obs₀, .dev _ d tid m', { g with m := σ' }, [], primStep_dev_live hl hs⟩
    iintro %es' %e₂ %g₂ %efs %hstep
    rcases primStep_dev_inv hstep with ⟨_, m', σ', rfl, hs, rfl⟩ | ⟨hnl, _⟩
    · obtain ⟨rfl, os, s', rfl, rfl, hls⟩ := localStep_of_devStep hm hs
      imod (devUpdateAt _ d (g.m.devs.st d) (g.m.devs.st d) s') $$ [Hauth Hfrag]
        with ⟨Hauth, Hfrag⟩
      · iframe Hauth Hfrag
      imod H $$ %os %m' %s' %⟨hls, hfacts⟩ with ⟨Hpay, %Rw, %Rf, HRw, HRf, H⟩
      imod ledgerEntry_dev_step $$ Hent Hpay with ⟨HB, HF, Hent⟩
      -- the moves of the step
      have hmv : DevMoves i d tid m m'
          (Lantana.Fairness.Assumptions.move (Idx := Fairness.Idx) (tp, g)
            (tp.set i (.dev (genId (GF := GF)) d tid m'), { g with m := g.m.setDev d s' })) := by
        refine ⟨fun k hk ht => ?_, fun hnc => ?_⟩
        · subst hk ht
          obtain ⟨v, hv, hcm⟩ := Fairness.chooseMoves_move hi hl hstep
          rw [List.append_nil] at hcm
          injection hv with _ _ _ hv
          exact ⟨v, hv, hcm⟩
        · have hu := Fairness.ungranted_dev (σ₁ := g) hi hnc
            (by rintro g' pa n w k rfl; rcases hm with ⟨-, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h)
            { g with m := g.m.setDev d s' } (.dev (genId (GF := GF)) d tid m') []
          rw [List.append_nil] at hu
          exact fun f hf => hu f hf
      imodintro
      isplitr
      · ipureintro
        rfl
      iexists B, B, Rw, Rf
      iframe HB HRw HRf
      isplitl [HF]
      · ileft
        iframe HF
        ipureintro
        rfl
      iintro HB HW HO Hc
      ispecialize H $$ %_ %hmv HW HO Hc
      inext
      iintro Hcred
      imod H $$ Hcred Hfrag with ⟨Ha, Hc, Hwp⟩
      imodintro
      ihave Hobs := obsInterp_close _ _ _ _ _ _ es hstep hwf $$ Ha
      iframe Hobs
      rw [show startCount { g with m := g.m.setDev d s' } = startCount g from rfl, hsc]
      rw [show diskFixedInterp (GF := GF) { g with m := g.m.setDev d s' } = diskFixedInterp g from by
        unfold diskFixedInterp
        rw [diskOf_set_other g.m.devs d s' hd.ne]]
      iframe Hgen Hstart Hdisk
      isplitl [HR Hσclose Hauth]
      · iexists R
        iframe HR
        isplit
        · ipureintro
          rw [← hsc]; exact Hok
        rw [eraCur_true (g := { g with m := g.m.setDev d s' }) hpow]
        iexists (MachGS.era (GF := GF))
        isplit
        · ipureintro
          exact HRg'
        rw [eraInterp_ambient]
        iapply Hσclose $$ %s' Hauth
      iexists B
      isplitl [Hent HB]
      · iapply Hent $$ HB
      iintro Hb
      iunfold wpDevAt at Hwp
      iapply Hwp $$ Hcert Hc Hb
    · exact absurd hl hnl
  · -- a passed generation: derive the death certificate and self-loop
    have hlt : genId (GF := GF) < g.gen := by omega
    ihave #Hdead := genAuth_get_dead _ _ hlt $$ Hgen
    have hnl : ¬ threadLive g (genId (GF := GF)) := fun h => hge h.2
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hclose
    isplitr
    · ipureintro
      exact ⟨[], .dev _ d tid m, g, [], primStep_dev_dead hnl⟩
    iintro %es' %e₂ %g₂ %efs %hstep
    rcases primStep_dev_inv hstep with ⟨hl, _⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
    · exact absurd hl hnl
    imodintro
    isplitr
    · ipureintro
      rfl
    rw [ledgerEntry_dev]
    icases Hent with ⟨HB, -⟩
    iexists B, ∅, ∅, ∅
    iframe HB
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, hnl⟩, rfl⟩
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - - Hc
    inext
    iintro -
    imod Hclose
    imodintro
    rw [List.append_nil es]
    iframe Hobs Hgen Hstart Hdisk
    isplitl [HR Hcur]
    · iexists R
      iframe HR Hcur
      ipureintro
      exact Hok
    iexists ∅
    isplitl [HG]
    · iapply ledgerEntry_empty i (.dev _ d tid m) nofun $$ HG
    iintro Hb
    iapply wp_dev_dead _ d tid m _ $$ Hdead %i %_ %∅ Hc Hb

/-! ## Before a step -/

/-- A model update in front of the next step, which may change the bill. -/
theorem wpDevAt_mupdD {i : ThreadId} {c : Fairness.Idx → Nat} {B : OblIds} {d : DevId}
    {tid : TaskId} {m : DevProg d} :
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpDevAt i c B' d tid m) ⊢@{IProp GF}
      wpDevAt i c B d tid m :=
  wpDevAt_bill

/-- A fairness witness of an assumption that the thread owns, allocated at its count. -/
theorem wpDevAt_wit_allocD {i : ThreadId} {c : Fairness.Idx → Nat} {B : OblIds} {d : DevId}
    {tid : TaskId} {m : DevProg d} {f : Fairness.Idx} (hf : f.owner = i) :
    (∀ kw, Fair.wit kw f (c f) -∗ wpDevAt i c B d tid m) ⊢@{IProp GF} wpDevAt i c B d tid m := by
  iintro H
  iunfold wpDevAt
  iintro #Hcert Hc Hb
  iapply mupd_lwp
  imod Fair.wit_alloc_of_countsOn ⊤ (S := fun f : Fairness.Idx => f.owner = i) hf $$ Hc
    with ⟨%kw, Hc, #Hw⟩
  imodintro
  ihave Hwp := H $$ %kw Hw
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hcert Hc Hb

end MachCSL
