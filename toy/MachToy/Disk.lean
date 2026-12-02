/-
MachToy: the disk that nobody drives is safe for ever.

The toy kernel never loads from or stores to the disk's registers.  So no driver ever makes the
disk's queue live, no request is ever popped, and the write cache stays empty.  The disk's
invariant says exactly this, beside the disk's half of its mirror (`diskInv`).  A device's mirror
is a ghost variable in two halves that follows its state: the state interpretation holds one half
and the invariant the other.

The disk is the one device whose steps may move the durable image, so its programs are proved
through the disk's derivation system (`DevM.LeaseD`, `MachCSL/WpDevDisk.lean`).  The root thread
loops for ever.  At each round it reads its state and chooses among its pop arm, its drain arm
and idling.  The read finds the queue not live and the cache empty, so the pop arm and the drain
arm end at once.  The derivation still covers the branches the read rules out, and there what
the read learned is false, so every obligation holds by absurdity.  The drain is the one step
that may move the image, and it is never taken.  So the proof uses neither the crash predicate
nor the durable image, and the environment of the derivation is `True`.

The derivation must also cover the serving task's program, because its rule asks for every task
the root may fork.  The idle root forks none, so each task starts from `False`.  A program that
drives no pin and whose moves keep the image has a derivation from `False` (`leaseD_absurd`), and
the serving task is such a program (`Virtio.serve_keepsDisk`, `serve_noPin`).

The theorem is stated on `wpDev`, through `wpDev_of_cert` of `MachToy/Devices.lean`.

A later stage that makes the kernel write a sector replaces `diskInv`.  The queue then goes
live, a task serves the request, and the drain moves the image.  So the root's round needs the
crash predicate and a write permit at the drain, and the task needs a derivation of its own, as
in xv6's proof of the disk (`Xv6/DiskInv.lean`).
-/
import MachCSL.WpDevDisk
import MachToy.Devices

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std MachCSL

/-! ## Programs that drive no pin -/

/-- A device program that never drives a hart's interrupt pin.  The disk's derivation system has
no rule for a pin, so a program it covers must be one of these. -/
inductive DevM.NoPin {S T α : Type} : DevM S T α → Prop
  | pure (a : α) : NoPin (.pure a)
  | op (o : DevOp S T) (k : o.ret → DevM S T α) (hp : ∀ c mm b, o ≠ .setPin c mm b)
      (hk : ∀ r, NoPin (k r)) : NoPin (.op o k)

/-- A sequence drives no pin when both parts drive none. -/
theorem DevM.NoPin.bind {S T α β : Type} {m : DevM S T α} {f : α → DevM S T β}
    (hm : DevM.NoPin m) (hf : ∀ a, DevM.NoPin (f a)) : DevM.NoPin (m >>= f) := by
  induction hm with
  | pure a => exact hf a
  | op o k hp _ ih => exact .op o _ hp ih

/-- A finished program drives no pin. -/
theorem DevM.NoPin.pure' {S T α : Type} (a : α) : DevM.NoPin (Pure.pure a : DevM S T α) :=
  DevM.NoPin.pure a

/-- A single primitive that is not a pin drives no pin. -/
theorem DevM.NoPin.lift {S T : Type} (o : DevOp S T) (hp : ∀ c mm b, o ≠ .setPin c mm b) :
    DevM.NoPin (DevM.lift (T := T) o) := .op o _ hp fun r => .pure r

/-- The disk's serving task drives no pin. -/
theorem serve_noPin (h : BitVec 16) : DevM.NoPin (Virtio.serve h) := by
  unfold Virtio.serve Virtio.fetch Virtio.fill Virtio.capture Virtio.stall
  simp only [DevM.get, DevM.modify, DevM.step, DevM.guard, DevM.await, DevM.dmaRead,
    DevM.dmaWriteIf, DevM.dmaWriteStep]
  repeat' (first
    | apply DevM.NoPin.bind
    | apply DevM.NoPin.pure'
    | (apply DevM.NoPin.lift; intro _ _ _ hc; cases hc)
    | split
    | intro _)

/-! ## The idle disk -/

/-- The disk is idle: no driver has made its queue live, no request is in flight, and its
write cache is empty. -/
def diskIdle (v : VirtioState) : Prop :=
  Virtio.live v.cfg = false ∧ v.inflight = [] ∧ v.cache = []

/-- A reset leaves the disk idle: the configuration is cleared, and so are the in-flight
requests and the cache. -/
theorem diskIdle_reset (v : VirtioState) : diskIdle (Virtio.reset v) := ⟨rfl, rfl, rfl⟩

/-- The disk's invariant's namespace. -/
def diskN : Namespace := ndot nroot "toydisk"

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- What the disk's invariant holds beside the mirror: the fact that the disk is idle. -/
def diskIdleR (s : DevSt .virtio) : IProp GF := iprop(⌜diskIdle s⌝)

instance diskIdleR_timeless (s : DevSt .virtio) : Timeless (diskIdleR (GF := GF) s) := by
  unfold diskIdleR; infer_instance

/-- The disk's invariant: its half of the mirror, at a state where it is idle. -/
def diskInv : IProp GF := devInvR diskN .virtio diskIdleR

instance diskInv_persistent : Persistent (diskInv (GF := GF)) := by
  unfold diskInv devInvR; infer_instance

/-- What a task of the disk starts from: nothing, since the idle root forks no task. -/
def noTask (_ : DevTask .virtio) : IProp GF := iprop(False)

/-! ## Derivations from a false context -/

/-- An obligation whose context is false holds. -/
theorem absurdL {C P Q : IProp GF} (hF : C ⊢ False) : iprop(C ∗ P) ⊢ Q :=
  sep_elim_left.trans (hF.trans false_elim)

/-- A program that drives no pin and whose moves keep the image has a derivation from a false
context. -/
theorem leaseD_absurd {S T : Type} (dk : S → Nat → BitVec 8) (Env : IProp GF) (E : CoPset)
    (R : S → IProp GF) (Lt : T → IProp GF) (Ce C : IProp GF) (hF : C ⊢ False)
    {m : DevM S T Unit} (hp : DevM.NoPin m) (hk : DevM.KeepsDisk dk m) :
    DevM.LeaseD dk Env E R Lt Ce C m := by
  induction hp with
  | pure a => exact .pure C a (hF.trans false_elim)
  | op o k hpin _ ih =>
    cases hk with
    | op _ _ hs hw hk' =>
      cases o with
      | step g => exact .step C C g k (fun _ _ _ _ => absurdL hF) (hs g rfl) (ih () (hk' ()))
      | get =>
        exact .get C (X := Unit) (fun _ _ => C) k (fun _ => absurdL hF) fun s _ => ih s (hk' s)
      | choose =>
        exact .op C .choose k (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun (fun _ => nofun)
          (fun _ => nofun) (fun _ _ _ => nofun) fun r => ih r (hk' r)
      | dmaRead pa n =>
        exact .dmaRead C pa n (fun _ _ => True) k (fun _ => absurdL hF) fun v _ => ih v (hk' v)
      | dmaWrite g pa n w =>
        exact .dmaWrite C C g pa n w k (fun _ _ _ => absurdL hF) (fun _ _ => absurdL hF)
          (hw g pa n w rfl) (ih () (hk' ()))
      | sample src =>
        exact .op C (.sample src) k (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
          (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) fun r => ih r (hk' r)
      | setPin c mm b => exact absurd rfl (hpin c mm b)
      | fork t => exact .fork C C t k (hF.trans false_elim) fun tid => ih tid (hk' tid)
      | join tid =>
        exact .op C (.join tid) k (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
          (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) fun r => ih r (hk' r)

/-! ## The disk's programs -/

/-- The root's read of its state learns that the disk is idle. -/
theorem idle_know (C : IProp GF) (s : DevSt .virtio) :
    iprop(C ∗ diskIdleR s) ⊢ |==> (diskIdleR s ∗ ∃ _ : Unit, iprop(⌜diskIdle s⌝)) := by
  unfold diskIdleR
  iintro ⟨_, %h⟩
  imodintro
  isplitl []
  · ipureintro; exact h
  · iexists (); ipureintro; exact h

/-- The root's round, from `True` back to `True`.  The pop arm finds the queue not live, the
drain arm finds the cache empty, and each ends at once. -/
theorem idle_body :
    DevM.LeaseD virtioDisk (iprop(True) : IProp GF) (⊤ \ ↑diskN) diskIdleR noTask iprop(True)
      iprop(True) Virtio.body := by
  unfold Virtio.body DevM.chooseLt DevM.choose DevM.get DevM.modify DevM.guard DevM.step
    DevM.lift Virtio.dma16 DevM.dmaRead DevM.fork
  simp only [bind, DevM.bind, Pure.pure]
  refine DevM.LeaseD.op _ _ _ (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
    (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) (fun kk => ?_)
  split
  · -- the pop arm
    refine DevM.LeaseD.get _ (X := Unit) (fun s _ => iprop(⌜diskIdle s⌝)) _
      (fun s => idle_know _ s) (fun v _ => ?_)
    split
    · rename_i hlive
      have hF : iprop(⌜diskIdle v⌝) ⊢@{IProp GF} False :=
        pure_elim' fun h => by rw [h.1] at hlive; cases hlive
      refine DevM.LeaseD.dmaRead _ _ 2 (fun _ _ => True) _ (fun _ => absurdL hF) (fun ai _ => ?_)
      simp only [DevM.bind]
      split
      · refine DevM.LeaseD.dmaRead _ _ 2 (fun _ _ => True) _ (fun _ => absurdL hF)
          (fun hw _ => ?_)
        simp only [DevM.bind]
        refine DevM.LeaseD.get _ (X := Unit) (fun _ _ => iprop(⌜diskIdle v⌝)) _
          (fun _ => absurdL hF) (fun _ _ => ?_)
        split
        · exact DevM.LeaseD.pure _ () true_intro
        · refine DevM.LeaseD.stepD _ iprop(⌜diskIdle v⌝) _ _
            (fun _ _ _ _ => sep_elim_right.trans (absurdL hF)) ?_
          exact DevM.LeaseD.fork _ iprop(True) _ _ (hF.trans false_elim)
            (fun _ => DevM.LeaseD.pure _ () true_intro)
      · exact DevM.LeaseD.pure _ () true_intro
    · exact DevM.LeaseD.pure _ () true_intro
  · split
    · -- the drain arm
      refine DevM.LeaseD.get _ (X := Unit) (fun s _ => iprop(⌜diskIdle s⌝)) _
        (fun s => idle_know _ s) (fun v _ => ?_)
      split
      · exact DevM.LeaseD.pure _ () true_intro
      · rename_i hne
        have hF : iprop(⌜diskIdle v⌝) ⊢@{IProp GF} False :=
          pure_elim' fun h => by rw [h.2.2] at hne; exact absurd rfl hne
        refine DevM.LeaseD.op _ _ _ (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
          (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) (fun j => ?_)
        exact DevM.LeaseD.stepD _ iprop(⌜diskIdle v⌝) _ _
          (fun _ _ _ _ => sep_elim_right.trans (absurdL hF)) (DevM.LeaseD.pure _ () true_intro)
    · exact DevM.LeaseD.pure _ () true_intro

/-- The disk's programs are derivable: the root's round from `True` to `True`, and each task
from `False`. -/
theorem idle_leaseD :
    DevSig.LeaseD (iprop(True) : IProp GF) (⊤ \ ↑diskN) diskIdleR noTask iprop(True) := by
  refine ⟨idle_body, fun t => ?_⟩
  cases t with
  | serve h =>
    exact leaseD_absurd _ _ _ _ _ _ _ .rfl (serve_noPin h) (Virtio.serve_keepsDisk h)

/-! ## The root thread -/

/-- The disk's root thread is safe under the disk's invariant. -/
theorem disk_safe : diskInv ⊢@{IProp GF} wpDev .virtio rootTask (DevM.pure ()) := by
  iintro #Hinv
  iapply wpDev_of_cert
  iintro #Hcert
  unfold diskInv
  iapply wpDev_dmaD_root diskN iprop(True) diskIdleR noTask iprop(True) idle_leaseD
  iframe Hinv Hcert
  isplitl [] <;> itrivial

/-! ## The set-up at power-on -/

/-- The disk's invariant, from its half of the mirror at a state where it is idle. -/
theorem diskInv_alloc (s : DevSt .virtio) (hs : diskIdle s) (E : CoPset) :
    devFrag .virtio s ⊢@{IProp GF} |={E}=> diskInv := by
  iintro Hfrag
  unfold diskInv devInvR
  iapply inv_alloc diskN E _
  inext
  iexists s
  iframe Hfrag
  unfold diskIdleR
  ipureintro; exact hs

/-- The disk's set-up at power-on: from its half of the mirror at its reset state, its invariant
and its root thread's safety.  A power-on resets the disk from what it was (`devFrags_reset`). -/
theorem disk_setup (ds : DevStates) (E : CoPset) :
    devFrag .virtio (ds.reset.st .virtio) ⊢@{IProp GF} |={E}=>
      diskInv ∗ wpDev .virtio rootTask (DevM.pure ()) := by
  iintro Hfrag
  imod diskInv_alloc (ds.reset.st .virtio) (diskIdle_reset (ds.st .virtio)) E $$ Hfrag with #Hinv
  imodintro
  iframe Hinv
  iapply disk_safe
  iexact Hinv

end

end MachToy
