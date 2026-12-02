/-
MachToy: the toy's trace predicate, its guarantee, and its hooks (task U3).

The *trace predicate* is the client's resource in the trace invariant `obsInv`.  It owns the
client's half of the history of events, and holds the facts of items 2 and 6 about it.  The
toy's trace predicate (`toyObsPred`) is the client's half at a history `h` with two facts: in
each era of `h`, the first UART's bytes are a prefix of `0x41, 0x42, 0x43` (`ErasPinned`); and,
if `0x43` is among the bytes of `h`, the durable fact `sectorDone`.

It guarantees the reading of task S2, `traceReading`: at every position where it is owned, the
events so far are well formed and, if the third byte is among them, the disk's sector holds the
data (`guar_toyObsPred`).  The guarantee reads three things beside the predicate.  The state
interpretation's half of the history agrees with the predicate's, so `h` is the events so far.
The state interpretation's `obsWf` says that the events parse from the powered-off machine,
the half of "well formed" that the predicate does not hold.  And the state interpretation's
authority over the disk's image agrees with `sectorDone` (`sectorDone_sectorWritten`).

The predicate holds no parse of the events because one hook could not keep it: the hook for a
user-boundary event is not told that the power is on, and such an event does not parse with the
power off.  The cycles of the events ignore such events whatever the power, so `ErasPinned` is
kept.  The toy never crosses the user boundary.

The trace invariant becomes an "always" formula at the start of the run, by Lantana's
`alwaysIGuar_register`; its guarantee is "always `traceReading`".  With the eras' always
formula it gives the global formula of the toy's trace specification `toyG` (`toyGlobal`), in
the form of the premise `HG` of stage 2 of adequacy (`riscvPowerAdequacy`,
`MachCSL/Adequacy.lean`).  The predicate's birth and hooks, on the raw ghost names, are in the
forms that stage 2 takes (`toyObsPredAt_birth`, `toyPowerHook`, `toyBack`, `toyUserExit`,
`toyUserEnter`).  `toyObsPred_bootFixedGS` shows that, at stage 2's record, the record's trace
predicate is the toy's.
-/
import MachCSL.Adequacy
import MachToy.Durable
import MachToy.ItemsOnTraces

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std MachCSL
open Lantana (TrSpec)
open scoped Lantana Lantana.TrSpec

/-! ## The eras' bytes -/

/-- In each era of `h`, the first UART's bytes are a prefix of `0x41, 0x42, 0x43`: the second
half of `EventsWellFormed`. -/
def ErasPinned (h : List Obs) : Prop := ∀ c ∈ cyclesOf h, obsWire .uart0 c <+: toyBytes

theorem erasPinned_nil : ErasPinned [] := by
  intro c hc
  simp [cyclesOf, cyclesRev] at hc

/-- A power event keeps the eras' bytes: a power-on opens an era with no byte, and a power-off
closes one. -/
theorem erasPinned_power {h : List Obs} (on : Bool) (hp : ErasPinned h) :
    ErasPinned (h ++ [powerEv on]) := by
  cases on
  · intro c hc
    rw [show powerEv false = Obs.powerOn from rfl, cyclesOf_on] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hp c hc
    · rw [List.mem_singleton.mp hc]
      exact List.nil_prefix
  · unfold ErasPinned
    rw [show powerEv true = Obs.powerOff from rfl, cyclesOf_off]
    exact hp

/-- A user-boundary event keeps the eras' bytes: it is in no era's console events. -/
theorem erasPinned_user {h : List Obs} (κ : List Obs) (hκ : ∀ e ∈ κ, isUser e = true)
    (hp : ErasPinned h) : ErasPinned (h ++ κ) := by
  rw [ErasPinned, cyclesOf_user h κ hκ]
  exact hp

/-- With the power on, the open era is one of the eras. -/
theorem openSeg_mem_cyclesOf {h : List Obs} (hs : traceShape h true) :
    openSeg h ∈ cyclesOf h := by
  obtain ⟨cs, hcs, -⟩ := cyclesOf_io h [] hs (fun _ h => nomatch h)
  rw [hcs]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Console events with the power on extend the open era alone: they keep the eras' bytes if
the open era's bytes with them are a prefix of `0x41, 0x42, 0x43`. -/
theorem erasPinned_io {h : List Obs} (κ : List Obs) (hs : traceShape h true)
    (hκ : ∀ e ∈ κ, isIo e = true) (hp : ErasPinned h)
    (hnew : obsWire .uart0 (openSeg h ++ κ) <+: toyBytes) : ErasPinned (h ++ κ) := by
  obtain ⟨cs, hcs, hcs'⟩ := cyclesOf_io h κ hs hκ
  intro c hc
  rw [hcs'] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hp c (by rw [hcs]; exact List.mem_append_left _ hc)
  · rw [List.mem_singleton.mp hc]
    exact hnew

/-- The events are well formed where they parse and the eras' bytes are pinned. -/
theorem eventsWellFormed_of {h : List Obs} {on : Bool} (hs : traceShape h on)
    (hp : ErasPinned h) : EventsWellFormed h :=
  ⟨⟨on, hs⟩, hp⟩

/-- The third byte is sent after events `κ` if it was sent before or is among `κ`'s bytes. -/
theorem thirdSent_append (h κ : List Obs) :
    thirdSent (h ++ κ) ↔ thirdSent h ∨ thirdByte ∈ obsWire .uart0 κ := by
  unfold thirdSent
  rw [obsWire_app, List.mem_append]

/-- A power event sends no byte. -/
theorem obsWire_powerEv (on : Bool) : obsWire .uart0 [powerEv on] = [] := by
  cases on <;> rfl

/-- User-boundary events send no byte. -/
theorem obsWire_user_nil (κ : List Obs) (hκ : ∀ e ∈ κ, isUser e = true) :
    obsWire .uart0 κ = [] := by
  have h := obsWire_user .uart0 κ hκ
  simpa using h

/-! ## The trace predicate at a disk's name -/

section raw
variable {GF : BundledGFunctors.{0}} [GhostMapG GF Nat (BitVec 8) DiskMapF]

/-- The facts of the toy's trace predicate at a history `h`, with the disk's ghost map at the
name `γdisk`: the eras' bytes are pinned, and the third byte is not sent or the durable fact
holds. -/
def toyObsRAt (γdisk : GName) (h : List Obs) : IProp GF :=
  iprop(⌜ErasPinned h⌝ ∗ (⌜¬ thirdSent h⌝ ∨ sectorDoneAt γdisk))

instance toyObsRAt_timeless (γdisk : GName) (h : List Obs) :
    Timeless (toyObsRAt (GF := GF) γdisk h) := by
  unfold toyObsRAt; infer_instance

/-- At no event, the facts hold with nothing. -/
theorem toyObsRAt_nil (γdisk : GName) : ⊢@{IProp GF} toyObsRAt γdisk [] := by
  unfold toyObsRAt
  isplit
  · ipureintro; exact erasPinned_nil
  · ileft; ipureintro; unfold thirdSent; decide

/-- A power event keeps the facts. -/
theorem toyObsRAt_power (γdisk : GName) (h : List Obs) (on : Bool) :
    toyObsRAt (GF := GF) γdisk h ⊢ toyObsRAt γdisk (h ++ [powerEv on]) := by
  unfold toyObsRAt
  iintro ⟨%hp, Hd⟩
  isplitr [Hd]
  · ipureintro; exact erasPinned_power on hp
  · rw [thirdSent_append, obsWire_powerEv]
    icases Hd with (%hn | #Hd)
    · ileft; ipureintro; simpa using hn
    · iright; iexact Hd

/-- User-boundary events keep the facts. -/
theorem toyObsRAt_user (γdisk : GName) (h κ : List Obs) (hκ : ∀ e ∈ κ, isUser e = true) :
    toyObsRAt (GF := GF) γdisk h ⊢ toyObsRAt γdisk (h ++ κ) := by
  unfold toyObsRAt
  iintro ⟨%hp, Hd⟩
  isplitr [Hd]
  · ipureintro; exact erasPinned_user κ hκ hp
  · rw [thirdSent_append, obsWire_user_nil κ hκ]
    icases Hd with (%hn | #Hd)
    · ileft; ipureintro; simpa using hn
    · iright; iexact Hd

end raw

/-! ## The trace predicate -/

section fixed
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-- The facts of the toy's trace predicate at a history, at the record's disk name. -/
def toyObsR (h : List Obs) : IProp GF := toyObsRAt (MachFixedGS.diskName (GF := GF)) h

instance toyObsR_timeless (h : List Obs) : Timeless (toyObsR (GF := GF) h) := by
  unfold toyObsR; infer_instance

/-- **The toy's trace predicate**: the client's half of the history at some `h`, with the eras'
bytes of `h` pinned, and the durable fact if the third byte is among them. -/
def toyObsPred : IProp GF := obsLedger toyObsR

instance toyObsPred_timeless : Timeless (toyObsPred (GF := GF)) := by
  unfold toyObsPred obsLedger obsFrag; infer_instance

/-! ## The guarantee -/

/-- **The guarantee**: the toy's trace predicate guarantees `traceReading`.  Beside the state
interpretation at `σ` and the events so far `es`, the two halves of the history agree, so the
predicate's history is `es`; `obsWf` parses `es`; and, if the third byte is among `es`, the
durable fact and the authority over the disk's image give the sector. -/
theorem guar_toyObsPred : ⊢@{IProp GF} toyObsPred ⊨ₜ traceReading := by
  refine Lantana.guar_stateEvents
    (fun σ es _ => EventsWellFormed es ∧ (thirdSent es → sectorWritten σ)) _ fun σ es tp => ?_
  rw [stateInterp_eq]
  unfold toyObsPred obsLedger toyObsR toyObsRAt obsInterp powerInterp
  iintro ⟨⟨⟨-, -, -, Hdisk⟩, ⟨%hwf, Ha⟩, -, -⟩, %h, Hf, %hp, Hd⟩
  ihave %he := obsAgree es h $$ [Ha Hf]
  · iframe Ha Hf
  subst he
  have hwf' := eventsWellFormed_of hwf.1 hp
  icases Hd with (%hn | #Hd)
  · ipureintro
    exact ⟨hwf', fun ht => absurd ht hn⟩
  · ihave %hw := sectorDone_sectorWritten σ $$ [Hdisk Hd]
    · iframe Hdisk
      unfold sectorDone
      iexact Hd
    ipureintro
    exact ⟨hwf', fun _ => hw⟩

/-! ## The trace invariant as an "always" formula -/

/-- **The trace invariant as an "always" formula.**  Where the trace predicate is the toy's,
the trace invariant registers as an "always" formula, which guarantees "always
`traceReading`".  The registration is a model update at the start of the run, so the formula
covers every position. -/
theorem traceAlways (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred) :
    obsInv ⊢@{IProp GF} |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ □ₛ traceReading) ∗ P := by
  iintro #Hinv
  have hg : ⊢@{IProp GF} MachFixedGS.obsPred (GF := GF) ⊨ₜ traceReading := by
    rw [heq]; exact guar_toyObsPred
  unfold obsInv
  imod Lantana.alwaysIGuar_register (E := ⊤) (N := obsN) (P := MachFixedGS.obsPred (GF := GF))
    (G := traceReading)
    (fun _ h => CoPset.subseteq_top _ h) $$ Hinv [] with #HA
  · inext
    iapply hg
  imodintro
  iexists (Lantana.alwaysIGuar obsN (MachFixedGS.obsPred (GF := GF)) traceReading)
  isplitl []
  · iapply Lantana.guar_alwaysIGuar
  · iexact HA

/-- **The global formula of the toy's trace specification**, in the form of the premise `HG` of
stage 2 of adequacy: given the eras' always formula, whose readings are the toy's, and the trace
invariant, whose predicate is the toy's, a model update to a formula that guarantees `toyG`.
The formula is the eras' always formula with the trace invariant registered as an "always"
formula. -/
theorem toyGlobal [MachGroupGS GF] (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred)
    (hR : erasReading (MachGroupGS.readings (GF := GF)) = erasReading (toyReadings (GF := GF))) :
    erasAlways ∗ obsInv ∗ crashInv ⊢@{IProp GF} |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ toyG) ∗ P := by
  iintro ⟨#Hea, #Hoinv, -⟩
  imod traceAlways heq $$ Hoinv with ⟨%P, #HP, HPo⟩
  imodintro
  iexists iprop(erasAlways ∗ P)
  isplitl []
  · have he : ⊢@{IProp GF} erasAlways ⊨ₜ □ₛ erasReading (toyReadings (GF := GF)) := by
      unfold erasAlways
      rw [hR]
      exact Lantana.guar_alwaysIGuar
    unfold toyG
    iapply Lantana.guar_sep $$ [] HP
    iapply he
  · iframe Hea HPo

end fixed

/-! ## The birth and the hooks, at the raw names

Stage 2 of adequacy takes the trace predicate on the raw names of the history and of the disk,
`toyObsPredAt γdisk γobs`, with its birth and its hooks.  The power hook and the hooks of the
user boundary keep the facts by `toyObsRAt_power` and `toyObsRAt_user`; the return path keeps
the history and hands the turn on. -/

section hooks
variable {GF : BundledGFunctors.{0}} [MachGpreS GF]

/-- The toy's trace predicate at the raw names: the client's half of the history at the name
`γobs`, and the facts at the disk's name `γdisk`. -/
def toyObsPredAt (γdisk γobs : GName) : IProp GF := obsLedgerAt (toyObsRAt γdisk) γobs

/-- **The birth**: from the client's half of the history at no event, the trace predicate.
`Cl` is the client's share of the birth's yield, which the predicate does not need. -/
theorem toyObsPredAt_birth (Cl : IProp GF) (γdisk γobs : GName) :
    Cl ∗ (γobs ↪VAR{.own (1 : Qp).half} ([] : List Obs)) ⊢@{IProp GF}
      |==> toyObsPredAt γdisk γobs :=
  obsLedgerAt_alloc_cl (toyObsRAt γdisk) γobs Cl
    ((sep_emp.2.trans (sep_mono_right (toyObsRAt_nil γdisk))).trans
      (sep_elim_right.trans BIUpdate.intro))

/-- **The power hook**: the history moves by the power event, which keeps the facts; a power-on
yields the trivial console claim, an empty turn, and the empty origin and registration
tickets, as the toy's other slots are. -/
theorem toyPowerHook (ndisk : Nat) (γdisk' γdisk γobs : GName) (h : List Obs) (on : Bool)
    (dk : Nat → BitVec 8) (hs : traceShape h on) :
    diskImgAuthSized γdisk' ndisk dk ∗ ▷ toyObsPredAt γdisk γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (diskImgAuthSized γdisk' ndisk dk ∗ ▷ toyObsPredAt γdisk γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} (h ++ [powerEv on])) ∗
        (if on then iprop(emp)
         else iprop(consResTriv (obsBoots h + 1) [] ⟨[], [], [], none⟩ ∗ iprop(emp) ∗
           iprop(emp) ∗ iprop(emp)))) :=
  powerHook_emp on _ _ _ _ _ _
    (obsLedgerAt_step (toyObsRAt γdisk) consResTriv (fun _ => iprop(emp))
      (fun h on _ _ => by
        iintro HR
        ihave HR := (toyObsRAt_power γdisk h on) $$ HR
        imodintro
        iframe HR
        cases on
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl []
          · unfold consResTriv; itrivial
          · iempintro
        · simp only [↓reduceIte]; iempintro)
      ndisk γdisk' γobs h on dk hs)

/-- **The return path**: at the power-on's second step the history does not move, and the turn
goes back as it came. -/
theorem toyBack (T : IProp GF) (γdisk γobs : GName) (h : List Obs) :
    ▷ toyObsPredAt γdisk γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [Obs.powerOn])) ∗ T
      ⊢@{IProp GF}
      |==> ◇ (▷ toyObsPredAt γdisk γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} (h ++ [Obs.powerOn])) ∗ T) :=
  backId _ _ _

/-- **The user-exit hook**: the history moves by the exit, which keeps the facts, and the exit
mints empty claims.  The toy never leaves user mode, as it never enters it. -/
theorem toyUserExit (γdisk γobs : GName) (h : List Obs) (e : Obs) (he : isUExit e = true) :
    ▷ toyObsPredAt γdisk γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (▷ toyObsPredAt γdisk γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [e])) ∗
        iprop(emp) ∗ iprop(emp)) :=
  uexitHook_emp _ _ _
    (obsLedgerAt_uexit (toyObsRAt γdisk)
      (fun h e he => (toyObsRAt_user γdisk h [e]
        (fun e' he' => by
          rw [List.mem_singleton.mp he']
          exact isUser_of_uexit he)).trans BIUpdate.intro)
      γobs h e he)

/-- **The user-entry hook**: the history moves by the entry, which keeps the facts, and the
claim and the evidence handed to it are dropped. -/
theorem toyUserEnter (Cl Ev : IProp GF) (γdisk γobs : GName) (h : List Obs) (e : Obs)
    (he : isUEnter e = true) :
    Cl ∗ Ev ∗ ▷ toyObsPredAt γdisk γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (▷ toyObsPredAt γdisk γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [e]))) :=
  uenterHook_drop Cl Ev _ _ _
    (obsLedgerAt_userP (toyObsRAt γdisk) (fun _ e => isUEnter e = true)
      (fun h e he => (toyObsRAt_user γdisk h [e]
        (fun e' he' => by
          rw [List.mem_singleton.mp he']
          exact isUser_of_uenter he)).trans BIUpdate.intro)
      γobs h e he)

/-- The record's trace predicate is the toy's: at the record literal of stage 2, with the trace
predicate at the raw names, the record's `obsPred` is `toyObsPred` at that record.  This is the
premise `heq` of `traceAlways` and `toyGlobal` where the premise `HG` of stage 2 uses them. -/
theorem toyObsPred_bootFixedGS (M : Lantana.ModelGS Fairness.Idx GF)
    (T : Lantana.TemporalGS Expr GState Obs GF) (L : LedgerGS GF)
    (γgen γstart γreg γdisk : GName) (ndisk : Nat) (γswap : GName) (Pcp : IProp GF)
    (Tkp : Nat → IProp GF) (Hkp : Nat → IProp GF → IProp GF) (γobs γhist : GName)
    (Tg : List Obs → IProp GF) (HTg : ∀ h, Persistent (Tg h)) (HTgt : ∀ h, Timeless (Tg h))
    (Kc : IProp GF) (HKc : Persistent Kc) (HKct : Timeless Kc)
    (Cres : Nat → List Obs → ConsHist → IProp GF) (HCrest : ∀ k h H, Timeless (Cres k h H))
    (Wd : Nat → IProp GF) (HWd : ∀ k, Persistent (Wd k)) (HWdt : ∀ k, Timeless (Wd k))
    (Rw : Nat → IProp GF) (HRw : ∀ k, Persistent (Rw k)) (HRwt : ∀ k, Timeless (Rw k))
    (Uf : Option (Nat × Obs) → Obs → Prop)
    (Ucr : Nat → IProp GF) (Ucx : Nat → Obs → IProp GF) (Uco : IProp GF)
    (Ue : Option (Nat × Obs) → Obs → IProp GF) (HUe : ∀ ox e, Persistent (Ue ox e))
    (Uet : Nat → IProp GF) (Uea : Nat → List GName → IProp GF)
    (HUea : ∀ k ns, Persistent (Uea k ns)) (γpow : GName) :
    @MachFixedGS.obsPred GF (bootFixedGS M T L γgen γstart γreg γdisk ndisk γswap Pcp Tkp Hkp
      γobs (toyObsPredAt γdisk γobs) γhist Tg HTg HTgt Kc HKc HKct Cres HCrest Wd HWd HWdt Rw HRw
      HRwt Uf Ucr Ucx Uco Ue HUe Uet Uea HUea γpow) =
    @toyObsPred GF (bootFixedGS M T L γgen γstart γreg γdisk ndisk γswap Pcp Tkp Hkp
      γobs (toyObsPredAt γdisk γobs) γhist Tg HTg HTgt Kc HKc HKct Cres HCrest Wd HWd HWdt Rw HRw
      HRwt Uf Ucr Ucx Uco Ue HUe Uet Uea HUea γpow) := rfl

end hooks

end MachToy
