/-
MachToy: the toy's two UARTs and its interrupt controller are safe for ever.

Each of the three devices runs its own program for ever, and nobody drives the second UART or
the interrupt controller (the PLIC).  So each device's invariant holds the device's half of its
mirror and nothing else.  A device's mirror is a ghost variable in two halves that follows its
state: the state interpretation holds one half and the invariant the other.

A UART's program is local: it never writes the bus and never drives a pin.  So its root thread
is safe by the generic rule for a local device (`wpDev_localO`, `MachCSL/WpDev.lean`), given a
step permit.  A step permit is the client's consent to a device's move, with the history of
events in hand: a UART's arms emit events, and the history is shared with the client's trace
predicate.  The PLIC drives the harts' interrupt pins, so the local rule does not fit it.  Its
root thread is safe by the rule for a pin-driving device (`wpDev_wireR`, `MachCSL/WpWire.lean`),
which takes the pins' invariant instead of a permit.

The first UART also takes the two bytes that hart 0 stores to its transmit register.  A store
to that register is defined in every state of the UART, so the same invariant gives the
store's premise (`uart0_thr_au`), and the toy's two `sb` instructions step with it.

The trace predicate is the trivial one here.  The step permit is a premise of the UARTs'
safety theorem (`uart_safe`), and one lemma gives it for the trivial predicate
(`stepPermit_triv`).  A later task pins the first UART's bytes.  It replaces that lemma for both
ports, and the first UART's invariant.  It keeps the programs' shapes, the PLIC's proof and the
general form of the store (`uart_thr_au`).

The theorems are stated on `wpDev`.  The generic rules give the bare weakest precondition of a
device thread under the generation's certificate, and `wpDev_of_cert` turns that into `wpDev`.
-/
import MachCSL.WpWire
import MachCSL.SmodeDevDefs
import MachToy.RulesCheck

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std MachCSL
open LeanRV64D LeanRV64D.Functions

/-! ## The devices' moves -/

/-- A UART's own moves: the transmit arm drains a byte, or the receive arm takes a byte from
outside.  They are the two arms of `Uart.body` that move the state. -/
def uartMove (i : UartId) (u u' : UartState) (os : List DevObs) : Prop :=
  Uart.txArm i u = some (u', os) ∨ ∃ b, Uart.rxArm i b u = some (u', os)

/-- A UART's program is local and moves by its arms. -/
theorem uart_localO (i : UartId) : DevSig.LocalO (.uart i) (uartMove i) := by
  refine ⟨?_, fun t => nomatch t⟩
  show DevM.LocalO (uartMove i) (Uart.body i)
  unfold Uart.body DevM.chooseLt DevM.chooseByte DevM.choose DevM.step DevM.lift
  simp only [bind, DevM.bind, Pure.pure]
  refine DevM.LocalO.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ => nofun) (fun _ h => nomatch h)
    fun r => ?_
  split
  · exact DevM.LocalO.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ => nofun)
      (fun g h s s' os hg => by cases h; exact Or.inl hg) fun _ => DevM.LocalO.pure ()
  split
  · refine DevM.LocalO.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ => nofun) (fun _ h => nomatch h)
      fun b => ?_
    exact DevM.LocalO.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ => nofun)
      (fun g h s s' os hg => by cases h; exact Or.inr ⟨b, hg⟩) fun _ => DevM.LocalO.pure ()
  · exact DevM.LocalO.pure ()

/-- The PLIC's program never writes the bus.  It drives pins, so it is not local.  Its moves
are unconstrained here, since the PLIC's invariant says nothing of its state. -/
theorem plic_wireR : DevSig.WireR .plic (fun _ _ => True) := by
  refine ⟨?_, fun t => nomatch t⟩
  show DevM.WireR (fun _ _ => True) Plic.body
  unfold Plic.body DevM.chooseLt DevM.chooseBool DevM.choose DevM.sample DevM.modify DevM.step
    DevM.get DevM.setPin DevM.lift
  simp only [bind, DevM.bind, Pure.pure]
  refine DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial) fun k => ?_
  split
  · -- the gateway: sample a source, latch it
    refine DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial) fun src => ?_
    refine DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial) fun lvl => ?_
    split
    · exact DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial)
        fun _ => DevM.WireR.pure ()
    · exact DevM.WireR.pure ()
  · -- the wire: drive one hart's external-interrupt pin
    refine DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial) fun c => ?_
    refine DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial) fun mm => ?_
    refine DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial) fun p => ?_
    exact DevM.WireR.op _ _ (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => trivial)
      fun _ => DevM.WireR.pure ()

/-- A store of one byte to a UART's offset 0 is defined in every state: it is the divisor
latch's low byte or the transmit register, and a full transmit FIFO drops the byte. -/
theorem uart_writeN_thr_isSome (u : UartState) (w : BitVec (8 * 1)) :
    (Uart.writeN u 0 1 w).isSome := by
  unfold Uart.writeN Uart.write
  simp only [true_or, ite_true]
  split
  · rfl
  · split <;> rfl

/-! ## The invariants' namespaces -/

/-- Port `i`'s invariant's namespace. -/
def uartN : UartId → Namespace
  | .uart0 => ndot nroot "toyuart0"
  | .uart1 => ndot nroot "toyuart1"

/-- The PLIC's invariant's namespace. -/
def plicN : Namespace := ndot nroot "toyplic"

theorem plicN_wireN : plicN ## wireN := ndot_ne_disjoint nroot (by decide)

/-- The trace invariant may be opened inside a port's invariant. -/
theorem obsN_uartN (i : UartId) : (↑obsN : CoPset) ⊆ ⊤ \ ↑(uartN i) := by
  have hd : (↑obsN : CoPset) ## ↑(uartN i) := by
    cases i
    · exact ndot_ne_disjoint nroot (by decide)
    · exact ndot_ne_disjoint nroot (by decide)
  intro p hp
  rw [CoPset.in_diff]
  exact ⟨CoPset.subseteq_top p hp, fun hc => hd p ⟨hp, hc⟩⟩

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## From the generic rules to `wpDev` -/

/-- A device thread is safe at the ambient generation if its bare weakest precondition
follows from the generation's certificate.  This is `wpDev`'s definition read backwards, and
the one place this file reads it. -/
theorem wpDev_of_cert (d : DevId) (tid : TaskId) (m : DevProg d) :
    (genCert -∗ devWP (genId (GF := GF)) d tid m) ⊢@{IProp GF} wpDev d tid m := by
  unfold wpDev
  iintro H
  iexact H

/-! ## The invariants -/

/-- A device's invariant is an invariant, so it is persistent. -/
instance devInvR_persistent (N : Namespace) (d : DevId) (R : DevSt d → IProp GF) :
    Persistent (devInvR (GF := GF) N d R) := by
  unfold devInvR; infer_instance

/-- Port `i`'s invariant: its half of the mirror, at some state. -/
def uartInv (i : UartId) : IProp GF := devInvR (uartN i) (.uart i) (fun _ => iprop(emp))

instance uartInv_persistent (i : UartId) : Persistent (uartInv (GF := GF) i) := by
  unfold uartInv devInvR; infer_instance

/-- The PLIC's invariant: its half of the mirror, at some state. -/
def plicInv : IProp GF := devInvR plicN .plic (fun _ => iprop(emp))

instance plicInv_persistent : Persistent (plicInv (GF := GF)) := by
  unfold plicInv devInvR; infer_instance

/-! ## The step permits -/

/-- The step permit of the trivial trace predicate, at any device whose invariant holds
nothing beside the mirror.  The trivial predicate holds the client's half of the history and
nothing about it, so the client moves its half by the step's events. -/
theorem stepPermit_triv (N : Namespace) (d : DevId)
    (rel : DevSt d → DevSt d → List DevObs → Prop) (hN : (↑obsN : CoPset) ⊆ ⊤ \ ↑N)
    (heq : MachFixedGS.obsPred (GF := GF) = obsPredTriv) :
    obsInv ⊢@{IProp GF} devStepPermit N d rel (fun _ => iprop(emp)) := by
  unfold devStepPermit
  iintro #Hoinv !> %h %ds %s' %os %_ _ Ha
  unfold obsInv
  rw [heq]
  imod (inv_acc_timeless (E := ⊤ \ ↑N) (N := obsN) (P := obsPredTriv (GF := GF)) hN)
    $$ Hoinv with ⟨HP, Hclose⟩
  unfold obsPredTriv
  icases HP with ⟨%h', Hfrag⟩
  ihave %he := obsAgree h h' $$ [Ha Hfrag]
  · iframe Ha Hfrag
  subst he
  imod obsUpdate h (h ++ os.map Obs.dev) (List.prefix_append _ _) $$ [Ha Hfrag] with ⟨Ha, Hfrag⟩
  · iframe Ha Hfrag
  imod Hclose $$ [Hfrag]
  · iexists (h ++ os.map Obs.dev)
    iexact Hfrag
  imodintro
  iframe Ha

/-! ## The root threads -/

/-- Port `i`'s root thread is safe under an invariant that holds the mirror beside `R`, given
the client's step permit at `R`. -/
theorem uart_safe (i : UartId) (R : DevSt (.uart i) → IProp GF) [∀ u, Timeless (R u)] :
    devInvR (uartN i) (.uart i) R ∗ devStepPermit (uartN i) (.uart i) (uartMove i) R ⊢@{IProp GF}
      wpDev (.uart i) rootTask (DevM.pure ()) := by
  iintro ⟨#Hinv, #Hperm⟩
  iapply wpDev_of_cert
  iintro #Hcert
  ihave H := wpDev_localO (uartN i) (.uart i) (uartMove i) R (uart_localO i)
    $$ [Hinv Hperm Hcert]
  · iframe Hinv Hperm Hcert
  iapply H $$ %rootTask %(DevM.pure ()) %(DevM.LocalO.pure ())

/-- Port `i`'s root thread is safe under its invariant and the trace invariant, for the
trivial trace predicate. -/
theorem uart_safe_triv (i : UartId) (heq : MachFixedGS.obsPred (GF := GF) = obsPredTriv) :
    uartInv i ∗ obsInv ⊢@{IProp GF} wpDev (.uart i) rootTask (DevM.pure ()) := by
  iintro ⟨#Hinv, #Hoinv⟩
  ihave #Hperm := stepPermit_triv (uartN i) (.uart i) (uartMove i) (obsN_uartN i) heq $$ Hoinv
  unfold uartInv
  iapply uart_safe i (fun _ => iprop(emp))
  iframe Hinv Hperm

/-- The PLIC's root thread is safe under its invariant and the pins' invariant. -/
theorem plic_safe : plicInv ∗ wireInv ⊢@{IProp GF} wpDev .plic rootTask (DevM.pure ()) := by
  iintro ⟨#Hinv, #Hw⟩
  iapply wpDev_of_cert
  iintro #Hcert
  unfold plicInv
  ihave H := wpDev_wireR plicN .plic devSilent_plic (fun _ _ => True) (fun _ => iprop(emp))
    plic_wireR (fun _ _ _ => by iintro H; imodintro; iexact H) plicN_wireN $$ [Hinv Hw Hcert]
  · iframe Hinv Hw Hcert
  iapply H $$ %rootTask %(DevM.pure ()) %(DevM.WireR.pure ())

/-! ## A hart's store to the first UART -/

/-- A store of one byte to port `i`'s offset 0, under an invariant that holds the mirror
beside `R`.  The caller moves `R` across the store and gets `Ψ`. -/
theorem uart_thr_au (i : UartId) (R : DevSt (.uart i) → IProp GF) [∀ u, Timeless (R u)]
    (w : BitVec (8 * 1)) (Ψ : IProp GF) :
    devInvR (uartN i) (.uart i) R ∗
      (∀ (u : UartState) (u' : UartState), ⌜Uart.writeN u 0 1 w = some u'⌝ -∗ R u ==∗ R u' ∗ Ψ)
      ⊢@{IProp GF}
      devWriteAU (.uart i) 0 1 w Ψ := by
  unfold devInvR devWriteAU
  iintro ⟨#Hinv, Hstep⟩
  iinv Hinv with Hbody Hclose
  icases Hbody with ⟨%u, >Hfrag, >HR⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  iexists u
  iframe Hfrag
  isplit
  · ipureintro; exact uart_writeN_thr_isSome u w
  inext
  iintro %u' %hwr Hfrag
  imod Hmask
  imod Hstep $$ %u %u' %hwr HR with ⟨HR, HΨ⟩
  imod Hclose $$ [Hfrag HR]
  · inext
    iexists u'
    iframe Hfrag HR
  imodintro
  iexact HΨ

/-- A hart may store any byte to the first UART's transmit register under the port's
invariant: the premise of `wp_m_sb_dev` at the toy's `sb t2, 0(t3)`. -/
theorem uart0_thr_au (w : BitVec (8 * 1)) (Ψ : IProp GF) :
    uartInv .uart0 ∗ Ψ ⊢@{IProp GF} devWriteAU (.uart .uart0) 0 1 w Ψ := by
  iintro ⟨#Hinv, HΨ⟩
  unfold uartInv
  iapply uart_thr_au .uart0 (fun _ => iprop(emp)) w Ψ
  iframe Hinv
  iintro %u %u' %_ HR
  imodintro
  iframe HR HΨ

/-- `sb t2, 0(t3)` at `80000024` steps under the first UART's invariant. -/
theorem step_sbA [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) :
    toyText (GF := GF) ∗ uartInv .uart0 ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗
    pcIs cpu pcSbA ∗ ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu pcLiB -∗ ctxTok cpu curCtx -∗
        gpr cpu 28#5 (DFrac.own 1) uartAddr -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  iintro ⟨#Ht, #Hinv, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HΦ⟩
  iapply check_sbA cpu dq z v iprop(emp)
  iframe Ht HmConf Hclock Hpc Htok Hrs1 Hrs2
  isplitr [HΦ]
  · iapply uart0_thr_au
    iframe Hinv
  · inext
    iintro HmConf Hclock Hpc Htok Hrs1 Hrs2 _
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2

/-- `sb t2, 0(t3)` at `8000002c` steps under the first UART's invariant. -/
theorem step_sbB [CurCtx] (cpu : CPU) (dq : DFrac) (z : BootGarb) (v : BitVec 64) :
    toyText (GF := GF) ∗ uartInv .uart0 ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗
    pcIs cpu pcSbB ∗ ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu pcLiOne -∗ ctxTok cpu curCtx -∗
        gpr cpu 28#5 (DFrac.own 1) uartAddr -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  iintro ⟨#Ht, #Hinv, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HΦ⟩
  iapply check_sbB cpu dq z v iprop(emp)
  iframe Ht HmConf Hclock Hpc Htok Hrs1 Hrs2
  isplitr [HΦ]
  · iapply uart0_thr_au
    iframe Hinv
  · inext
    iintro HmConf Hclock Hpc Htok Hrs1 Hrs2 _
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2

/-! ## The set-up at power-on -/

/-- Port `i`'s invariant, from its half of the mirror at any state. -/
theorem uartInv_alloc (i : UartId) (u : DevSt (.uart i)) (E : CoPset) :
    devFrag (.uart i) u ⊢@{IProp GF} |={E}=> uartInv i := by
  iintro Hfrag
  unfold uartInv devInvR
  iapply inv_alloc (uartN i) E _
  inext
  iexists u
  iframe Hfrag

/-- The PLIC's invariant, from its half of the mirror at any state. -/
theorem plicInv_alloc (p : DevSt .plic) (E : CoPset) :
    devFrag .plic p ⊢@{IProp GF} |={E}=> plicInv := by
  iintro Hfrag
  unfold plicInv devInvR
  iapply inv_alloc plicN E _
  inext
  iexists p
  iframe Hfrag

/-- A power-on resets every device, so its mirrors come at the reset states: both UARTs at
`Uart.reset`, the PLIC at `Plic.reset`.  The disk keeps its own state. -/
theorem devFrags_reset (ds : DevStates) :
    ([∗list] d ∈ DevId.all, devFrag d (ds.reset.st d)) ⊢@{IProp GF}
      devFrag (.uart .uart0) Uart.reset ∗ devFrag (.uart .uart1) Uart.reset ∗
      devFrag .plic Plic.reset ∗ devFrag .virtio (ds.reset.st .virtio) := by
  have e0 : ds.reset.st (.uart .uart0) = Uart.reset := rfl
  have e1 : ds.reset.st (.uart .uart1) = Uart.reset := rfl
  have ep : ds.reset.st .plic = Plic.reset := rfl
  iintro H
  simp only [DevId.all]
  icases H with ⟨H0, H1, Hp, Hv, -⟩
  rw [e0, e1, ep]
  iframe H0 H1 Hp Hv

/-- The three devices' set-up at power-on, for the trivial trace predicate: from each device's
half of its mirror at its reset state, the pins' invariant and the trace invariant, the three
invariants and the three root threads' safety. -/
theorem devices_setup (E : CoPset) (heq : MachFixedGS.obsPred (GF := GF) = obsPredTriv) :
    devFrag (.uart .uart0) Uart.reset ∗ devFrag (.uart .uart1) Uart.reset ∗
      devFrag .plic Plic.reset ∗ wireInv ∗ obsInv ⊢@{IProp GF} |={E}=>
      uartInv .uart0 ∗ uartInv .uart1 ∗ plicInv ∗
      wpDev (.uart .uart0) rootTask (DevM.pure ()) ∗ wpDev (.uart .uart1) rootTask (DevM.pure ()) ∗
      wpDev .plic rootTask (DevM.pure ()) := by
  iintro ⟨H0, H1, Hp, #Hw, #Hoinv⟩
  imod uartInv_alloc .uart0 Uart.reset E $$ H0 with #Hi0
  imod uartInv_alloc .uart1 Uart.reset E $$ H1 with #Hi1
  imod plicInv_alloc Plic.reset E $$ Hp with #Hip
  imodintro
  iframe Hi0 Hi1 Hip
  isplitl []
  · iapply uart_safe_triv .uart0 heq
    iframe Hi0 Hoinv
  isplitl []
  · iapply uart_safe_triv .uart1 heq
    iframe Hi1 Hoinv
  · iapply plic_safe
    iframe Hip Hw

end

end MachToy
