/-
MachToy: the first UART with pinned bytes (task U3).

The first UART's invariant pins the bytes it may hold and send.  Beside the device's half of its
mirror, it holds half of a counter of the bytes the primary has stored in this era; the primary
holds the other half.  At the count `k` the state is pinned (`UartPinned k`): loopback is off,
the divisor latch is closed, and the bytes on the wire followed by the queue are the first `k`
bytes of `0x41, 0x42, 0x43`.  Once the count is 3, so that `0x43` is among them, the invariant
also holds the durable fact `sectorDone`.  The invariant is `uartPinInv`.

Only the holder of the counter's other half may store to the transmit register, and only the
next byte.  A store moves the state, and the invariant must hold at the new state.  There the
pinned facts hold only if the store queued the next byte and the count moved, and the count moves
only with both halves (`uart0_byte_au`).  For the same reason no store may clear the queue, set
loopback or open the divisor latch.  The pinned facts do not mention the interrupt-enable and
scratch registers, the receive queue or the transmit latch, so stores to the first two and reads
stay possible; the toy makes none.

The root thread's arms keep the pinned facts: the transmit arm moves a byte from the queue to the
wire, since loopback is off, and the receive arm touches neither (`pinned_move`).  Its step
permit keeps the trace predicate of `MachToy.TracePred` (`stepPermit_pinned`).  The open era's
bytes on the wire are the wire's (`devStepPermit` hands that over), a prefix of `0x41, 0x42, 0x43`
by the pinned facts.  An arm that sends `0x43` runs at the count 3, where the invariant holds
the durable fact, and hands it to the trace predicate.  The second UART keeps its trivial
invariant; its events are on its own port and do not touch the first UART's bytes
(`stepPermit_uart1`).

The primary's three stores are accessors in the form that `wp_m_sb_dev` takes (`devWriteAU`).
The store of byte `j` moves the count from `j` to `j + 1`; the third asks for `sectorDone`, and
so gives the third byte's accessor `thirdAU` of `MachToy/Driver.lean` (`uart0_third_au`).  The
pinned forms stand beside the trivial ones of `MachToy/Devices.lean`, which stay.
-/
import MachToy.Devices
import MachToy.Driver
import MachToy.TracePred

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std MachCSL
open LeanRV64D LeanRV64D.Functions

/-! ## The pinned state -/

/-- The first UART's state `u` pinned at the count `k` of the bytes the primary has stored:
`k` is at most 3, loopback is off, the divisor latch is closed, and the bytes on the wire
followed by the queue are the first `k` bytes of `0x41, 0x42, 0x43`. -/
structure UartPinned (k : Nat) (u : UartState) : Prop where
  le : k ≤ 3
  loop : Uart.loopback u = false
  dlab : Uart.dlab u = false
  bytes : u.wire ++ u.tx = toyBytes.take k

/-- A power-on's reset state is pinned at no byte. -/
theorem pinned_reset : UartPinned 0 Uart.reset := ⟨by decide, rfl, rfl, rfl⟩

/-- The root thread's arms keep the pinned facts: the transmit arm moves the queue's head to the
wire, since loopback is off; the receive arm touches neither. -/
theorem pinned_move {k : Nat} {u u' : UartState} {os : List DevObs} (hp : UartPinned k u)
    (hm : uartMove .uart0 u u' os) : UartPinned k u' := by
  rcases hm with h | ⟨b, h⟩
  · unfold Uart.txArm Uart.txPop at h
    cases htx : u.tx with
    | nil =>
      rw [htx] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hp
    | cons c tx' =>
      rw [htx] at h
      simp only [hp.loop, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      refine ⟨hp.le, hp.loop, hp.dlab, ?_⟩
      have hb := hp.bytes
      rw [htx] at hb
      simpa using hb
  · unfold Uart.rxArm at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨hp.le, hp.loop, hp.dlab, hp.bytes⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hp

/-- The queue holds fewer than 16 bytes where the state is pinned. -/
theorem pinned_tx_length {k : Nat} {u : UartState} (hp : UartPinned k u) :
    u.tx.length < Uart.fifoDepth := by
  have h := congrArg List.length hp.bytes
  rw [List.length_append, List.length_take] at h
  have : toyBytes.length = 3 := rfl
  unfold Uart.fifoDepth
  omega

/-- A store of the next byte `b` to the transmit register moves the pinned facts from the count
`k` to `k + 1`. -/
theorem pinned_write {k : Nat} {u u' : UartState} {w : BitVec (8 * 1)} {b : BitVec 8}
    (hp : UartPinned k u) (hk : toyBytes[k]? = some b) (hb : BitVec.extractLsb' 0 8 w = b)
    (hw : Uart.writeN u 0 1 w = some u') : UartPinned (k + 1) u' := by
  have hk3 : k < 3 := (List.getElem?_eq_some_iff.mp hk).1
  have htx := pinned_tx_length hp
  unfold Uart.writeN Uart.write at hw
  simp only [true_or, ite_true, hp.dlab, Bool.false_eq_true, ite_false, htx, hb,
    Option.some.injEq] at hw
  rw [← hw]
  refine ⟨by omega, hp.loop, hp.dlab, ?_⟩
  show u.wire ++ (u.tx ++ [b]) = toyBytes.take (k + 1)
  rw [← List.append_assoc, hp.bytes, List.take_add_one, hk]
  rfl

/-- Where the state is pinned at `k`, the wire is a prefix of `0x41, 0x42, 0x43`. -/
theorem pinned_wire_prefix {k : Nat} {u : UartState} (hp : UartPinned k u) :
    u.wire <+: toyBytes := by
  have h : u.wire <+: toyBytes.take k := hp.bytes ▸ List.prefix_append _ _
  exact h.trans (List.take_prefix _ _)

/-- Where the state is pinned at `k` and `0x43` is on the wire, `k` is 3. -/
theorem pinned_third {k : Nat} {u : UartState} (hp : UartPinned k u)
    (ht : thirdByte ∈ u.wire) : ¬ k < 3 := by
  intro hk
  have hm : thirdByte ∈ toyBytes.take k := hp.bytes ▸ List.mem_append_left _ ht
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> revert hm <;> decide

/-- The first UART's output events on the second UART's port are none. -/
theorem devObsOut_uart0_of_uart1 (os : List DevObs) (h : ∀ o ∈ os, o.port = .uart1) :
    devObsOut .uart0 os = [] := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have ho := h o (List.mem_cons_self ..)
    have ih' := ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    cases o with
    | uartOut j b =>
      have : j = .uart1 := ho
      subst this
      simp [devObsOut, ih']
    | uartIn j b => simp [devObsOut, ih']

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The invariant -/

/-- Half of the counter of the bytes the primary has stored in this era, at `k`. -/
def uartCnt (γ : GName) (k : Nat) : IProp GF :=
  MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat k)

instance uartCnt_timeless (γ : GName) (k : Nat) : Timeless (uartCnt (GF := GF) γ k) := by
  unfold uartCnt; infer_instance

/-- What the first UART's invariant holds beside its half of the mirror, at the state `u`: half
of the counter at some `k`, the state pinned at `k`, and, at the count 3, the durable fact. -/
def uartPinR (γ : GName) (u : DevSt (.uart .uart0)) : IProp GF :=
  iprop(∃ k : Nat, uartCnt γ k ∗ ⌜UartPinned k u⌝ ∗ (⌜k < 3⌝ ∨ sectorDone))

instance uartPinR_timeless (γ : GName) (u : DevSt (.uart .uart0)) :
    Timeless (uartPinR (GF := GF) γ u) := by
  unfold uartPinR; infer_instance

/-- **The first UART's invariant with pinned bytes.** -/
def uartPinInv (γ : GName) : IProp GF := devInvR (uartN .uart0) (.uart .uart0) (uartPinR γ)

instance uartPinInv_persistent (γ : GName) : Persistent (uartPinInv (GF := GF) γ) := by
  unfold uartPinInv devInvR; infer_instance

/-! ## The step permits -/

/-- **The pinned UART's step permit**: where the trace predicate is the toy's, an arm of the
first UART's root thread keeps it.  The predicate's history is the events so far; the open era's
bytes with the arm's are the wire after the arm, a prefix of `0x41, 0x42, 0x43` by the pinned
facts; and if the arm sends `0x43`, the count is 3 and the invariant's durable fact goes to the
predicate. -/
theorem stepPermit_pinned (γ : GName) (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred) :
    obsInv ⊢@{IProp GF} devStepPermit (uartN .uart0) (.uart .uart0) (uartMove .uart0) (uartPinR γ) := by
  unfold devStepPermit
  iintro #Hoinv !> %h %ds %s' %os %⟨hrel, hok, hs, hwire, -, -⟩ HR Ha
  unfold obsInv
  rw [heq]
  imod (inv_acc_timeless (E := ⊤ \ ↑(uartN .uart0)) (N := obsN) (P := toyObsPred (GF := GF))
    (obsN_uartN .uart0)) $$ Hoinv with ⟨HP, Hclose⟩
  unfold toyObsPred obsLedger toyObsR toyObsRAt
  icases HP with ⟨%h', Hfrag, %hep, Hd⟩
  ihave %he := obsAgree h h' $$ [Ha Hfrag]
  · iframe Ha Hfrag
  subst he
  unfold uartPinR
  icases HR with ⟨%k, Hc, %hp, #Hk⟩
  have hp' : UartPinned k s' := pinned_move hp hrel
  obtain ⟨-, hw', -⟩ := hok
  -- the open era's bytes after the arm are the wire after it
  have hnew : obsWire .uart0 (openSeg h ++ os.map Obs.dev) <+: toyBytes := by
    rw [obsWire_app, obsWire_map_dev, hwire .uart0]
    show UartState.wire (ds.st (.uart .uart0)) ++ devObsOut .uart0 os <+: toyBytes
    rw [← hw']
    exact pinned_wire_prefix hp'
  have hep' : ErasPinned (h ++ os.map Obs.dev) :=
    erasPinned_io _ hs (isIo_map_dev os) hep hnew
  imod obsUpdate h (h ++ os.map Obs.dev) (List.prefix_append _ _) $$ [Ha Hfrag] with ⟨Ha, Hfrag⟩
  · iframe Ha Hfrag
  by_cases ht : thirdSent (h ++ os.map Obs.dev)
  · -- the third byte is sent: the durable fact, from the predicate or from the invariant
    ihave #Hdone : sectorDone (GF := GF) $$ [Hd Hk]
    · rcases (thirdSent_append h _).mp ht with ho | hn
      · icases Hd with (%hn | #Hd)
        · exact absurd ho hn
        · unfold sectorDone; iexact Hd
      · have hn' : thirdByte ∈ UartState.wire s' := by
          rw [hw']
          rw [obsWire_map_dev] at hn
          exact List.mem_append_right _ hn
        icases Hk with (%hk | #Hk)
        · exact absurd hk (pinned_third hp' hn')
        · iexact Hk
    imod Hclose $$ [Hfrag]
    · iexists (h ++ os.map Obs.dev)
      iframe Hfrag
      isplit
      · ipureintro; exact hep'
      · iright; unfold sectorDone; iexact Hdone
    imodintro
    iframe Ha
    iexists k
    iframe Hc
    isplit
    · ipureintro; exact hp'
    · iright; iexact Hdone
  · imod Hclose $$ [Hfrag]
    · iexists (h ++ os.map Obs.dev)
      iframe Hfrag
      isplit
      · ipureintro; exact hep'
      · ileft; ipureintro; exact ht
    imodintro
    iframe Ha
    iexists k
    iframe Hc Hk
    ipureintro
    exact hp'

/-- **The second UART's step permit** under the toy's trace predicate: its events are on its
own port, so the open era's bytes of the first UART do not move. -/
theorem stepPermit_uart1 (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred) :
    obsInv ⊢@{IProp GF}
      devStepPermit (uartN .uart1) (.uart .uart1) (uartMove .uart1) (fun _ => iprop(emp)) := by
  unfold devStepPermit
  iintro #Hoinv !> %h %ds %s' %os %⟨-, hok, hs, -, -, -⟩ _ Ha
  unfold obsInv
  rw [heq]
  imod (inv_acc_timeless (E := ⊤ \ ↑(uartN .uart1)) (N := obsN) (P := toyObsPred (GF := GF))
    (obsN_uartN .uart1)) $$ Hoinv with ⟨HP, Hclose⟩
  unfold toyObsPred obsLedger toyObsR toyObsRAt
  icases HP with ⟨%h', Hfrag, %hep, Hd⟩
  ihave %he := obsAgree h h' $$ [Ha Hfrag]
  · iframe Ha Hfrag
  subst he
  obtain ⟨hport, -, -⟩ := hok
  have hout : obsWire .uart0 (os.map Obs.dev) = [] := by
    rw [obsWire_map_dev]
    exact devObsOut_uart0_of_uart1 os hport
  have hnew : obsWire .uart0 (openSeg h ++ os.map Obs.dev) <+: toyBytes := by
    rw [obsWire_app, hout, List.append_nil]
    exact hep _ (openSeg_mem_cyclesOf hs)
  have hep' : ErasPinned (h ++ os.map Obs.dev) :=
    erasPinned_io _ hs (isIo_map_dev os) hep hnew
  imod obsUpdate h (h ++ os.map Obs.dev) (List.prefix_append _ _) $$ [Ha Hfrag] with ⟨Ha, Hfrag⟩
  · iframe Ha Hfrag
  imod Hclose $$ [Hfrag Hd]
  · iexists (h ++ os.map Obs.dev)
    iframe Hfrag
    isplit
    · ipureintro; exact hep'
    · rw [thirdSent_append, hout]
      icases Hd with (%hn | #Hd)
      · ileft; ipureintro; simpa using hn
      · iright; iexact Hd
  imodintro
  iframe Ha

/-! ## The root threads -/

/-- **The first UART's root thread is safe** under its pinned invariant and the trace invariant,
for the toy's trace predicate. -/
theorem uart0_safe_pinned (γ : GName) (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred) :
    uartPinInv γ ∗ obsInv ⊢@{IProp GF} wpDev (.uart .uart0) rootTask (DevM.pure ()) := by
  iintro ⟨#Hinv, #Hoinv⟩
  ihave #Hperm := stepPermit_pinned γ heq $$ Hoinv
  unfold uartPinInv
  iapply uart_safe .uart0 (uartPinR γ)
  iframe Hinv Hperm

/-- The second UART's root thread is safe under its trivial invariant and the trace invariant,
for the toy's trace predicate. -/
theorem uart1_safe_toy (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred) :
    uartInv .uart1 ∗ obsInv ⊢@{IProp GF} wpDev (.uart .uart1) rootTask (DevM.pure ()) := by
  iintro ⟨#Hinv, #Hoinv⟩
  ihave #Hperm := stepPermit_uart1 heq $$ Hoinv
  unfold uartInv
  iapply uart_safe .uart1 (fun _ => iprop(emp))
  iframe Hinv Hperm

/-! ## The primary's three stores -/

/-- **The store of byte `k`** to the first UART's transmit register, in the form `wp_m_sb_dev`
takes: with the counter's half at `k`, and the durable fact if the byte is the third, the store
of `toyBytes[k]` moves the count to `k + 1`. -/
theorem uart0_byte_au (γ : GName) (k : Nat) (w : BitVec (8 * 1)) (b : BitVec 8)
    (hk : toyBytes[k]? = some b) (hb : BitVec.extractLsb' 0 8 w = b) :
    uartPinInv γ ∗ uartCnt γ k ∗ (⌜k + 1 < 3⌝ ∨ sectorDone) ⊢@{IProp GF}
      devWriteAU (.uart .uart0) 0 1 w (uartCnt γ (k + 1)) := by
  iintro ⟨#Hinv, Hc, Hd⟩
  unfold uartPinInv
  iapply uart_thr_au .uart0 (uartPinR γ) w
  iframe Hinv
  iintro %u %u' %hw HR
  unfold uartPinR
  icases HR with ⟨%k', Hc', %hp, -⟩
  unfold uartCnt
  ihave %hkk := mono_halves_agree γ k k' $$ [Hc Hc']
  · iframe Hc Hc'
  subst hkk
  imod mono_halves_update γ k (k + 1) (Nat.le_succ k) $$ [Hc Hc'] with ⟨Hc, Hc', -⟩
  · iframe Hc Hc'
  imodintro
  isplitl [Hc' Hd]
  · iexists (k + 1)
    iframe Hc' Hd
    ipureintro
    exact pinned_write hp hk hb hw
  · iexact Hc

/-- The first byte, `0x41`, as `t2` holds it after `li t2, 0x41`. -/
theorem uart0_first_au (γ : GName) :
    uartPinInv γ ∗ uartCnt γ 0 ⊢@{IProp GF}
      devWriteAU (.uart .uart0) 0 1
        (BitVec.extractLsb' 0 8 (BitVec.signExtend 64 0x41#12 : BitVec 64)) (uartCnt γ 1) := by
  iintro ⟨#Hinv, Hc⟩
  iapply uart0_byte_au γ 0 _ 0x41#8 rfl (by decide)
  iframe Hinv Hc
  ileft; ipureintro; omega

/-- The second byte, `0x42`, as `t2` holds it after `li t2, 0x42`. -/
theorem uart0_second_au (γ : GName) :
    uartPinInv γ ∗ uartCnt γ 1 ⊢@{IProp GF}
      devWriteAU (.uart .uart0) 0 1
        (BitVec.extractLsb' 0 8 (BitVec.signExtend 64 0x42#12 : BitVec 64)) (uartCnt γ 2) := by
  iintro ⟨#Hinv, Hc⟩
  iapply uart0_byte_au γ 1 _ 0x42#8 rfl (by decide)
  iframe Hinv Hc
  ileft; ipureintro; omega

/-- **The third byte's accessor**: with the counter's half at 2, the store of `0x43` given the
durable fact, `thirdAU` of `MachToy/Driver.lean`, moving the count to 3. -/
theorem uart0_third_au (γ : GName) :
    uartPinInv γ ∗ uartCnt γ 2 ⊢@{IProp GF} thirdAU (uartCnt γ 3) := by
  iintro ⟨#Hinv, Hc⟩
  unfold thirdAU
  iintro #Hd
  iapply uart0_byte_au γ 2 _ 0x43#8 rfl (by decide)
  iframe Hinv Hc
  iright; iexact Hd

/-! ## The set-up at power-on -/

/-- The pinned invariant, from the first UART's half of its mirror at the reset state: a new
counter, its other half to the primary at 0. -/
theorem uartPinInv_alloc (E : CoPset) :
    devFrag (.uart .uart0) Uart.reset ⊢@{IProp GF} |={E}=> ∃ γ, uartPinInv γ ∗ uartCnt γ 0 := by
  iintro Hfrag
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γ, Hs, -⟩
  icases (mono_halves γ 0).1 $$ Hs with ⟨Hs1, Hs2⟩
  imod inv_alloc (uartN .uart0) E iprop(∃ s, devFrag (.uart .uart0) s ∗ uartPinR γ s)
    $$ [Hfrag Hs1] with #Hinv
  · inext
    iexists Uart.reset
    iframe Hfrag
    unfold uartPinR uartCnt
    iexists 0
    iframe Hs1
    isplit
    · ipureintro; exact pinned_reset
    · ileft; ipureintro; omega
  imodintro
  iexists γ
  unfold uartPinInv devInvR uartCnt
  iframe Hinv Hs2

/-- **The three devices' set-up at power-on, with the pinned first UART**, for the toy's trace
predicate: from each device's half of its mirror at its reset state, the pins' invariant and the
trace invariant, the pinned invariant with the counter's other half for the primary, the second
UART's and the PLIC's invariants, and the three root threads' safety. -/
theorem devices_setup_pinned (E : CoPset) (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred) :
    devFrag (.uart .uart0) Uart.reset ∗ devFrag (.uart .uart1) Uart.reset ∗
      devFrag .plic Plic.reset ∗ wireInv ∗ obsInv ⊢@{IProp GF} |={E}=>
      ∃ γ, uartPinInv γ ∗ uartCnt γ 0 ∗ uartInv .uart1 ∗ plicInv ∗
        wpDev (.uart .uart0) rootTask (DevM.pure ()) ∗
        wpDev (.uart .uart1) rootTask (DevM.pure ()) ∗ wpDev .plic rootTask (DevM.pure ()) := by
  iintro ⟨H0, H1, Hp, #Hw, #Hoinv⟩
  imod uartPinInv_alloc E $$ H0 with ⟨%γ, #Hi0, Hc⟩
  imod uartInv_alloc .uart1 Uart.reset E $$ H1 with #Hi1
  imod plicInv_alloc Plic.reset E $$ Hp with #Hip
  imodintro
  iexists γ
  iframe Hi0 Hc Hi1 Hip
  isplitl []
  · iapply uart0_safe_pinned γ heq
    iframe Hi0 Hoinv
  isplitl []
  · iapply uart1_safe_toy heq
    iframe Hi1 Hoinv
  · iapply plic_safe
    iframe Hip Hw

end

end MachToy
