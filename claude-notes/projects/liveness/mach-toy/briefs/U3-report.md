# U3: the first UART with pinned bytes, and the trace predicate: the prover's report

Recorded by the integrator on 2026-12-02 from the report of the prover of task U3
(`lean-prover-2`, Opus 5.5), who wrote no file for it.  The code is merged
(`toy/MachToy/UartPinned.lean`, `TracePred.lean`, `PrimaryPinned.lean`).

## What was built

The first UART's invariant with pinned bytes:

```lean
structure UartPinned (k : Nat) (u : UartState) : Prop where
  le : k ≤ 3; loop : Uart.loopback u = false; dlab : Uart.dlab u = false
  bytes : u.wire ++ u.tx = toyBytes.take k
def uartCnt (γ) (k) := MonoNat.auth_own γ (.own ½) (MaxNat.ofNat k)   -- the other half is the primary's
def uartPinR (γ) (u) := ∃ k, uartCnt γ k ∗ ⌜UartPinned k u⌝ ∗ (⌜k < 3⌝ ∨ sectorDone)
def uartPinInv (γ) := devInvR (uartN .uart0) (.uart .uart0) (uartPinR γ)
```

Nothing can clear the queue, set loopback or open the divisor latch.  Only the holder of
the counter's other half can store, and only the next byte.

The trace predicate and its guarantee:

```lean
def ErasPinned (h) : Prop := ∀ c ∈ cyclesOf h, obsWire .uart0 c <+: toyBytes
def toyObsRAt (γdisk) (h) := ⌜ErasPinned h⌝ ∗ (⌜¬ thirdSent h⌝ ∨ sectorDoneAt γdisk)
def toyObsPred := obsLedger toyObsR
theorem guar_toyObsPred : ⊢ toyObsPred ⊨ₜ traceReading
theorem traceAlways (heq : obsPred = toyObsPred) :
  obsInv ⊢ |={⊤}=>m ∃ P, (P ⊨ₜ □ₛ traceReading) ∗ P
theorem toyGlobal [MachGroupGS GF] (heq : obsPred = toyObsPred)
  (hR : erasReading MachGroupGS.readings = erasReading toyReadings) :
  erasAlways ∗ obsInv ∗ crashInv ⊢ |={⊤}=>m ∃ P, (P ⊨ₜ toyG) ∗ P
```

One deviation from the brief.  The trace predicate holds the second half of
`EventsWellFormed` only, the bytes of each era.  The first half, that the events parse
from the powered-off machine, comes in the guarantee from the state interpretation's
`obsWf`.  Reason: stage 2's hook for a user exit is not told that the power is on, and a
user event does not parse with the power off, so with the parse in the predicate that
hook could not be proved.

Also built: the three stores' accessors (`uart0_first_au`, `uart0_second_au`,
`uart0_third_au`, the last giving `thirdAU`); `stepPermit_pinned` and `uart0_safe_pinned`;
`stepPermit_uart1` and `uart1_safe_toy` for the second UART under the toy's predicate; the
birth and the hooks in stage 2's forms (`toyObsPredAt_birth`, `toyPowerHook`, `toyBack`,
`toyUserExit`, `toyUserEnter`); `devices_setup_pinned`; `primary_safe_pinned`.

The hypothesis held: no replaced or linked file changed.  Axioms: Lean's three, and for
`primary_safe_pinned` the 14 `bv_decide` certificates of the base's byte lemmas that
`primary_safe` already has.

## Note for stage M3

1. **Where the link's share of the UART's mirror comes from.**  The only half of the
   mirror that is not the state interpretation's is in `devInvR`'s body.  The primary's
   stores are no problem: the client's `devWriteAU` can open the UART's invariant and the
   registry and join two quarters into the half the store needs.  The root's arms are the
   problem: `wpDev_localO` (`toy/MachCSL/WpDev.lean`) opens the invariant, takes the half
   and updates the mirror before it runs the step permit, so the permit cannot supply the
   link's quarter.  Stage M3 needs a variant of `wpDev_localO` whose body holds a quarter
   and which takes the other quarter from an accessor the client gives.  That is a change
   to the base.
2. **The root under `pops b`, at each arm.**  Transmit arm, queue not empty: the step
   sends the next byte; afterwards the root discharges `pops b` with a persistent lower
   bound of the events (`obsHistLb`), makes `pops (b + 1)` with new fuel, and records it.
   Transmit arm, queue empty: it discharges with the mirror share at the empty queue and
   makes `pops b` anew.  Receive arm and idle choice: the transmitter's state does not
   move; while the queue is not empty, the step is paid by the credit of the transmit
   arm's fairness witness for a refused attempt.
3. **How the waiting primary finds the current `pops`.**  The UART's invariant gains half
   of a ghost variable that names the root's current promise (its identifier and `b`),
   with the root holding the other half, and that promise's persistent part and layer.  At
   each lap the primary reads the identifier and waits on it.  When it sees the promise
   discharged, the invariant tells it what held at the discharge: more than `b` bytes
   sent, or the queue empty, which with the pinned facts and its stored byte `j` means
   that more than `j` bytes are sent.  While a byte of the primary is queued, every
   discharge is a send, so the primary waits through at most three.
