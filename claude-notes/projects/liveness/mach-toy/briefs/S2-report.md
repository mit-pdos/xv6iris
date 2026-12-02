# S2: the toy's promises as readings, and items 2 to 6 on traces

Items 2 to 6 of the toy's theorem follow from the readings, with no general lemma about traces
added.  The toy's trace specification `toyG` is "always, the eras' reading at the toy's
readings, and always, the trace predicate's reading".  Its external reading gives the five items
on every behaviour, which is the premise `G.external ⊆ R` of MachCSL's adequacy.  Every theorem
rests on Lean's three axioms.  One finding changes the plan for item 5: the first UART's promise
"more than `b` bytes are sent" cannot be the root thread's.  The primary owns one for each byte
it stores, and the root keeps a standing promise with the escape "or the queue is empty", on
which the primary waits.

Written 2026-12-02 by the prover of task S2 (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`, from commit `82c144b3c` of `agent/mach-toy`.  The files
are `toy/MachToy/Readings.lean` (the tags, the layers, the readings) and
`toy/MachToy/ItemsOnTraces.lean` (the items, `toyG`, the premise of adequacy).  The terms are
the brief's: a *promise* is an obligation with an until made through the era's crash registry,
its *tag* fixes how its two sides are read, and the *link* is the group's resource that ties the
registered tags to the state.

## The tags, their layers and the readings

The toy has four kinds of promise.

| tag | owner | made | discharged | layer | waits on |
|---|---|---|---|---|---|
| `stores` | the primary | at the power-on, by the boot hook | at the store of the flag | 0 | nothing |
| `leaves x` | secondary `x` | at the power-on, by the boot hook | at `0x80000014`, after reading 1 | 1 | `stores` |
| `sends j` | the primary, one per byte `j` it stores | `j` = 0, 1 by the boot hook; `j` = 2 by the primary before its third store | once the primary learns the byte has left | 1 | `pops` |
| `pops b` | the first UART's root thread, one at all times | at the power-on, then anew at every send | at every send, or with the queue empty | 0 | nothing |

The readings, as they are in `Readings.lean`:

```lean
inductive Tag | stores | leaves (x : CPU) | sends (b : Nat) | pops (b : Nat)

def toyLayer (_g : Nat) : Tag → Layer
  | .stores => 0 | .leaves _ => 1 | .sends _ => 1 | .pops _ => 0

def goalAt (g : Nat) : Tag → GState → Prop
  | .stores, σ => flagStored σ ∨ g < σ.gen
  | .leaves x, σ => pastSpin x σ ∨ g < σ.gen
  | .sends b, σ => b < uartSent σ ∨ g < σ.gen
  | .pops b, σ => b < uartSent σ ∨ ¬ uartQueued σ ∨ g < σ.gen

def linkStores g tags σ := threadLive σ g → ¬ flagStored σ → ∃ k, get? tags k = some .stores
def linkLeaves g tags σ :=
  threadLive σ g → ∀ x, x ≠ primary → ¬ seen x σ → ∃ k, get? tags k = some (.leaves x)
def linkSends g tags σ :=
  threadLive σ g → uartQueued σ → ∃ k b, get? tags k = some (.sends b) ∧ uartSent σ ≤ b
def LinkAt g tags σ := linkStores g tags σ ∧ linkLeaves g tags σ ∧ linkSends g tags σ

def toyReadings : EraReadings Tag GF where
  left _ _ := TrSpec.true
  goal g t := TrSpec.state fun σ _ => goalAt g t σ
  linkSpec g tags := TrSpec.state fun σ _ => LinkAt g tags σ
```

Each goal reads "the goal, or generation `g` is over", so the cut discharges every promise with
that fact.  The link has one clause per item and none for `pops`, which only the primary reads,
by waiting on it.  The UART's clause names a bound: a promise `sends b` with `b` at or past the
bytes sent meets it, so no step has to change the tags.  The bound points that way because a
promise `sends b` gives "more than `n` bytes sent" wherever `n ≤ b`.

## The theorems

```lean
theorem primaryStores_of_erasReading (hbeh : isBehavior τ)
    (h : (□ₛ erasReading toyReadings).external τ) : primaryStores τ
theorem leavesSpin_of_erasReading (hbeh : isBehavior τ)
    (h : (□ₛ erasReading toyReadings).external τ) : leavesSpin τ
theorem bytesLive_of_erasReading (hbeh : isBehavior τ)
    (h : (□ₛ erasReading toyReadings).external τ) : bytesLive τ

def traceReading : TrSpec Expr GState Obs GF :=
  TrSpec.stateEvents fun σ es _ => EventsWellFormed es ∧ (thirdSent es → sectorWritten σ)
theorem eventsWellFormed_of_traceReading : (□ₛ traceReading).external ⊆ eventsWellFormed
theorem writeDurable_of_traceReading : (□ₛ traceReading).external ⊆ writeDurable

def toyG : TrSpec Expr GState Obs GF := (□ₛ erasReading toyReadings) ∧ₛ □ₛ traceReading
def ToyItems : TrProp Pos := fun τ => isBehavior τ →
  eventsWellFormed τ ∧ primaryStores τ ∧ leavesSpin τ ∧ bytesLive τ ∧ writeDurable τ
theorem toyG_external_subset : toyG.external ⊆ ToyItems
theorem toySpec_of_items (hh : Fairness.Hyps τ) (h : ToyItems τ) (hn : noStuck τ) : ToySpec τ
theorem toyTheorem_of_items (h : ∀ τ, Fairness.Hyps τ → ToyItems τ ∧ noStuck τ) : ToyTheorem
```

`toyG_external_subset` is adequacy's premise at `G = toyG` and `R = ToyItems`.  Adequacy's
conclusion, `R τ` and "no thread is ever stuck", gives the six items by `toySpec_of_items`.
`#print axioms` prints `[propext, Classical.choice, Quot.sound]` for each theorem above.

## The hypothesis holds

The three liveness items follow by Lantana's `CrashRegistry.eventually_of_spec` and
`CrashRegistry.leadsTo_of_groups` and MachCSL's `Fairness.Era.leadsTo_or_powerOff_of_forall_gen`,
with no new general lemma about traces.  Two lemmas were added, both about MachCSL's eras and
generic in the client's readings.  `always_erasReading_groups` turns the eras' reading into the
premise of `leadsTo_of_groups`.  It belongs beside `erasReading` in `MachCSL/Resources.lean`.
`eraForm_of_erasReading` chains the three lemmas once.  It also meets a trigger at once where the
power is off, which item 5 needs because its trigger does not say the power is on.  It belongs in
`MachCSL/Liveness/`, beside the era lemma.  Nothing goes to Lantana.

## Why the UART's promise is the primary's

The goal of `sends b` has no escape "or the queue is empty".  With the escape, the readings
would not give item 5.  MachCSL's UART can lose queued bytes without sending them: a write of the
FIFO control register clears the queue, and a pop under loopback leaves the wire unchanged.  Only
the toy's code rules that out, and only the program logic knows the code.  So a promise `sends b`
must be registered from the step that fills an empty queue on.

That promise cannot be the root's.  A root that held it in advance would owe a byte that nobody
may store: the third byte waits on the disk, and no byte follows it.  While the queue is empty
the root's arm is not enabled, so the root earns no credit and its fuel runs out.  The primary
cannot make the promise for the root at its store either, because the root's record of its bill
sits in the root's weakest precondition between its steps.  The primary knows every byte it will
store, so it makes the promise before the store and owns it.

The primary waits on the root's standing promise `pops`, which the root can always discharge.
The waits are in the primary's two loops: the loop that polls the disk, for the first two bytes,
and the last loop, for all three.  Before the flag's store the primary does not wait, so its
promise `stores` at layer 0 does not meet the wait on `pops` at layer 0.

## For the proofs of the threads

### What the link must hold

A guarantee reads the state interpretation and the resource, and nothing else: it cannot open an
invariant.  So each clause's resource must agree with the state interpretation directly.

**The primary's clause.**  The link holds "a promise `stores` is registered", or the knowledge
that the flag is stored in era `g`.  That knowledge is a share of era `g`'s heap points-to of the
flag's first byte, with the store's entry in its history, and the persistent record that era `g`
is the one the state interpretation names while `g` is live.  The ghost record `flagRec γ t`
alone does not do: it is ghost state that does not agree with the machine's memory.  So the
flag's invariant (`flagBody`, `toy/MachToy/Flag.lean`) must give up a persistent share of the
store's entry after the store.  Its second state can hold the flag's first byte's cell as a
discarded points-to, from which the primary copies one for the link.  Nobody stores to the flag
again, and a load needs any fraction of the cell.  The primary may discharge `stores` after the
step of the store, since the clause holds at once where the flag is stored.

**The secondaries' clause.**  For each secondary `x`, the link holds "a promise `leaves x` is
registered", or `x`'s floor receipt `floorLbAt E_g x flagAddr tvn` with the same knowledge of the
store at a position `t ≤ tvn`.  The receipt agrees with the state interpretation's floors
(`memModel_floorLb`), and together they give `seen x`.  The load that reads 1 returns the
receipt.  The flag's invariant must also hand the reading secondary the persistent share of the
store's entry.

**The UART's clause.**  The link must know the first UART's queue exactly: a lower bound or the
events cannot show that a queue is empty.  So it holds a share of the first UART's mirror in era
`g`, at a state `u`, with the fact "if `u`'s queue is not empty, the promise `sends` of the last
queued byte, `u.wire.length + u.tx.length - 1`, is registered".  The primary's store of byte `j`
keeps the fact, because the primary registers `sends j` before the store and `j` is then the
count of bytes on the wire and in the queue.  The root's pop keeps it, because with loopback off
the wire grows by the byte the queue loses.  The primary discharges `sends j` only once more than
`j` bytes are sent, which keeps it too.

### Giving the link the UART's state

Today the first UART's invariant holds the whole non-authoritative half of its mirror
(`devInvR (uartN i) (.uart i) R`, `toy/MachToy/Devices.lean`).  Three ways:

1. Split that half into two quarters, the link's and the invariant's.  Every step that changes
   the first UART's state then opens the registry and joins the quarters: the root's transmit
   arm and receive arm, and the primary's three stores to the transmit register.  The client's
   atomic update around each step can do the opening, and the base needs a quarter form of
   `devFragAt` with its split and its agreement.  With the bound and the order "register, then
   store", no step changes the tags.
2. Move the invariant's content into the link, so that whoever touches the first UART opens the
   registry instead of the invariant.
3. Change the base: the state interpretation keeps, beside the mirror, a record of the UART's
   counts whose fragments a link can hold.

Judgment: the first way.  It changes no base rule.  It costs one registry opening at each step
that changes the first UART, against the second way's change of every rule that takes the
device's invariant.

### What the first UART's invariant must add

Its resource is `emp` today.  It must allow only stores to the transmit register: no write of
the FIFO control register, and no setting of loopback.  It must tie the bytes on the wire and in
the queue to the bytes the primary has stored, so that the primary, when it sees `pops`
discharged with the queue empty after storing byte `j`, learns that more than `j` bytes are sent.
Inferred, not checked against Lantana's wait rule: since `pops` is made anew at every send with a
new identifier, the waiting primary must learn the identifier and layer of the current one, and
the invariant can name them.  While a byte of the primary is queued, every discharge of `pops` is
a send, so the primary sees at most three.

### What ToyMach's device does

ToyMach's link holds a quarter of the ghost variable of the bytes the era has emitted, with a
promise `devPops` of their count registered (`devLink`, `Lantana/ToyMach/EraRegistry.lean`).  The
device's invariant on what was sent holds another quarter and the state interpretation the half.
The device's pop step opens that invariant, the registry and the global formula around the step,
joins the two quarters into the half the step updates, and changes the tags in the step's model
update, because its link names the exact count (`Lantana/ToyMach/Device.lean`).  Its link never
reads the queue.  Its promise's goal has the escape "or the queue is empty", and ToyMach's machine
gives the fact the toy's lacks: a queue drains only by pops.

### Discharging `sends j` from the events

The primary needs a persistent resource that guarantees "more than `j` bytes are sent, or
generation `g` is over" wherever it is owned.  The base has no persistent lower bound of a
device's wire, but the events give one.  The state interpretation holds `obsWf es g`
(`MachCSL/ObsTrace.lean`): the number of power-ons in the events is the generation plus one while
the power is on, and the first UART's bytes in the open era's events are its wire.  A persistent
lower bound of the events, `obsHistLb h'`, with `g + 1` power-ons in `h'` and more than `j` bytes
of the first UART in its open era, then guarantees the goal.  If the power is on at generation
`g`, no power-on follows `h'`, so the open era extends `h'`'s and the wire holds more than `j`
bytes.  Otherwise the generation is past `g`.  Not proved here.  The root's pop moves the events
through the client's trace permit, so whoever sees the send can take the lower bound, and the
first UART's invariant can keep it for the primary.
