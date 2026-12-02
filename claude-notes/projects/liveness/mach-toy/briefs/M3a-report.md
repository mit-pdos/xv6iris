# M3a: the first UART's root under its standing promise: stopped at the step

I stopped before building item 3, because the hypothesis fails at the first step that must
touch the link.  The link of task G2 holds a quarter of the first UART's mirror.  So every step
that moves the UART's state must take that quarter out of the era's registry while the step is
open, and give it back at the new state.  The client opens the registry inside the base's step
accessor, and there the registry may answer "dead", with `genDead g`.  The client cannot refute
that answer, because no base rule lends it the generation authority, and it cannot proceed
without the quarter.  So no step of the root that moves the UART's state can be proved from
`wpDevAt_lift_gen` as it is stated.  The same holds for the primary's stores, whose accessor
`devWriteAU` has the same shape; my G2 report missed this, and `toyLink_store` is unusable as it
stands.  Two small changes to the base would each remove the obstruction; they are below.  I made
neither, as the brief asks.

Written 2026-12-02 by the prover of task M3a (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`, after merging the lane's branch at `f743a4f86`
(`relink.sh`: 287 linked, 8 replaced, 13 new; build green, 621 jobs).  No code is committed for
this task.

## Where it fails

The base lemma's callback (`wpDevAt_lift_gen`, `toy/MachCSL/WpDev.lean`) is called only for a
live step, at a state `g` with `threadLive g genId`.  It lends the client the machine's
interpretation, the machine's half of the history, the durable disk's authority and the
started-generations authority.  It does not lend the generation authority `genAuth`.  Inside
it, the client opens the era's registry with `CrashRegistry.registry_acc`, which returns
`(∃ tags, opened ∗ link) ∨ genDead g`.  In the dead case the client holds `genDead g`, a lower
bound of the generation counter past `g`.  Only `genAuth` refutes it (`genAuth_dead`), and only
the state interpretation holds `genAuth`.  None of the lent resources ties the generation counter
to anything: `startAuth` counts power-ons, and is the same before and after the cut of era `g`.

In reality a live step never meets a dead registry: the only killer is the power thread, and its
cut makes the era's threads dead at once.  But the proof cannot see that inside the accessor.

Taking the quarter out earlier does not help.  A model update in front of the step has the state
interpretation and can refute the dead case, but it must close the registry again, with the link
whole; the link without its quarter does not guarantee its reading.  The dead case is harmless
only where a resource goes back into the registry, never where one comes out.

The primary's stores meet the same case.  `wp_m_sb_dev` (`toy/MachCSL/WpMmodeDev.lean`) takes the
client's accessor `devWriteAU d off 1 w Ψ` (`MachCSL/SmodeDevDefs.lean`, a linked file), which is
`|={⊤,∅}=> ∃ s, devFrag d s ∗ …`.  To give the half of the mirror the client must join the UART
invariant's quarter with the link's, and the registry may answer dead.

ToyMach does not meet this, because its base rules take the dead case from the caller: its pop
rule's accessor is `|={⊤,∅}=> eraOver g ∨ ▷ …`, and the rule refutes `eraOver g` with the state
interpretation (`wpDevAt_pop_acc_mupd`, `Lantana/ToyMach/RulesAt.lean`).

## The smallest changes

Either of these is enough; the first is smaller.

1. **The step accessors take the dead case.**  `wpDevAt_lift_gen`'s callback may return
   `genDead genId` in place of its first result, which the lemma refutes with the state
   interpretation's `genAuth`, as ToyMach's rules do.  Or the callback is lent
   `genAuth genId` and gives it back; then the client refutes the dead case itself.  For the
   harts, `devWriteAU` and `devReadAU` gain the alternative `genDead genId ∨ …`, and the hart's
   device rules (`wp_m_sb_dev` and its neighbours, `wp_m_sw_dev`) refute it.  `devWriteAU` is in
   a linked file, so this changes the main tree's file or adds a variant of it and of the rules
   in the overlay.
2. **The cut returns the dead group's link to the client.**  The power thread's cut takes the
   registry's content and drops the link (`toy/MachCSL/Power.lean`).  If it handed the link to a
   client hook instead, the UART's invariant could hold "the link has the other quarter, or the
   quarter is back here", and the hook would move the quarter back at the cut.  A client that
   finds the registry dead in a step would then take the quarter from the invariant, with no
   contradiction needed.  This changes the cut's statement and every client's hooks.

Building the root's rule on `lwp_dev_step` instead, which hands its callback the whole power
interpretation, would solve the device side without changing a file, at the cost of repeating
the era bookkeeping of `wpDevAt_lift_gen` in the new rule.  It does not help the primary's
stores, so I did not take it.

## What the rest of the design needs, checked on paper

These points hold with either change; I worked them out before stopping.

**Registry operations run in front of a step, not in its tail.**  The tail of
`wpDevAt_lift_gen` is `▷ (£ 1 ={∅,⊤}=∗ …)`, a fancy update, while `promise_create`,
`promise_discharge_drop`, `bill_obl_new` and `bill_erase_discharged` are model updates.  So the
root renews its promise in a model update in front of its next step (`wpDevAt_bill`, or a
`wpDevAt_mupd` derived from it).  Such an update runs at the thread's next step, with no other
step between them.

**Where the root discharges and renews `pops b`.**

- At the front of its restart (the body at `pure ()`), if more than `b` bytes are sent, it
  discharges and makes `pops w`, where `w` is the wire's length then.  "More than `b` sent" stays
  true until the cut, so a front some steps after the send still sees it.
- At the front of the transmit arm's step, if the queue is empty, it discharges and makes `pops`
  anew at the same bound.  This front is next to the arm's step, so the queue is still empty
  there.  Discharging at a later front would be wrong: a store may refill the queue in between.
- At the front of its restart, if the queue is empty, it does the same.

**The discharging resource.**  Both goals can be met with one lent resource: the UART
invariant's quarter of the mirror at the current state `u`, with the era's certificate
`genCertAt0 g E` and the fact `b < u.wire.length ∨ u.tx = []`.  It guarantees
`b < uartSent σ ∨ ¬ uartQueued σ ∨ g < σ.gen` wherever it is owned.  While era `g` is live, the
quarter agrees with the era's devices, which gives one of the first two.  Otherwise `genBorn g`
and `genStarted g` give `g < σ.gen`.  `promise_discharge_drop` lends the resource and hands it
back.  So the goal as `Readings.lean` states it can be met at the empty queue, and no persistent
witness is needed for either case.

**The fuel.**  A `pops` promise is made with `ℵ + ℵ · ▽`: one large unit for the restart of the
round in which it is made, and a package of one large unit per credit.  At its making the root
allocates a fairness witness of `arm i 0` at the current count, by unfolding `wpDevAt` as
`wpDevAt_bill` does, and fills the witness's package from the promise.

- A refused transmit arm (the receive or the idle arm chosen) gives the witness a credit, which
  releases a large unit for the next restart.
- A granted arm makes the witness stale, and every grant is followed by a renewal: a send
  renews at the restart's front, an empty queue at the arm's front.  So the new promise brings
  a new witness and package.
- Every other step of the root lands below its program, and the ledger pays it.

**Blocked retries.**  No step of a UART's root can be a blocked retry.  Its primitives are
`choose` and two guarded updates, `txArm` and `rxArm`; each update always answers, with a move
faithful to its events (`devBlocked` is false for them).  The disk's root is different: its DMA
write is blocked while a hart's reservation covers the footprint (`devBlocked`, `.dmaWrite`), and
the thread retries in place at a large unit.  Only a fairness witness of `dma i tid` can refill
that.

**The waiting primary.**  It must learn, when the current `pops` is found discharged, that a byte
was sent; an empty-queue renewal must not count.  While its byte `j` is queued, the queue is not
empty, so every renewal is a send.  But the primary cannot see the order of events from a
persistent record alone.  The invariant needs a stamp the primary writes when it starts to wait,
"the waiter has stored `j + 1` bytes", which the root's empty-queue discharge reads.  The
invariant's fact that every stamp is at most the count then gives "all stamped bytes are sent".

## What xv6's devices would need beyond this

The disk's root has two declared arms, poll and drain (`declaredArms`), each needing its own
witness and package.  Its drain moves the durable image, so its rule must also take the lent
durable authority through the client's write permit, as `wpDev_lift_obs_disk` does.  A DMA write
that a reservation blocks needs the witness of `dma i tid` above, with a large unit per retry.
Any device whose link holds a share of its mirror needs the first change above at every step
that moves its state, hart or device.
