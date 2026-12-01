# Are the four assumptions realistic?

Written 2026-11-04 at the owner's request.  The four strong assumptions of `four-assumptions.md` are
audited one by one: what each says, what the hardware guarantees, what the model admits, and the
verdict.  Then the hart's reservation problem is explained from the ground up, with what the program
logic has to do about it and whether there is a general rule behind it.  The last section gives the
names the literature uses for this form of fairness.  Hardware quotations are from the RISC-V manual
as quoted in `lang-drop-justification.md` §2 and from the manual's current text online (version
20260120); the model's rules are from `MachCSL/Lang.lean` at `f0888bc7e`.

**Verdict.**  All four assumptions are realistic.  Three of them, the tick, the arms and visibility, are
weaker than what hardware does, and the model can always continue a run so as to satisfy them.  Harts
progress is the one that needs care.  It is the memory model's Progress Axiom, hardware guarantees it,
and the model satisfies it for the reservations that atomic operations and page-table updates take.
The model does not satisfy it for the reservation an LR instruction takes, because the model lets that
reservation block other harts until its holder chooses to store, which hardware never does.  The
assumption therefore does not count retries blocked by an LR reservation, and the logic must show that
kernel stores are never blocked by one.  For the xv6 kernel this is a safety fact about the memory map.
The underlying rule is general: a fairness assumption may cover a block only if the machine itself
releases it; a block that only a program can release is an obligation of that program.

## 1. Two tests

An assumption is realistic if it passes two tests.

The first test is about the hardware.  The assumption must be implied by what the architecture
guarantees, so that a program proved live under it is live on a conforming machine.  An assumption
weaker than the hardware is fine; one stronger would prove programs live that hardware can starve.

The second test is about the model.  Whatever finite run the model has produced, it must be possible to
continue it so that the assumption holds.  Otherwise the assumption secretly forbids some reachable
states and is a safety restriction in disguise.  This is machine closure in Abadi and Lamport's sense.
A third, smaller check is that the premise of the assumption can actually occur, so that it is not
vacuous.

## 2. The base: fair scheduling

Every live thread other than the power thread is scheduled infinitely often.  On hardware every hart
and every device runs all the time, so this is weaker than reality.  In the model any scheduler can be
chosen at any point, so the run can always be continued fairly.  The power thread is exempt because its
only steps are a cut and a boot, and a fair power thread would mean infinitely many power failures.

## 3. The tick

The assumption says: if a hart restarts its cycle without the tick infinitely often, it restarts with
the tick infinitely often.

On hardware the timer is a clock.  The Sail model advances it once every fixed number of instructions,
and MachCSL replaced that counter by a free choice at each cycle boundary.  So the real machine ticks
at least once in every such number of consecutive cycles, which is much more than the assumption asks.
In the model both choices are available at every boundary, so a run can always be continued with ticks.
The premise occurs: every hart restarts its cycle again and again.  Realistic.

## 4. The arms

The assumption says: if a device root chooses at a node infinitely often, it chooses each class that
xv6 depends on infinitely often.  The classes are listed in `fairness-formulas.md` §3.4: the UART's
transmit arm, the PLIC's gateway and wire arms and its sampling of each wired source, and the disk's
poll and drain arms.

The devices' choices stand for internal state machines that run continuously: a real PLIC samples its
sources every cycle and drives every hart's pin, a real UART shifts bytes out at its baud rate, a real
disk controller processes its queue after it is notified.  Each of these does its work periodically,
which is more than "infinitely often".  The one arm no specification promises is the disk's: virtio
guarantees no forward progress, and the owner accepted this hypothesis on 2026-10-24.  In the model any
class is available at any node.  Realistic, with the disk's two arms as an accepted hypothesis.

## 5. Visibility

The assumption says: once store `t` exists, if a hart loads byte `a` at a view that does not include `t`
infinitely often, it loads it at a view that includes `t` infinitely often.

On hardware a store propagates to every other hart within bounded time.  Lahav, Namakonov, Oberhauser,
Podkopaev and Vafeiadis call the corresponding requirement of a weak memory model *memory fairness*
and show it is what makes spin loops terminate (OOPSLA 2021).  The assumption asks only that a spinning
hart does not read stale values for ever.  In the model a load may read any view from the hart's floor
to the top of the store order, and the top view is admissible whenever the floors are below the top,
which every run from boot keeps.  So a run can always be continued with fresh reads.  Once a hart has
seen `t`, its coherence floor keeps every later load above `t`, so "infinitely often" is the same as
"eventually".  Realistic.

## 6. Harts progress

The assumption says: if a hart retries a RAM access that is blocked by other harts' reservations
infinitely often, it takes a real step infinitely often.  (Until 2026-11-04 the miss excluded retries
blocked by an LR reservation; see the end of this section.)  Since a hart blocked on an access
takes no real step until the access is served, this means every such blocked access is eventually served.

Hardware guarantees exactly this.  The RVWMO memory model has a Progress Axiom: "No memory operation
may be preceded in the global memory order by an infinite sequence of other memory operations".  An
aligned atomic operation "gives rise to a single memory operation" and the implementation "can
guarantee the AMO eventually completes".  A store competing with other harts' atomics is one memory
operation among finitely many, so it is eventually performed.  In particular the split-coverage schedule
of `conversion-assessment.md`, in which a wide store is kept covered by atomics alternating on its two
halves, cannot starve the store on hardware.  Strong fairness of the hart's real step, the earlier form,
asked nothing in that schedule, because the store was never enabled; the present form rules it out, as
hardware does.  The premise occurs in xv6 every time a hart's store or exclusive read meets another
hart's atomic operation or page-table update.

What the axiom means for the model deserves spelling out.  RVWMO has a *global memory order*, one
total order over all memory operations of all harts, and the axiom says every operation is placed in it
after finitely many others.  Hardware never blocks a store; it orders the store after whatever atomics
come first, and the axiom says there are finitely many.  MachCSL renders the same thing as reservations
and retries: each window that holds a store off is one atomic operation that will precede it in the
order, and a store held off by window after window for ever would be one preceded by infinitely many
operations.  So the axiom says the preempting ends and the access happens.  Two refinements.  The
number of preemptions is finite in each run but bounded by nothing fixed in advance, which is why the
assumption's counter is the environment's and fuel chosen by the program cannot stand in for it.  And
in the model the blocked hart must be scheduled to retry, so the assumption presupposes fair
scheduling, which is the base of the design.

Whether the model can always continue a run so as to satisfy the assumption depends on what blocks the
access, and that is the subject of the next section.  For the reservations that atomic operations and
page-table updates take the answer is yes: the holder's remaining steps inside the operation are never
blocked, so scheduling the holder closes the window and the blocked hart can then be served.  The one
exception is a holder that is stuck, which the safety proof excludes.  For an LR reservation the answer
was no, and the assumption did not count retries blocked by one.  Since lane `lr-nonblock` landed
(2026-11-04, `8ce1d17f5`, merged `133d7967c`; policy decision (22)), an LR's
reservation blocks nobody, so no retry is blocked by one and the assumption is realistic with no
exclusion.

## 7. The hart's reservation problem

> 2026-11-04: lane `lr-nonblock` landed (2026-11-04, `8ce1d17f5`, merged `133d7967c`; policy
> decision (22)).  Sections 7.2 and 7.3 describe the model before it, as the record of
> why the change was wanted; under the change the rule of 7.4 gives "every block in the model is
> machine-released", and the LR obligation of 7.3 is no longer needed for liveness.

### 7.1 What a reservation is

The RISC-V atomic instructions read a word and write it back as one operation.  The Sail model has no
single read-write event, so MachCSL implements atomicity by mutual exclusion.  When a hart performs the
exclusive read that starts an atomic operation, the model records a *reservation* on the bytes read.
While it stands, every other hart's store or exclusive read into those bytes is blocked: the hart's step
is a retry that changes nothing, and it will try again next time it is scheduled.  The reservation is
released when the holder performs the write that completes the operation, or any other store, or its
next exclusive read, or at its cycle boundary, or when it is itself blocked on a plain store.  The last
two releases are the reservation drop of 2026-10-24.  So a reservation taken by an atomic operation or
by the page-table walker's accessed and dirty update lives at most for the rest of the holder's
instruction, and the holder's steps inside that instruction are never blocked, because its own
reservation protects its footprint.  A blocked hart waits for a bounded, unblockable activity of the
holder.  That is the situation the Progress Axiom describes, and the model and hardware agree.

> 2026-11-04, after the independent audit of lane `lr-nonblock`: "unblockable" has one corner in the generic
> model.  A walker reservation left dangling by `PTE_Update_Done none` lives to the end of its instruction; if
> that instruction is an SC whose conditional write is blocked, the hart keeps it while blocked, and two
> harts SC-ing into each other's leaf page-table entries would deadlock.  That needs a page table writable at
> the SC's privilege, which xv6 never has, and the kernel has no SC, so for xv6 every block is still
> machine-released.  The repair (a blocked conditional write releases a non-LR reservation, as a blocked
> plain store does) is recorded as future work in `lrsc-future.md` §6.

### 7.2 What an LR reservation is, and why it is different

LR, load-reserved, and SC, store-conditional, are the other way RISC-V offers to build atomic
operations.  An LR reads a word and registers a reservation on it.  The matching SC stores to the word
only if the reservation is still valid, and tells the program whether it succeeded.  On hardware a
reservation is a *watch*: it never holds any other hart back.  The manual says "the SC must fail if a
store to the reservation set from another hart can be observed to occur between the LR and SC".  The
other hart's store simply happens, and the SC fails.  Hardware also promises that constrained LR/SC
loops make progress: if a hart runs such a loop, then eventually some hart's SC to those bytes
succeeds, or another hart or device writes them, or the loop exits, or the hart traps.

The model treats an LR's reservation like an atomic operation's: it blocks other harts' stores into the
reserved bytes.  But nothing bounds how long it stands.  It is released only when its holder performs
a store or an exclusive read, and the drop of 2026-10-24 deliberately exempts it, so that a successful SC
keeps the atomicity it has today.  A hart whose program never stores again after an LR holds its
reservation for ever, and every other hart's store into those bytes is blocked for ever.  Hardware has
no such behaviour.  This is the recorded LR/SC limitation; the faithful semantics, in which the SC's
success depends on whether a store intervened, needs the SC to read the memory state, which the model's
reservation hooks prevent.  Making LR a watch is the watch model of N-D3, a planned edit of the fork.

For the assumption this matters as follows.  If retries blocked by an LR reservation counted as misses,
the assumption would demand that they be served, and in the model they may never be.  Two harts that
each hold an LR reservation and each try to store into the other's would be a run that no continuation
can repair.  The assumption would then fail the second test of §1.  Not counting them keeps the
assumption true of the model and true of hardware.

### 7.3 What the program logic has to do

A hart whose store is blocked by an LR reservation gets no credit from the assumption.  To prove such a
hart live, the proof must either show that the situation does not arise, or wait on the holder.

For the xv6 kernel the situation does not arise, and the proof of that is a safety invariant.  The
kernel executes no LR or SC.  A user program's LR reservation belongs to the hart that executed it, and
it disappears at that hart's next store.  Entering the kernel stores to the trap frame within a few
instructions, so by the time a process could run on another hart, the reservation is gone.  While the
reservation stands, the hart is running user code, and the only bytes it can have reserved are in the
pages mapped user-accessible, which in xv6 are the private memory of the process running on that hart.
The kernel on another hart never stores into a running process's private memory, and the kernel's own
data is never user-accessible.  So no kernel store, on any hart, is ever blocked by an LR reservation.
The invariant to carry in the state interpretation is: every LR reservation lies in user-accessible pages
of the process running in user mode on its hart.  It is maintained at the LR instruction, at every trap
entry, and at every page-table change, and it is the LR clause of the `ResvLoc` invariant that
`conversion-assessment.md` already listed.  Each lifting of a kernel store then discharges "not blocked
by an LR" from it.

For an arbitrary user program the situation can arise, and then the logic can only wait on the holder's
promise to store or to execute another exclusive read.  That promise is an obligation of the holder's
own proof.  For a constrained LR/SC loop the holder keeps it, since the loop stores at its SC within
sixteen instructions.  For a program that executes an LR and then never stores, nothing keeps it, and
no logic can prove the blocked hart live, because in the model it is not.  Theorems about arbitrary
user programs therefore wait for the watch model, under which an LR blocks nobody and this whole
section disappears.

### 7.4 Is there a general rule?

Yes, and the LR reservation is one instance of it.  A blocked retry can be counted as a miss, and so
be covered by the fairness assumption, exactly when the machine itself releases the block within a
bounded number of the holder's steps that nothing can prevent.  Call such a block *machine-released*.
A block that only a program action can release is *program-released*.  A machine-released block is a
fact about the hardware, and the Progress Axiom covers it.  A program-released block is a liveness
property of the holder, and only an obligation of the holder can cover it.

In the present model the reservations of atomic operations and of page-table updates are
machine-released, the LR reservation is program-released, and no other blocking exists.  The device
gates are program-released too, which is why device tasks wait on the kernel's obligations and have no
fairness assumption of their own.  Under the watch model the LR reservation blocks nothing and every
block in the model is machine-released.  The rule also says what to do if a future model adds a new
blocking mechanism: decide which kind it is, and either count its retries as misses or make its release
an obligation.

## 8. What this form of fairness is called

The form `□◇ miss → □◇ hit` has standard names.

In Manna and Pnueli's fair transition systems a strong fairness requirement is a *compassion*
requirement, a pair of assertions `⟨p, q⟩` meaning that a computation with infinitely many `p`-states has
infinitely many `q`-states.  The usual instance takes `p` to be "the transition is enabled" and `q` to be
"the transition is taken", but the definition allows any pair, and the step predicates `miss` and `hit`
fit it once a step is recorded in the state it leads to.  Weak fairness is their *justice*.  The
terminology comes from Lehmann, Pnueli and Stavi, "Impartiality, justice and fairness: the ethics of
concurrent termination" (ICALP 1981), and Francez's book *Fairness* (1986) develops it for the
alternatives of a nondeterministic choice.  For a choice point that only the choosing thread leaves,
"every alternative is chosen infinitely often if the choice is made infinitely often" is their
*impartiality* of the alternatives, and the tick, arm and visibility assumptions are of this kind.

In automata theory the same shape is a *Streett pair*: a run is accepted if, for each pair `(E, F)`,
visiting `E` infinitely often forces visiting `F` infinitely often.  Strong fairness constraints are
Streett conditions, and model checking under strong fairness is checking emptiness of Streett automata.
The counter of `four-assumptions.md`, which drops at every miss and resets at a hit, is the
*progress measure* of such a pair in Klarlund's sense: a well-founded ranking that must decrease at the
`E`-visits.

In the memory-model literature the hart's assumption is the RVWMO *Progress Axiom*, and the related
hardware guarantee for LR/SC loops is called *eventual success* or *forward progress*.  Visibility is
*memory fairness* in the sense of Lahav and others (OOPSLA 2021).  At the program level the properties
these assumptions buy are called *starvation freedom* or *lockout freedom*.

So the owner's form is the strong-fairness pair of Manna and Pnueli with the two assertions chosen by
the thread's own steps.  The action form `SF A` is its instance with the pair `(enabled, taken)`, and
`miss-hit-form.md` says exactly when the two instances coincide.
