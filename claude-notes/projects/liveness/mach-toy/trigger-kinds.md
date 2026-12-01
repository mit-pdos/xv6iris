# What the triggers of xv6's liveness properties read

Two of the properties planned for xv6 have a trigger that reads a hart's code position: the
first target (a secondary at the spin's load) and "locks are acquired".  Both can be stated
on memory instead.  Every other trigger reads memory, a device or the events.

Written 2026-12-01 from the planning documents: `../liveness/R3-xv6-spec-and-kernel.md`
(cited as R3), `../xv6-liveness-spec/target-1.md`, `MachCSL/Liveness/Spec.lean` §8 and §9,
and the plan of lane `xv6-liveness-spec`, which is still in `local-plan/`.  Rows marked
"inferred" are not quoted from a document.

## Why the kind of state matters

A liveness item says: whenever a trigger holds, later a goal holds or the power is off.
With Lantana's crash registry, a group of threads keeps a *link*: a resource in a shared
formula that ties the group's pending promises to the state.  The item follows on traces
when the link says, at every position, "a promise for the goal is pending, or the trigger
does not hold" (`docs/adequacy.md` §7.2 of Lantana).

The link can say "the trigger does not hold" with a resource that many parties may hold: a
fact about memory or a device kept in an invariant, a fact about the events so far, or a
persistent lower bound of a quantity that only grows.  A hart's program counter is none of
these.  The hart's own proof owns the cell, and its value goes up and down.  The design of
the registry noted that in MachCSL "the program counter is state", and did not note that the
state is owned (`DESIGN-registry-v3.md` §10, in `local-plan/lantana-machine/`).

A goal on a code position is harmless when it holds for a moment: the hart discharges its
promise with its own cell at that moment and gets the cell back.

## The properties

Kinds: S is shared memory or device state; E is the events so far; M is a per-hart quantity
of the memory model that only grows (views, floors); C is one hart's control state (program
counter, the rest of its instruction, private registers); N is no trigger.

| property | trigger | kind | goal | kind | source |
|---|---|---|---|---|---|
| T1, a secondary leaves the boot spin | the hart is at the plain load of `started`, with the load's program counter | C, once per lap | the program counter is the first address after the loop, for one cycle | C | `Spec.lean:753-764` |
| the primary stores `started` | the power is on and no store of the flag exists | S | a store of the flag exists | S | `Spec.lean:779-786` |
| T2, every hart's scheduler runs infinitely often | none | N | the hart is in the scheduler (inferred) | C | the spec lane's plan, line 55 |
| T3, every byte written to the UART reaches the wire | a byte accepted (inferred) | S | on the wire | S, E | the same |
| T4, every disk request completes | a request issued (inferred) | S | completed | S | the same |
| the boot banner appears | the power is on | S | the banner's bytes are out, or out of memory | E | R3:118-120 |
| all secondaries have started | the power is on | S | every hart's program counter is past the spin | C, at one position for all harts | R3:130-131 |
| the console drains | `n` bytes accepted | S | `n` bytes on the wire | S | R3:136 |
| a typed command is answered | the line is in the input history | E | the answer is out, or an escape | E | R3:146-149 |
| runnable processes run | the process is runnable | S | it is running | S | R3:160 |
| interrupts are handled | the source is pending | S | it is not pending | S | R3:161-162 |
| locks are acquired | the hart's program counter is in `acquire`'s loop with the lock in its register | C, at every acquire | the lock's owner word names the hart | S | R3:163, 168-170 |
| the clock advances | the tick count is `t` | S | it is `t + 1` | S | R3:164 |
| system calls return | the last user-boundary event of the address space is a call | E | a return event, or the process is gone | E, S | R3:165-196 |

Six components carry the escape "some hart's program counter is in `panic`" in their goal
(R3:78).  It weakens a goal and asks nothing of a link.

## The three places that speak of a code position

**T1's trigger.**  State it on memory: the power is on and the hart has not seen the stored
flag.  "Seen" means that the hart's floor of the flag's address is at or past the store's
position; the floor is the oldest store that the hart's next load of the address may read,
and it only rises within an era.  The load that sees the store leaves a persistent receipt
of the floor (`floorLbAt`, `MachCSL/Ctx.lean:72`; `memModel_load_floor`,
`MachCSL/Wp.lean:1547`), and the link holds that receipt once the promise is discharged.
This trigger holds from the power-on until the load that reads the flag, so it covers every
position at which a hart is at the load in a run of the kernel.

**The trigger of "locks are acquired".**  Inferred, no document says it: index the property
by the ticket instead of the code position.  The trigger is that the hart's draw of a ticket
sits at some position of the store order and the owner word has no later entry by the hart.
The goal is that such an entry exists.  Both read memory that the lock's invariant owns.
The plan already asks for ticket locks, since a test-and-set lock starves (R3 §5 and §6).

**The goal of "all secondaries have started".**  Inferred: it asks for one position at which
every hart is past the spin, so it needs each hart's program counter to stay past the spin.
One T1 per hart says the same without that.

## If a statement on a code position is kept

Then the logic must pin the program counter: a shared resource holds part of the hart's cell
and says where it is not.  The model writes the cell at one point of a cycle (`tick_pc`,
`model/Lean_RV64D/LeanRV64D/PcAccess.lean:239`), and reads need only a fraction, so the pin
costs one opening per instruction.  In xv6 the hart is outside the marked code for almost
all of its run, so every instruction of the kernel would show that its next address is
unmarked.  `pcIs`, the resource of the program counter, is named in 59 files of `MachCSL/`
and 623 of `Xv6/`.

The tree has a precedent for the shape.  The rule for a register write takes the side
condition "not `cur_privilege`, or the same value", and the write that crosses the user
boundary has rules of its own that take the client's consent (`MachCSL/Wp.lean`, header).
A pin would add "not the program counter, or the same class of address" to the same rule,
with the class kept by the state interpretation, and a rule for the write that changes
class.
