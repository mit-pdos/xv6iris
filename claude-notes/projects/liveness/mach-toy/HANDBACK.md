# Lane `mach-toy`: the hand-back (draft)

MachCSL's base is on Lantana, in an overlay beside the main tree, and a toy kernel of 30
instructions is being proved on it against a theorem of six items.  On the day of this
draft, item 1 is closed, items 2 to 6 are reduced to one hypothesis that is in work, and
one question waits for the owner.  The answer to the lane's question is yes: ToyMach's
patterns carry to MachCSL's real machine, with four changes that the switch of xv6's
proofs must take over.  They are listed under "What the switch should do".

A draft, written by the integrator on 2026-12-02 on branch `agent/mach-toy-next`.  It is
completed when the theorem is closed.  The numbers are those of `log.md` and of
`toy/README.md`, which names the command behind each.

Terms.  The *overlay* is the lake package `toy/`: it links the main tree's `MachCSL/`,
replaces the files that Lantana forces to change, and adds new ones.  The *base* is the
part of MachCSL that states the ghost state, the threads' weakest preconditions, the power
thread's rule and adequacy.  The *switch* is the planned move of MachCSL's and xv6's
proofs onto Lantana.  A thread's *bill* is the set of obligations it pays fuel for at each
of its steps.  A *promise* is an obligation with an until, made through an era's crash
registry.  The *link* is the registry's resource that ties the registered promises to the
state.

## Where things stand

| what | state | where |
|---|---|---|
| the base on Lantana | whole: ghost state, the hart's and the device's weakest preconditions, the power-on, the cut, adequacy | `toy/MachCSL/`, 8 files replaced, 287 linked, 19 new |
| `MachCSL/Liveness/` on Lantana | done; xv6's own theory of fairness and traces is deleted | the main package |
| item 1, no thread is ever stuck | closed: `MachToy.toy_safe_closed` | `toy/MachToy/Safe.lean` |
| items 2 to 6 on traces | proved from the readings | `toy/MachToy/ItemsOnTraces.lean` |
| the trace predicate's guarantee (items 2, 6) | proved | `toy/MachToy/TracePred.lean` |
| the link and its guarantee | proved | `toy/MachToy/Group.lean` |
| a secondary under its promise (item 4) | proved, `secondary_promise`; its last premise goes with task M2g | `toy/MachToy/SecondaryPromise.lean` |
| the first UART's root under its promise (item 5, device side) | proved, `root_loop` | `toy/MachToy/UartRoot.lean` |
| the primary under its promises (items 3 and 5, hart side) | in work, task M2e | |
| the theorem from the boot hook | in work, task A4 | |
| the boot hook with promises | not started | |

Two branches.  `agent/mach-toy` holds everything up to and without a change of a declared
fairness assumption.  `agent/mach-toy-next` holds that change (`da3dd7b05`) and all work
since.  The owner chooses among three ways to close the gap behind it:
`decision-blocked-retries.md`.

## The questions of the hand-off

**Q1, how much of MachCSL re-checks unchanged.**  Of the 293 files of `MachCSL/`, 285 are
linked and compile again with no change, and 8 are replaced; one of those is the kernel's
image.  All 286 linked modules that the lane measures (the 285 and `Xv6.UmodeArith`)
re-check after every change of the base, the last time in 790 jobs and 9 minutes at 4
threads.  The seven replaced files of the logic against the main tree's:

| file | lines added | removed | of |
|---|---|---|---|
| `Resources.lean` | 585 | 142 | 2,149 |
| `Wp.lean` | 819 | 168 | 2,324 |
| `HartCustody.lean` | 55 | 35 | 128 |
| `WpDev.lean` | 1,100 | 111 | 773 |
| `WpDevDisk.lean` | 6 | 1 | 723 |
| `Power.lean` | 1,284 | 410 | 825 |
| `Adequacy.lean` | 544 | 280 | 816 |

What kept the statements: a hart's weakest precondition at every counts and the empty
bill under the old name; the names of Iris-Lean's invariant library exported from Lantana
inside namespace `MachCSL`; the thread, like the era, in the ambient instance.

**Q2, does the rank pay when the program is a Sail term.**  Yes.  A step that answers an
event or a choice lands on a subterm, and the ledger pays it from fuel at the rank of the
hart's term.  Only the cycle boundary does not land below; it costs one unit `hartLarge`
of each obligation of the bill.

**Q3, how a bill passes through the instruction rules.**  `swp` is stated at the ambient
thread and at every bill.  One definition and eight proofs of `Wp.lean` changed for it,
and no statement of the 251 event rules, the stage specifications or the 370 instruction
rules.  An instruction under a bill is a cycle schema at a bill applied to the
instruction's existing execute-stage fact; each schema is proved a second time (three are,
of xv6's nine).  A blocked retry of a store is paid by the ledger, from a witness of the
hart's progress assumption that the ledger holds for each hart; this is the part that
rests on the owner's pending decision.

**Q4, how counts pass.**  Every rule is uniform in the counts.  The exact counts exist in
the base lemma, at each step.  The count of the hart's progress assumption sits in the
ledger with its witness.  A rule that waits names a witness of the instance's thread, and
the base keeps a receipt of the hart's floor for every grant of visibility, so that a
refused attempt always yields the credit.

**Q5, one registry per era.**  It works.  The members of era `g`'s group are the threads
of generation `g` in the pool; the state interpretation holds the outer half of their
record; a device's fork adds a member; the cut crashes exactly them.  The power-on is one
step on the late lifting lemma and needed one lemma on the pool that the design had not
foreseen.  The client's group is a class over the fixed record, because a group's
guarantees are read through the state interpretation.

**Q6, the wait under TSO.**  `wpIn_m_ld_wait` (`toy/MachCSL/WpAt.lean`): a plain load
through an accessor, with a witness of the visibility assumption; on a granted load the
view read at is at or past the store, on a refused one the witness has a credit.  The
main tree's load scripts run again with one new leaf.

**Q7, the statement.**  `ToyTheorem : Prop := ∀ τ, Fairness.Hyps τ → ToySpec τ`
(`toy/MachToy/Spec.lean`), on Lantana's runs with events.  `Fairness.Hyps`
(`MachCSL/Liveness/Hyps.lean`) is a behaviour from the power thread alone, at generation 0
with the power off, fairly scheduled, with every declared action strongly fair; it gives
Lantana's two hypotheses (`Fairness.adequacy`).  Item 4's trigger is on memory: the hart
has not seen the stored flag.

## ToyMach's patterns on MachCSL

| pattern of ToyMach | on MachCSL | reason |
|---|---|---|
| the ledger: fuel at the rank of the thread's program | carried over, with the rank's fuel scaled | a granted access must free the fuel of the next witness's package |
| every rule stated a second time at a bill (`RulesAt.lean`) | replaced by `swp` at every bill and a schema at a bill | 370 rules |
| the thread holds all its counts, exactly | adapted: uniform in the rules, exact in the base lemma | the rules must re-check unchanged |
| the primary's store takes a witness of progress and a reserve | replaced: the ledger holds the witness and pays | no store rule's statement may change |
| the wait at the load's step with a witness | carried over; the thread joins the ambient instance, and the base keeps receipts of the floor | a rule at every thread cannot name a witness of one thread; uniform counts cannot exclude a grant before the load |
| the secondary's two waits | carried over, with laps of two instructions | |
| the era's registry with fixed members, their record with the killer | adapted: the record's outer half in the state interpretation | a device may fork during an era |
| the power-on on the late lifting lemma; the cut by `crash_open` and `crash_close_si` | carried over | |
| the formula that holds the current era's registry, kept by the client | adapted: kept by the base (`erasAlways`) | the power thread's rule is the base's |
| goals that read "or generation `g` is over"; first promises made at the power-on | carried over | |
| the device's standing promise for the bytes, with the escape "or the queue is empty" | replaced: the hart that stores a byte promises it and waits on the root's standing promise | MachCSL's UART can lose queued bytes without a send; only the program logic knows the code never does |
| the rules take "the era is over" from an accessor and refute it | carried over, after the lane first left it out | a link that holds a share of a device's mirror is opened inside a step |
| readings free of ghost state; the items by the registry's two lemmas on traces | carried over, with no new general lemma | |

## What belongs in Lantana

| what | where it is |
|---|---|
| a definition and three lemmas on actions and fair scheduling: `Action.response`, `weakFair_of_own_certain`, `strongFair_of_response`, `fairScheduling_map` | `MachCSL/Liveness/ForLantana.lean` |
| `Cfg.crashed_set_append_eq`: a step that keeps one thread's status and appends threads that are not crashed keeps the crashed threads | `toy/MachCSL/Bills.lean` |
| four lemmas of the lifting chain with the model update between the opening of the state interpretation and the step kept; Lantana's lemma drops it, so a witness allocated there cannot reach the step | `toy/MachCSL/LiftMupd.lean` |
| two facts proved inline for xv6's assumptions: an action enabled at finitely many positions is strongly fair; a convex condition holds eventually always or eventually never | `MachCSL/Liveness/Spec.lean` |
| a redeclaration: Lantana's language file and Iris-Lean's weakest precondition both declare `Iris.Stuckness.MaybeReducible`, so no module can import both | Lantana's `ProgramLogic/Language.lean` |

## What the switch should do

1. Take the seven replaced files of the logic into the main tree, and the new files of
   the base (`toy/README.md` says for each what becomes of it).
2. Prove each cycle schema once more at a bill and derive the main tree's from it; three
   of nine exist, and the compressed-instruction schema does not.
3. Fold the answer "the era is over" into the two base lemmas (task M2g) and into the main
   tree's accessors: `devWriteAU` and `devReadAU` gain the alternative, their leaves
   refute it, every client that builds one answers the other case.
4. Give the device side what the hart side has: the progress assumption of a DMA write
   without its condition on the footprint, a witness of it in the device's entry of the
   ledger, a scaled rank; and a variant of the local-device rule that lets a link hold a
   share of the mirror (`wpDevAt_localD` is the model).
5. Small things in main-tree files: `writeAU`'s continuation hands over that the store's
   position is positive; the lemmas of `toy/MachCSL/DiskImgRange.lean` join `DiskImg.lean`.
6. Undo what the name clash forced in the main package: the `globs` of the library, five
   lemmas proved twice in `Fairness.Mem`, `TickRestart.lean` apart from `Cycle.lean`, the
   stutter allowed in `first_step`, and the audit's tool, which finds the 119 liveness
   theorems only then.

## Open with the owner

| what | note |
|---|---|
| how to close the gap between the machine's blocking of an access and the progress assumption | `decision-blocked-retries.md`; the lane built the second way on `agent/mach-toy-next` |
| the statements of the power thread's rule and adequacy | `checkpoint-M1.md`; proved since as stated |
| how a hart under a bill uses the rules; the thread in the ambient instance | `checkpoint-M2.md` with its addendum |
| the kernel's bytes for the durable write and item 6's statement | `briefs/D5-design.md`; merged since |
| the first UART's bytes are promised by the primary, not by the UART's root | the log's entry for task S2 |
| an option inherited from the main tree in `Resources.lean`, `set_option synthInstance.checkSynthOrder false`, on `MachGS.mem` | it moved with the definition and was not added |
