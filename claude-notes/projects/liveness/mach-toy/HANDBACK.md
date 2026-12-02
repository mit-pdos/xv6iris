# Lane `mach-toy`: the hand-back

The toy's theorem is proved.  A kernel of 30 instructions, on MachCSL's real machine with
8 harts, 4 devices and a power thread, satisfies six items on every run of the bundle of
fairness hypotheses: two safety items, three liveness items and one durability item.
MachCSL's base is on Lantana for it, in an overlay beside the main tree, and
`MachCSL/Liveness/` is restated on Lantana's theory.  The answer to the lane's question is
yes: ToyMach's patterns carry to MachCSL, with five changes that the switch of xv6's
proofs must take over.  One thing waits for the owner: the theorem rests on a change of a
declared fairness assumption, built on a branch of its own.

Written by the integrator on 2026-12-02, on branch `agent/mach-toy-next` at the merge of
task B6.  The numbers are the integrator's last measure on that tip, unless a prover is
named.  `toy/README.md` describes the overlay, `plan.md` the stages, `log.md` every merge.

Terms.  The *overlay* is the lake package `toy/`: it links the main tree's `MachCSL/`,
replaces the files that Lantana forces to change, and adds new ones.  The *base* is the
part of MachCSL that states the ghost state, the threads' weakest preconditions, the power
thread's rule and adequacy.  The *switch* is the planned move of MachCSL's and xv6's
proofs onto Lantana.  A thread's *bill* is the set of obligations it pays fuel for at each
of its steps.  A *promise* is an obligation with an until, made through an era's crash
registry.  The *link* is the registry's resource that ties the registered promises to the
state.  An *era* is the time from a power-on to the next cut.

## The theorem

```lean
-- toy/MachToy/TheoremClosed.lean
theorem toy_theorem_closed : ToyTheorem

-- toy/MachToy/Spec.lean
def ToyTheorem : Prop := ∀ τ : Run, Fairness.Hyps τ → ToySpec τ
def ToySpec (τ : Run) : Prop :=
  noStuck τ ∧ eventsWellFormed τ ∧ primaryStores τ ∧ leavesSpin τ ∧ bytesLive τ ∧
    writeDurable τ
```

`Run` is a trace of Lantana with events.  `Fairness.Hyps τ` (`MachCSL/Liveness/Hyps.lean`)
says: `τ` is a behaviour from the power thread alone, at generation 0 with the power off;
it is fairly scheduled; every declared action is strongly fair.  The items:

| item | what it says | kind |
|---|---|---|
| 1, `noStuck` | no thread is ever stuck | safety |
| 2, `eventsWellFormed` | power-on and power-off alternate, and in each era the first UART's bytes are a prefix of `0x41, 0x42, 0x43` | safety |
| 3, `primaryStores` | whenever the power is on and the flag is not stored, later it is stored or the power is off | liveness |
| 4, `leavesSpin` | for every secondary: whenever the power is on and it has not seen the stored flag, later it is past the spin or the power is off | liveness |
| 5, `bytesLive` | for every `n`: whenever the first UART's queue is not empty and it has sent `n` bytes, later it has sent more or the power is off | liveness |
| 6, `writeDurable` | always, if the first UART has sent `0x43` so far, the disk's sector holds the kernel's data | durability |

`#print axioms MachToy.toy_theorem_closed`: `propext`, `Classical.choice`, `Quot.sound`,
and fifteen `bv_decide` certificates of byte lemmas in linked files of `MachCSL`, which
the main tree allows.  No `sorry`, `admit`, `axiom` or `native_decide` is in the 80
regular Lean files of the overlay and of `MachCSL/Liveness/`.

The gate on the tip: `toy/tools/relink.sh` prints `287 linked, 8 replaced, 19 new`.  From
an emptied build directory, the toy library and every module of the overlay (313 module
targets) build in 810 jobs, 8 minutes 14 seconds at 8 threads.  `lake build MachCSL` in
the root is green, 737 jobs.  `git diff lean-lantana --stat` shows nothing outside `toy/`,
the notes, `MachCSL/Liveness/`, `MachCSL.lean`, the lakefile, the manifest and the audit's
list.

## What waits for the owner

| what | note |
|---|---|
| **A change of a declared assumption.**  The machine blocks a store whose footprint another hart's reservation overlaps, wherever the footprint lies; the hart's progress assumption covered footprints in RAM only.  The lane changed the assumption to cover every pending store and exclusive read (commit `da3dd7b05`).  The theorem rests on it. | `decision-blocked-retries.md`: three ways, the integrator's recommendation, what the change did in `MachCSL/Liveness/`.  Until the owner decides, `agent/mach-toy` stops before that commit and `agent/mach-toy-next` has everything. |
| The statements of the power thread's rule and of adequacy | `checkpoint-M1.md`; proved since as stated |
| How a hart under a bill uses the rules; the thread in the ambient instance | `checkpoint-M2.md` with its addendum |
| The kernel's bytes for the durable write and item 6's statement | `briefs/D5-design.md` |
| The first UART's bytes are promised by the primary, not by the UART's root | the log's entry for task S2 |
| Options inherited from the main tree in replaced files: `synthInstance.checkSynthOrder false` on `MachGS.mem` (`Resources.lean`), `hygiene false` twice (`WpDevDisk.lean`) | none was added; the lane's own options raise limits (`maxHeartbeats`, `maxRecDepth`) or set the tactic's `swp_run.memStop`, as the neighbours they copy |
| The audit's tool | it loads `Xv6` and `MachCSL` into one environment and finds none of the 119 liveness theorems until the main tree's base is on Lantana |

## The questions of the hand-off

**Q1, how much of MachCSL re-checks unchanged.**  Of the 293 files of `MachCSL/`, 285 are
linked and compile again with no change, and 8 are replaced; one of those is the kernel's
image.  The seven replaced files of the logic against the main tree's, by a line diff:

| file | main tree | overlay | added | removed |
|---|---|---|---|---|
| `Resources.lean` | 2,149 | 2,592 | 586 | 143 |
| `Wp.lean` | 2,324 | 3,157 | 1,001 | 168 |
| `HartCustody.lean` | 128 | 148 | 55 | 35 |
| `WpDev.lean` | 773 | 1,771 | 1,133 | 135 |
| `WpDevDisk.lean` | 723 | 728 | 6 | 1 |
| `Power.lean` | 825 | 1,702 | 1,293 | 416 |
| `Adequacy.lean` | 816 | 1,080 | 549 | 285 |

The base has 19 new files, 5,370 lines.  What kept the linked files' statements: a hart's
weakest precondition at every counts and the empty bill under the old name; the names of
Iris-Lean's invariant library exported from Lantana inside namespace `MachCSL`; the
thread, like the era, in the ambient instance.

**Q2, does the rank pay when the program is a Sail term.**  Yes.  A step that answers an
event or a choice lands on a subterm, and the ledger pays it from fuel at the rank of the
hart's term.  Only the cycle boundary does not land below; it costs one unit `hartLarge`
of each obligation of the bill.

**Q3, how a bill passes through the instruction rules.**  `swp`, the weakest precondition
of a sub-computation, is stated at the ambient thread and at every bill, with no
condition.  For the bill, one definition and eight proofs of `Wp.lean` changed (task D2);
for the thread, twelve proofs of `Wp.lean` and one of `HartCustody.lean` (task M2b).  No
statement of the 251 event rules, the stage specifications or the 370 instruction rules
changed.  An instruction under a bill is a cycle schema at a bill applied to the
instruction's existing execute-stage fact.  Each schema is proved a second time.  Of the
nine schemas that xv6 uses, one exists at a bill (`wpLoopIn_m_base`, with a second form
that names obligation witnesses at the boundary).  A blocked retry of a store is paid by
the ledger, from a witness of the hart's progress assumption that the ledger holds for
each hart.

**Q4, how counts pass.**  Every rule is uniform in the counts.  The exact counts exist in
the base lemma, at each step.  The count of the hart's progress assumption sits in the
ledger with its witness.  A rule that waits names a witness of the instance's thread.  The
base keeps a receipt of the hart's floor for every grant of visibility, so that a refused
load always yields the witness's credit.

**Q5, one registry per era.**  It works.  The members of era `g`'s group are the threads
of generation `g` in the pool; the state interpretation holds the outer half of their
record; a device's fork adds a member; the cut crashes exactly them.  The power-on is one
step on the late lifting lemma.  The client's group is a class over the fixed record,
because a group's guarantees are read through the state interpretation.  A step's accessor
may answer that the era is over, and the base lemma refutes it.

**Q6, the wait under TSO.**  `wpIn_m_ld_wait` (`toy/MachCSL/WpAt.lean`): a plain load
through an accessor, with a witness of the visibility assumption.  On a granted load the
view read at is at or past the store; on a refused one the witness has a credit.  The main
tree's load scripts run again with one new leaf.

**Q7, the statement.**  Above.  The bundle gives Lantana's two hypotheses
(`Fairness.adequacy`).  Item 4's trigger is on memory: the hart has not seen the stored
flag.  No program counter is pinned.

## What was built, by thread

| thread | theorem | its promises |
|---|---|---|
| the primary, hart 0 | `primary_promise` | `stores` (the flag is stored), discharged at the flag's store; `sends j` for each byte it stores to the first UART, discharged once the byte is known sent; it waits in its two loops on the root's promise |
| each secondary | `secondary_promise` | `leaves x` (it is past the spin); it waits on `stores`, then on the visibility of the store |
| the first UART's root | `root_loop` | `pops b` (more than `b` bytes are sent, or the queue is empty), a standing promise, made anew at each discharge; it waits on the fairness of its transmit arm |
| the second UART, the interrupt controller | at the empty bill | none |
| the disk's root and its serving task | `disk_req_safe`, at the empty bill | none; the write's durable fact is a persistent fragment of the disk's ghost map |

The boot hook (`toyBootHook_holds`) makes the era's first eleven promises at each
power-on.  The items follow on traces from the readings of the promises
(`toy/MachToy/ItemsOnTraces.lean`), which the link and the trace predicate guarantee
(`guar_toyLink`, `guar_toyObsPred`).  The toy is 41 files, 14,162 lines.

## ToyMach's patterns on MachCSL

| pattern of ToyMach | on MachCSL | reason |
|---|---|---|
| the ledger: fuel at the rank of the thread's program | carried over, with the rank's fuel scaled | a granted access must free the fuel of the next witness's package |
| every rule stated a second time at a bill | replaced by `swp` at every bill and a schema at a bill | 370 rules |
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
| readings free of ghost state; the items by the registry's two lemmas on traces | carried over, with no new general lemma about traces | |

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
   the base; `toy/README.md` says for each what becomes of it.
2. Prove each cycle schema once more at a bill and derive the main tree's from it.  One
   of nine exists; the compressed-instruction schema does not.
3. Let the main tree's accessors answer that the era is over: `devWriteAU` and
   `devReadAU` gain the alternative, their leaves pass it to the base lemma, and every
   client that builds one answers the other case.  The overlay has it as a variant for the
   byte store (`toy/MachCSL/WpMmodeDevDead.lean`).  A store to RAM that must open the
   registry in its step would need the same in its accessor.
4. Give the device side what the hart side has: the progress assumption of a DMA write
   without its condition on the footprint, a witness of it in the device's entry of the
   ledger, a scaled rank; a rule for a device's step at a bill for the disk
   (`wpDevAt_localD` is the model for a local device).
5. Small things in main-tree files: `writeAU`'s continuation hands over that the store's
   position is positive; the lemmas of `toy/MachCSL/DiskImgRange.lean` join `DiskImg.lean`;
   `execSpecPP.frameRes` of `WpAt.lean` is the main tree's `execSpecPP.frame`.
6. Undo what the name clash forced in the main package: the `globs` of the library, five
   lemmas proved twice in `Fairness.Mem`, `TickRestart.lean` apart from `Cycle.lean`, the
   stutter allowed in `first_step`.

## Differences from the hand-off's design

1. Lantana is required from GitHub; the notes are tracked.
2. `MachCSL/Liveness/` is re-implemented on Lantana, with no bridge and no theory of its
   own, by the owner's decision.
3. Stage M5 is new: the kernel writes one sector durably, and item 6 says so.  The
   kernel has 30 instructions, not 15.
4. Item 4's trigger is on memory, and no program counter is pinned.
5. `swp` is not parametric in the thread and its bill by a quantifier: the thread is in
   the ambient instance.
6. The ledger pays blocked retries, with the change of the progress assumption above.
7. The first UART's bytes are promised by the hart that stores them; the root's standing
   promise has the escape "or the queue is empty" and no clause in the link.
8. A step's accessor may answer that the era is over.
9. The base keeps receipts of the floor beside a hart's counts.

## How the lane ran

The integrator cut the work into tasks, 46 briefs under `briefs/`, and handed them to
provers on Opus 5.5, at most three at once, each in its own worktree.  Every task stated
the hypothesis it tested.  The hypotheses that were refuted changed the design: the bill
by a quantifier alone (the blocked retry), the wait through exact counts, a rule at every
thread that names a witness of one thread, the UART's promise held by the root, the
registry opened in a step.  No task ended with a `sorry`.
