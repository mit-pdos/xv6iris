# The overlay `toy/`: MachCSL's base on Lantana, and a toy kernel proved on it

`toy/` is a second lake package inside this tree.  It compiles the main tree's `MachCSL/` again
with its base moved from Iris-Lean's weakest precondition onto Lantana's.  It proves a toy kernel
of 30 instructions on that base.  Eight files of `MachCSL/` are replaced, the other 285
are used as they are through symbolic links, and 19 files of the base are new.  All 286 linked
modules that the lane has measured compile again with no change.  The toy's theorem is closed.
Its six items hold on every run that satisfies the bundle of hypotheses, a fair run from the
power thread alone (`MachToy.toy_theorem_closed`, `toy/MachToy/TheoremClosed.lean`).  The
theorem has no other premise.  It rests on a change of a declared fairness assumption that the
owner has not approved yet, so it is on the branch `agent/mach-toy-next` (the section on the
two branches).

Lantana is a liveness logic for Iris-Lean (`https://github.com/mit-pdos/lantana`, pinned at
`d5b9b18d07195d37ad25faff208813c9d158ead2`, the tip of its branch `agent/machine`).  MachCSL's
*base* is the part that states the ghost state, the weakest preconditions of a hart and of a
device thread, the power thread's rule and adequacy.  Every rule above it is derived from it.
The *switch* is the planned move of MachCSL's and xv6's proofs onto Lantana's weakest
precondition, and this package is its first part, done for a small client.  The work is lane
`mach-toy`.  Its plan is `claude-notes/projects/liveness/mach-toy/plan.md`, its history is
`log.md` beside it, and the provers' reports are under `briefs/` there.  This document says what
a reader needs to build, check and change the package.  The plan, the log and the reports have
the rest.

## What the overlay is, and why it is a package of its own

The directory `toy/MachCSL/` mirrors the main tree's `MachCSL/`.  A *linked* file is a symbolic
link to the main tree's file.  A *replaced* file is a regular file of the overlay at the same
path, listed in `toy/REPLACED`.  A *new* file is a regular file that only the overlay has.  Lake
compiles every linked file again, against the replaced ones.  Two more links sit outside that
directory: `toy/MachCSL.lean`, the main tree's root module, and `toy/Xv6/UmodeArith.lean`.  The
second is the one file of `Xv6/` that a module of `MachCSL/` imports (`MachCSL/UMemMisPlan.lean`).
`toy/MachToy/` holds what only the toy has: its kernel's code facts, its proofs and its theorem.

| kind of file | count |
|---|---|
| linked: 285 under `toy/MachCSL/`, the root `MachCSL.lean`, `Xv6/UmodeArith.lean` | 287 |
| replaced | 8 |
| new, under `toy/MachCSL/` | 19 |
| the toy's, under `toy/MachToy/`, beside the root `toy/MachToy.lean` | 41 |

A package of its own keeps the main package green while the base changes.  The main tree's
`MachCSL/` and all of `Xv6/` stay on Iris-Lean's weakest precondition and keep building, so the
lane's branch can be merged or dropped at any time.  A branch that changed the base in place
would stop `Xv6/` from building until the switch is done, and it could not be merged.  The toy's
image replaces xv6's in the overlay alone, and `MachCSL/Lang.lean`, the trusted definition of
the machine, is not edited.  The list in `toy/REPLACED` is the measure of the switch: it names
the files of MachCSL that Lantana forces to change.  At the switch the main tree takes seven of
the eight replaced files.  Their instance, state interpretation, base lemmas and adequacy are
the real ones, which the switch keeps (the hand-off, §2).  `KernelElf.lean` is the toy's image
and stays here, and the toy can stay as a test.

The overlay shares the main package's dependencies.  `toy/lakefile.toml` requires the same four
packages at the same revisions as `lakefile.toml`.  Its `packagesDir = "../.lake/packages"`
points at the main tree's fetched packages, so nothing is fetched or built twice, and the model
is required by path.  The manifest `toy/lake-manifest.json` is written by hand from the main one,
because `lake update` fails: Lantana's own manifest names `ordinals` by a path relative to
Lantana's directory.  The overlay has three libraries: `MachCSL`, `Xv6` with the one module
`Xv6.UmodeArith`, and `MachToy`.  Each repeats the main lakefile's `leanOptions`, because lake
options are not inherited and a linked file must compile as it does in the main tree.  Only the
lane's integrator changes a lakefile or a manifest.

### The name clash between Iris-Lean and Lantana

Lantana's `Lantana/ProgramLogic/Language.lean` and Iris-Lean's
`Iris/ProgramLogic/WeakestPre.lean` both declare `Iris.Stuckness.MaybeReducible`, so no module
can import both.  The main tree's base imports Iris-Lean's weakest precondition
(`MachCSL/Resources.lean`), and the liveness files `MachCSL/Liveness/` are stated on Lantana.
That forces four things in the main package, each to be undone at the switch.

1. The main library `MachCSL` has `globs = ["MachCSL", "MachCSL.Liveness.+"]`.  The liveness
   files are built beside the root module, and the root does not import them.
2. A liveness file cannot import `MachCSL.Resources`.  Five small lemmas of it are proved again
   in `Fairness.Mem` (`MachCSL/Liveness/Cycle.lean`).  One fact about the restarted cycle sits
   apart in `MachCSL/Liveness/TickRestart.lean`, the one liveness file not on Lantana.
3. `first_step` (`MachCSL/Liveness/Hyps.lean`) allows a stutter of the power thread at the
   start.  The lemma that the power thread can step sits above `MachCSL/Wp.lean`, which a
   liveness file cannot import.
4. The audit's tool loads `Xv6` and `MachCSL` into one environment, so it finds none of the
   119 names of `tools/audit/liveness.txt` until the main tree's base is on Lantana.

In the overlay the clash does not arise, because no file imports Iris-Lean's weakest
precondition.  The replaced files import Lantana's.  Of Iris-Lean's program logic the overlay
imports only the language (`MachCSL/Lang.lean`) and its evaluation contexts
(`toy/MachCSL/LantanaLang.lean`).  So a toy file imports the base and the liveness files
together, and the toy's root imports the theorem's statement.  Iris-Lean's invariant library is
not imported either.  `toy/MachCSL/LantanaNames.lean` makes its names `inv`, `inv_acc`,
`inv_alloc`, `inv_iff` and `inv_acc_timeless` stand for Lantana's inside namespace `MachCSL`,
where the linked files use them.

## How to build and check it

Run one `lake build` per tree at a time.  `LEAN_NUM_THREADS=4` is a prover's setting, and the
integrator uses 8.  The commands, from `toy/`:

```
cd toy
# the toy library
LEAN_NUM_THREADS=4 lake build MachToy
# the gate: the toy library and the three measured modules
LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.HartCustody +MachCSL.WpMmodeWait2 +MachCSL.UMemMisPlan
# everything the overlay has: the gate and every module under MachCSL/ and Xv6/
LEAN_NUM_THREADS=4 lake build MachToy $(find MachCSL Xv6 -name '*.lean' | sed 's/\.lean$//; s|/|.|g; s/^/+/')
# the trusted language, with the image
LEAN_NUM_THREADS=4 lake build +MachCSL.Lang
```

The main package's liveness files are built from the tree's root, with
`LEAN_NUM_THREADS=4 lake build MachCSL`.  The job counts below are today's, printed by
`lake build --no-build` with the same targets.  The times are those of the log and the reports,
on this machine, at the state of the tree they name.  A library's *cone* is the set of modules
it imports, directly or not.

| build | what it covers | jobs | time recorded |
|---|---|---|---|
| the toy library | the root `MachToy` and the 41 toy modules, 25 of the 27 regular files of `toy/MachCSL/`, and 130 of the 287 linked modules | 652 | none recorded |
| the gate | the toy library and the three modules outside its cone, so all 27 regular files | 658 | 85 s wall at 6 threads, the first build after task T1d's merge (588 jobs then); 1 min 54 s wall and 9.5 min CPU at 4 threads from an emptied build directory (task D2, 590 jobs then) |
| everything | the toy library and 313 module targets: 285 linked, 27 regular, `Xv6.UmodeArith` | 810 | 494 s wall at 8 threads from an emptied build directory (the integrator's measure at task B6's merge); 9 min 19 s wall and 31 min CPU at 4 threads from an emptied build directory (task M2g, 799 jobs then) |
| the language | `MachCSL/Lang.lean` and the 14 modules of `MachCSL` below it, the image among them | 369 | 7 s wall (task I0) |
| the main package | in the root: the main framework on Iris-Lean, and the 11 files of `MachCSL/Liveness/` beside it | 737 | none recorded |

The *measured modules* are the modules a gate names beside `MachToy`, so that the gate builds
what the toy library does not import.  Today three are outside its cone: `HartCustody` and
`WpMmodeWait2`, regular files that no toy file imports, and `UMemMisPlan`, the linked module
that imports `Xv6.UmodeArith`.  The log's gates before the merge of task W1 named other
modules, such as `Power`, `Adequacy` and `WpAt`, which the toy library already reaches.

A change to a replaced file rebuilds every linked module above it.  For `Resources.lean` that is
about 8 minutes of wall time at 4 threads (the brief of task P1a).  Two linked modules take
about 200 s each, `UMemRam` and `UMemAmoPhys` (task C2b's report), and both are outside the toy
library's cone.  Use the lean-lsp tools between builds.  One warning is expected: `if_pos` is
deprecated at `toy/MachCSL/WpDev.lean:500`.

Do not build the library `MachCSL` in `toy/`.  Its root is the main tree's `MachCSL.lean`, the
one linked module that no measure has built in the overlay.  The commands above use module
targets.

### The links: `relink.sh` and its three counts

`toy/tools/relink.sh` makes the links again.  It is idempotent and runs from anywhere.  Run it
after a file of the main tree's `MachCSL/` is added or removed, and after a change to
`toy/REPLACED`.  It prints three counts.

```
$ toy/tools/relink.sh
relink: 287 linked, 8 replaced, 19 new
```

*Linked* counts the links it made: every `MachCSL/**/*.lean` of the main tree that
`toy/REPLACED` does not list, the root `MachCSL.lean`, and the files of the script's variable
`extra`, today `Xv6/UmodeArith.lean`.  *Replaced* counts the entries of `toy/REPLACED`.  *New*
counts the regular files under `toy/MachCSL/` that `toy/REPLACED` does not list.  The script
removes a link whose target is gone.  It fails if a listed file is missing or is still a link,
or if a regular file stands at the path of a main-tree file without being listed.

Never edit through a link: an edit of a linked file changes the main tree's file.  To change a
file of the base, delete its link and write a regular file at the same path.  Make it a copy of
the main tree's file, changed only where Lantana forces it.  Then add its path to `toy/REPLACED` and run
`relink.sh`.  The lane changes no file of the main tree's `MachCSL/` outside
`MachCSL/Liveness/`, so a change that `git status` shows there means a file was edited through
a link.

### The scan for forbidden constructs

The lane's gate (the plan's section "The gate") allows no `sorry`, `admit`, `axiom`,
`native_decide` or check-disabling `set_option` in a new or replaced file.  An option that a
replaced file inherits from the main tree is reported when the file is copied.

```
cd toy
grep -rnwE 'sorry|admit|axiom|native_decide' MachCSL MachToy
grep -rn 'set_option' MachCSL MachToy
```

`grep -r` does not follow the links, so it reads only the overlay's regular files.  Today the
first command prints nothing.  The second prints 34 lines, the options of the last section.  The
gate has two more checks.

- `#print axioms MachToy.toy_theorem_closed`, in a scratch file that imports
  `MachToy.TheoremClosed`.  At task B6's merge it showed `propext`, `Classical.choice`,
  `Quot.sound` and fifteen `bv_decide` certificates of linked files.  The main tree allows
  those (`README.md`, "What is proved").
- `git diff lean-lantana --stat`, in the tree's root.  It must show nothing outside `toy/`,
  `claude-notes/projects/liveness/`, `MachCSL/Liveness/`, `MachCSL.lean`, `lakefile.toml`,
  `lake-manifest.json` and `tools/audit/liveness.txt`.  The lane's first commit, `3b39f9c9f`,
  brings the project's liveness notes into the tree, so all of
  `claude-notes/projects/liveness/` is in the diff.

## The replaced files

Each replaced file keeps every definition and statement that the linked files use, and changes
only what Lantana forces (the owner's decision 3 in the plan).  Five terms recur below.  A
thread's *bill* is the set of obligations it pays one unit of fuel for at each of its steps.
The *ledger* is the part of the state interpretation that holds every thread's bill and fuel.
A *witness* of a fairness assumption, or of another thread's obligation, gives credits that pay
a waiting thread's steps.  A *blocked retry* is a hart's step in place while another hart's
reservation blocks its store or exclusive read.  The visibility assumption says that a hart
that loads a byte again and again infinitely often reads it at or past a given store.  For each
grant of it that a hart has had, a *floor receipt* says that the hart's later loads of that
byte read at or past that store.  The sizes come from `wc -l` and from
`git diff --no-index --numstat MachCSL/<file> toy/MachCSL/<file>` in the tree's root.

| file | why it is replaced | tasks | lines, main tree | lines, overlay | added | removed |
|---|---|---|---|---|---|---|
| `KernelElf.lean` | the toy kernel's image in place of xv6's: 2688 bytes, the 30 instructions and the one disk request | K1, D5 | 1379 | 83 | 62 | 1358 |
| `Resources.lean` | the ghost state on Lantana's worlds: Lantana's model and temporal ghost state replace Iris-Lean's invariant world; the state interpretation holds the events so far and the ledger; an era's threads are a group of Lantana's crash registry; the ambient instance carries the thread | C1, C2a, C2b, P1a, M2b | 2149 | 2592 | 585 | 142 |
| `Wp.lean` | a hart's weakest precondition is Lantana's, stated at a thread and its bill, and holds the hart's floor receipts; the base lemma comes from Lantana's lifting lemma, and its callback may answer that the era is over, which the lemma refutes; `swp` holds at every bill; the ledger pays blocked retries | C2b, C2c, D2, P1a, M2b, M2f, M2g | 2324 | 3157 | 1001 | 168 |
| `HartCustody.lean` | the custody lemma unfolds the weakest precondition; it is stated on Lantana's and proved by Lantana's custody of the state interpretation | C2b, M2b, M2f | 128 | 148 | 55 | 35 |
| `WpDev.lean` | a device thread's weakest precondition is Lantana's; a forked thread's is `forkWP`; the fork is a base lemma of its own that adds the new thread to the era's group; the base lemma's callback may answer that the era is over, which the lemma refutes | C2c, P1a, M2b, M2f, M2g | 773 | 1771 | 1109 | 111 |
| `WpDevDisk.lean` | one statement, `wpDev_lift_disk`, names `forkWP` where the main tree names Iris-Lean's `WP` | C2c | 723 | 728 | 6 | 1 |
| `Power.lean` | the power-on and the cut on Lantana's crash registry, and the power thread's rule by Löb induction over the two; a forked hart's weakest precondition holds its floor receipts | P1b, M2b, M2f | 825 | 1702 | 1287 | 410 |
| `Adequacy.lean` | adequacy from Lantana's adequacy theorem; its conclusion is about runs, with "no thread is ever stuck" | P1b | 816 | 1080 | 544 | 280 |

`Wp.lean` and `WpDev.lean` keep the main tree's text below one heading each, "Sub-computation
WPs" and "The device mirrors in the interpretation".  The new part is above it, but for one
section of `WpDev.lean` below its heading, task P1a's forking device step.  The header of
every replaced file but `KernelElf.lean` has a paragraph "THE OVERLAY'S COPY" that says what
changed.

## The new files of the base

The 19 new files under `toy/MachCSL/`, by layer from the bottom.  The last column says what
becomes of each when MachCSL itself moves onto Lantana.  Where a header, a report or the
hand-off says it, the column cites it.  Otherwise it is marked as a judgment.

| layer | file | lines | what it holds | tasks | at the switch |
|---|---|---|---|---|---|
| adapters to Lantana | `LantanaNames.lean` | 31 | Iris-Lean's five names of the invariant library, as aliases of Lantana's | C1, C2b, C2c | Judgment: it stays while MachCSL's files use Iris-Lean's plain names |
| | `LantanaLang.lean` | 31 | the trivial evaluation contexts of MachCSL's language, which Lantana's weakest precondition asks for | C2a | it stays; the main tree lacks it only because it is on Iris-Lean (its header) |
| | `LiftMupd.lean` | 395 | four lemmas of Lantana's lifting chain, copied with the model update in front of the step kept | M2b | it goes to Lantana, beside the originals (its header) |
| the ledger | `Ledger.lean` | 948 | each thread's bill and its fuel at the rank of its program; a hart's progress witness | G1, M2b | it stays; the hand-off lists the ledger among the files the switch keeps (§4) |
| | `Bills.lean` | 181 | the model updates that change a bill; one lemma for Lantana | C2b, C2c, P1a, M2b | Judgment: it stays beside the ledger, and its lemma for Lantana goes there |
| rules at a thread and a bill | `WpAtWait.lean` | 140 | a plain load at exact counts with a fairness witness (`wpHartAt_load_wit`) | D2, M2b, M2f, M2g | Judgment: it goes; no proof uses `wpHartAt_load_wit`, and `not_blockedStep_plain` joins `Wp.lean` |
| | `WpAtThread.lean` | 209 | `swp_memRead_wit`, a plain load that names a witness of its own thread, whose refused attempt gives the credit alone; the model's facts that the wait uses | M2a, M2b, M2f, M2g | Judgment: it joins the event rules of `Wp.lean` |
| | `WpAt.lean` | 665 | the machine-mode cycle schema at a bill, with and without obligation witnesses; the fuel of a lap; instruction rules at a bill | D2, M2a, M2b, M2c, M2f, M2g | the schemas join `MachCSL/WpCycle.lean`, each proved once at a bill with the main tree's form at the empty bill (D2's design note, "What the switch of xv6's proofs would have to do") |
| | `WpAtPromise.lean` | 286 | a hart's operations on its era's group, as model updates in front of a step | M2d, M2g | Judgment: it stays |
| | `WpDevDead.lean` | 211 | one step of a local device at its thread and a bill, whose accessor may answer that the era is over (`wpDevAt_localD`); a model update in front of a step, and a fairness witness allocated at its count | M3a, M2g | Judgment: it joins `WpDev.lean`, whose base lemma it stands on, when the main tree's device lifting lemmas gain the same answer (M3a's report, "The fold") |
| machine-mode rules | `WpMmodeBranch.lean` | 253 | `j` and the six conditional branches | R1 | Judgment: these five files import only linked files, and they can join the main tree as they are, beside `MachCSL/WpMmode.lean` |
| | `WpMmodeDev.lean` | 202 | a byte store to a device register | R1 | as above |
| | `WpMmodeDev4.lean` | 170 | a word store to a device register | H2 | as above |
| | `WpMmodeShared.lean` | 450 | `ld` and `sd` of a shared word through accessors; the read accessor `readAUv` | R2 | as above |
| | `WpMmodeShared2.lean` | 170 | `lhu` of a shared halfword | H2 | as above |
| | `WpMmodeWait.lean` | 275 | `ld` with a wait on the visibility of a store | M2c, M2f | Judgment: it stays; task M2f removed its stale case |
| | `WpMmodeWait2.lean` | 178 | `lhu` with a wait | M2c | Judgment: it stays |
| | `WpMmodeDevDead.lean` | 368 | a byte store whose accessor may answer that the era is over, and the path to it from `wpHartIn_lift_paid` | M3h, M2g | task M2g folded its copy of the base lemma into `Wp.lean`; the rest folds into the event rules of `Wp.lean` and the main tree's `devWriteAU`, and only the byte store at a bill is left (M3h's report, "The fold") |
| the disk | `DiskImgRange.lean` | 207 | the disk's ghost map a range at a time, and persistent fragments | K2 | it joins `MachCSL/DiskImg.lean` (its header) |

## The toy

The toy kernel starts on every hart at `0x80000000`.  Hart 0, the primary, stores two bytes to
the first UART and stores a flag.  It then configures the disk with six word stores, polls until
the disk's one request is complete, sends a third byte and halts.  The other seven harts, the
secondaries, spin on a plain load of the flag and halt.  The plan's sections "The kernel" and
"The theorem" give the instructions and the six items.

The toy's proofs use eight more terms.  An *era* is the time from a power-on to the next cut,
and its number is the *generation*.  A *promise* is an obligation made through the era's crash
registry, and its *tag* names its kind.  The *link* is the resource that ties the registered
tags to the machine's state.  A *reading* says how a promise, the link or the client's trace
predicate is read on traces.  The *trace predicate* is the client's resource in the trace
invariant, and it holds facts about the events so far.  The *boot hook* is the client's part of
a power-on.  It makes the era's first promises, if the client has any, gives back the registry
with the link at their tags, and owes the weakest precondition of each of the twelve threads
that the power-on forks.

| stage | files (lines) | what they hold | tasks |
|---|---|---|---|
| the kernel and its image | `Addrs` (130), `Kernel` (539), `RulesCheck` (403); the image is the replaced `toy/MachCSL/KernelElf.lean` | the addresses; each instruction's decode fact; the disk request's bytes; the kernel's text as a resource; each machine-mode rule applied at the toy's instruction of its kind | K1, S1, R1, D5, H2 |
| the threads' safety | `Devices` (361), `Disk` (256), `Flag` (396), `HartBase` (55), `Harts` (278), `HartsAtThread` (74) | the two UARTs and the PLIC; the disk that nobody drives, kept beside the disk with a request; the flag's invariant and its load and store; `primary_safe` and `secondary_safe`; the primary at its thread's instance | T1a, T1b, R2, T1c, H2, M2b |
| the durable write | `Durable` (342), `DiskReq` (996), `DiskServe` (782), `Driver` (212) | the durable fact `sectorDone`, the crash predicate and the write permit; the disk with the kernel's request, safe (`disk_req_safe`); the driver from the flag's store to the halt (`driver_safe`) | K2, D6, H2 |
| the statement, the readings, the items on traces | `Spec` (459), `Readings` (180), `ItemsOnTraces` (203), `TracePred` (368), `UartPinned` (417), `PrimaryPinned` (139) | the six items and `ToyTheorem`; the four tags and their readings; items 2 to 6 from the readings; the trace predicate of items 2 and 6 with its guarantee; the first UART with pinned bytes, and the primary with it | S1, L3b, L3c, D5, S2, U3 |
| the group and the link | `Group` (745) | the link `toyLink`, its guarantee, the toy's group `toyGroup`, and the lemmas by which each thread keeps the link | G2 |
| the threads under promises | `FlagWait` (235), `ToyHart` (151), `FlagPromise` (434), `SecondaryPromise` (574), `BootPromise` (101), `UartStoreDead` (135), `UartRoot` (1754) | the load of the flag with a wait; a hart's instance with the toy's group; the flag's invariant with the primary's promise; a secondary under its promise; the boot's part of that promise; the primary's byte store to the first UART that keeps the link; the first UART's invariant for the link, its root under the promise `pops b` that it renews for ever, what the waiting primary gets, and the boot's part for the UART | M2c, M2d, M3h, M3a, M2f, M2g |
| the primary under its promises | `PrimaryFront` (254), `PrimaryWait` (157), `PrimaryLoops` (177), `PrimaryThird` (186), `PrimaryDriver` (286), `PrimaryPromise` (252), `PrimaryBoot` (189) | its operations on the first UART's promises in front of a step; its wait on the root's promises; its instructions and the laps of its two loops at a bill; the third byte and the halt; the driver and the poll; `primary_promise`, from the kernel's entry; the boot's part | M2e |
| the boot client with no promise, and item 1 | `Slots` (123), `Boot` (753), `Safe` (277) | the slots of a client that makes no promise and writes one sector; the boot client of the twelve threads; `toy_safe` and `toy_safe_closed` | T1d, T1e |
| the client with promises, and the closed theorem | `SlotsPromise` (169), `Theorem` (198), `BootHookPromise` (387), `TheoremClosed` (35) | the slots of the client with promises and its boot hook as a statement; the theorem from that hook; the hook's proof, `toyBootHookP`; the hook in the form the theorem takes, and `toy_theorem_closed` | A4, B6 |

The toy's theorem `ToyTheorem` (`toy/MachToy/Spec.lean`) says that the six items hold on every
run that satisfies the bundle of hypotheses `Fairness.Hyps` (`MachCSL/Liveness/Hyps.lean`).
Such a run is a behaviour from the power thread alone, with the power off at generation 0,
fairly scheduled, and with every declared fairness assumption strongly fair.  On 2026-12-02 all
six items are closed: `MachToy.toy_theorem_closed : ToyTheorem`
(`toy/MachToy/TheoremClosed.lean`) has no premise.  The table says how each item follows.

| item | says | follows from | the promises it rests on |
|---|---|---|---|
| 1 | no thread is ever stuck | adequacy's conclusion | none |
| 2 | power-on and power-off alternate, and each era's bytes of the first UART are a prefix of `0x41, 0x42, 0x43` | the trace predicate's reading (`toy/MachToy/ItemsOnTraces.lean`), which the predicate guarantees (`toy/MachToy/TracePred.lean`) | none |
| 3 | whenever the power is on and the flag is not stored, later it is stored or the power is off | the eras' reading | `stores`, the primary's (`primary_promise`, `toy/MachToy/PrimaryPromise.lean`) |
| 4 | for every secondary: whenever the power is on and it has not seen the stored flag, later it is past the spin or the power is off | the eras' reading | `leaves x`, each secondary's (`secondary_promise`, `toy/MachToy/SecondaryPromise.lean`) |
| 5 | for every `n`: whenever the first UART's queue is not empty and it has sent `n` bytes, later it has sent more or the power is off | the eras' reading | `sends j`, the primary's (`primary_promise`), and `pops b`, the first UART's root's (`root_loop`, `toy/MachToy/UartRoot.lean`) |
| 6 | always: once the first UART has sent the third byte in some era, the disk's sector holds the kernel's data | the trace predicate's reading | none |

The proof has three steps.  `toyTheorem_of_items` (`toy/MachToy/ItemsOnTraces.lean`) gives
`ToyTheorem` from adequacy's conclusion at the toy's trace specification.
`toyTheorem_of_bootHook` (`toy/MachToy/Theorem.lean`) gives that conclusion from the boot hook
of the client with promises, through the overlay's adequacy theorem (`riscvPowerAdequacy`,
`toy/MachCSL/Adequacy.lean`).  `toyBootHookP` (`toy/MachToy/BootHookPromise.lean`) proves the
hook.  At each power-on it makes `stores`, `sends 0` and `sends 1` under the primary, `leaves x`
under each secondary and `pops 0` under the first UART's root, each with the fuel its proof
needs.  The primary makes `sends 2` itself.  `MachToy.toy_safe_closed` (`toy/MachToy/Safe.lean`)
stays beside the theorem: it is item 1 alone, for the client that makes no promise.

## What a change must respect

### The statements the linked files use

A linked file compiles against the replaced ones only if they keep what it uses.  Each replaced
file keeps the following for that reason.  The reports of tasks C1, C2b and C2c, and the log's
entries for tasks P1b and M2b, give the details.

- `Resources.lean` keeps every field, definition and lemma with its name and statement, but
  two: the record loses the field `obsTotal`, and `obsInterp` reads the events so far.  Later
  tasks add the era's group and the ambient thread.
- `Wp.lean` keeps `wpHart`, `wpLoop`, `swp`, `wpHart_lift_obs` and `wpHart_lift` as the main
  tree states them.  Below the heading "Sub-computation WPs" its text is the main tree's but for
  the definition of `swp` and eight proofs, and no statement changed.
- `WpDev.lean` keeps `wpDev` as the main tree defines it, `genCert -∗ devWP genId d tid m`.
  `MachCSL/WpWire.lean:170`, the replaced `WpDevDisk.lean` and `toy/MachToy/Devices.lean:132`
  unfold it.  The device rules name `forkWP` where the main tree names Iris-Lean's `WP` of a
  forked expression.
- `HartCustody.lean` keeps `wpHart_startAuth_fupd` and `wpHart_crash_fupd`.
- `Power.lean` keeps `memCells`, `powerBootRes`, `powerEv` and `powerYield`.  Since task M2b,
  `hartWP`, `MachGS.ofEra` and `wpLoop_ofEra` also take the thread.
- `Adequacy.lean` keeps the stage-3 helpers of the main tree, among them `powerInterp_mmOk`,
  `obsPredAt`, `obsLedgerAt`, `backId` and `powerHook_emp`.
- `LantanaNames.lean` keeps the five names of the invariant library.

After a change to a replaced file, build everything the overlay has and check that no linked
file needed an edit.  The integrator's measure at task B6's merge, `8931e59ed`, built all 313
module targets green from an emptied build directory, so the 286 linked modules compile with
no change.  Since then the base and the main tree's `MachCSL/` have not changed
(`git diff --stat 8931e59ed HEAD -- toy/MachCSL toy/REPLACED MachCSL`).

A change to `MachCSL/Lang.lean` or to a file it imports is a change to the trusted machine and
needs the owner.  Lantana is not changed: a lemma it lacks is proved in the overlay and listed
as belonging there.

### The branch with the assumption the owner has not approved

The lane has two branches.  `agent/mach-toy` stops at `eb000e7f0`, the log of the lane's third
pause and its resume, and lacks one change of a declared fairness assumption.
`agent/mach-toy-next` holds that change and all later work: task M2b's second part, tasks M2d,
M3h, M3a, M2f, M2g, M2e, A4 and B6, the closed theorem and this file.  The change is commit
`da3dd7b05`.  In `MachCSL/Liveness/Fairness.lean`, the harts' progress assumption
`Hart.pending` no longer asks that the footprint of a pending store or exclusive read lie in
RAM.  The commit also adapts `Cycle.lean`, `Idx.lean` and `Owned.lean` of `MachCSL/Liveness/`,
and one line of `toy/MachCSL/WpAtWait.lean`.  The owner has not approved it.

The change closes a gap.  The machine blocks a store whose footprint another hart's reservation
overlaps, wherever the footprint lies, and the old assumption covered only footprints in RAM.
`claude-notes/projects/liveness/mach-toy/decision-blocked-retries.md` gives the three ways to
close the gap and the integrator's recommendation of this one.  Nothing from
`agent/mach-toy-next` reaches `agent/mach-toy` before the owner decides.  So a change that
relies on the ledger's payment of blocked retries (task M2b's second part), or on any work
after it, belongs on `agent/mach-toy-next`.  If the owner chooses another way, `da3dd7b05` is
reverted, and one lemma is proved the other way: `blockedStep_drop` (`toy/MachCSL/Wp.lean:319`).
Nothing else of the ledger depends on the choice.  The device side has the same gap, which
no commit closes yet: `Dma.pending` still asks for the footprint in RAM (task M2b's second
report).

### The options that raise a limit

These are all the options in the overlay's regular files, from the second command of the scan.
None disables a check but the one that `Resources.lean` inherits.

| option | where | why |
|---|---|---|
| `maxHeartbeats 4000000` | `WpAt.lean:122` and `:437`, on `wpLoopIn_m_base` and `wpLoopIn_m_base_obl` | copies of the main tree's cycle schema, which sets it |
| `maxHeartbeats 4000000` | 12 stage lemmas and execute-stage facts: `WpMmodeDev4.lean` (2), `WpMmodeShared.lean` (4), `WpMmodeShared2.lean` (2), `WpMmodeWait.lean` (2), `WpMmodeWait2.lean` (2) | as on their neighbours in the main tree, for example `MachCSL/WpSmodeDev4.lean` |
| `maxHeartbeats 4000000` | `WpDevDisk.lean:223`, on `wpDev_dmaD` | inherited from the main tree |
| `maxRecDepth 100000` | 8 declarations in `WpMmodeDev4`, `WpMmodeShared`, `WpMmodeShared2`, `WpMmodeWait`, `WpMmodeWait2` | the libraries' default in `toy/lakefile.toml`, so it raises nothing |
| `synthInstance.checkSynthOrder false` | `Resources.lean:2460`, on the instance `MachGS.mem` | inherited; it disables the instance order check, and the file fails without it because the world is an out-parameter of Iris-Lean's `genHeapGS` (task C1) |
| `hygiene false` | `WpDevDisk.lean:210` and `:694` | inherited |
| `swp_run.memStop true` | 8 physical stages in the `WpMmode*` files | a setting of MachCSL's own tactic, as `MachCSL/WpCtxBytes.lean:255` sets it; no limit |

### The lemmas marked as belonging elsewhere

| lemmas | now in | they belong in |
|---|---|---|
| `lwp_lift_step_gen_si_late_mupd`, `lwp_lift_step_gen_later_mupd`, `lwp_lift_step_or_crashed_later_mupd`, `lwp_lift_step_or_crashed_later_owned_mupd` | `toy/MachCSL/LiftMupd.lean` | Lantana, beside the originals in `Lantana/ProgramLogic/Lifting.lean` and `OwnedActions.lean` |
| `Lantana.Cfg.crashed_set_append_eq` | `toy/MachCSL/Bills.lean` | `Lantana/ProgramLogic/Configuration.lean` |
| the definition `response` and the lemmas `strongFair_of_response`, `weakFair_of_own_certain`, `fairScheduling_map` | `MachCSL/Liveness/ForLantana.lean`, in the main package | the files of Lantana that each docstring names |
| `ledger_init` | `toy/MachCSL/Adequacy.lean` | `toy/MachCSL/Ledger.lean`, beside `ledger_append` |
| the disk's ghost map a range at a time | `toy/MachCSL/DiskImgRange.lean` | `MachCSL/DiskImg.lean` |
| `always_erasReading_groups` | `toy/MachToy/ItemsOnTraces.lean` | `toy/MachCSL/Resources.lean`, beside `erasReading` |
| `eraForm_of_erasReading` | `toy/MachToy/ItemsOnTraces.lean` | `MachCSL/Liveness/`, beside `Fairness.Era.leadsTo_or_powerOff_of_forall_gen` |
| the dead case of a device store: `devWriteAUd` and the variants of the event rule, the leaf and the stage | `toy/MachCSL/WpMmodeDevDead.lean` | `devWriteAU` and `devReadAU` of `MachCSL/SmodeDevDefs.lean`, the leaves of `MachCSL/WpSmodeDev.lean` and the event rules of `toy/MachCSL/Wp.lean` (M3h's report, "The fold"); task M2g folded the base lemma's part into `Wp.lean` |
