# Lane `mach-toy`: hand-off for the agent who takes it

You are asked to verify a kernel of 14 instructions on MachCSL's machine with Lantana, end to
end: one theorem with safety and liveness items, in the shape of ToyMach's theorem and of xv6's
first liveness target.  The owner wants to learn from it whether the patterns of ToyMach carry
over to MachCSL, before the xv6 proofs are moved onto Lantana.  The code goes into a worktree
of `/work/xv6iris-lean`; the plan, the log and the notes go into this directory.

Written 2026-12-01 by the integrator session of the lane `lantana-machine` (Claude, Fable 5.2),
which built ToyMach and does not work this lane.  Everything below was true at xv6iris-lean
`050cf0808` (branch `lean-lantana`) and Lantana `d5b9b18` (branch `agent/machine`).  Re-verify
any `file:line` you rely on.

The owner read the design's summary on 2026-12-01 and decided three things:

1. A small kernel on the real machine is what is wanted: a unit test before the full
   verification of xv6 starts.
2. The dependency on Lantana's unmerged tip is fine as a temporary one, until Lantana's review
   ends.  The owner expects no significant change to Lantana from the review.
3. The work is done on a fresh branch of xv6iris-lean's repository (§7).

## 1. What you are taking over

xv6iris-lean proves safety of the xv6 kernel over a RISC-V machine model, in Lean 4 with
Iris-Lean.  Its program logic is called MachCSL.  The owner's project is to prove liveness too,
with Lantana, a liveness logic for Iris-Lean built on obligations, fuel and fair traces.

The lane `../lantana-machine/` ended on 2026-11-30.  It gave Lantana events in the trace and a
library for threads that crash together, the crash registry.  It also built ToyMach: a small
machine with a power thread, two harts and a device, with one theorem proved end to end.
ToyMach imitates MachCSL but is not MachCSL.  Its harts run a list of seven abstract
instructions, and its memory is one cell.

The next step planned on the xv6 side is called the switch: pin Lantana, declare MachCSL's
instance, and move MachCSL's proofs from Iris-Lean's weakest precondition onto Lantana's,
`lWP`.  About 776,000 lines sit above it.  The owner wants evidence before it starts, and asked
for a toy program on the real machine, verified end to end, small enough to finish soon: a
unit test for the full verification.

Your lane produces two things: the verified toy, and findings.  The findings say which pattern
of ToyMach carried over as it is, which had to change, and what the switch should do.  §5.2
lists the questions.

## 2. Three facts that decide the design

**MachCSL does not use Lantana yet.**  `lakefile.toml` requires Iris-Lean, lean-sail and the
generated model.  Every rule is stated on Iris-Lean's weakest precondition: 251 rules for one
event of an instruction (`swp_*`), 119 for a supervisor-mode instruction (`wp_s_*`), 38 for a
machine-mode instruction (`wp_m_*`).  Few declarations touch that weakest precondition
directly.  The main ones are the base lemmas and adequacy:

| what | Lean |
|---|---|
| a step of a live hart; a hart whose era is over | `wpHart_lift_obs`, `wp_dead` (`MachCSL/Wp.lean:188`, `:80`) |
| the same for a device task | `wpDev_lift_obs`, `wp_dev_dead` (`MachCSL/WpDev.lean:298`, `:90`) |
| the power thread | `wp_power` (`MachCSL/Power.lean:456`) |
| adequacy | `powerAdequacyCore` (`MachCSL/Adequacy.lean:116`) |

Everything above them is derived from `wpHart`, `swp` and `wpDev`.  Only `Resources.lean`,
`Wp.lean` and `Adequacy.lean` import Iris-Lean's invariants, weakest precondition, lifting
lemmas or adequacy.

**A power-on always loads xv6.**  The power-on step sets memory to the constant `bootImage`
(`bootFacts`, `MachCSL/Lang.lean:413`), which is built from the kernel's bytes in
`MachCSL/KernelElf.lean`.  `lWP` asks for a proof of every step of every thread, for ever.  So
no toy can run on xv6's image without all of xv6's safety proof on `lWP`.  The toy needs an
image of its own.  Inside `MachCSL/`, no proof depends on the kernel's bytes: `bootImage` is
used by `Lang.lean`, by one lemma of `Resources.lean` and by two lemmas under `Liveness/`.

**The machine is the real one.**  A hart runs machine code through the Sail model.  Its
expression holds the rest of the current instruction's Sail term, and one step is one event of
that term: a register read, a register write, a memory access.  At the end of the term, the
*cycle boundary*, the hart restarts with the fetch, decode and execution of the next
instruction (`hartStep`, `MachCSL/Lang.lean:636`).  Every power-on forks 8 harts and the root
threads of 4 devices (`powerFork`, `:438`).  Memory is TSO with a view per hart
(`MachCSL/TsoMem.lean`).

It follows that the toy is the first part of the switch, done for a small client.  What is
small is the kernel.  The instance, the state interpretation, the base lemmas and adequacy are
the real ones, and the switch keeps them.

## 3. The toy kernel and its theorem

### 3.1 The kernel

Every hart starts at `0x80000000` in machine mode.  Hart 0 is the *primary*; the other seven
are the *secondaries*.

| address | instruction | what it does |
|---|---|---|
| `80000000` | `auipc t1, 0x1` | `t1` is `0x80001000`, the flag's address |
| `80000004` | `csrr t0, mhartid` | |
| `80000008` | `bnez t0, spin` | the secondaries go to the spin |
| `8000000c` | `lui t3, 0x10000` | `t3` is `0x10000000`, the first UART |
| `80000010` | `li t2, 0x41` | |
| `80000014` | `sb t2, 0(t3)` | a byte to the UART's transmit register |
| `80000018` | `li t2, 0x42` | |
| `8000001c` | `sb t2, 0(t3)` | a second byte |
| `80000020` | `li t2, 1` | |
| `80000024` | `sd t2, 0(t1)` | stores the flag |
| `80000028` | `j .` | `halt`: loops for ever |
| `8000002c` | `ld t2, 0(t1)` | `spin`: a plain load of the flag; it may read a stale 0 |
| `80000030` | `beqz t2, spin` | |
| `80000034` | `j halt` | past the spin |

The flag lies beyond the image's bytes, so it is zero at every power-on.  The UART's transmit
queue holds 16 bytes (`MachCSL/Dev/Uart.lean:73`), so the two writes need no wait.  The kernel
never leaves machine mode and never enables an interrupt.  No assembler is installed in the
container: encode the 56 bytes by hand.  Lean's decoder checks them, since every instruction
rule asks for the decoded instruction at its address.

### 3.2 What each part mirrors

| the toy kernel | ToyMach | xv6 |
|---|---|---|
| the secondaries spin on a plain load of the flag | the secondary's load loop | the first target, T1: every secondary hart leaves its boot spin (`MachCSL/Liveness/Spec.lean` §9, `../xv6-liveness-spec/target-1.md`) |
| the primary stores the flag | `store 1` | `main` stores `started`; T1 takes "hart 0 stores it" as a hypothesis, the toy proves it |
| two bytes to the UART, sent by its transmit arm | `send 1`, `send 2`, the device's pop arm | target T3: every UART byte reaches the wire |
| 12 threads forked at a power-on, a cut at any step | 3 threads | the same machine |

### 3.3 The theorem

The theorem is about a run with events: a Lantana trace of `EventCfg Expr GState Obs`.  Its
hypotheses are the hypotheses of xv6's liveness theorem, the bundle `Hyps`
(`MachCSL/Liveness/Spec.lean:476`), restated for such a run: the run starts at
`[Expr.power]` with the power off at generation 0, live threads are scheduled fairly, and the
five declared families are strongly fair.  The owner decided on 2026-11-29 that `Hyps` moves to
runs with events (`../liveness/HANDOFF.md`, header).  Your bundle is the proposal for it.

The items, with `EraLive T B` meaning "whenever `T` holds, later `B` holds or the power is
off" (`Spec.lean:111`), read on the run's configurations:

1. No thread is ever stuck.
2. The events are well formed: power-on and power-off alternate, and in each era the bytes the
   first UART has sent are a prefix of `0x41, 0x42`.
3. `EraLive` (the power is on and the flag is not stored) (the flag is stored).  This is the
   shape of `PrimaryStores` (`Spec.lean:785`).
4. For every secondary `x`: `EraLive` (`x` is at the load of the flag) (`x`'s program counter
   is `0x80000034`).  This is the shape of T1's component (`atSpinLoad`, `pastSpin`,
   `Spec.lean:753`).  The goal is transient on purpose, as T1's is: the hart moves on to
   `halt`.
5. `EraLive` (the first UART's queue is not empty and it has sent `n` bytes) (it has sent more
   than `n`), for every `n`.

A corollary gives the plain forms from some position on, for a run whose power stays on from
some position (`live_of_eraLive`, `Spec.lean:159`).

### 3.4 What the toy leaves out

Supervisor mode, paging, traps and interrupts.  Locks and atomic memory operations: no hart
ever holds a reservation that blocks a store, though the primary's store must still account
for a blocked retry.  The tick as an assumption that a proof uses.  The disk, device access to
memory, and device tasks forked during an era.  User mode and its events.  A hart that waits
for a device.  §6 lists the ones worth adding if the owner asks.

## 4. Where the code lives: a second package that re-checks MachCSL

**Recommendation.**  Put the work in an *overlay*: a second lake package in a directory
`toy/` of your worktree.  Its `MachCSL/` directory holds a symbolic link to every file of the
main tree's `MachCSL/`, except the files it replaces.  Lake then compiles the linked files
again, against the replaced ones.

```
toy/lakefile.toml        requires iris, Sail, the model by path, and lantana
toy/lean-toolchain       the main tree's
toy/MachCSL/…            links, and the replaced files as regular files
toy/MachToy/…            what only the toy needs
```

The files to replace, as far as I can tell: `KernelElf.lean` (the toy kernel's bytes),
`Resources.lean`, `Wp.lean`, `WpDev.lean`, `Power.lean`, `Adequacy.lean`, perhaps
`HartCustody.lean` and `ObsTrace.lean`, and whatever else does not re-check.  New files that
the switch will keep (the instance, the bundle, the ledger) also go under `toy/MachCSL/`.

**Why.**  No tracked file of the main package changes, its `lakefile.toml` and manifest
included, so the main tree keeps building and the branch can be merged or dropped.  The image
is replaced without touching the trusted definition of the language.  The list of replaced
files is the measure of the switch (§5.2, Q1).  The toy can stay as a test after the switch.

**Evidence.**  I tried the mechanism on packages of trivial modules with the same Lean: linked
modules build against a replaced module, and with `packagesDir = "../.lake/packages"` the
dependencies fetched by git and the dependency by path are shared and not rebuilt.
`probe-overlay.py` beside this file creates those packages.  I did not try the mechanism on
MachCSL.  Check on the first day: that `lake build MachCSL.Lang` in `toy/` builds
without rebuilding the model; that the lean-lsp tools work on a linked file; that lake
resolves the overlay's manifest without the network (if not, write the manifest by hand from
the main tree's, plus Lantana's entry).  The overlay's library must repeat the main
`lakefile.toml`'s `leanOptions`.

**The fallback** is a branch that replaces the files in place and does not build `Xv6/`.  It
needs no links, and it cannot be merged.  Use it if the overlay fails, and tell the owner.

**Lantana.**  Require it by git from `/work/lantana` at
`d5b9b18d07195d37ad25faff208813c9d158ead2`.  That is the tip of `agent/machine`, which the
owner is reviewing and has not merged into `fairness`.  The owner agreed to this pin as a
temporary one; move it when the branch is merged.  Lantana is under review, so do not change
it: not `/work/lantana`, not `/work/wt/lantana-machine`, and no new branch of it.  If the toy
needs a lemma Lantana lacks, prove it in the overlay, in a file of its own, and list it in the
hand-back as a lemma that belongs in Lantana.  If something cannot be done outside Lantana, go
to the owner.

AGENT-ENV forbids changing `lakefile.toml` and the manifest unless the task is about
dependencies.  This task is: it adds Lantana, in the overlay's own lakefile.  The main
package's files stay as they are.

## 5. What carries over from ToyMach, and what the toy must find out

Read `docs/toymach.md` of Lantana first; this section uses its terms.  §13 repeats them.

### 5.1 The map

| ToyMach (`Lantana/ToyMach/`) | in MachCSL | expected |
|---|---|---|
| the language's instance, and which threads are crashed (`Lang.lean`) | `Language` exists; add the trivial `EvContext` and `Crash`: a hart or device thread is crashed when its generation is not live, the power thread always | as it is |
| three declared families with owners, and the move of each kind of step (`Fairness.lean`) | five families: `Tick`, `Arm`, `Fresh`, `Hart`, `Dma` (`MachCSL/Liveness/Fairness.lean` §5); the owner is the pool position; the facts about steps exist (`X.changes`, the sole owners in `Liveness/Cycle.lean`) | adapted; `Fresh` is indexed by a store's position and a byte's address, and one load attempts many |
| mirrors with ghost names per era (`Resources.lean`) | exist: ToyMach copied them (`EraGS`, `eraCur`, `genDead`, `MachCSL/Resources.lean`) | as it is |
| the events so far in the state interpretation (`eventsVar`) | replaces the history ghost `obsInterp` and the hooks of `wp_power` | simpler |
| the ledger: each thread's bill, its record, fuel for the rank of its program | new; the rank is that of the hart's Sail term | Q2 |
| a thread's counts in its weakest precondition (`wpHartAt`); a uniform form at the empty bill (`wpHart`) | `wpHart`, `swp` and `wpDev` | Q3, Q4 |
| a live and a dead base lemma for a hart and the device (`BaseLemmas.lean`) | replace the four of §2 | adapted |
| the era as a group of the crash registry; the power-on that starts it; the cut (`EraRegistry.lean`, `EraCut.lean`) | replace the two arms of `wp_power`; twelve members; the client's promises are a parameter, as `Hboot` is today | Q5 |
| a wait on a fairness witness (`Wait.lean`) | the spin's load; the grant's effect is a floor of the hart's view | Q6 |
| the harts' promises (`Harts.lean`), the device's standing promise (`Device.lean`) | the primary, the secondaries, the first UART's root thread | as it is |
| facts of runs and the liveness items on traces (`Runs.lean`, `BytesLive.lean`, `Liveness.lean`) | `EraLive` exists; the facts about generations exist (`gen_mono`, `genPow_of_step`, `Fairness.lean` §2) | as it is |
| the closed world and one adequacy theorem (`World.lean`) | replaces `powerAdequacyCore` | adapted |

`../lantana-machine/FINDINGS.md` §3 and §4 say what to copy and what to avoid.
`../lantana-machine/HANDBACK-integrator.md` §7 says what each kind of step must say.

### 5.2 The questions

Each is a place where ToyMach's answer may not scale.  Answer each in the findings, with
numbers.

**Q1. How much of MachCSL re-checks unchanged on `lWP`?**  ToyMach has no tower, so it says
nothing here.  Lantana registers its update as Iris-Lean's and keeps the names of credits and
invariants so that proofs keep working (`../lantana-machine/HANDBACK-integrator.md` §3).
Report the files replaced against the files linked, for the toy's import cone.  If time
allows, also build the rest of the linked `MachCSL/` once and count what fails.

**Q2. Does the rank pay when the program is a Sail term?**  In ToyMach the ledger holds, for
each obligation of a hart's bill, fuel at the rank of the hart's remaining program; a step to
a smaller program is paid there, and the rules never mention fuel (`docs/toymach.md` §6;
`Obl.fuels_embed`, `Obl.fuels_large`).  In MachCSL an event steps to a subterm of the Sail
term, so the same should hold inside a cycle.  A cycle boundary and a blocked retry do not
step to a subterm.  Each needs a large unit `ℵ` per obligation, as ToyMach's `jump` does.  So
every instruction costs one large unit, and a proof under a bill needs a budget of them.  A
blocked retry is also a refused attempt of `Hart`, so the primary's store waits on a fairness
witness, as the store of ToyMach's primary does.  Check that the subterm order on
`SailM Unit` fits `Obl.fuels_embed`, which takes a relation on a type in `Type`.

**Q3. How do a bill and its budget pass through the instruction rules?**  This is the main
question.  ToyMach states every rule twice: uniform at the empty bill (`Rules.lean`), and at a
bill and exact counts (`RulesAt.lean`).  That does not scale to 370 rules.  In the toy kernel
every hart holds a promise from the power-on, so every instruction runs under a bill.  Three
candidates:

- The rules for events are parametric in the thread and its bill, because the ledger pays
  inside a cycle.  Then `swp` quantifies over them, and the 251 rules re-check unchanged.
- The budget rides on a resource that every instruction rule already takes and returns.  The
  earlier plan chose the clock cells: `clockCells cpu` becomes a certificate indexed by the
  bill and the budget, consumed at `b + 1` and returned at `b` (`../liveness/R4-integration.md`
  §4).  Then each instruction rule's statement changes by an index.
- The thread and its bill are part of the ambient class `MachGS`, as the era is today.

Judgment: try the first two together.  The fallback is ToyMach's way, with the toy kernel's
few rules restated; if you take it, say what a rule cost.

**Q4. How do counts pass?**  A count is the exclusive resource that says how often an
assumption was granted; a step that may be a granted attempt hands it in.  In ToyMach a thread
holds all its counts, exactly, in its weakest precondition.  A lifting lemma of Lantana asks
only for the counts of assumptions that are enabled at the step.  For a hart that is `Tick` at
a cycle boundary, `Fresh` at a plain load of the bytes loaded, `Hart` at a store to RAM, and
nothing at a register event.  So the counts of `Fresh` for the flag's bytes can stay with the
secondary's proof and be handed in only at the spin's load, while every other rule is uniform
in the counts.  Find out whether that works, and where the uniform counts live.

**Q5. Does one registry per era work for MachCSL's eras?**  Twelve members instead of three.
The power-on must be generic in the client's promises, as `wp_power` is generic in `Hboot`
today.  `Power.lean` is 825 lines, with the boot resources of 8 harts and the invariant of
the interrupt pins; find out what the late lifting lemma (`lwp_lift_step_gen_si_late_owned`)
changes in it.  ToyMach's cut is 168 lines on two lemmas of the registry
(`../lantana-machine/CHECKPOINT-M5.md`); expect the same.  The pool's shape is not fixed in
MachCSL, because a device may fork tasks.  The toy never forks one (the disk's root forks
only for a driver that set the device up), but do not build the ledger on a fixed shape.

**Q6. The wait under TSO.**  The secondary waits first for the primary's promise, then for
`Fresh` at the store's position.  A granted load moves the hart's floor past the store, and
then the load reads 1.  The leaf rule for that load must give the floor it reached, tied to
the grant (`target-1.md` §5).  The template is the load of a lock word,
`wp_s_lw_lockword` (`MachCSL/WpLock.lean:128`).

**Q7. The statement.**  The bundle on runs with events; that its strong-fairness fields give
Lantana's two hypotheses, fair scheduling and the declared assumptions
(`hold_of_strongFair`, `Lantana/ProgramLogic/OwnedActions.lean:61`); item 4 stated with the
definitions of `Spec.lean` §9 made generic in their constants.

## 6. The stages, each ending in a closed theorem

Each stage ends with a closed theorem and a green build.  Judgment on sizes: M1 is the
largest, several thousand lines new or changed; the others are smaller.  The owner has set no
budget; report at each checkpoint of §10.

| stage | content | accepted when |
|---|---|---|
| M0 | the worktree, the overlay, the toy kernel's bytes, Lantana fetched | `MachCSL.Lang` and `MachCSL/Liveness/` build in the overlay; a file that imports `MachCSL.Lang` and Lantana compiles; baseline times recorded |
| M1 | safety on Lantana: the instance, the five families and their moves, the bundle; the state interpretation with the ledger; the base lemmas in their general form, with counts and a bill; the era's registry with no promise; the power-on and the cut; the four devices; the kernel's proof with uniform rules | item 1 is proved for the toy kernel from the bundle; Q1 has its numbers |
| M2 | bills under instruction rules: a design note and an experiment on three rules (Q3, Q4), then the harts' promises | items 3 and 4 |
| M3 | the first UART's standing promise, and the events | items 2 and 5 |
| M4 | the theorem and its corollary; the findings; a document of the overlay | §11 |

Four leaf rules are missing in machine mode: a conditional branch, a byte stored to a device
register, a store to a shared cell, and the load of Q6.  Supervisor-mode versions exist
(`wp_s_sb_dev`, `MachCSL/WpSmodeDev.lean:510`; the lock word's rules).  The machine-mode
rules that exist are in `WpMmode*.lean` and `WpStore.lean`; `Xv6/ProofEntry.lean` shows a
proof that chains them.

Today the device threads are proved in `Xv6/`, against xv6's drivers (`UartInv.lean`,
`PlicInv.lean`, `DiskInv.lean`).  The toy needs its own, simpler proofs: three devices that
nobody drives, and the first UART with its two bytes.

Only if the owner asks, after M4: a hart that waits for the UART by polling its status
register; a hart that holds a reservation through an atomic memory operation, so that a store
is really blocked; a device task forked during an era.

## 7. The state of the trees, and first steps

| tree | branch and tip | state |
|---|---|---|
| `/work/xv6iris-lean` | `lean-lantana` at `050cf0808` | clean; the main checkout; do not work in it |
| `/work/lantana` | `fairness` at `d39eb27` | the main checkout; the last lane is not merged yet |
| `/work/wt/lantana-machine` | `agent/machine` at `d5b9b18` | the last lane, finished; its gate is green; read it, do not change it |
| `/work/wt/xv6iris-lean-mach-toy` | `agent/mach-toy` | does not exist yet |

```sh
/work/bin/wt-new xv6iris-lean mach-toy   # the worktree, on branch agent/mach-toy
cd /work/wt/xv6iris-lean-mach-toy
lake build MachCSL                       # the baseline; record the result and the time
```

`wt-new` makes the fresh branch `agent/mach-toy` from `lean-lantana`, in a worktree of its
own, and copies the build outputs.  All of the lane's code goes on that branch, and nothing
goes into the main checkout or onto `lean-lantana`.  In Claude Code, enter the worktree with
`EnterWorktree` and its path.  Then write `plan.md` and start `log.md` in this
directory, as `/work/AGENT-LOOP.md` asks, and begin M0.

## 8. What to read, in this order

1. `/work/AGENT-ENV.md`, `/work/AGENT-LOOP.md`, and `../WRITING.md`.  Take the writing guide
   literally.
2. `README.md` and `claude-notes/LEAN.md` of xv6iris-lean.
3. Lantana at `/work/wt/lantana-machine`: `README.md`, `docs/program-logic.md`,
   `docs/fairness.md`, `docs/activity.md`, `docs/adequacy.md`, `docs/crash-registry.md`, and
   `docs/toymach.md` with the files of `Lantana/ToyMach/` it names.
4. `../lantana-machine/HANDBACK-integrator.md`, `FINDINGS.md` and `CHECKPOINT-M5.md`.
5. The machine: `MachCSL/Lang.lean` (expressions `:336`, state `:381`, `bootFacts` `:413`,
   `hartStep` `:636`, `devStep` `:708`, `primStep` `:736`); `MachCSL/TsoMem.lean`;
   `MachCSL/Dev/Uart.lean`.
6. The logic: `MachCSL/Resources.lean` (the state interpretation near `:1389` to `:1660`);
   `MachCSL/Wp.lean` to line 700; `MachCSL/WpDev.lean`; `MachCSL/Power.lean`;
   `MachCSL/Adequacy.lean` to line 390; `MachCSL/WpCycle.lean`; `Xv6/SpecEntry.lean` and
   `Xv6/ProofEntry.lean`.
7. The liveness side: `MachCSL/Liveness/Fairness.lean` §2 and §5; `MachCSL/Liveness/Spec.lean`;
   `../xv6-liveness-spec/target-1.md`; `../liveness/R4-integration.md` §4, read with
   `../lantana-fairness/HANDBACK-integrator.md` §4 to §6, which corrects it.

## 9. How to work

**Where.**  Code changes in your worktree only, under `toy/`.  A change to any tracked file
outside `toy/` needs the owner (§10).  Notes, the plan, the log and prover briefs live in this
directory, which git ignores.

**Git.**  Commit freely to `agent/mach-toy`.  To pick up `lean-lantana`, merge it; do not
rebase.  Merge into a main branch only when the owner says so.  Never push, never change
remotes.

**Builds.**  One `lake build` per tree at a time; the overlay and the main package of one
worktree count as one tree.  `LEAN_NUM_THREADS=8` for you and 4 for each subagent.  The
container has 52 GB for all agents.  A killed build means fewer threads, not a retry.

**The gate**, on every tip you report: `lake build MachToy` in `toy/`; no `sorry`, `admit`,
`axiom`, `native_decide` or check-disabling `set_option` in a new or replaced file;
`#print axioms` of the theorem shows only what the main tree allows (`README.md:45`); and
`git diff lean-lantana --stat` shows nothing outside `toy/`.

**Provers.**  In Claude Code, parallel proof work goes to `lean-prover-1`, `-2` and `-3`, at
most three at once, each on Opus 5.5: set the model on every call.  Commit before you spawn
them.  Give each a brief as a file under `briefs/` here.  When one returns, read its diff,
merge its branch into yours with `--no-ff`, rebuild, and remove its worktree and branch.  Then
end the `lake` and `lean` processes left in that worktree; they hold several GB each.  In
Codex there is no prover pool: work alone and say when a task needs splitting.

**Records.**  `log.md`: one entry per merge, gate run and decision of the owner, with the
commit, the commands and the result.  Report every `declaration uses 'sorry'`, every new axiom
and every option that disables a check when you add it, not at the end.

## 10. When to go to the owner

Bring the Lean definitions themselves; the owner reads them, bottom-up.

| at | what you show |
|---|---|
| the end of M0 | the overlay as it builds, and whether the fallback was needed |
| M1, before its proofs | the instance, the five families with their moves, and the bundle, as Lean; the statements of the base lemmas, the power-on and the cut |
| the start of M2 | the design note for Q3 and Q4, with the experiment's numbers |
| M4 | the finished lane |

Go to the owner also for: a change to a tracked file outside `toy/`, above all to the trusted
definitions (`MachCSL/Lang.lean` and what it imports); any change to Lantana; a weaker theorem
than §3.3; three iterations without progress on one task.
Do not wait in silence, and do not work around a blocker without saying so.

## 11. What you hand back

- `HANDBACK.md` in this directory: what was built, the names as built, the answers to Q1 to
  Q7 with numbers, every difference from this design, and what the switch should do next.
- A table of ToyMach's patterns: carried over as it is, adapted, or replaced, with the reason.
- The lemmas proved in the overlay that belong in Lantana, if any, with their files.
- `log.md`, complete, and a document of the overlay in `toy/`.
- The gate green on the tip you report.

## 12. Things that went wrong before

- **A goal that speaks of the live era alone.**  "The flag is stored, or the power is off"
  cannot be guaranteed: the resource that discharges a promise is still owned in later eras.
  Goals read "the goal, or generation `g` is over"; the form of `EraLive` follows on runs.
  The last lane lost an afternoon to this.
- **Promises made by a thread at its first step.**  The registry's link is then false between
  the fork and that step.  The power thread makes the era's first promises.
- **Lemmas generic in the temporal interpretation.**  The registry's updates are at the
  global one.  Keep the lemmas that use the registry in files that fix it.
- **An option that disabled a check, found at the end.**  The owner asks about each one.
- **Processes left by provers.**  They exhausted the machine once.
- **Loose wording about fuel.**  A thread never waits on its own fuel.  It burns fuel at every
  step of its own, and it waits only on witnesses.
- **Names used before they were explained**, and numbers written from memory.  Say what a
  thing is before its name.  Check every number, name and line against the code.
- **The shell.**  A background session may be refused heredocs, compound commands and
  `git -C` into another checkout.  Write scripts as files and run them.

## 13. Terms

| term | meaning |
|---|---|
| era | the time from a power-on to the next cut; its threads share a generation number |
| live, crashed | a hart or device thread is live while its generation is current and the power is on; Lantana calls a thread crashed when the language declares it so, and fair scheduling asks nothing of it |
| event | something a step emits that is visible outside; MachCSL calls it an observation (`Obs`) |
| obligation, promise | Lantana's promise that a formula will hold, owned by a thread |
| fuel | what an obligation holds to pay for its owner's steps |
| bill | the set of obligations a thread must pay for at each step |
| ledger | the part of the state interpretation that holds each thread's bill and its fuel |
| rank | the ordinal of a program in a well-founded order; "the rank pays" means the ledger holds fuel at the rank and pays a step to a smaller program |
| large unit | the fuel `ℵ`, which buys the rank of any program |
| declared assumption | a fairness assumption that a language declares and adequacy assumes of the run |
| count | the exclusive resource that says how often an assumption was granted |
| witness, fairness witness | the handle by which a thread waits for another thread's promise, or for a grant of an assumption; a step that waits in vain earns a credit that refills fuel |
| crash registry | Lantana's library for the promises of threads that one step crashes together |
| base lemma | a rule proved directly from a lifting lemma of `lWP` |
| leaf rule | a rule for one instruction, proved by running its Sail term |
| the switch | the move of MachCSL's and xv6's proofs from Iris-Lean's weakest precondition onto `lWP` |
| overlay | the second lake package of §4 |
