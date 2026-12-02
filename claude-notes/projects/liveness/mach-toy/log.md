# Lane `mach-toy`: log

One entry per merge, gate run and decision of the owner, newest last.  The plan is `plan.md`
beside this file.

## 2026-12-01: the lane opens

The session is Claude (Fable 5.2), as integrator.  The owner asked for a study of the plan
and the code first, and a list of decisions; no code is written yet.

The worktree is `/work/wt/xv6iris-lean-mach-toy`, on the new branch `agent/mach-toy`, made
by `/work/bin/wt-new xv6iris-lean mach-toy` from `lean-lantana` at `050cf0808`.

The baseline is green.

```
cd /work/wt/xv6iris-lean-mach-toy
LEAN_NUM_THREADS=8 lake build MachCSL
```

Result: `Build completed successfully (671 jobs)`, 0.45 s wall, no warning, no `sorry`.
Every job was replayed from the build outputs that `wt-new` copied, so this run measures no
compile time.  A timed build of the overlay's cone is M0's.

Facts of the hand-off checked against the code at `050cf0808` and Lantana `d5b9b18`:

| claim | result |
|---|---|
| 251 `swp_*`, 119 `wp_s_*`, 38 `wp_m_*` theorems in `MachCSL/` | exact |
| only `Lang.lean`, `Resources.lean`, `Wp.lean`, `Adequacy.lean` import Iris-Lean's language, invariants, weakest precondition, lifting or adequacy | exact |
| `bootImage` is used by `Lang.lean`, one lemma of `Resources.lean` (`mmOk_boot`) and two under `Liveness/` (`Cycle.lean:1005`, `Spec.lean:873`) | exact; the kernel's bytes enter through `BootImage.lean` alone |
| 8 harts, 4 devices, reset vector `0x80000000`, RAM from `0x80000000` to `0x88000000`, first UART at `0x10000000`, transmit queue of 16 bytes | exact |
| Lantana and xv6iris-lean pin the same Iris-Lean (`439abbbb`), Lean `v4.34.1`, batteries and Qq | exact |
| machine-mode rules exist for `auipc`, `lui`, `li`, `csrr mhartid`, `sd`, `ld`, `jal`; none for a conditional branch, a byte stored to a device, a store to a shared cell, a load of a shared cell | exact; `wp_m_sd` takes the cell owned |

Found in the study, not in the hand-off:

1. Item 4's goal holds for one cycle, so the registry's link for a secondary must say "the
   promise is registered, or the hart is not at the load".  ToyMach's goal was stable and
   its link's second case was the goal.  MachCSL has no shared resource that says where a
   hart's program counter is not.
2. `MachCSL/Resources.lean:472` carries `set_option synthInstance.checkSynthOrder false in`,
   older than this lane.  The file is one the overlay replaces.  Its comment says the option
   dates from a parameter that no longer exists; the replaced copy will be tried without it.
3. `MachCSL/Liveness/` rests on `FairnessTheory.lean`, a stand-in for Lantana's theory of
   fairness that Lantana's lane was to delete.

No `sorry`, no axiom and no option was added.

## 2026-12-01: the owner's decisions

The owner answered the opening questions.  `plan.md`, "The owner's decisions", has them in
full: no limit of hours or iterations; the overlay, with Lantana from GitHub; faithful base
files; the notes in `claude-notes/projects/liveness/`; a pinned program counter tried in the
toy if xv6 needs one; `MachCSL/Liveness/` re-implemented on Lantana's theory, which is the
only theory of fairness and trace properties under xv6; durability wanted in the toy.

## 2026-12-01: the second study

Three read-only research agents (Opus 5.5) read the trees; their reports are the three
notes beside this file.

| question | answer | note |
|---|---|---|
| How much of `MachCSL/Liveness/` duplicates Lantana? | about 1,520 of 9,400 lines duplicate it, 1,270 are restated, 6,260 are xv6's own; Lantana lacks four general things; a stuck thread stutters in Lantana and cannot step in xv6's runs | `liveness-on-lantana-map.md` |
| Does the toy test durability, and what would? | no: it never touches the disk, the one thing that survives a cut; six register stores and a request in the boot image write one sector durably | `durability-facts.md` |
| Does xv6 need a pinned program counter? | two planned properties have a trigger on a code position, and both can be stated on memory | `trigger-kinds.md` |

Checked by the integrator:

- `git ls-remote https://github.com/mit-pdos/lantana` answers from the container without
  credentials; `agent/machine` is at `d5b9b18d07195d37ad25faff208813c9d158ead2`.
- The model writes the register `PC` at one point of a cycle
  (`model/Lean_RV64D/LeanRV64D/PcAccess.lean:239`) and at reset.  `pcIs` is named in 59
  files of `MachCSL/` and 623 of `Xv6/`.
- `tools/ci/toolchain_check.sh` compares every git requirement of the main lakefile with
  the manifest, so a requirement on Lantana needs no change to the script.

The documents of the project were copied from `local-plan/` of the main checkout into
`claude-notes/projects/liveness/`: 17 files, listed in that directory's `README.md`.  The
originals are untouched: the session's harness refuses changes to the main checkout.  For
the same reason the pointer to this lane that `local-plan/liveness/HANDOFF.md` §2 would
carry is not written; the copy of that hand-off here is the one kept current.

Four questions went back to the owner.  No code is written, and no `sorry`, axiom or option
was added.

## 2026-12-01: the owner's answers, and the documents removed from `local-plan/`

(A) The new `MachCSL/Liveness/` lives in the main package.  (B) Durability is a stage after
the five items, and the toy should explore as many nontrivial features of xv6's verification
as it can.  (C) xv6's verification will not need a pinned program counter, so none is built
and item 4 takes the memory trigger.  (D) The duplicates in `local-plan/` are removed.  The
owner also set the way of working: the session is the integrator, hands tasks to Opus 5.5
subagents, and works in the loop with a worktree per task.

The 17 copied documents were removed from `/work/xv6iris-lean/local-plan/` by a script that
compared each with its committed copy first: 16 were identical, and the master hand-off
differed by the pointer paragraph added to the copy.  `local-plan/MOVED.md` points here.

## 2026-12-01: task I0, Lantana in the main package and the overlay's skeleton (M0)

By the integrator.  Commit `e7f179159` adds the requirement on Lantana to `lakefile.toml`
and `lake-manifest.json`.

`lake update lantana` fails: Lantana's own manifest lists `ordinals` by a path relative to
Lantana's directory, which does not exist when Lantana is a dependency.  The manifest entry
is written by hand, and so is the overlay's manifest.

| check | command | result |
|---|---|---|
| Lantana builds in the main package | `LEAN_NUM_THREADS=8 lake build lantana/+Lantana.ProgramLogic.OwnedActions` | 319 jobs, 26 s wall, 86 s CPU |
| MachCSL's language beside Lantana | a scratch file importing `MachCSL.Lang`, `Lantana.Temporal`, `Configuration`, `OwnedActions`, with a `Crash` instance | compiles; `Cfg.Active`, `fairScheduling`, `isBehavior` elaborate at MachCSL's types |
| the pins agree | `tools/ci/toolchain_check.sh --with-lake` | ok |
| the main tree | `LEAN_NUM_THREADS=8 lake build MachCSL` | green, 671 jobs |
| the overlay re-checks a linked module | `cd toy && lake build +MachCSL.Lang` | 369 jobs; 15 modules of `MachCSL` compiled, none of the model, Sail, Iris or Lantana; 7 s wall, 16 s CPU |
| the overlay's own library | `cd toy && lake build MachToy` | green, 398 jobs |
| the language server | diagnostics on `toy/MachToy/Kernel.lean`, hover in the linked `toy/MachCSL/BootImage.lean` | both answer |
| baseline of the cone the toy stands on | `cd toy && lake build +MachCSL.Adequacy +MachCSL.WpMmode +MachCSL.WpMmodeCsr +MachCSL.WpMmodeCtl +MachCSL.WpMmodeAlu +MachCSL.WpStore +MachCSL.WpSmodeDev +MachCSL.Liveness.Spec +MachCSL.Liveness.DiskProtocol` | 113 more modules, 80 s wall, 640 s CPU at 8 threads, no warning |

The overlay: `toy/lakefile.toml` (the main package's four requirements, `packagesDir`
pointing at the main tree's packages), `toy/lake-manifest.json`, `toy/REPLACED` (empty so
far), `toy/tools/relink.sh` (289 links: 288 files of `MachCSL/` and `MachCSL.lean`), and a
placeholder `toy/MachToy/Kernel.lean`.  The fallback of the hand-off is not needed.

Handed out: K1 (the kernel's bytes, `briefs/K1-kernel-bytes.md`) to `lean-prover-1` and L1
(`Fairness.lean` on Lantana, `briefs/L1-fairness-on-lantana.md`) to `lean-prover-2`.

No `sorry`, no axiom and no option was added.

## 2026-12-01: task I1, the index of the declared assumptions; C1 handed out

By the integrator, commit `ba01f6a6f`.  `MachCSL/Liveness/Idx.lean` declares `Fairness.Idx`
(the tick, a device arm by its position in the list of declared arms, the visibility of a
store, harts progress, the disk's DMA writes; each with the owner's position in the pool)
and `Idx.owner`.  It is data only.  Lantana's model is indexed by this type, and the ghost
state sits below the files that state the actions, so the type was split off.  `MachCSL.lean`
does not import it yet, to keep task L1's edit of the import list free of conflicts.

Handed out: C1 (`briefs/C1-resources-on-lantana.md`) to `lean-prover-3`.  Briefs G1 (the
ledger) and R1 (three machine-mode rules) were written for the next free provers.

## 2026-12-01: merge of K1, the toy kernel's image and its decode facts

Merge `69bac9cc8` of `agent/sub-agent-a7c3bf7ebc92cd286` (`6fd367381`, by `lean-prover-1`,
Opus 5.5).  M0 is complete with it.

- `toy/MachCSL/KernelElf.lean` is the overlay's first replaced file: 60 bytes, `elfEnd` at
  `0x8000003c`.  All 15 words encoded by hand decode to the intended instruction.
- `toy/MachToy/Kernel.lean`: the addresses, the instructions (`kEntry` to `kHalt`), the
  decode fact of each (`KInstr.Decodes`: the image's bytes, the side conditions of a fetch,
  the decode walk in machine and in supervisor mode), `flag_bootByte` and `flag_image`, the
  persistent text resource `toyText` and `text_instr`, which gives `instr pc false i`.
- The hypothesis held: the linked files re-check against another image with no change.

Gate on `69bac9cc8`: `toy/tools/relink.sh` prints `289 linked, 1 replaced, 0 new`;
`cd toy && LEAN_NUM_THREADS=8 lake build MachToy` is green, 410 jobs, 25 s wall, 39 s CPU;
`lake build MachCSL` in the root is green; no `sorry`, `admit`, `axiom`, `native_decide` or
check-disabling option in the three files.  The decode walks are proved by `rfl` under
`attribute [local semireducible]` on two definitions of the model, as xv6's code files do;
that is a reducibility attribute, not a disabled check.

Noted for M1: `toyText` carries the execute claim of the kernel's page (`kmapRx pcEntry`)
directly, so whatever mints it at a power-on must provide that claim.

The prover's worktree and branch are removed, and its two language-server workers ended.
Handed out next: G1 (the ledger) to `lean-prover-1`.

## 2026-12-01: task C1 returned, the ghost state on Lantana's worlds; not merged yet

Branch `agent/sub-agent-adc967fa18140b7e1` (`0c6598d25` the code, `fa4cd8907` the report;
by `lean-prover-3`, Opus 5.5).  The hypothesis is confirmed.

| measure | value |
|---|---|
| linked modules below `Wp.lean` | 59 |
| of them, re-checked against the replaced `Resources.lean` | 14, all unchanged |
| of them, failing | 0 |
| names added so that Iris-Lean's names stand for Lantana's | 3: `export Lantana (inv inv_acc inv_alloc)` in `toy/MachCSL/LantanaNames.lean` |
| diff of the replaced `Resources.lean` against the main tree's (2,149 lines) | 82 lines added, 61 removed |

What changed in `Resources.lean`: `MachGpreS` extends Lantana's `TemporalGpreS`;
`MachFixedGS` carries Lantana's `ModelGS Fairness.Idx GF` and `TemporalGS` in place of
Iris-Lean's invariant world; the field `obsTotal` goes, and `obsInterp g es` is the
well-formedness of the events so far with the machine's half of the history at them; one
`Lantana.StateInterp` instance replaces Iris-Lean's two.  Every other field, definition and
lemma keeps its name and statement.  Lantana's fancy update, credits and proof-mode support
serve the linked files through Iris-Lean's classes.

Reported, as the plan asks: the replaced file keeps the main tree's
`set_option synthInstance.checkSynthOrder false in` on the instance `MachGS.mem`.  The file
fails without it.  The cause is Iris-Lean's: the world is an out-parameter of `genHeapGS`.
It is inherited, not new, and Lantana plays no part.

Noted for Lantana: `TemporalGpreS` is declared in the adequacy module, so importing it
builds 13 more modules; it belongs beside `TemporalGS`.

The branch is kept and not merged: `toy/MachToy/Kernel.lean` imports `MachCSL.Instr`, which
sits above `Wp.lean`, and everything above `Wp.lean` fails in the overlay until `Wp.lean`
is replaced.  Task C2 starts from this branch.  The prover's worktree is removed.
Handed out next: R1 (three machine-mode rules) to `lean-prover-3`.

## 2026-12-01: merge of G1, the ledger; question Q2 answered

Merge `840c1d7ed` of `agent/sub-agent-a8577c271c78b0318` (`6142bf612`, by `lean-prover-1`,
Opus 5.5).  `toy/MachCSL/Ledger.lean` is new, 608 lines, and imports `MachCSL.Lang`,
`MachCSL.Liveness.Idx` and Lantana only.

Q2, "does the rank pay when the program is a Sail term?": yes.  `SailM Unit` and
`DevProg d` are in `Type`, the subterm orders `SailBelow` and `DevBelow` are well-founded,
and `Obl.fuels_embed` accepts both.  Every step is sorted into its kind
(`SailBelow.of_hartStep`, `DevBelow.of_devStep`):

| thread | step | paid by |
|---|---|---|
| hart | an event or a finite choice answered | the entry, from the rank (`ledgerEntry_hart_below`) |
| hart | the cycle boundary; a blocked retry | a large unit of each obligation (`ledgerEntry_hart_large`) |
| device thread | a primitive answered | the entry (`ledgerEntry_dev_below`) |
| device thread | the root's restart; a finished task's self-loop; a blocked retry | a large unit (`ledgerEntry_dev_large`) |

So an instruction costs one large unit per obligation, at its cycle boundary, and a proof
under a bill needs a budget of them, as the hand-off expected.  No general lemma was missing
from Lantana.  Left for C2: the model updates that change a bill, the ledger at the initial
pool, and the class `LedgerGS` as a field of MachCSL's ghost-state record.

Gate on `840c1d7ed`: `relink.sh` prints `289 linked, 1 replaced, 1 new`;
`cd toy && lake build MachToy +MachCSL.Ledger` green, 469 jobs; no forbidden construct.
The prover's worktree and branch are removed.

## 2026-12-01: merge of L1, `Fairness.lean` on Lantana; a name clash and its fix

Merge `d23165a2c` of `agent/sub-agent-a8aa3670b711e2d3f` (`72a5903d0`, `cf3d9b131`, by
`lean-prover-2`, Opus 5.5), then commit `6e8f8d12c` by the integrator.

- `MachCSL/Liveness/FairnessTheory.lean` is deleted (1,375 lines).
- `MachCSL/Liveness/Fairness.lean` is on Lantana: the crashed threads (`Fairness.instCrash`),
  `Cfg.Active` in place of `liveAt` with `Era.active_iff`, `∃ es, ThreadStep i c es c'` for a
  real step, behaviours for runs, and each family as an `Action` with `ownGrant`, `stable`
  and `persists`.  Every `X.SF`, `X.AG`, `X.sf_iff` and `X.counter_of_sf` is dropped as an
  instance of a Lantana lemma.  `briefs/L1-fates.md` has every declaration's fate.
- `MachCSL/Liveness/ForLantana.lean`: `Lantana.Fairness.Action.response` and
  `weakFair_of_own_certain`.  The task's hypothesis held: nothing else was missing.
- Three statements changed in content, all from the stuck-thread difference: Lantana's view
  of a thread counts a stutter of a stuck thread as a refused attempt; persistence and fair
  scheduling accept a stutter as the thread's step; and `Dev.certain` now rests on a new
  machine fact, `Dev.reducible`, that a task at an open gate is not stuck.

The clash.  Lantana's `ProgramLogic/Language.lean` and Iris-Lean's
`Iris.ProgramLogic.WeakestPre` both declare `Iris.Stuckness.MaybeReducible`, so no module
can import both.  In the main package only the root `MachCSL.lean` would, since it imports
the base (on Iris-Lean's weakest precondition) and the liveness files (on Lantana).  The
fix is in the main lakefile: the library `MachCSL` now has `globs` that name the root and
the liveness files on Lantana so far (`Idx`, `ForLantana`, `Fairness`), so
`lake build MachCSL` builds them beside the root and nothing imports both.  The clash ends
when the base is on Lantana.  It is a note for Lantana: it should not redeclare a name in
Iris-Lean's namespace.  The audit's tool will need the same care when its list is updated
(task L3).

Gate on `6e8f8d12c`: `lake build MachCSL` green, 694 jobs; `tools/ci/toolchain_check.sh`
ok; `cd toy && lake build MachToy +MachCSL.Ledger +MachCSL.Liveness.Fairness` green, 471
jobs.  `Cycle`, `Gates`, `DiskProtocol` and `Spec` are out of the build until L2 and L3
move them; that is the one orphan the lane carries.  The prover's worktree and branch are
removed.

Handed out: L2 (`briefs/L2-cycle-and-owned-actions.md`) to `lean-prover-2`, and C2a
(`briefs/C2a-state-interpretation.md`) to `lean-prover-1`.

## 2026-12-01: task C2a returned, the state interpretation with the ledger; held with C1

Branch `agent/sub-agent-a679fddb785f28694` (`ff5795bbd` the merge of C1, `993f41963` the
code, `1d48790b6` the report; by `lean-prover-1`, Opus 5.5).  It contains C1, whose own
branch is deleted.

- `MachGpreS` and `MachFixedGS` carry the ledger's ghost state.
- The state interpretation is `powerInterp g ∗ obsInterp g es ∗ ledger tp`.
- `instLantanaGS : Lantana.LantanaGS Expr GState Obs Val GF`, with `True` after a fork.
- `toy/MachCSL/LantanaLang.lean`: the trivial evaluation contexts, `EvContext Expr Unit`.
- No name was added to `LantanaNames.lean`.  All 14 linked dependents of `Resources.lean`
  below `Wp.lean` still re-check unchanged.  The hypothesis held.
- The replaced `Resources.lean` against the main tree's: 105 lines added, 61 removed.

The branch stays unmerged for the reason C1's did, and task C2b (the weakest preconditions
of a hart, `Wp.lean`) starts from it once L2's instance exists.  Its worktree is removed.

## 2026-12-01: merge of R1, three kinds of machine-mode rule

Merge `9a7133844` of `agent/sub-agent-a68a48e5e9299537f` (`61d0b2219`, by `lean-prover-3`,
Opus 5.5).

| rule | instruction | where |
|---|---|---|
| `wp_m_j` | `jal x0, imm` | `toy/MachCSL/WpMmodeBranch.lean` |
| `wp_m_branch`, `wp_m_branchz` | any of the six conditional branches, on two registers or on one against `x0` | the same |
| `wp_m_beq`, `wp_m_bne`, `wp_m_beqz`, `wp_m_bnez` | the named forms, corollaries | the same |
| `wp_m_sb_dev` | a byte stored to a device register in machine mode | `toy/MachCSL/WpMmodeDev.lean` |

The task's hypothesis held for the jump and the branches and failed for the device store,
which needed one new stage lemma, `swp_checked_mem_write_dev1_M` (the tree had the
supervisor-mode form only), and a new premise, `MConf.pmpOkAt c addr width`: `MConf.ok`
covers the PMP check inside RAM only.  The premise's instances come from the PMP lemmas the
tree has.  `toy/MachToy/RulesCheck.lean` applies each rule at the toy's instruction of that
kind, through `toyText` and `text_instr`.

No proof raises the heartbeat limit.  One option is set, `swp_run.memStop true` on the new
stage lemma: it is an option of MachCSL's own tactic that the main tree sets the same way
(`MachCSL/WpCtxBytes.lean:255`), and it disables no check.

Gate on `9a7133844`: `relink.sh` prints `289 linked, 1 replaced, 3 new`;
`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger` green, 541 jobs, 83 s
wall, 376 s CPU; no `sorry`, `admit`, `axiom` or `native_decide`.  The prover's worktree
and branch are removed.

Handed out: L3a (`briefs/L3a-gates-and-disk-protocol.md`) to `lean-prover-3`; S1, the toy
theorem's statement (`briefs/S1-statement.md`), to `lean-prover-1`.  Brief C2b (the hart's
weakest precondition on Lantana's) is written and waits for L2's instance and a prover.

## 2026-12-01: interim merge of L2, the declared assumptions as an instance

Merge `682e4436f` of the interim commit `adb73c3c0` of `agent/sub-agent-a6d30fbf117839af6`
(by `lean-prover-2`, Opus 5.5; the task goes on), then `6a9b99559` by the integrator, which
adds the new modules to the library's `globs`.  Merged ahead of the task's end because the
base waits for the instance.

- `MachCSL/Liveness/Cycle.lean` is on Lantana.
- `MachCSL/Liveness/Arms.lean`: the declared device arms, moved out of `Spec.lean`.
- `MachCSL/Liveness/Owned.lean`: `Fairness.instOwnedActions`, an instance of
  `Lantana.Fairness.OwnedActions Idx Expr GState`.  Its owner is `Idx.owner`
  (`owner_eq`, by `rfl`); its action is `Idx.action` (the tick, the `k`-th declared arm,
  the visibility of a store, harts progress, the disk's DMA write).  The first law comes
  from each family's `ownGrant`, the second from each family's `changes`
  (`Cycle.lean` 3.6).  The task's hypothesis held: neither law needed a new fact about the
  machine.  `hold_of_strongFair` gives Lantana's hypothesis from the strong fairness of the
  five families.

Two things to undo at the switch, both caused by the name clash between Lantana and
Iris-Lean's weakest precondition, which keeps a liveness file from importing
`MachCSL.Resources`:
- four small lemmas of `Resources.lean` about device addresses and RAM are proved again in
  `Fairness.Mem` (`devAddr_false_of_inRam`, `not_devBytes_of_ramBytes`, `devRead_pos`,
  `devWrite_pos`, and `dropWindow_mem`);
- `MachCSL/Liveness/TickRestart.lean` holds one fact about the restarted cycle, apart from
  the rest, because it imports `MachCSL.UWait`, which reaches Iris-Lean's weakest
  precondition; `Tick.exists_not_grant` takes that fact as a hypothesis.

Gate on `6a9b99559`: `lake build MachCSL` green, 732 jobs; `relink.sh` prints
`292 linked, 1 replaced, 3 new`; `cd toy && lake build MachToy +MachCSL.Ledger
+MachCSL.Liveness.Owned` green, 551 jobs.  `Gates`, `DiskProtocol` and `Spec` are still out
of the build.

## 2026-12-01: merge of L2, the moves of the steps

Merge `ff7453903` of `agent/sub-agent-a6d30fbf117839af6` (`a09c39789` the moves,
`26433f51b` the fates; by `lean-prover-2`, Opus 5.5).  L2 is complete.

`MachCSL/Liveness/Owned.lean` now has the move of each kind of step under the declared
assumptions, which every base lemma will use:

| step | lemma |
|---|---|
| a thread that is not active; a crashed thread; the power thread | `ungranted_of_not_active`, `ungranted_of_crashed`, `ungranted_power` |
| a hart's event that is no access and no boundary; a device thread's other steps | `ungranted_hart`, `ungranted_dev` |
| the cycle boundary, on the tick | `boundaryMoves_move` |
| a plain load, on the visibility of a store | `loadMoves_move`, with `plainLoad_step` |
| a store or an exclusive read, on harts progress | `accessMoves_move` |
| a device root's choice, on its arms | `chooseMoves_move` |
| a DMA write | `dmaMoves_move` |

Statements of `Cycle.lean` whose content changed, all from the stuck-thread difference or
from the import rule (`briefs/L2-fates.md` has every declaration):
1. `boundary_or_dead_or_retry` has a fourth case, the hart stutters stuck; `boundary_or_dead`
   and `boundary_of_live` take the hypothesis that it does not.
2. `Hart.miss_iff` and `Dma.miss_iff` have a second case, a stuck stutter at a pending access.
3. `next_own` finds the thread's next trace step, which may be a stutter.
4. `Fresh.exists_grant` and `exists_readBytes_top` take the parts of `mmOk` they use, since
   `mmOk` is defined in `Resources.lean`.
5. `Tick.exists_not_grant` takes the inequality of the two restarted cycles as a hypothesis.

No run-level fact needed `Cfg.NotStuck`; each handles the stutter in its proof.  The six
sole-owner lemmas are dropped.  `ForLantana.lean` gains `strongFair_of_response`; it now
holds three general lemmas for Lantana.

Gate on `ff7453903`: `lake build MachCSL` green, 732 jobs; `cd toy && lake build MachToy
+MachCSL.Ledger +MachCSL.Liveness.Owned` green, 551 jobs; no forbidden construct in the six
liveness files that are on Lantana.  The prover's worktree and branch are removed.
Handed out next: C2b (`briefs/C2b-wp-on-lantana.md`) to `lean-prover-2`.

## 2026-12-01: merge of S1, the toy theorem's statement

Merge `4250fdf41` of `agent/sub-agent-a6c330b74149b858e` (`73a122951`, by `lean-prover-1`,
Opus 5.5), then `9d3abdfc4` by the integrator (the toy lakefile's `globs`).

`toy/MachToy/Spec.lean` states the five items over the language alone:

| item | name | statement |
|---|---|---|
| 1 | `noStuck` | always, the configuration is not stuck (Lantana's `Cfg.NotStuck`) |
| 2 | `eventsWellFormed` | always, the events so far alternate power-on and power-off (`traceShape`) and each era's bytes of the first UART are a prefix of `0x41, 0x42` (`cyclesOf`, `obsWire`) |
| 3 | `primaryStores` | the era form of (power on, flag not stored) and (flag stored) |
| 4 | `leavesSpin` | for every hart but hart 0: the era form of (power on, the hart has not seen the stored flag) and (its program counter is `pcPastSpin`) |
| 5 | `bytesLive` | for every `n`: the era form of (queue not empty, `n` bytes sent) and (more than `n` sent) |

`ToySpec` is their conjunction, `ToyCorollary` the plain forms when the power stays on, and
`eraForm T B` is `T ⇝ₜ (B ∨ₜ off)`.  The events are read through MachCSL's own
`traceShape`, `cyclesOf` and `obsWire`; no new reading of traces was defined.

Two definitions to show the owner.  `flagStoredAt t σ`: the history of the flag's first
byte holds the entry of hart 0 with the byte 1 at the positive position `t`.
`seen x σ`: the flag is stored at some `t` and `t ≤ loadFloor σ.m x flagAddr`, where
`loadFloor` is the larger of the hart's data view and its coherence floor of the address,
the oldest position a plain load may read from.  The logic's receipt bounds the coherence
floor, which bounds `loadFloor` from below.

Lemmas against vacuity: the triggers of items 3 and 4 hold after every power-on; the
predicates hold together after hart 0's store and a load at the top; item 4's trigger holds
without its goal; item 5's trigger arises and one transmitter step reaches its goal; each of
items 3 to 5 is false on a run that stays at its trigger; `EventsWellFormed` accepts two
eras and rejects a power-off first and a wrong byte; the corollary follows from `ToySpec`.
Not proved: that no hart is past the spin at a power-on (the lemma for the program counter
after boot sits above `Wp.lean`).

`toy/MachToy/Addrs.lean` holds the kernel's addresses, moved out of `Kernel.lean`.  The
statement cannot be imported by `MachToy.lean` while the linked base reaches Iris-Lean's
weakest precondition, so the toy library's `globs` build it beside the root.

Noted as belonging elsewhere: `loadFloor` (MachCSL's memory model has the view and the
coherence floor, and no floor of an address) and a lemma on what a store leaves at its
first byte.

Gate on `9d3abdfc4`: `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger`
green, 554 jobs; no forbidden construct.  The prover's worktree and branch are removed.
Handed out next: L3b, the bundle of hypotheses (`briefs/L3b-bundle.md`), to
`lean-prover-1`.

## 2026-12-01: merge of L3a, `Gates.lean` and `DiskProtocol.lean` on Lantana

Merge `ee15b9bcb` of `agent/sub-agent-a3722e04bcf453499` (three commits, tip `736535f74`;
by `lean-prover-3`, Opus 5.5), then `a5ffd1c99` by the integrator (the `globs`).

- Both files are on Lantana's behaviours, steps and actions.  `DiskProtocol.lean` changed in
  vocabulary only: its 21 run-level theorems take a behaviour and handle a stuck thread's
  stutter in their proofs; none takes `Cfg.NotStuck`.  `NoBusyReset`, `NoWceOff`,
  `NoConfigWrite` and `BoundedInflight` are trace properties.
- Two statements of `Gates.lean` changed in content, as `Dev.certain` did in L1:
  `Gate.certain` now rests on the fact that an open primitive has an answer, and
  `Gate.strongFair_of_persists` takes Lantana's persistence, which counts the owner's
  stutter.
- Dropped as one application of a Lantana lemma: the persistence and the strong fairness of
  each single gate (`briefs/L3a-fates.md`).  Seven of the dropped names are in
  `tools/audit/liveness.txt`.
- New: `Gate.threadStep_inv` and `Gate.action`.  The first repeats Lantana's
  `ThreadStep.inv`, whose module would import Lantana's adequacy proof; it is a note for
  Lantana that the lemma sits too high.
- Nothing was added to `ForLantana.lean`, and no fact needed `Cycle.lean`.

Gate on `a5ffd1c99`: `lake build MachCSL` green, 734 jobs; no forbidden construct in the
two files.  Of the liveness directory only `Spec.lean` is still on the deleted theory and
out of the build; task L3c moves it once the bundle (L3b) is in.  The prover's worktree and
branch are removed.  Handed out next: T1a, the toy's UARTs and interrupt controller
(`briefs/T1a-devices-safe.md`), to `lean-prover-3`.

## 2026-12-01: merge of L3b, the bundle of hypotheses on a run with events

Merge `cdc25447b` of `agent/sub-agent-ad65ce1aee8f78370` (`a5e305d57`, by `lean-prover-1`,
Opus 5.5), then `afd41c584` by the integrator (the `globs`).

`MachCSL/Liveness/Hyps.lean`: `Fairness.Hyps τ` for a run with events `τ`, four fields.

| field | says |
|---|---|
| `run` | `isBehavior τ` |
| `init` | `τ.pos = 0`, and the first configuration is the pool `[Expr.power]` with generation 0 and the power off (`Initial`) |
| `sched` | `fairScheduling τ` |
| `fair` | every declared action is strongly fair on the run's configurations |

`Hyps.adequacy` gives the two hypotheses of Lantana's adequacy theorems.  The task's
hypothesis held: the bundle needed no further field.  The facts of such a run are restated
(`Hyps.first_step`, `Hyps.ramHist`, and "a generation ends only by a cut" as
`Era.leadsTo_or_powerOff_of_leadsTo_or_gen_lt`), with one addition,
`Era.leadsTo_or_powerOff_of_forall_gen`, for triggers that say "the power is on" without
naming a generation.  `ForLantana.lean` gains `fairScheduling_map`; it now holds four
general lemmas for Lantana.  `toy/MachToy/Spec.lean` states
`ToyTheorem : Prop := ∀ τ, Fairness.Hyps τ → ToySpec τ`.

One difference from the old file: `first_step` allows a stutter of the power thread at the
start.  That the power thread can step when the power is off is `bootShape_bootWitness`
(`MachCSL/BootReset.lean`), which sits above `Wp.lean`, and a liveness file cannot import
it until the base is on Lantana.  The logic's "no thread is stuck" closes it in the end.

Gate on `afd41c584`: `lake build MachCSL` green, 736 jobs; `cd toy && lake build MachToy
+MachCSL.Ledger` green, 562 jobs; no forbidden construct.  The prover's worktree and
branch are removed.  Handed out next: L3c, `Spec.lean` on Lantana and the audit's list
(`briefs/L3c-spec-on-lantana.md`), to `lean-prover-1`.

Stage L's checkpoint went to the owner on 2026-12-01 with the definitions as Lean: the
crashed threads, the index, the declaration with its two laws, the bundle, the toy
theorem's statement.  It blocks nothing; `Spec.lean` and the audit's list follow in L3c.

## 2026-12-01: merge of T1a, the toy's UARTs and interrupt controller

Merge `a07e3ec6d` of `agent/sub-agent-a5c001a4d0cebee65` (`4ce824812`, by `lean-prover-3`,
Opus 5.5).  `toy/MachToy/Devices.lean` is new, 361 lines.

- `uartInv i` and `plicInv`: the device's half of its mirror in an invariant, and nothing
  about its state.
- `uart_safe`, `uart_safe_triv`, `plic_safe`: the root threads are safe from their
  boundary.  The UARTs go through the generic rule for a local device (`wpDev_localO`).
  The PLIC does not fit it, because its wire arm drives the harts' pins; it goes through
  `wpDev_wireR` with the pins' invariant.
- `uart0_thr_au`: the premise of `wp_m_sb_dev` for a byte to the first UART's transmit
  register.  `step_sbA`, `step_sbB`: the toy's two byte stores.
- `devices_setup`: the three invariants and root threads from the devices' mirror halves at
  reset, the pins' invariant and the trace invariant.

The task's hypothesis held: no fact about a driver or a protocol was needed.  The trace
predicate is the trivial one; `stepPermit_triv` is the one lemma to replace when stage M3
pins the first UART's bytes.  The prover's list of what changes then is in its report:
the first UART's invariant must say that loopback is off and that what it sent and holds
is a prefix of `0x41, 0x42`, with a ghost that the hart's stores move.

One deviation, accepted: `wpDev` is unfolded once, in `wpDev_of_cert`, to state the generic
rules' conclusions on `wpDev`.  Task C2c must keep that lemma true when it restates `wpDev`.

Axioms: `step_sbA` and `step_sbB` rest on `bv_decide` certificates of byte lemmas in the
linked files, which the main tree allows; `devices_setup` on the three standard axioms.

Gate on `a07e3ec6d`: `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger`
green, 565 jobs; no forbidden construct.  The prover's worktree and branch are removed.
Handed out next: R2, a shared word in machine mode and the toy's flag
(`briefs/R2-shared-word.md`), to `lean-prover-3`.

## 2026-12-01: merge of L3c, `Spec.lean` on Lantana; stage L is complete

Merge `66520f92e` of `agent/sub-agent-a972e102c1902e4d2` (four commits, tip `c70352886`;
by `lean-prover-1`, Opus 5.5), then `0932fe5ce` by the integrator: the library's `globs`
are `["MachCSL", "MachCSL.Liveness.+"]`, and the comment in `MachCSL.lean` is current.

- `MachCSL/Liveness/Spec.lean` is on Lantana.  Its temporal vocabulary and its copies of
  the declared arms are deleted.
- xv6's bundle: `Fairness.Spec.Hyps img τ` extends `Fairness.Hyps τ` by the disk's image at
  the start and `KernelStores` on the run's configurations.
- The first target takes the memory trigger.  Its predicates are generic in a `BootSpin`
  (the flag's address, the storing hart, the stored byte, the program counter past the
  loop): `flagStoredAt`, `loadFloor`, `seen`, `leavesSpin`.  xv6's instance is
  `Target1.spin`; the toy's is `MachToy.spin`, and `toy/MachToy/Spec.lean`'s predicates are
  abbreviations of the generic ones, with every vacuity lemma kept.
- Dropped as one application of a lemma: the old §3 and §7 (`briefs/L3c-fates.md`).  Two
  general facts are proved inline for xv6's assumptions and could move to Lantana: an
  action enabled at finitely many positions is strongly fair; a convex condition holds
  eventually always or eventually never.
- `tools/audit/liveness.txt` lists the 119 main theorems of the directory as it is now.
  The prover checked each by hand: it exists and rests on Lean's three axioms (one of them
  also on a `bv_decide` certificate).

The task's hypothesis held: no definition of a general notion of fairness or of trace
properties is left in the directory.  Stage L is complete.

What the lane removed from the main package: `FairnessTheory.lean` (1,375 lines), the
temporal vocabulary and the labelled views, and every per-family instantiation that is one
application of a Lantana lemma.  What it added for Lantana: four general lemmas in
`ForLantana.lean`.  What the name clash forced, to undo at the switch: five small lemmas of
`Resources.lean` proved again in `Fairness.Mem`; `TickRestart.lean` apart from `Cycle.lean`;
`first_step` allowing a stutter at the start; the liveness files built beside the root.

Open with the owner: the audit's tool loads the roots `Xv6` and `MachCSL` into one
environment, so it finds none of the 119 names until the base is on Lantana in the main
tree.  To check them now it needs a second environment that imports
`MachCSL.Liveness.Spec`, and `MachCSL.Liveness.TickRestart` added to its first.  The tool
is CI's and is not changed.

Gate on `0932fe5ce`: `lake build MachCSL` green, 737 jobs; `cd toy && lake build MachToy
+MachCSL.Ledger` green, 568 jobs; the names of the deleted theory occur only in history
sentences of two headers; no forbidden construct in `MachCSL/Liveness/`.  The prover's
worktree and branch are removed.  Handed out next: T1b, the idle disk
(`briefs/T1b-idle-disk.md`), to `lean-prover-1`.

## 2026-12-01: task C2b returned, the hart's weakest precondition on Lantana's; question Q1's main number

Branch `agent/sub-agent-a913cecf043fb288a` (tip `f3ce0949a`; by `lean-prover-2`, Opus 5.5).
It contains C1 and C2a; the older held branch is deleted.  Not merged yet: `lake build
MachToy` needs `WpDev.lean` replaced too (task C2c).  `briefs/C2b-report.md` on the branch
has the tables.

The hypothesis held.  With `wpHart cpu m := ∀ i c, wpHartAt i c ∅ cpu m` and
`wpHart_lift_obs`, `wpHart_lift`, `swp` stated exactly as in the main tree:

| linked modules above `Wp.lean`, below `WpDev.lean` | 218 |
|---|---|
| re-check with no change | 204 |
| replaced because they name internals of the base | 1, `HartCustody.lean` |
| fail for a reason unrelated to Lantana | 1, `UMemMisPlan.lean`, which imports `Xv6.UmodeArith` |
| not built because they import that one | 12 |

`Wp.lean` itself: from "Sub-computation WPs" on it is the main tree's text, 2,000 lines and
91 theorems, byte for byte; above that, 408 lines added and 117 removed.  One more name was
exported in `LantanaNames.lean`, `inv_iff`.  New: `toy/MachCSL/Bills.lean` (`bill_obl_new`,
`bill_erase_discharged`, `wpHartAt_bill`, `wpHartAt_of_wpHart`).  `wpHartAt_lift_gen` has
the shape planned in the brief; the report quotes it.  No lemma was missing from Lantana;
one belongs there (a step that keeps one thread's status keeps the crashed threads).

The 13 modules were not Lantana's doing.  Commit `080deca50` by the integrator links
`Xv6/UmodeArith.lean` into the overlay (`relink.sh`'s `extra`, a library `Xv6` in
`toy/lakefile.toml` with that one module); `cd toy && lake build +MachCSL.UMemMisPlan`
is green on the lane's branch.  Task C2c re-runs the measure with it.

## 2026-12-01: merge of R2, a shared word in machine mode and the toy's flag

Merge `6d3803f97` of `agent/sub-agent-afbfea0b2d48ebbe7` (`f6cd61129`, `132e9e57d`; by
`lean-prover-3`, Opus 5.5).

- `toy/MachCSL/WpMmodeShared.lean`: `wp_m_ld_auv` (an 8-byte plain load through a read
  accessor, handing the receipts of the hart's floor at the view it read at) and
  `wp_m_sd_au` (an 8-byte store through the write accessor; a blocked store is retried by
  the existing leaf).
- `toy/MachToy/Flag.lean`: `flagInv` in two states, `flag_spin` (the secondaries' `ld`),
  `flag_store` (the primary's `sd`), `flag_alloc`.

The task's hypothesis failed in part: the invariant and the accessor pattern of xv6's
`started` carried over, but machine mode had no stage that takes an accessor and no
accessor handed floor receipts.  New: the accessor `readAUv`, whose postcondition may
depend on the view; one load leaf; four machine-mode stage lemmas.  Those four raise
`maxHeartbeats` to 4,000,000 and three raise `maxRecDepth`, as their neighbours do; none
disables a check.

For stage M2 (question Q6), from the prover's report.  A floor receipt bounds the floor
from below.  The grant of the visibility assumption says that the floor after the load is
at or past the store.  To conclude that the load read the store, the rule must know that
the floor after the load is the load's view.  So the load's rule for a hart under a bill
must be stated over Lantana's step, which sees the state before and after, and pass that
fact into the accessor's continuation.  `flagStored` already carries the receipt that the
store order reached the store, which the assumption's enabling needs.

Gate on `6d3803f97`: `relink.sh` prints `294 linked, 1 replaced, 4 new`; `cd toy &&
LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger +MachCSL.WpMmodeShared` green, 571
jobs; no forbidden construct.  The prover's worktree and branch are removed.

Handed out next: C2c (`briefs/C2c-wpdev-on-lantana.md`) to `lean-prover-2`; T1b
(`briefs/T1b-idle-disk.md`) to `lean-prover-1`; T1c, the kernel's two hart programs
(`briefs/T1c-harts-safe.md`), to `lean-prover-3`.

## 2026-12-01: the session's usage limit; three tasks stopped, to resume

The session reached its usage limit while C2c, T1b and T1c were running.  The integrator
stopped the three provers at once, before any of them reported.  Nothing of theirs is
merged, and nothing is lost: each worktree is on disk with whatever the prover had written,
committed or not.

| task | brief | worktree and branch | state when stopped |
|---|---|---|---|
| C2c | `briefs/C2c-wpdev-on-lantana.md` | `/work/wt/sub-agent-a9fc8baa673596267`, `agent/sub-agent-a9fc8baa673596267` | early: it was about to write the base lemmas of `WpDev.lean`.  A message from the integrator asked it to hand the forked threads' nodes to the caller of `wpDevAt_lift_gen` and to drop them, with a comment, in the rules that keep the main tree's statements; it may not have read it |
| T1b | `briefs/T1b-idle-disk.md` | `/work/wt/sub-agent-a2677aae2517a15be`, `agent/sub-agent-a2677aae2517a15be` | unknown |
| T1c | `briefs/T1c-harts-safe.md` | `/work/wt/sub-agent-a61399100c178ba49`, `agent/sub-agent-a61399100c178ba49` | unknown |

To resume: look at `git status` and `git log` in each worktree; either continue the prover
with a message to its id, or commit what is there on its branch and hand the brief out
again from that state.  End the `lake` and `lean` processes left in the three worktrees
first if memory is short.

Also ready and not handed out: `briefs/P0-power-statements.md`, the power thread's rule on
the crash registry as statements, with the integrator's design direction in seven points.
It is the next checkpoint with the owner.

The lane's branch is `agent/mach-toy` at the commit of this entry, gate green as of
`6d3803f97` (`lake build MachCSL`, 737 jobs; `cd toy && lake build MachToy +MachCSL.Ledger
+MachCSL.WpMmodeShared`, 571 jobs).  The base on Lantana so far (C1, C2a, C2b) is held on
`agent/sub-agent-a913cecf043fb288a` until C2c makes `lake build MachToy` green on it.
No `sorry` and no new axiom is in any merged file.

## 2026-12-02: the lane resumes

The owner reset the limit and asked to resume.  The three stopped provers had written no
file of their own yet: C2c had merged the base and `WpDev.lean` was still a link; T1b and
T1c had no `Disk.lean` and no `Harts.lean`.  No process of theirs was left.  Each prover
was resumed from its transcript by a message to its id, with its brief unchanged; C2c's
message repeats the instruction on the forked threads' nodes.

Gate on `2a761cdf4`, re-run after the pause: `lake build MachCSL` green, 737 jobs;
`cd toy && lake build MachToy +MachCSL.Ledger +MachCSL.WpMmodeShared +MachCSL.UMemMisPlan`
green, 575 jobs.

## 2026-12-02: merges of T1c and T1b, the kernel's harts and the idle disk

Merge `5a13ae6e1` of `agent/sub-agent-a61399100c178ba49` (`2f9a7079f`, `848ca4683`; by
`lean-prover-3`, Opus 5.5): `toy/MachToy/Harts.lean`.

- `primary_safe`: hart 0 at `pcEntry`, with `mBoot`, `clockCells`, `ctxTok`, `toyText`,
  `flagInv γ`, `flagPrim γ`, `uartInv .uart0`, `pcIs`, and `x5`, `x6`, `x7`, `x28` at any
  values, gives `wpLoop`.
- `secondary_safe`: any other hart, without `flagPrim`, the UART and `x28`.
- Both are closed safety statements: each program ends in a halt that never leaves.
- The hypothesis held: one rule per instruction, no symbolic execution in the file, no
  missing rule.  The `csrr` step uses the existing `wp_m_csrr_mhartid_hw`, which reads the
  hart's id from the configuration inside `mBoot`.  One helper about the logic is new,
  `ctxTok_viewLb`.

Merge `eeb11b796` of `agent/sub-agent-a2677aae2517a15be` (`2c1b72363`; by `lean-prover-1`,
Opus 5.5): `toy/MachToy/Disk.lean`.

- `diskInv`: the disk's mirror half at a state where the queue is not live, nothing is in
  flight and the cache is empty.  `disk_safe : diskInv ⊢ wpDev .virtio rootTask (pure ())`.
  `disk_setup` from the disk's mirror half at its reset state.
- The hypothesis held: no crash predicate, no fact about a driver.  The drain is the only
  step that moves the durable image, and an idle disk never takes it.
- The rules ask for the serving task's program although the idle root never forks it; it
  is a derivation from `False`, with a small new predicate `DevM.NoPin`.

Gate on `eeb11b796`: `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger`
green, 581 jobs; no forbidden construct in the two files.  Both provers' worktrees and
branches are removed.

With these, all twelve threads of an era are proved safe on today's base: 8 harts by two
programs, 4 device roots.  Handed out next: P0, the power thread's rule as statements
(`briefs/P0-power-statements.md`), to `lean-prover-3`; T1d, the toy's boot client and its
closed safety theorem on today's base (`briefs/T1d-boot-and-safety.md`), to
`lean-prover-1`.  C2c is still running.

## 2026-12-02: merge of the base on Lantana (C1, C2a, C2b, C2c); question Q1 answered

Merge `288beeb99` of `agent/sub-agent-a9fc8baa673596267` (tip
`f350b1702`; C2c by `lean-prover-2`, Opus 5.5; it contains C1, C2a and C2b).  The held
branches are deleted.  `briefs/C2c-report.md` has the tables.

Q1, "how much of MachCSL re-checks unchanged on `lWP`?", for everything below the power
thread's rule:

| measure | value |
|---|---|
| linked modules outside `Power`, `Adequacy` and the root that re-check with no change | 286 |
| linked modules that fail | 0 |
| files replaced | 6: `KernelElf` (the image), `Resources`, `Wp`, `HartCustody`, `WpDev`, `WpDevDisk` |
| files only the overlay has, for the base | `LantanaNames` (5 exported names), `LantanaLang`, `Ledger`, `Bills` |
| `Resources.lean` against the main tree's | 105 lines added, 61 removed, of 2,149 |
| `Wp.lean` | 408 added, 117 removed; from "Sub-computation WPs" on, the main tree's text (2,000 lines, 91 theorems) |
| `WpDev.lean` | 590 added, 110 removed; from "The device mirrors in the interpretation" on, the main tree's text |
| `WpDevDisk.lean` | 6 added, 1 removed |
| one build of the 286 modules | 744 jobs, 7 min 43 s wall at 4 threads |

What kept the statements: `wpHart cpu m := ∀ i c, wpHartAt i c ∅ cpu m`, uniform in the
thread and its counts at the empty bill, with `wpHart_lift_obs`, `wpHart_lift` and `swp` as
in the main tree; `wpDev` with the main tree's definition over `devWP`, which is now
`forkWP (Expr.dev …)`, the weakest precondition of a forked expression uniform in the
thread and its counts; and the names of Iris-Lean's invariant library exported from
Lantana inside namespace `MachCSL`.  The device rules changed in one respect: where the
main tree says Iris-Lean's `WP` of a forked expression they say `forkWP`.

The general lemmas: `wpHartAt_lift_gen` and `wpDevAt_lift_gen`, at exact counts and a bill,
naming witnesses, paying from the rank or with a large unit.  The device's also hands its
caller the forked threads' nodes.  `wpDev_lift_obs_disk` drops them, at
`toy/MachCSL/WpDev.lean:764`, under a comment; every rule that forks derives from it.  The
power thread's task parks them in the era's crash registry.

For Lantana: `Lantana.Cfg.crashed_set_append_eq` (a step that keeps one thread's status and
appends threads that are not crashed keeps the crashed threads), in `Bills.lean`.

## 2026-12-02: merge of T1d; the toy is safe on the main tree's base

Merge `a703fc560` of `agent/sub-agent-a4a99e95202496928` (`b47908baa`, `807178f61`,
`59c43bbfd`; by
`lean-prover-1`, Opus 5.5), then `f5af37035` by the integrator.

`toy_safe_closed` (`toy/MachToy/Safe.lean`), proved from the main tree's
`riscvPowerAdequacy`:

```lean
theorem toy_safe_closed (g : GState) (Hgen0 : g.gen = 0) (Hpow : g.pow = false) (n : Nat)
    (κs : List Obs) (t2 : List Expr) (g2 : GState)
    (hsteps : ([Expr.power], g) -<κs>->ₜₚ^[n] (t2, g2)) :
    ∀ e2, e2 ∈ t2 → Reducible (e2, g2)
```

Its axioms: `propext`, `Classical.choice`, `Quot.sound` and twelve `bv_decide` certificates
of byte lemmas in `MachCSL`.  It is item 1 of the toy's theorem in the form of the main
tree's safety theorems, for finite runs.  The task's hypothesis held: the twelve thread
proofs fit a power-on's resources with no change to any of them.

- `Boot.lean`: `hart_carve`, `harts_safe`, `image_carve`, `text_of_cells`, `flag_of_cells`,
  `devices_boot`, `eraBoot`, stated on the pieces of a power-on's resources; `toyBoot` in
  the form of the power rule's premise.  The kernel map is one executable page.
- `Slots.lean`: written: the crash predicate `toyCrash` (the disk's fragments at some image
  and the swap counter's authority) with its birth, projection and swap hook, the mirror,
  the sync slots; reused: the trivial trace predicate with its hooks.

The theorem stands on the main tree's power rule and adequacy, which no longer build in the
overlay now that the base under them is on Lantana.  It is proved at `59c43bbfd`, kept as
branch `agent/mach-toy-safe-iris`.  On the lane's branch `Slots`, `Boot` and `Safe` are in
the directory and out of the toy library's root until the power thread's rule and adequacy
are on Lantana; `Boot`'s carving lemmas and `Slots` carry over.

`f5af37035` also makes the root import `MachToy.Spec` and drops the toy lakefile's `globs`:
nothing in the toy library's cone reaches Iris-Lean's weakest precondition any more.  The
flag's persistent record is renamed `flagRec`, because the statement has a state predicate
`flagStored`.

Gate on `f5af37035`: `relink.sh` prints `289 linked, 6 replaced, 7 new`; `cd toy &&
LEAN_NUM_THREADS=6 lake build MachToy +MachCSL.Ledger +MachCSL.WpDevDisk +MachCSL.WpWire
+MachCSL.UMemMisPlan` green, 588 jobs (85 s wall for the first build after the merge);
`lake build MachCSL` in the root is unchanged.  All merged provers' worktrees and branches
are removed.  P0 is still running.

## 2026-12-02: merge of P0, the power thread on the crash registry as statements

Merge `a2f000b54` of `agent/sub-agent-a5ca39fea58ad3176` (four commits, tip `9b15d7ecd`; by
`lean-prover-3`, Opus 5.5): `toy/MachCSL/PowerSpec.lean` (795 lines) and
`briefs/P0-design.md`.

The statements, each a definition in `Prop`: `PowerOnRule`, `PowerCutRule`, `PowerRule`,
`DevForkRule`, `PowerAdequacy`.  One check is proved, `powerRule_of_on_cut`.  The
definitions that must change a replaced file of the base are stated under primed names.

Of the integrator's seven points, two were corrected:

- The client's group cannot be a field of the fixed record, because a group's `Spec`
  holds guarantees, which are read through the state interpretation.  It is a second
  class, `MachGroupGS`, which the ambient class carries.
- The outer half of the record of an era's members sits in the state interpretation, at
  the threads of the current generation.  No invariant with a dead branch is needed: every
  change of membership is a step, and no thread of MachCSL ends.

Two things were added: a power mirror (a ghost variable over the generation and the power
bit), and an "always" formula that the base keeps, `erasAlways`, whose content holds the
current era's registry.

The integrator's review is in `checkpoint-M1.md`, the note for the owner's checkpoint "M1,
before its proofs".  One refinement was asked for: the forking thread can make a promise
under the new thread within the fork's step.  One finding: Lantana's
`alwaysIGuar_register` turns an invariant that exists into an "always" formula, so item 2
can be read off the trace invariant as it is, and the design's risk 5 does not arise for
it.

Question Q5 so far: one registry per era fits MachCSL's eras as statements.  The proofs
are tasks P1a to P1c.

Gate on `a2f000b54`: `relink.sh` prints `289 linked, 6 replaced, 8 new`; `cd toy &&
LEAN_NUM_THREADS=4 lake build +MachCSL.PowerSpec` green, 491 jobs.

Handed out, three provers at once:

| task | brief | prover | what |
|---|---|---|---|
| D2 | `briefs/D2-bills-under-rules.md` | `lean-prover-1` | a hart under a bill through the instruction rules: `swp` parametric in the thread and its bill, three rules at a bill, a design note (questions Q3, Q4, Q6); not merged before the owner has read the note |
| P1a | `briefs/P1a-group-in-the-base.md` | `lean-prover-3`, the prover of P0, continued in its worktree | the era's group in the replaced base files; the forking device step proved; `PowerSpec.lean` without stand-ins |
| D5 | `briefs/D5-durable-write-design.md` | `lean-prover-2` | stage M5 as a design: the kernel's new bytes, item 6's statement, the proof plan; not merged before the owner has read the note |

The proofs of the base's changes started before the owner read the statements.  The
checkpoint note says so and says which choice would cost what.

## 2026-12-02: task D5 returned, the durable write as a design; the line of stage M5

Branch `agent/sub-agent-a92e400b91e76bea3` (`2191c8324`, `9ee96e52a`; by `lean-prover-2`,
Opus 5.5).  Not merged: the longer kernel breaks the primary's proof at its old halt
(`toy/MachToy/Harts.lean:298`) until the driver's lemma exists.  The design note is copied
to the lane's branch, `briefs/D5-design.md`; it is the owner's checkpoint at M5's start.

- The kernel gains 16 instructions, 30 in all, from `0x80000038`: six word stores to the
  disk's registers, a loop that polls the used index, the byte `0x43` to the first UART,
  the halt.  No earlier instruction moves.  Every new word decodes in the model's decoder.
- The request is bytes of the boot image from `0x80000800`: three descriptors, the
  available ring, the header for sector 1, 512 bytes of data (byte `j` is `j` mod 256).
  The status byte and the used ring are zero RAM past the flag.  The image ends at
  `0x80000a80`, in the kernel's one page.
- Item 6, `writeDurable`: always, if the bytes the first UART has sent so far include
  `0x43`, sector 1 of the disk's image holds the kernel's data.  Item 2 allows three bytes.
  Vacuity checks: the trigger can hold; the conclusion is false on a blank disk; the item
  is false on a run that sends `0x43` without the write.
- The hypothesis held: nothing new in the model, no rule of a new kind.  Two rules are
  missing and differ from existing ones in width or mode only: `wp_m_sw_dev` (the six
  stores) and `wp_m_lhu_auv` (the poll).
- The durable fact is a persistent fragment of the disk's ghost map at the data
  (`sectorDone`).  The drain mints it through a write permit that is a closed lemma.  It
  passes through the disk's invariant, the used index, the poll, the first UART's
  invariant and its step permit into the trace predicate, and the trace invariant is
  registered as the "always" formula of item 6.
- Four statements of `durability-facts.md` are stale or loose; none carries the design.
  The note lists them.

The integrator checked two points against `MachCSL/Dev/Virtio.lean`: a write completes
only once its sector has left the cache for the image (`completeOk`), and the model has no
capacity check that could complete a write without writing.

The proof tasks, from the note: R3 (the two rules, 400 lines), K2 (the ghost map's lemmas,
the crash predicate, the write permit, 450), D6a and D6b (the disk with one request,
1,500), H2 (the primary's driver, 500), then after M3 and P1: U3 (the third byte on the
UART, 200), O3 (the trace predicate's clause and the "always" formula, 250), B5 (the boot,
items 1 and 6 closed, 500).  Sizes are the prover's judgment.

The line of stage M5 is the prover's branch: its tasks are chained there and reach the
lane's branch when the chain is green.  R3 is independent of the kernel and goes to the
lane's branch directly.  Handed out: K2 (`briefs/K2-durable-fact.md`) to the prover of D5,
continued in its worktree.  The stage's proofs start before the owner has read the bytes
and the statement; what they fix are constants (the sector, the data, the addresses) and
the structure the plan already had.

## 2026-12-02: task K2 returned, the durable fact, the crash predicate and the write permit

On the line of stage M5, `agent/sub-agent-a92e400b91e76bea3` at `3d57ffd16` (by
`lean-prover-2`, Opus 5.5); not merged into the lane's branch, as the line's rule says.

- `toy/MachCSL/DiskImgRange.lean` (207 lines): the ghost map's lemmas that `DiskImg.lean`
  lacks, for any instance: `diskImgSized_writeRange`, the discarded fragments of a range
  `diskImgBytesD` with `diskImgBytes_persist`, and their agreement with the authority,
  `diskImgSizedD_read`.  They belong in `MachCSL/DiskImg.lean` at the switch.
- `toy/MachToy/Durable.lean` (341 lines): the durable fact `sectorDone`, persistent and
  timeless, with `sectorDone_sectorWritten : diskFixedInterp g ∗ sectorDone ⊢
  ⌜sectorWritten g⌝`, the form item 6's guarantee uses; the crash predicate `writeCrash`
  (the sector's full fragments or the durable fact, and the swap counter's authority) with
  its birth, projection and swap hook in the forms of `Slots.lean`; the write permit
  `writePermit : ⊢ diskWritePermit gd toyWr sectorDone`, a closed lemma, given that the
  record's crash predicate is `writeCrash`.
- The hypothesis held: the permit needs no resource that is not timeless and no channel
  from a hart.  A discarded fragment would block a drain of other bytes to the sector, so
  the disk's invariant must keep the cache at the kernel's sector with the kernel's data.
- Two one-line definitions of `Resources.lean` are unfolded (`diskFixedAuth`,
  `diskFixedInterp`); nothing else of the base's internals is used.

The prover's gate, not re-run by the integrator (the line is another worktree): `cd toy &&
LEAN_NUM_THREADS=4 lake build +MachCSL.DiskImgRange +MachToy.Durable +MachToy.Kernel
+MachToy.RulesCheck +MachToy.Spec` green; the theorems rest on Lean's three axioms.  The
integrator's scan of the line's seven changed files finds no `sorry`, `admit`, `axiom`,
`native_decide` or `set_option`.

Handed out next, to the same prover on the same line: D6
(`briefs/D6-disk-with-one-request.md`), the disk with one request, in two milestones: the
invariant with the hart's accessors and the root's derivation, then the serving task and
the disk's safety.

## 2026-12-02: task D2 returned, a hart under a bill through the instruction rules

Branch `agent/sub-agent-a89c1be325c500e9b` at `bfb721ea6` (six commits from `ed412f00b`;
by `lean-prover-1`, Opus 5.5).  Not merged.  The design note is copied to the lane's
branch, `briefs/D2-design.md`; with `checkpoint-M2.md` it is the owner's checkpoint at the
start of M2.

Question Q3: confirmed in the main, refuted at one place.

- `swp` is stated on `wpHartIn i B cpu` (the weakest precondition at thread `i` and bill
  `B`, at every counts) for every `i` and `B`.  In `toy/MachCSL/Wp.lean`: 1 definition and
  8 proofs changed, 0 of 109 statements, 11 new declarations, 259 lines added and 34
  removed.  `wpHartAt_lift_gen` is not touched.
- The prover's measure, on an emptied build directory: 286 of 286 linked modules re-check
  with no change; `relink.sh` prints `289 linked, 6 replaced, 9 new`.
- An instruction under a bill is one cycle schema at a bill (`wpLoopIn_m_base` and three
  wrappers, the main tree's proved a second time, 160 lines in `toy/MachCSL/WpAt.lean`)
  applied to the instruction's existing execute-stage fact.  `wpIn_m_li` is one term;
  `wpIn_m_sd_au` and `wpIn_m_ld_auv` repeat the 20 and 10 lines of their rules.  It costs
  one large unit of each obligation, at the cycle boundary.
- Refuted: `swp` is not parametric in the thread and its bill alone.  A blocked retry of
  a store or an exclusive read costs a large unit before the step's later, where no rule's
  caller can pay.  The experiment's `swp` asks `retriesPaid B cpu`: the bill is empty, or
  no event of the hart is ever blocked (`noBlocked`).  17 theorems in 7 files have such a
  branch.  `noBlocked` holds in the toy but needs a ghost protocol on reservations to
  prove; it is false in xv6, whose locks use AMOs.

Question Q4: the counts are uniform in every rule.  The plan to keep the counts of the
visibility assumption with the secondary's proof and hand them in at the spin's load
fails: the load is inside a uniform stage rule.

Question Q6: the step's facts must be exposed.  `wpHartAt_load_wit`
(`toy/MachCSL/WpAtWait.lean`) is a plain load at exact counts with a witness of `fresh i t
a`: a granted load gives `t ≤ tv` for the view `tv` read at and leaves the floors at `tv`;
a refused one gives the credit and leaves the count.  `wpHartAt_store_wit` is the store's
step with a witness of `hart i` and a reserve.  Neither is an instruction rule yet.

The prover's judgments, which the integrator takes as the design of M2's base
(`checkpoint-M2.md`): the ledger pays blocked retries from a witness of `hart i` that it
holds for each hart with a bill; `wpHartAt` carries a floor receipt for every grant of
`fresh` it has seen, so that uniform counts suffice for a wait; a cycle schema at a bill
names obligation witnesses at the boundary.

The line of stage M2 is the prover's branch; it reaches the lane's branch when
`retriesPaid` is gone.  Handed out, to the same prover: M2a
(`briefs/M2a-waits-at-a-bill.md`), the rules at one thread and the boundary with
obligation witnesses, which need no base change.  The two base changes start when P1a is
merged.

## 2026-12-02: merge of P1a, the era's group in the base; the forking device step

Merge `6de0f9893` of `agent/sub-agent-a5ca39fea58ad3176` (`71d094873`, `0d8cd2b8c`,
`6ab61df90`; by `lean-prover-3`, Opus 5.5).

- `toy/MachCSL/Resources.lean` (472 lines added, 89 removed): the era's names and the
  ambient class `MachGS` gain the names of the era's crash registry; the fixed record
  gains the camera of the members' records and the power mirror (`powerVar`); the state
  interpretation gains the conjunct `eraGroupInterp`; then `EraReadings`, the client's
  class `MachGroupGS`, `eraSpec`, `erasAlways`, and the certificate `genCertAt` with the
  registry (`genCertAt0` is the part that exists before it).  `MachGS` moves below the
  state interpretation and carries the group.  The option inherited on `MachGS.mem` moved
  with it; no other was added.
- `toy/MachCSL/WpDev.lean` (595 added, 108 removed): the fork is a base lemma of its own
  on the late lifting lemma, `wpDevAt_fork_gen`, with the leaf form `wpDevAt_fork` and the
  corollary at the empty bill.  The base adds the new thread to the era's group after the
  caller's update, at the full mask, so no rule opens the registry before a step.  The
  forking thread can make a promise under the new thread within the step.
  `wpDevAt_lift_gen` takes the premise that the program is not at a fork and hands back
  no node.  `wpDev_lift_obs_disk` keeps its statement and no longer drops nodes.
- `toy/MachCSL/Wp.lean` (7 added, 4 removed, all in `lwp_hart_step`) and `Bills.lean`
  (5 and 5): the new conjunct is framed.  `HartCustody.lean` and `WpDevDisk.lean` re-check
  unchanged.
- `toy/MachCSL/PowerSpec.lean` (133 added, 494 removed): the stand-ins are gone.  The four
  statements left are on the base's definitions; `adeqBirth'` is now `powerAdeqBirth`;
  `PowerAdequacy` quantifies the record and the group.  `DevForkRule` is replaced by the
  proved lemma.

The task's hypothesis held: no statement that a linked file or a toy proof uses changed,
and no seventh file was replaced.  The prover built all 286 linked modules below the power
thread's rule: 747 jobs, green, none changed.

One pitfall the prover reports, for later proofs: unfolding a definition whose body is a
structure update inside a proof-mode goal gives two forms of the same update that the
proof mode does not match; name the state and state the lemma at the name.

Gate on `6de0f9893`, by the integrator: `relink.sh` prints `289 linked, 6 replaced, 8
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger +MachCSL.WpDevDisk
+MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.PowerSpec` green, 598 jobs.  The one
`set_option` among the added lines is the inherited one.

Handed out next, to the same prover in its worktree: P1b
(`briefs/P1b-power-and-adequacy.md`), in two milestones: `Power.lean` replaced, with the
power-on, the cut and the power thread's rule proved and a corollary for a client with no
promise; then `Adequacy.lean` replaced, with the core and stage 2 proved.  The plan's P1b
and P1c are this one task.

## 2026-12-02: the usage limit again; three provers stopped and resumed

The session's usage limit stopped the three provers in the middle of P1b, M2a and D6.
Their work was on disk.  State when stopped:

| task | branch | tip | what was in hand |
|---|---|---|---|
| P1b | `agent/sub-agent-a5ca39fea58ad3176` | `cab03f57c`, no commit of the task yet | the first part of the new `Power.lean`: definitions, pure lemmas, the mirror's lemmas, the cut |
| M2a | `agent/sub-agent-a89c1be325c500e9b` | `15382d6e7`, the merge of the lane's branch | the boundary with obligation witnesses, the schema, the lap's lemma, in `WpAt.lean`; a file `WpAtThread.lean` |
| D6 | `agent/sub-agent-a92e400b91e76bea3` | `81c7de8de`, the first milestone | the serving task's derivation |

D6's first milestone (`toy/MachToy/DiskReq.lean`, 464 lines added): the disk's invariant
`diskReqInv` with a stage counter and a request counter; the six stores' accessors
`drvStore_au` in `devWriteAU` form at width 4; the poll's accessor `poll_au` in `readAUv`
form at width 2, with the result "read 0, or `sectorDone`"; the root's round over
`DevM.LeaseD`.  All proved.

After the owner reset the limit each prover was resumed from its transcript by a message
to its id, with its brief unchanged.  P1a's merge landed while M2a and D6 were running;
both finish on their bases and merge the lane's branch at their next task.  The machine is
shared with another project's builds; the provers are told to drop to 2 threads if a build
is killed.

Ready and not handed out, for the next free prover: R3
(`briefs/R3-word-store-and-halfword-load.md`), the two machine-mode rules the disk's
driver lacks, on the lane's branch.

## 2026-12-02: task D6 returned, the disk with one request, safe

On the line of stage M5, `agent/sub-agent-a92e400b91e76bea3` at `216df5607` (by
`lean-prover-2`, Opus 5.5).  Milestones `81c7de8de` (the invariant, the hart's accessors,
the root) and `216df5607` (the serving task, the disk's safety, the set-up).  Not merged
into the lane's branch, as the line's rule says.

- `toy/MachToy/DiskReq.lean` (996 lines) and `DiskServe.lean` (782 lines).
- The invariant `diskReqInv γ`: the request's read-only bytes; a stage counter `k` (how
  many of the driver's six stores have happened, which fixes the disk's configuration) and
  a request counter `n` (not popped, popped, fetched, latched, served, status written,
  pushed, complete), each in halves; the durable fact once the sector has left the cache;
  the serving task's cells until the pop; the used index's cells, which hold the boot
  image's zero until the request is complete.
- The hart's accessors, proved: `drvStore_au` (store `k` of the six, in `devWriteAU` form
  at width 4, moving the stage token) and `poll_au` (in `readAUv` form at width 2: the
  load reads 0, or the durable fact holds).
- `disk_req_safe : diskReqInv γ ∗ crashInv ∗ rootC γ ⊢ wpDev .virtio rootTask (DevM.pure
  ())`, given that the record's crash predicate is `writeCrash`; `diskReq_setup` from the
  disk's mirror half at reset and the era's memory cells of the request and of the zero
  RAM.
- The hypothesis held: every step of the two threads goes through an arm of `DevM.LeaseD`
  that exists, and the invariant states no fact about the hart's code beyond the stage
  token.  One helper was written for branches that a read of the state rules out
  (`leaseD_of_false`), from the existing arms.
- The rules it uses that fork: `wpDev_dmaD_root` and `wpDev_dmaD` of `WpDevDisk.lean`,
  through their fork arm.  They keep their statements on P1a's base; the next task checks
  it by merging.

The prover's gate, not re-run by the integrator (the line is another worktree): `cd toy &&
LEAN_NUM_THREADS=4 lake build +MachToy.DiskServe +MachToy.DiskReq +MachToy.Durable
+MachCSL.DiskImgRange +MachToy.Kernel +MachToy.RulesCheck +MachToy.Spec` green; the main
theorems rest on Lean's three axioms.  The integrator's scan of the four proof files finds
no forbidden construct.

Handed out next, to the same prover on the same line: H2 (`briefs/H2-driver.md`), in three
milestones: the line merged onto P1a's base; the two rules of brief R3; the primary's
driver code and `primary_safe` for the longer kernel.  R3 is therefore done on the line
and not on the lane's branch.

## 2026-12-02: task M2a returned, the wait on a promise works, the wait on a fairness witness does not yet

On the line of stage M2, `agent/sub-agent-a89c1be325c500e9b` at `6d871ff76` (by
`lean-prover-1`, Opus 5.5).  Not merged.  The report is copied to the lane's branch,
`briefs/M2a-report.md`.

- Built from `wpHartAt_lift_gen` as stated, with no change to the base
  (`toy/MachCSL/WpAt.lean`, 326 lines added): `wpLoopIn_restart_obl`, the cycle boundary
  that names obligation witnesses and hands their credits on; the schema around it
  (`wpLoopIn_m_base_obl`, the main tree's schema proved a third time) with its wrappers;
  `wpIn_m_branchz_obl`, the spin's branch; the fuel of a lap (`lapPackage`, `lap_refill`,
  `lapPackage_fill`): one credit pays `n` large units of each obligation of the bill.
- Built and not usable yet (`toy/MachCSL/WpAtThread.lean`, 293 lines): `swp` at one
  thread (`swpAt`) with its laws, the stage specifications at a thread, and the load at a
  thread that names a witness of `fresh i t a` (`swpAt_memRead_wit`).  A stage at a thread
  cannot be composed from the main tree's proofs, because their tactic (`swp_run`) works
  only on `swp` goals.  The `ld` instruction with a wait is stated (`LdWaitAt`), not
  proved.
- A correction to D2's note: a rule stated with `swp` holds at every thread, so it cannot
  take a witness that names one thread.  Floor receipts alone do not give the `ld` with a
  wait.
- The secondary's proof of item 4 in outline, with its fuel: seven large units and two
  packages of two large units per credit, at layer 1.

The prover's gate, not re-run by the integrator: `cd toy && LEAN_NUM_THREADS=4 lake build
MachToy +MachCSL.WpAt` green, 587 jobs.  Two raised heartbeat limits (`maxHeartbeats
4000000`) on the two copies of the cycle schema, as on the original; no other option.

Decision of the integrator, recorded in the addendum of `checkpoint-M2.md`: the thread
joins the ambient instance (`MachGS` carries the thread's id, and `swp` is at that
thread), so that the load with a wait is an ordinary rule and the tactic works as it is.
The prover recommended that the base keep the waiting witnesses; the integrator's
objection is that the loop's proof could not learn at its next boundary that a credit
arrived.  The prover is asked to confirm or refute the objection before it builds.

Handed out next, to the same prover on the same line: M2b
(`briefs/M2b-thread-and-retries.md`), in four milestones: the line merged onto P1a's base;
the thread in the ambient instance; the ledger pays blocked retries; the measure.

## 2026-12-02: merge of stage M5's line: the longer kernel, the durable fact, the disk with one request, the driver

Merge `be65231a5` of `agent/sub-agent-a92e400b91e76bea3` at `0c8f92e16` (tasks D5, K2, D6, H2; by
`lean-prover-2`, Opus 5.5).  The line is merged before the owner has read the kernel's
bytes and item 6's statement: once the driver's lemma existed, the line no longer broke
the primary's proof, and keeping it apart would only have let it drift from the base.

Task H2, the last on the line:

- The merge of P1a's base changed nothing in K2's and D6's proofs.
- `toy/MachCSL/WpMmodeDev4.lean`: `wp_m_sw_dev`, a word to a device register in machine
  mode, with its execute-stage fact `execSpec_sw_dev`.  `toy/MachCSL/WpMmodeShared2.lean`:
  `wp_m_lhu_auv`, a halfword plain load through `readAUv`, with `execSpec_lhu_auv`.  Each
  is its neighbour with the width changed, from stage lemmas and leaves that exist.
  Options, as on the neighbours: `maxHeartbeats 4000000` and `maxRecDepth 100000` on the
  four stage lemmas, and the tactic option `swp_run.memStop true` on the two physical
  stages.  None disables a check.
- `toy/MachToy/Driver.lean`: `driver_safe`, the primary from `pcDisk` to the halt, one
  rule per instruction; the poll's loop by Löb induction; the third byte's accessor is a
  premise (`thirdAU Ψ`: given `sectorDone`, the accessor of the byte `0x43` to the first
  UART).  Its conclusion is `wpLoop`, so a proof of the primary under a bill can end at
  `pcDisk` with it.
- `toy/MachToy/Harts.lean`: `primary_safe` for the longer kernel gains `diskReqInv γd`,
  `stageTok γd 0` and the cells of `x29`, `x30`, `x31`; it gives `driver_safe` today's
  trivial accessor of the first UART.  `secondary_safe` is unchanged.  `halt_safe` and
  `ctxTok_viewLb` moved to `HartBase.lean`.
- The task's three hypotheses held.

Question for the findings: the stage needed nothing new in the machine's model and no rule
of a new kind; two rules differed from existing ones in width only (340 lines).

Gate on the merge, by the integrator: `relink.sh` prints `289 linked, 6 replaced, 11
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger +MachCSL.WpDevDisk
+MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.PowerSpec +MachCSL.WpMmodeDev4
+MachCSL.WpMmodeShared2 +MachCSL.DiskImgRange` green, 608 jobs, on a build that re-checked
the framework against the longer kernel's image.  No `sorry`, `admit`, `axiom` or
`native_decide` among the added lines.

What is left of stage M5, after stage M3 and the power thread's rule: the third byte on a
UART with pinned bytes (U3), the trace predicate's clause and item 6's "always" formula
(O3), the boot's assembly with items 1 and 6 closed (B5).

Handed out next: S2 (`briefs/S2-readings-and-items-on-traces.md`), the toy's promises as
readings and items 2 to 6 on traces, to `lean-prover-2`.

## 2026-12-02: merge of P1b, the power thread's rule and adequacy; the base is whole on Lantana

Merge `d3823c975` of `agent/sub-agent-a5ca39fea58ad3176` at `b6f1d79a0` (milestones
`064ff7c23`, the rule, and `b6f1d79a0`, adequacy; by `lean-prover-3`, Opus 5.5).

- `toy/MachCSL/Power.lean` (1,644 lines; the main tree's is 825): `powerOn`, `powerCut`,
  `powerRule`; `wp_power_noPromise`, the corollary for a client that makes no promise,
  with the boot premise in the main tree's form; `eraThreads_powerOn` (with the power off,
  the threads a power-on forks are exactly the next ids); `MachGS.ofEra` with the
  registry's names and the group; the main tree's helpers with their names.
- `toy/MachCSL/Adequacy.lean` (1,079 lines; the main tree's is 816): `powerAdequacy`, the
  core, from Lantana's `lwp_adequacy_temporal_notStuck_si_late`; stage 2,
  `riscvPowerAdequacy`, with the main tree's parameters and hooks, the client's group, and
  a trace specification with a global formula in place of the final observation; its form
  for a client with no promise, `riscvPowerAdequacy_noPromise`, whose conclusion is "no
  thread is ever stuck"; the stage-3 helpers.
- `toy/MachCSL/PowerSpec.lean` is deleted, folded into the two.  None of its four
  statements changed.  `powerBootRes'` is `powerBootRes0`.
- The seven theorems rest on Lean's three axioms.  No option, no raised limit.
- Two things the prover flags: `ledger_init` sits in `Adequacy.lean` and unfolds the
  ledger, so the ledger's next change must update it; in stage 2's hooks the model's
  instance is a binder, and a client rewrites it to the record's, as `Safe.lean` did for
  the invariant world.

Question Q5 is answered: one registry per era works for MachCSL's eras, with twelve
members that a device's fork can extend.  The power-on needed one lemma on the pool that
the design had not foreseen.

Gate on `d3823c975`, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 10
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger +MachCSL.WpDevDisk
+MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.Power +MachCSL.Adequacy +MachCSL.WpMmodeDev4
+MachCSL.WpMmodeShared2 +MachCSL.DiskImgRange` green, 615 jobs.  One linter warning:
`toy/MachCSL/WpDev.lean:481`, `if_pos` is deprecated.

## 2026-12-02: merge of S2, the toy's promises as readings; who owns the UART's promise

Merge of `agent/sub-agent-af408310275e66f88` at `dae42a587` (by `lean-prover-2`, Opus
5.5): `toy/MachToy/Readings.lean`, `ItemsOnTraces.lean`, `briefs/S2-report.md`.

- Items 3 to 5 follow from `□ (erasReading toyReadings)`, and items 2 and 6 from the
  trace predicate's reading; `toyG_external_subset` is the premise of adequacy for items 2
  to 6; `toyTheorem_of_items` assembles the theorem from them and item 1.  Lean's three
  axioms.  The hypothesis held: no general lemma about traces was needed.  Two lemmas on
  MachCSL's eras were added (`always_erasReading_groups`, `eraForm_of_erasReading`); they
  belong beside `erasReading` and in `MachCSL/Liveness/`.
- A decision of the integrator, on the prover's finding.  The hand-off planned a standing
  promise of the first UART's root for item 5.  It does not work on this machine: a
  promise held in advance for a byte nobody may store starves its holder; ToyMach's escape
  "or the queue is empty" does not give item 5 here, because MachCSL's UART can lose
  queued bytes without a send, and only the program logic knows that the toy's code never
  does.  So the primary owns a promise `sends j` for each byte it stores (layer 1): the
  boot hook makes the first two, the primary makes the third before the third store, and
  it discharges each when it learns the byte has left, waiting in its poll and halt loops
  on a standing promise of the root, `pops b` (layer 0): "more than `b` bytes are sent, or
  the queue is empty".  Consequence: the primary's driver code runs under a bill, and the
  toy has a hart that waits for a device.
- The prover's note for the proofs of the threads (`briefs/S2-report.md`): the flag's
  record alone cannot guarantee the link's first clause, because a guarantee cannot open an
  invariant, so the flag's invariant must give up a persistent share of the store's entry;
  the link needs a share of the first UART's mirror; the first UART's invariant must forbid
  stores to the FIFO control register and loopback.

Gate on the merge, by the integrator: `cd toy && LEAN_NUM_THREADS=4 lake build MachToy
+MachCSL.Power +MachCSL.Adequacy` green, 613 jobs.

## 2026-12-02: task M2b returned, the thread in the ambient instance; the ledger's retries stopped at a gap

On the line of stage M2, `agent/sub-agent-a89c1be325c500e9b` at `9825ec704` (by
`lean-prover-1`, Opus 5.5).  Not merged yet: it has to take P1b's files first.  The
report is `briefs/M2b-report.md`.

- The prover confirms the integrator's objection to keeping the waiting witnesses in the
  base, and built the thread in the ambient instance: `MachGS` has a field `thread`;
  `wpHart`, `wpLoop` and `swp` are at it; `MachGS.atThread` rebuilds an instance at another
  thread, and the passage to `hartWPAt` is definitional.  Its measure, on an emptied build
  directory: 286 of 286 linked modules re-check with no change, 774 jobs.  The load at the
  event level with a witness, `swp_memRead_wit`, is now an ordinary rule.
- The ledger's payment of blocked retries stopped, by the brief's rule, at a gap between
  two definitions of MachCSL: the machine blocks a store whose footprint another hart's
  reservation overlaps, wherever the footprint lies (`blockedStep`), and the progress
  assumption is attempted only at a footprint in RAM (`Hart.pending`).  A blocked store
  that straddles RAM's boundary gets no credit.  `retriesPaid` stays for now.

The gap needs the owner: `decision-blocked-retries.md` gives the three ways and the
integrator's recommendation, the change of the assumption.

Handed out next, to the prover of the M2 line: `briefs/M2b2-merge-and-retries.md`, in two
milestones: the line on the whole base, ready to merge; then the ledger's payment, with
the assumption's change as one commit that the lane's branch does not take before the
owner decides.

## 2026-12-02: merge of stage M2's line up to its first milestone: `swp` at any bill, the thread in the ambient instance

Merge `5ebd8be86` of `agent/sub-agent-a89c1be325c500e9b` at `d4978f50a` (tasks D2, M2a and
M2b up to that commit; by `lean-prover-1`, Opus 5.5).  The line's later commits, with the
change of the progress assumption, are not merged.

- `MachGS` carries the thread's id; `wpHart`, `wpLoop` and `swp` are at it.  `swp` holds at
  every bill whose blocked retries are paid (`retriesPaid`).  No linked file was edited.
- The five statements `powerOn`, `powerCut`, `powerRule`, `powerAdequacy` and
  `riscvPowerAdequacy` are unchanged.  What changed, because a forked hart's weakest
  precondition must name the thread it runs at:
  - `hartWP gen j cpu m := forkWPAt j (Expr.hart gen cpu m)`, where it held at every id;
  - the boot premise of `wp_power_noPromise`, `bootHook_noPromise` and
    `riscvPowerAdequacy_noPromise` is told the pool's length `n` and gives
    `[∗list] k ↦ cpu ∈ cpus, hartWP gen (n + k) cpu (pure ())`; the devices' part is
    unchanged;
  - `MachGS.ofEra E gen cP cI j` takes the thread, and `wpLoop_ofEra` gives
    `hartWP gen j cpu (pure ())`.
- `toy/MachToy/HartsAtThread.lean`: `toyEraAt E gen j`, the toy's instance at a thread, and
  `primary_hartWP`: the primary's weakest precondition at any thread from `primary_safe`.
  The resources move between instances by `rfl`, since none mentions the thread.
- `toy/MachCSL/WpAt.lean`, `WpAtThread.lean`, `WpAtWait.lean`: the schemas at a bill, the
  boundary with obligation witnesses, the fuel of a lap, the load with a witness at the
  event level.  Two raised heartbeat limits (`maxHeartbeats 4000000`), on the two copies
  of the cycle schema.

Gate on `5ebd8be86`, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 13
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt +MachCSL.Ledger
+MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpMmodeDev4 +MachCSL.WpMmodeShared2 +MachCSL.DiskImgRange +MachCSL.HartCustody`
green, 622 jobs.

Questions Q3 and Q4, as they stand: a bill passes through the instruction rules with no
statement changed, at the cost of one large unit of each obligation per instruction, a
second proof of each cycle schema, and one condition that is still open (the blocked
retries); the counts stay uniform, and a rule that waits names a witness of the instance's
thread.

Running: the ledger's payment of blocked retries on the M2 line (with the assumption's
change, not to be merged before the owner decides); U3 (`briefs/U3-…`); T1e
(`briefs/T1e-…`), whose second milestone starts from this merge.

## 2026-12-02: merge of U3, the first UART with pinned bytes and the trace predicate

Merge `fea095678` of `agent/sub-agent-af408310275e66f88` at `868e0603c` (by
`lean-prover-2`, Opus 5.5).  One conflict, in the import list of `toy/MachToy.lean`, where
both sides added modules; all are kept.  The prover's report is recorded in
`briefs/U3-report.md`.

- `toy/MachToy/UartPinned.lean`: `uartPinInv`, the first UART's invariant with a counter of
  the bytes the primary has stored, loopback and the divisor latch off, the wire followed
  by the queue equal to the first bytes of `toyBytes`, and the durable fact once the third
  is among them; the three stores' accessors, the third giving `thirdAU`;
  `stepPermit_pinned`, `uart0_safe_pinned`; `devices_setup_pinned`.
- `toy/MachToy/TracePred.lean`: `toyObsPred`, its birth and hooks in stage 2's forms;
  `guar_toyObsPred : ⊢ toyObsPred ⊨ₜ traceReading`; `traceAlways` and `toyGlobal`, the
  global formula of items 2 to 6 in the form of stage 2's premise.
- `toy/MachToy/PrimaryPinned.lean`: `primary_safe_pinned`.
- One deviation, accepted: the trace predicate holds the bytes of each era only; that the
  events parse from the powered-off machine comes in the guarantee from the state
  interpretation's `obsWf`.  With the parse in the predicate, stage 2's hook for a user
  exit could not be proved, because it is not told that the power is on.
- The hypothesis held: no replaced or linked file changed.
- For stage M3, from the report: the root's arms go through `wpDev_localO`, which takes
  the invariant's half of the mirror before it runs the step permit, so a link that holds
  a share of the mirror needs a variant of that rule: a change to the base.

Gate on `fea095678`, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 13
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpAt` green, 620 jobs.

Items 2 and 6 now lack only the boot's assembly with the pinned UART and the toy's trace
predicate, and adequacy at `toyG`.

Handed out next, to the same prover: G2 (`briefs/G2-toy-group.md`), the toy's group: the
link from the base's resources of the era, its guarantee, and the lemmas by which each
thread keeps it.

## 2026-12-02: merge of T1e; item 1 is closed on Lantana; stage M1 is complete

Merge `79a1e9c7e` of `agent/sub-agent-a5ca39fea58ad3176` at `06c271aa0` (milestones
`5c4152283`, the
slots and the carving, and `06c271aa0`, the boot client and the theorem; by
`lean-prover-3`, Opus 5.5).

```lean
theorem toy_safe_closed (τ : Trace (EventCfg Expr GState Obs)) (hh : Fairness.Hyps τ) : noStuck τ
```

Item 1 of the toy's theorem, for the 30-instruction kernel, from
`riscvPowerAdequacy_noPromise` at a concrete functor list (`toyGF`, 42 slots: Lantana's 19,
MachCSL's 21, the group's 2 at the tag type `Empty`).  Stage 2's premise on the initial
state needs nothing beyond the bundle.

- `toy/MachToy/Boot.lean`: `toyBoot`, in the form of stage 2's boot premise: it reads the
  power-on's rows at the toy's instance, gives hart 0 through `primary_hartWP` and the
  others through `secondary_hartWP` at their threads, sets the disk up with
  `diskReq_setup` and runs it with `disk_req_safe`.  The carving gained `x29` to `x31`,
  the request's fields and the zero RAM the disk writes; that the 715 addresses are
  distinct is checked by a linear test that they ascend.
- `toy/MachToy/Slots.lean`: `noPromiseGroup`; the crash slots from `Durable.lean`; the
  trivial trace predicate's hooks, renamed `trivPowerHook`, `trivUserExit`,
  `trivUserEnter`, because task U3's file has the toy's.
- The hypothesis held: none of the twelve thread proofs changed, and no lemma of the base
  was missing.

Gate on the merge, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 13
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpAt` green, 623 jobs.  `#print axioms MachToy.toy_safe_closed`, run by the
integrator: `propext`, `Classical.choice`, `Quot.sound` and fifteen `bv_decide`
certificates of linked files of `MachCSL` (`add_lsb0`, `from_bytes_le_vecbytes_2`, `_4`,
`_8`, `nthByte_hi0`, `_hi1`, `_lo0`, `_lo1`, `page_mask_same2`, `_4`, `_8`,
`sext_lsb0_13`, `_21`, `vecbytes_to_bitvec_to_bytes_le_4`, `_8`), which the main tree
allows.  `git diff lean-lantana --stat` outside `toy/` and the notes shows only
`MachCSL/Liveness/`, `MachCSL.lean`, the lakefile, the manifest and the audit's list.

Stage M1 is complete: the base of MachCSL is on Lantana, with 287 files linked and 8
replaced, and the toy has no stuck thread on every run of the bundle.

Handed out next: M2c (`briefs/M2c-ld-with-a-wait.md`), the `ld` instruction with a wait,
to a fresh `lean-prover-3`.

## 2026-12-02: merge of G2, the toy's group: the link, its guarantee, how each thread keeps it

Merge `675c76776` of `agent/sub-agent-af408310275e66f88` at `e142d55ff` (by
`lean-prover-2`, Opus 5.5): `toy/MachToy/Group.lean` (745 lines), `briefs/G2-report.md`.
One conflict, in the import list of `toy/MachToy.lean`; all imports kept.

- The link of era `g` holds the persistent record `eraRegistered g E` and three parts at
  `E`: the flag's store (a promise `stores` is registered, or `storeKnown E t`, a discarded
  share of the heap cell of the flag's first byte whose history holds hart 0's entry at
  `t`); each secondary (a promise `leaves x` is registered, or `seenKnown E x`, the same
  knowledge with a receipt of `x`'s floor at or past `t`); the first UART (a quarter of
  its mirror at a state `u` with `Covered tags u`: every byte stored and not yet sent has
  its `sends j` registered).  No part looks at `pops`.
- `guar_toyLink : ⊢ toyLink g tags ⊨ₜ toyReadings.linkSpec g tags`;
  `guar_genDead_toyGoal`; `toyGroup`, the instance of `MachGroupGS`.  Lean's three axioms.
- How a thread keeps the link: `toyLink_open`, `toyLink_close`; `toyLink_insert_pops`,
  `toyLink_delete_pops`; `toyLink_delete_stores`; `toyLink_delete_leaves`;
  `toyLink_insert_sends`, `toyLink_delete_sends`; `toyLink_store` (the primary's store of
  the next byte) and `toyLink_move` (the root's arms), which join the link's quarter of
  the mirror with the invariant's for the step.
- The hypothesis held for the link and its guarantee: no ghost name of the client's, and
  the state interpretation as it is.  The gap, as task U3 foresaw: `wpDev_localO` takes
  the invariant's whole share of the mirror before the client's step permit runs, so the
  root's arms cannot keep the UART's part yet.
- For later tasks, from the report: the flag's invariant must keep half of the first
  byte's cell and discard the other half after the store, and its read accessor must hand
  the discarded share out; the pinned UART's invariant must hold a quarter of the mirror
  and record the root's current `pops`; the boot hook makes `stores`, `sends 0`, `sends
  1`, `leaves x` for the seven secondaries and `pops 0`, and splits the UART's mirror.

Gate on `675c76776`, by the integrator: `cd toy && LEAN_NUM_THREADS=4 lake build MachToy
+MachCSL.Power +MachCSL.Adequacy +MachCSL.WpAt` green, 624 jobs.

Handed out next, to the same prover: M3a (`briefs/M3a-uart-root-under-its-promise.md`),
the first UART's root under its standing promise: a rule for a local device's root at a
bill, the pinned invariant for the link, the root's proof, what the waiting primary gets,
the boot's part.

## 2026-12-02: merge of M2c, the `ld` instruction with a wait

Merge of `agent/sub-agent-a50da15c334c43975` at `7b1ec80f9` (by `lean-prover-3`, Opus
5.5), then a commit by the integrator: the root imports `MachToy.FlagWait`, and
`execSpecPP.frame` of `toy/MachCSL/WpAt.lean` is renamed `execSpecPP.frameRes`.  The linked
`MachCSL/WpSmodeRules.lean` declares the same lemma under that name, and the two met once
one module imported both.

- `toy/MachCSL/WpMmodeWait.lean`: `swp_sail_mem_read_plain_auv_wit`, the plain read at
  the Sail primitive with a witness of `fresh threadId t aw`; the 8-byte stage;
  `execSpec_ld_auv_wit`; the outcome `waitOut kw t aw e tv`: the load read at or past
  `t`, or it read before `t` and the witness has a credit or was granted before.
  `toy/MachCSL/WpAt.lean`: `wpIn_m_ld_wait`, the theorem in place of the statement
  `LdWaitAt` (which lacked side conditions).  `WpMmodeWait2.lean`: the same for `lhu`.
- `toy/MachToy/FlagWait.lean`: `flag_spin_wait`, `flag_lap_wait`, `flag_wait_phase2` (the
  second phase by induction on the witness's budget), `wpLoopB_fresh_wit`.
- The hypothesis held: the main tree's two load scripts run again with the new leaf, and
  the only edits pass the new resources.  Options, as on the neighbours:
  `maxHeartbeats 4000000` on four stage lemmas, `maxRecDepth 100000` on two,
  `swp_run.memStop true` on the two physical stages.
- What removes the case of a grant before the load: the base keeps, beside the counts, a
  receipt of the hart's floor for every `fresh` it has granted, and hands it to the
  callback; `waitOut_rcpt` then refutes the case.

Gate, by the integrator: `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power
+MachCSL.Adequacy +MachCSL.WpAt +MachCSL.WpMmodeWait +MachCSL.WpMmodeWait2` green, 627
jobs; `relink.sh` prints `287 linked, 8 replaced, 15 new`.

## 2026-12-02: task M3a stopped: a registry opened in a step may answer that the era is over

Branch `agent/sub-agent-af408310275e66f88` at `5c239fafe`, the report only
(`briefs/M3a-report.md`, copied to the lane's branch).  No code.

The link holds a quarter of the first UART's mirror, so a step that moves the UART's
state must take the quarter out of the era's registry while the step is open.  Opened
there, the registry may answer `genDead g`, and nothing the base lends the step's callback
refutes it: the generation's authority stays in the state interpretation.  The primary's
stores to the UART meet the same case, through `devWriteAU`.  So task G2's `toyLink_store`
and `toyLink_move` cannot be used yet.  ToyMach's rules take the dead case from the
caller and refute it themselves.

Decision of the integrator: the step accessors take the dead case, the report's first
way.  The second way, the cut handing the dead group's link to a client hook, changes the
cut's statement and every client's hooks.  It is built as variants in new files for now,
from `lwp_hart_step` and `lwp_dev_step`, because the base lemmas are being changed on the
line of stage M2 and `devWriteAU` is a linked file's; it is folded into the base lemmas
when that line lands.  For the switch: `devWriteAU` and `devReadAU` gain the alternative,
and the leaves that run them refute it.

Also from the report, for the root's proof: the registry's operations are model updates,
so the root renews its promise in front of a step, not in a step's tail; one lent
resource (the invariant's quarter at the current state, with the era's certificate)
discharges `pops b` in both cases; a `pops` promise is made with `ℵ + ℵ · ▽`; no step of
a UART's root is a blocked retry, but the disk's DMA write can be.

Handed out next:
- to the prover of M3a: `briefs/M3a2-dead-case-and-root.md`: the dead case in the step
  accessors, as variants; then the rest of M3a;
- to the prover of M2c: `briefs/M2d-secondary-under-its-promise.md`: the flag's invariant
  with its promise, and a secondary hart under its promise `leaves x`, with the two open
  conditions (`retriesPaid`, the grant before the load) as explicit premises.

## 2026-12-02: the usage limit a third time; three provers stopped and resumed

The session's usage limit stopped the provers of M2b's second part, M3a and M2d.  State
when stopped:

| task | branch | tip | what was in hand |
|---|---|---|---|
| M2b, second part | `agent/sub-agent-a89c1be325c500e9b` | `6ed6245c7` | both commits exist: `da3dd7b05`, the progress assumption covers every pending access, and `6ed6245c7`, the ledger pays blocked retries; the measuring build was running |
| M3a, continued | `agent/sub-agent-af408310275e66f88` | `c774813be` | committed: the device-side rule with the dead case (`wpDevAt_localD`, on `lwp_dev_step`), the root's discharging resource and its promise in the registry, the first UART's invariant for the link; starting the invariant's front lemma |
| M2d | `agent/sub-agent-a50da15c334c43975` | the lane's `a1c8fb71c` | no commit of the task yet |

Twelve Lean workers of the stopped sessions held about 25 GB; the integrator ended them
before resuming.  After the owner reset the limit each prover was resumed from its
transcript by a message to its id, with its brief unchanged.  The prover of M2b is told
what landed on the lane's branch since its first milestone (T1e, U3, G2, M2c) and to
remove `retriesPaid` from the rules those tasks added.

## 2026-12-02: the ledger pays blocked retries; the provisional branch `agent/mach-toy-next`

Task M2b's second part returned (`agent/sub-agent-a89c1be325c500e9b` at `e7ac0f247`; by
`lean-prover-1`, Opus 5.5; report `briefs/M2b2-report.md`).  It contains `da3dd7b05`, the
change of the progress assumption, which waits for the owner
(`decision-blocked-retries.md`).  So it is merged into a new branch,
`agent/mach-toy-next`, made from the lane's tip `eb000e7f0`; the lane's branch
`agent/mach-toy` does not move until the owner decides.  The integrator's worktree is on
`agent/mach-toy-next` from here on, and the provers' tasks start from it.

- `da3dd7b05`, in `MachCSL/Liveness/`: `Hart.pending` without `ramBytes`.  The lemmas that
  used the footprint in RAM take it as a hypothesis (`served_of_unblocked`,
  `exists_served`); `pending_of_blocked` and `enabled_of_blocked_step` take that the
  footprint is not on devices; five lemmas on strong fairness take a new invariant at the
  behaviour's start, `resvRam` (every reservation lies in RAM), which is proved of a
  booted state and kept by every step.  Six theorems of the audit's list change statement;
  no name changes.
- `6ed6245c7`, in the overlay: a hart's entry in the ledger holds the count of `hart j`, a
  reserve of one unit of each obligation, and a witness of `hart j` with a package for
  the bill or the fuel of the next package; the rank's fuel is scaled by
  `hartUnit = 1 + 1 · ▽`, so that each step below frees a unit and a package's entry.  A
  blocked retry is a refused attempt of `hart i` (`blockedStep_drop`, the one lemma that
  the choice among the three ways changes); the reserve pays it and the witness's credit
  refills it.  `retriesPaid` and `noBlocked` are gone.  The boundary of an instruction
  costs `hartLarge = hartUnit · ℵ + hartUnit` of each obligation.  A thread holds the
  counts of `thOwns i`, what it owns but `hart i`.
- `toy/MachCSL/LiftMupd.lean`: Lantana's lifting chain drops the model update between the
  opening of the state interpretation and the step, so a witness allocated there could
  not reach the step; four lemmas of the chain are copied with that update kept.  They
  belong in Lantana.
- The prover's measure on an emptied build directory: 790 jobs, green; 286 of 286 linked
  modules re-check with no change.

Gate on the merge into `agent/mach-toy-next`, by the integrator: `relink.sh` prints `287
linked, 8 replaced, 16 new`; the overlay's gate (`MachToy` and the fourteen measured
modules) green, 633 jobs; `lake build MachCSL` in the root green, 737 jobs.  Two raised
heartbeat limits, as before; no other option.

Questions Q3 and Q4 are answered with it: a bill passes through the instruction rules
with no statement of a linked file changed and no condition on the bill; an instruction
costs `hartLarge` of each obligation, at its boundary; the counts stay uniform, with the
count of `hart i` in the ledger.

Handed out next, to the same prover: M2f (`briefs/M2f-floor-receipts.md`), the receipts
of the floor in the hart's weakest precondition.  The provers of M3a and M2d are told to
merge `agent/mach-toy-next` and adapt.

## 2026-12-02: merge of M2d, a secondary hart under its promise

Merge into `agent/mach-toy-next` of `agent/sub-agent-a50da15c334c43975` at `8a13d8071` (by
`lean-prover-3`, Opus 5.5).  Report: `briefs/M2d-report.md`.

```lean
theorem secondary_promise [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (k₂ : OblId) (x : CPU)
    (hx : x ≠ flagPrimary) (dq : DFrac) (v5 v6 v7 : BitVec 64) :
    noStaleWait (GF := GF) ∗
      toyText ∗ flagPInv γ k₁ p₁ ∗ secPromise k₂ x secReserve ∗
      mBoot x dq ∗ clockCells x ∗ ctxTok x curCtx ∗ pcIs x pcEntry ∗
      Register.x5 ↦ᵣ[x] v5 ∗ Register.x6 ↦ᵣ[x] v6 ∗ Register.x7 ↦ᵣ[x] v7 ⊢
      wpLoopB {k₂} x
```

The first thread under a promise on MachCSL's rules: at its thread's instance with the
toy's group, a secondary that owes `leaves x` (`k₂`, layer 1) runs the prelude, waits lap
after lap on the primary's promise `stores` (`k₁`, layer 0) through the cycle boundary
that names obligation witnesses, passes to the wait on the store's visibility when
`stores` is found discharged, and discharges `k₂` at `0x80000014` with the program
counter's cell as the discharging resource.

- `toy/MachCSL/WpAtPromise.lean`: a hart's operations on its era's group as model updates
  in front of a step: open the registry (a dead answer ends the proof by the rule for a
  dead hart), discharge a promise, read a fact of the era's state; `promise_new_under`
  for the boot hook.
- `toy/MachToy/FlagPromise.lean`: `flagPInv`, the flag's invariant with the primary's
  promise: before the store, the record of `stores` and its layer; after it, half of each
  byte's cell, a discarded share of the first byte, hart 0's authorship of the store's
  position.  `stores_discharge`, for the primary.
- `toy/MachToy/ToyHart.lean`, `BootPromise.lean`: the hart's instance with the toy's
  group; `leaves_new`, `secondary_hartWPAt`.
- The fuel of `leaves x`, `secReserve`: seven units `hartLarge` and two packages of two
  units per credit.
- One premise is left, `noStaleWait`: the case of a grant before the load.  Task M2f
  removes it.
- The hypothesis held but for one step of a kind it had not listed: the link's knowledge
  of the store needs the store's position to be positive, which the store's accessor
  `writeAU` (`MachCSL/WpAtomic.lean`) does not say; the proof reads it off the era's
  memory model in a model update.  For the switch: `writeAU`'s continuation could hand
  over `0 < t`.
- The lemmas of the second phase of task M2c are stated over the invariant without a
  promise, so they are copied over `flagPInv`.

Gate on the merge, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 17
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpAt +MachCSL.WpAtPromise` green, 637 jobs.  The prover's `#print axioms
secondary_promise`: Lean's three and the `bv_decide` certificates of the instruction
rules.

Handed out next: the hart side of the dead case is cut out of task M3a as task M3h
(`briefs/M3h-hart-store-with-dead-case.md`), to the prover of M2d; the prover of M3a
keeps the device side, the first UART's invariant and the root.

## 2026-12-02: merge of M3h, a hart's store to a device register with the dead case

Merge into `agent/mach-toy-next` of `agent/sub-agent-a50da15c334c43975` at `fb5dc083e` (by
`lean-prover-3`, Opus 5.5).  Report: `briefs/M3h-report.md`.

- `toy/MachCSL/WpMmodeDevDead.lean` (676 lines): `devWriteAUd`, the accessor that may
  answer `genDead genId`, with `devWriteAU_dead` from the old form; the path with the case
  passed down: `wpHartAt_lift_gen_dead` (the one lemma on `lwp_hart_step`; it refutes the
  answer with `genAuth_dead` where it has found the state at the hart's generation),
  `wpHartIn_lift_paid_dead`, `swp_event_step_dead`, the device leaf, the machine-mode
  stage, `execSpec_sb_dev_dead`, `wpIn_m_sb_dev_dead` at a bill and `wp_m_sb_dev_dead` at
  the empty bill.
- `toy/MachToy/UartStoreDead.lean`: `uart0_writeAUd`, the accessor of the primary's store
  of a byte to the first UART that opens the invariant and the registry and keeps the link
  with `toyLink_store`, the invariant's side being a premise; `primary_sbA_dead`.
- The hypothesis held: no existing statement changed, and each lemma is its neighbour
  with one case added.  About 560 of the 676 lines are copies; `wpHartAt_lift_gen_dead`
  is 266 lines, 262 of them the base lemma's.
- The fold, for the hand-back: the base lemma gains the alternative at a cost of 3 proof
  lines, and its 5 callers answer the other case or keep a wrapper; `devWriteAU` and
  `devReadAU` of the main tree gain the alternative, their two leaves the dead case, and
  every client that builds one answers the other case.  Then only the byte store at a
  bill is left of the file.

Gate on the merge, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 18
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpAt +MachCSL.WpAtPromise +MachCSL.WpMmodeDevDead` green, 639 jobs.

Handed out next: W1 (`briefs/W1-overlay-document.md`), the document of the overlay, to a
fresh `lean-prover-3`.  The primary under its promises waits for task M3a.

## 2026-12-02: merge of M3a, the first UART's root keeps its standing promise

Merge `319b2cf28` into `agent/mach-toy-next` of `agent/sub-agent-af408310275e66f88` at
`6f8cfddf8` (by `lean-prover-2`, Opus 5.5).  One conflict, in the import list of
`toy/MachToy.lean`; both imports kept.  Report: `briefs/M3a-report.md`, extended.

- `toy/MachCSL/WpDevDead.lean` (317 lines): `wpDevAt_localD`, one step of a local
  device's thread at a thread, exact counts and a bill, on `lwp_dev_step`, with an
  accessor that may answer `genDead genId`; `wpDevAt_mupdD`, `wpDevAt_wit_allocD`.  About
  120 of its 163 proof lines are the base lemma's.
- `toy/MachToy/UartRoot.lean` (1,754 lines): `uartLinkInv`, the first UART's invariant for
  the link: a quarter of the mirror with the pinned facts, the root's current promise
  with its registry record, a counter at that promise's bound, and the promises a waiter
  has seen.  `root_front` (the root renews or keeps its promise in a model update),
  `root_step` (the one use of `wpDevAt_localD`), `root_loop` (by Löb induction at the
  restart), `root_start`.  The root keeps `pops b` for ever: it discharges at a send or at
  an empty queue, makes the promise anew with `ℵ + ℵ · ▽`, and at another arm with a byte
  queued it is paid by the credit of the transmit arm's fairness witness.
- For the primary: `uart_peek`, `uart_seen_discharged`, `uart_share_acc`, `guar_sendsR`;
  each discharge a waiter sees raises the current promise's bound, so a wait for byte
  `jb` needs at most `jb + 1` more laps than its credits pay.  `uart_store_au`, the
  invariant's side of a byte store, in the accessor form with the dead case.  For the
  boot: `uart_boot`.
- Two changes against the prover's first design: the invariant, not the root, holds the
  current promise's registry record, so that a waiter can tell that it is not discharged;
  a list of seen promises with the bound's counter replaces the waiter's stamp.
- The hypothesis held: no statement of an existing file changed.  The root's theorem
  closed at the first attempt.  The theorems rest on Lean's three axioms.

Gate on the merge, by the integrator: `relink.sh` prints `287 linked, 8 replaced, 19
new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpAt +MachCSL.WpAtPromise +MachCSL.WpMmodeDevDead +MachCSL.WpDevDead` green, 641
jobs.

With it the device side of item 5 is proved, and stage M3's question has its answer: a
device's root keeps a standing promise with one rule for a step of a local device at a
bill, built on the lower step lemma, and the dead case in the step's accessor.

Handed out next, to the same prover: M2e (`briefs/M2e-primary-under-its-promises.md`), the
primary under `stores` and `sends j`, with its waits on the root's promise.

## 2026-12-02: M2f returned; merge of W1, the overlay's document; what the document's prover found

**M2f**, the receipts of the floor (`agent/sub-agent-a89c1be325c500e9b` at `3165432a3`; by
`lean-prover-1`, Opus 5.5; report `briefs/M2f-report.md` on its branch).  Not merged yet:
it was built on `agent/mach-toy-next` before tasks M2d, M3h and M3a landed, and their
files unfold `wpHartAt` or carry the stale case.

- `freshRcptsAt E i c cpu := □ ∀ t a, ⌜1 ≤ c (.fresh i t a)⌝ → floorLbAt E cpu a t`, beside
  the thread's counts in `wpHartAt` and `hartWPAt`.  The base lemma hands the callback the
  receipts at the counts before the step and keeps one for each new grant, read off the
  memory model after the step.  The ledger's entry is unchanged.
- The wait's rules lose the stale case: a refused load gives the credit alone
  (`swp_memRead_wit`, `waitOut`, `flagWaitOut`, `flag_wait_phase2`).  `forkWPAt` is at zero
  counts, where the receipts are free.
- No statement of a linked file changed.  The prover's measure on an emptied build
  directory: 790 jobs, green; 286 of 286 linked modules unchanged; `lake build MachCSL`
  in the root, 737 jobs, green.

Handed to the same prover: M2g (`briefs/M2g-join-and-fold.md`): merge
`agent/mach-toy-next` into its line, adapt the secondary's proof (the premise
`noStaleWait` goes) and the dead-case variants, and fold the dead case into the two base
lemmas.

**W1**, merged into `agent/mach-toy-next` from `agent/sub-agent-a1bf65b35b360f474` at
`6202c8798` (by `lean-prover-3`, Opus 5.5): `toy/README.md`, 367 lines.  Every number in
it is the output of a command the prover names; the times are the log's.

What its prover found in the tree, to act on:

- The gate named in the last entries does not build `MachCSL.HartCustody`,
  `MachCSL.WpMmodeWait2` and `MachCSL.UMemMisPlan`, which the toy library does not import;
  the other modules those gates name are in the toy library's cone already.  The gate from
  here on: `cd toy && lake build MachToy +MachCSL.HartCustody +MachCSL.WpMmodeWait2
  +MachCSL.UMemMisPlan`.
- No measure has built the overlay's root module `MachCSL.lean`; "286 of 286" is the 285
  linked files under `toy/MachCSL/` and `Xv6.UmodeArith`.
- Stale headers, to correct after task M2g's merge: `toy/MachCSL/Power.lean` (it says
  `MachGS.ofEra` and `wpLoop_ofEra` keep their statements; both take the thread),
  `toy/MachToy/Addrs.lean` (it says no module can import both `Kernel` and `Spec`),
  `toy/MachToy/Durable.lean` (it says `MachCSL.Adequacy` does not build on the overlay's
  base), `toy/MachToy.lean` (no line on `FlagWait`).  `toy/tools/relink.sh`'s comment says
  it removes a link whose file is listed in `REPLACED`; the code fails on it instead.
- `wpHartAt_load_wit` (`toy/MachCSL/WpAtWait.lean`) has no user.
- Corrections to this log: `MachCSL/Liveness/ForLantana.lean` holds one definition and
  three lemmas, not four lemmas; the commit `da3dd7b05` also changes `Cycle.lean`,
  `Idx.lean` and `Owned.lean` of `MachCSL/Liveness/` and one line of
  `toy/MachCSL/WpAtWait.lean`; the deprecation warning has moved with the file
  (`toy/MachCSL/WpDev.lean`, `if_pos`).

## 2026-12-02: merge of M2f and M2g: the receipts in the base, the dead case folded in; the secondary's theorem has no open premise

Merge into `agent/mach-toy-next` of `agent/sub-agent-a89c1be325c500e9b` at `108582faa`
(by `lean-prover-1`, Opus 5.5).  Reports: `briefs/M2f-report.md`, `briefs/M2g-report.md`.
Then a commit by the integrator that corrects four stale headers
(`toy/MachCSL/Power.lean`, `toy/MachToy/Addrs.lean`, `Durable.lean`, `MachToy.lean`).

- The join.  `secondary_promise`, `secondary_hartWPAt` and `flagP_wait_phase2` lose the
  premise `noStaleWait`; `flagP_lap_wait` takes the credit alone when the load reads 0.
  In `WpAtPromise.lean` one proof passes the receipts on; no statement changed.
- The fold.  The callbacks of `wpHartAt_lift_gen`, `wpHartIn_lift_paid` and
  `wpDevAt_lift_gen` may answer `genDead genId` in their first update, and the lemmas
  refute it with the generation's authority, in three proof lines for the hart's.  Their
  callers answer the other case and keep their statements.  `wpHartAt_lift_gen_dead` is
  gone; `wpDevAt_localD` stands on the base lemma with its statement unchanged.
  `swp_event_step_dead` stays a variant, because `swp_event_step_dep` is the main tree's
  statement and linked files use it.
- Sizes: `toy/MachCSL/WpMmodeDevDead.lean`, 676 lines before and 368 after;
  `WpDevDead.lean`, 317 and 211.
- The hypothesis held: no statement that a linked file or a thread's proof uses changed.
- The prover's measure on an emptied build directory: 799 jobs, green; 286 of 286 linked
  modules unchanged; `lake build MachCSL` in the root, 737 jobs, green.

Gate, by the integrator, after the headers' commit: `relink.sh` prints `287 linked, 8
replaced, 19 new`; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.HartCustody
+MachCSL.WpMmodeWait2 +MachCSL.UMemMisPlan` green, 647 jobs.

`#print axioms`, run by the integrator on the merged branch:
- `MachToy.secondary_promise`: `propext`, `Classical.choice`, `Quot.sound` and eleven
  `bv_decide` certificates of linked files (`add_lsb0`, `from_bytes_le_vecbytes_2`, `_4`,
  `_8`, `nthByte_hi0`, `_hi1`, `_lo0`, `_lo1`, `page_mask_same8`, `sext_lsb0_13`, `_21`).
  Its statement has the hart's resources, the flag's invariant with the primary's promise
  and the secondary's promise with its reserve, and nothing else.
- `MachToy.toy_safe_closed`: unchanged, the three and fifteen certificates.
- `MachToy.guar_toyLink`, `MachToy.guar_toyObsPred`, `MachToy.toyG_external_subset`: the
  three alone.

Item 4's thread side is proved with it.  What is left of the hart's base, for the switch
and not for the toy: the compressed-instruction schema at a bill, and the device side of
the blocked retries.

## 2026-12-02: merges of M2e, the primary under its promises, and of A4, the theorem from the boot hook

Both into `agent/mach-toy-next`.

**M2e**, from `agent/sub-agent-af408310275e66f88` at `9ffcd17bd` (by `lean-prover-2`, Opus
5.5; report `briefs/M2e-report.md`).  `primary_promise` (`toy/MachToy/PrimaryPromise.lean`):
at its thread's instance with the toy's group, hart 0 is safe from the kernel's entry at
the bill of `stores`, `sends 0` and `sends 1`, with no premise that cannot be discharged.

- It discharges `stores` at the flag's store, keeps the link at each byte store through
  the store rule with the dead case (`wpIn_m_sb_dev_dead`, `uart_store_au`), makes
  `sends 2` in a model update in front of the third store, and in the poll's and the
  halt's loops waits on the root's standing promise until its bytes are known sent.
- Seven files, 1,501 lines: `PrimaryFront`, `PrimaryWait`, `PrimaryLoops`, `PrimaryThird`,
  `PrimaryDriver`, `PrimaryPromise`, `PrimaryBoot` (`primary_promises_new`,
  `primary_hartWPAt`).
- The reserves, in units `hartLarge`: 10 for `stores`; for `sends 0` and `sends 1` each,
  the 23 instructions, two rounds of the poll's wait and three of the halt's (a round is
  its first lap and a package of one lap per credit); for `sends 2`, one unit and three
  rounds of the halt's wait.
- The hypothesis held: one schema per instruction, every promise operation a model update
  in front of a step, both waits at a branch's or a jump's boundary; no existing statement
  changed and no step unfolds `wpHartAt`.  Each part closed at its first attempt.

**A4**, from `agent/sub-agent-a5a3d4d235c467f77` at `8c632f65d` (by `lean-prover-3`, Opus
5.5; report `briefs/A4-report.md`).  `toyTheorem_of_bootHook (Hboot : ToyBootHook toyPGF) :
ToyTheorem` (`toy/MachToy/Theorem.lean`): all six items from the boot hook of the client
with promises, and nothing else.

- `toy/MachToy/SlotsPromise.lean`: `toyRecord`, stage 2's record with the toy's slots;
  `toyGrp`; `toyHG`, stage 2's premise at `toyG`, from `toyGlobal`; `ToyBootHook`, stage
  2's `Hboot` at the toy's slots.  The birth's value is the disk's ghost name, because
  stage 2 hands the trace slot only the history's name and the toy's trace predicate needs
  the disk's.
- The functor list `toyPGF`: `toyGF` with the group's two cameras at the toy's tags, and
  two more for the first UART's invariant (a ghost variable over `OblId × Nat × Bool` and
  a monotone list over `OblId × Nat`).
- `#print axioms toyTheorem_of_bootHook`, by the prover: Lean's three.

Gate after both merges, by the integrator (two conflicts in `toy/MachToy.lean`, header
and import list, both sides kept): `relink.sh` prints `287 linked, 8 replaced, 19 new`;
`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.HartCustody
+MachCSL.WpMmodeWait2 +MachCSL.UMemMisPlan` green, 656 jobs.  `#print axioms
MachToy.primary_promise`, by the integrator: Lean's three and fourteen `bv_decide`
certificates of linked files.

All twelve threads are proved under their promises, and the theorem is reduced to the
boot hook.  Gaps the A4 prover names for it: a form of `promise_new_under` that makes
several promises under one thread (the primary's part has `primary_promises_new`); the
flag's cells from the carving in the form `flagP_alloc` takes; a set-up of the devices
with `uart_boot` and `uart1_safe_toy`.

Handed out next, to the prover of M2e: B6 (`briefs/B6-boot-hook-with-promises.md`), the
boot hook with promises and the theorem closed.

## 2026-12-02: merge of B6; the toy's theorem is closed; the final measure

Merge `8931e59ed` into `agent/mach-toy-next` of `agent/sub-agent-af408310275e66f88` at
`19876920a` (by `lean-prover-2`, Opus 5.5; report `briefs/B6-report.md`).

```lean
theorem toy_theorem_closed : ToyTheorem :=
  toyTheorem_of_bootHook (toyBootHook_holds toyPGF)
```

On every run that satisfies `Fairness.Hyps`, the six items of `ToySpec` hold
(`toy/MachToy/TheoremClosed.lean`).

- `toy/MachToy/BootHookPromise.lean` (387 lines): `toyBootHookP`, the boot hook of the
  client with promises, from the record's two equations: at each power-on it makes
  `stores`, `sends 0` and `sends 1` under the primary, `leaves x` under each of the seven
  secondaries and `pops 0` under the first UART's root, with the reserves their proofs
  need; gives back the registry at their tags with the link (`link_boot`); and owes the
  twelve threads' weakest preconditions at their bills.  `sends 2` is the primary's own.
- The hypothesis held: the hook is an assembly of lemmas that exist; no thread's proof,
  no statement of the base and no statement of `Spec.lean` changed.  Its own helpers:
  `leaves_list`, `link_boot`, `flagCells_of_bytes`, and the two hart theorems restated at
  the boot's era, generation and thread (`secondary_at`, `primary_boot`).

The final measure, by the integrator, on the merge:

| check | result |
|---|---|
| `toy/tools/relink.sh` | `287 linked, 8 replaced, 19 new` |
| the overlay from an emptied build directory: `lake build MachToy` with every module under `MachCSL/` and `Xv6/` as a target (313 module targets), `LEAN_NUM_THREADS=8` | 810 jobs, green, 494 s of wall time |
| `lake build MachCSL` in the root | 737 jobs, green |
| the theorem against the six items written out (`(toy_theorem_closed : ∀ τ : Run, Fairness.Hyps τ → noStuck τ ∧ eventsWellFormed τ ∧ primaryStores τ ∧ leavesSpin τ ∧ bytesLive τ ∧ writeDurable τ)`) | elaborates |
| `#print axioms MachToy.toy_theorem_closed` | `propext`, `Classical.choice`, `Quot.sound` and fifteen `bv_decide` certificates of linked files (`add_lsb0`, `from_bytes_le_vecbytes_2`, `_4`, `_8`, `nthByte_hi0`, `_hi1`, `_lo0`, `_lo1`, `page_mask_same2`, `_4`, `_8`, `sext_lsb0_13`, `_21`, `vecbytes_to_bitvec_to_bytes_le_4`, `_8`) |
| `#print axioms MachToy.toyTheorem_of_bootHook` | Lean's three |
| a scan of the 80 regular Lean files of `toy/MachCSL/`, `toy/MachToy/` and `MachCSL/Liveness/` for `sorry`, `admit`, `axiom`, `native_decide` in code | none |
| the options set in those files | `maxHeartbeats 4000000` in 15 places, `maxRecDepth 100000` in 8, `swp_run.memStop true` in 8; inherited from the main tree's files: `hygiene false` twice in `WpDevDisk.lean`, `synthInstance.checkSynthOrder false` once in `Resources.lean` |
| `git diff lean-lantana --stat` outside `toy/` and the notes | `MachCSL.lean`, 12 files of `MachCSL/Liveness/`, the lakefile, the manifest, the audit's list |

The theorem rests on `da3dd7b05`, the change of the harts' progress assumption, which
waits for the owner (`decision-blocked-retries.md`).  The lane's branch `agent/mach-toy`
stops before it, at `eb000e7f0`.

The lane's proofs are done.  `HANDBACK.md` is complete.  Running: W2
(`briefs/W2-overlay-document-update.md`), `toy/README.md` brought up to the closed theorem.
All provers' worktrees and branches but that one are removed.

## 2026-12-02: merge of W2; two more headers corrected; the lane's last gate

Merge into `agent/mach-toy-next` of `agent/sub-agent-a9a3a16f841ba91e4` at `958e0c6cf`
(by `lean-prover-3`, Opus 5.5): `toy/README.md` brought up to the closed theorem, every
number from a command.  Then a commit by the integrator that corrects two headers its
prover found stale: `toy/MachCSL/WpDev.lean` (below the heading "The device mirrors in the
interpretation" the file is the main tree's text but for its last section, the forking
device step as a rule; a line diff confirms it) and `toy/MachCSL/WpAtThread.lean` (the
receipts of the floor have landed).

The last gate, by the integrator, on that commit: `relink.sh` prints `287 linked, 8
replaced, 19 new`; `cd toy && LEAN_NUM_THREADS=8 lake build MachToy +MachCSL.HartCustody
+MachCSL.WpMmodeWait2 +MachCSL.UMemMisPlan` green, 658 jobs; the toy library with every
module of the overlay as a target, 810 jobs, green; `lake build MachCSL` in the root, 737
jobs, green; `#print axioms MachToy.toy_theorem_closed` as in the entry before.  One
linter warning remains: `toy/MachCSL/WpDev.lean:501`, `if_pos` is deprecated.

Every prover's worktree and branch is removed.  The branches of the lane:
`agent/mach-toy` at `eb000e7f0`, without the change of the progress assumption;
`agent/mach-toy-next`, with it and with the closed theorem; `agent/mach-toy-safe-iris` at
`59c43bbfd`, the first safety theorem on the main tree's base.
