# Task W2: the overlay's document, brought up to the closed theorem

You bring `toy/README.md` up to date.  It was written when item 1 of the toy's theorem was
closed and items 2 to 6 were not.  Since then the theorem is closed, with all six items,
and files were added and changed.  You change the document where the tree has moved, and
nothing else.  You prove nothing.

Read first: `claude-notes/projects/liveness/WRITING.md`, which governs the document;
`toy/README.md` as it is; the entries of `claude-notes/projects/liveness/mach-toy/log.md`
from "merge of M3a" to the end, and the reports `briefs/M3a-report.md`,
`briefs/M2e-report.md`, `briefs/M2f-report.md`, `briefs/M2g-report.md`,
`briefs/A4-report.md`, `briefs/B6-report.md`.

## What changed since the document was written

- The theorem is closed: `MachToy.toy_theorem_closed : ToyTheorem`
  (`toy/MachToy/TheoremClosed.lean`), all six items on every run of the bundle, with no
  hypothesis.  The integrator's check: it typechecks against the six items written out,
  and `#print axioms` shows `propext`, `Classical.choice`, `Quot.sound` and fifteen
  `bv_decide` certificates of linked files of `MachCSL`.
- It rests on commit `da3dd7b05`, the change of the harts' progress assumption, which
  waits for the owner; the document already says where that stands.
- New files of the base: `toy/MachCSL/WpDevDead.lean`.  Changed since: `Wp.lean`,
  `WpDev.lean`, `Power.lean` (receipts of the floor in a hart's weakest precondition; the
  dead case folded into the base lemmas), `WpMmodeDevDead.lean` (it shrank), `WpAt.lean`,
  `WpAtThread.lean`, `WpAtWait.lean`, `WpMmodeWait.lean`.
- New files of the toy: `UartRoot`, `PrimaryFront`, `PrimaryWait`, `PrimaryLoops`,
  `PrimaryThird`, `PrimaryDriver`, `PrimaryPromise`, `PrimaryBoot`, `SlotsPromise`,
  `Theorem`, `BootHookPromise`, `TheoremClosed`.  `secondary_promise` has no premise left.
- The integrator's final measure, on the tip you start from: `toy/tools/relink.sh` prints
  `287 linked, 8 replaced, 19 new`; from an emptied build directory of the overlay,
  `lake build MachToy` with every module under `MachCSL/` and `Xv6/` as a target (313
  module targets) is 810 jobs, green, 494 seconds of wall time at 8 threads;
  `lake build MachCSL` in the root is 737 jobs, green.  A scan of the 80 regular Lean
  files of `toy/MachCSL/`, `toy/MachToy/` and `MachCSL/Liveness/` finds no `sorry`,
  `admit`, `axiom` or `native_decide` in code.  The options set in them:
  `maxHeartbeats 4000000` (15 places), `maxRecDepth 100000` (8), `swp_run.memStop true`
  (8), and three inherited from the main tree's files: `hygiene false` twice in
  `WpDevDisk.lean`, `synthInstance.checkSynthOrder false` once in `Resources.lean`.

## What to produce

`toy/README.md`, corrected in place:

1. The opening paragraph and every sentence that says which items are closed.
2. The counts of files, the sizes of the replaced files against the main tree's, the list
   of new files of the base with their layer and what becomes of each, the table of the
   toy by stage, the table of the six items.
3. The build table's job counts (use `lake build --no-build` with the same targets, as
   the document's first author did) and the times above.
4. The section on what a change must respect, where the options and the lemmas that
   belong elsewhere are listed.

Check every number you write with a command, and name the commands in your report.

## Rules

- Work in your worktree.  Write only `toy/README.md`.  Never edit a Lean file, a
  lakefile, a manifest or Lantana.  Do not run a full build.
- Commit to your branch with a clear message that ends in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what you changed, section by section; the commands behind the numbers;
anything in the tree you found inconsistent with the log.
