# Task C2c: the device thread's weakest precondition on Lantana's

You replace `WpDev.lean` in the overlay: the weakest precondition of a device thread
becomes Lantana's `lWP`, with the thread's counts and bill, as task C2b did for a hart in
`Wp.lean`.  When you are done, `lake build MachToy` is green in the overlay on Lantana's
weakest precondition, and the base so far can be merged into the lane's branch.

Terms are those of `briefs/C2b-wp-on-lantana.md`.  A device's root thread may *fork* a
task, which is a new thread of the pool; the pool has no fixed shape.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `briefs/C2b-wp-on-lantana.md` and, on the branch you merge, `briefs/C2b-report.md`:
   above all its last section, "What `WpDev.lean` needs", and how `Wp.lean` was cut.
3. The replaced `toy/MachCSL/Wp.lean` to its heading "Sub-computation WPs",
   `toy/MachCSL/Bills.lean`, `toy/MachCSL/HartCustody.lean`, `toy/MachCSL/Ledger.lean`
   (`ledgerEntry_dev_step`, `DevBelow.of_devStep`, `ledger_acc`, `ledger_append`).
4. Lantana at `.lake/packages/lantana`: `Lantana/ToyMach/BaseLemmas.lean` (`wpDevAt`,
   `wpDev`, `wpDevAt_of_eraOver`, `wpDevAt_lift_gen`, `wpDev_lift`), and the power-on's use
   of the late lifting lemma for forked threads, `Lantana/ToyMach/EraRegistry.lean`;
   `docs/program-logic.md` §3 on forked threads' pieces.
5. `MachCSL/WpDev.lean` of the main tree, whole, and the linked files that unfold its
   internals: `MachCSL/WpWire.lean`, `MachCSL/WpDevDisk.lean`.
6. The toy's files that stand on it: `toy/MachToy/Devices.lean` (its `wpDev_of_cert` reads
   `wpDev`'s definition), `toy/MachCSL/WpMmodeDev.lean`.

## Where you start

The base so far is on a branch that is not merged into the lane's:
`agent/sub-agent-a913cecf043fb288a` (tasks C1, C2a, C2b).  **Your first step is
`git merge agent/sub-agent-a913cecf043fb288a`** in your worktree; expect conflicts only in
`toy/REPLACED` (keep every line), then run `toy/tools/relink.sh`.

## What to produce

1. `toy/MachCSL/WpDev.lean`, a regular file in place of the link.
   - `wpDevAt i c B d tid m` and the uniform `wpDev d tid m`, as `wpHartAt` and `wpHart`.
   - The dead rule in place of `wp_dev_dead`.
   - The general base lemma `wpDevAt_lift_gen`.  A device thread's step pays as the ledger
     says (`ledgerEntry_dev_step`); it may emit events; it may fork.  A forked task is a
     thread at a fresh id with zero counts and an empty bill; the caller owes its weakest
     precondition in the uniform form.
   - `wpDev_lift_obs_disk`, `wpDev_lift_obs`, `wpDev_lift` and the rules below them with
     the main tree's statements, wherever a statement does not name Iris-Lean's weakest
     precondition.  Where one does (a forked thread is handed back there as Iris-Lean's
     `WP` of the forked expression), state it with a named weakest precondition of a forked
     expression, uniform in the thread and its counts, and keep the rest of the statement.
   - Everything of the file that is not about the weakest precondition stays as it is.
2. The linked files that unfold the base's internals (`WpWire.lean`, `WpDevDisk.lean`, any
   other you find): replace each with the smallest change, and list it.  A file that fails
   for another reason is reported, not fixed.
3. The general lemma "a step that keeps one thread's status and every status of the state
   keeps the crashed threads" goes into the section for Lantana at the top of
   `toy/MachCSL/Bills.lean`, and both `Wp.lean` and `WpDev.lean` use it.
4. The toy's files: adapt `wpDev_of_cert` in `toy/MachToy/Devices.lean` to the new
   definition, changing nothing else there.  If nothing in the toy library's cone reaches
   Iris-Lean's weakest precondition any more, import `MachToy.Spec` from `toy/MachToy.lean`
   and say so; the integrator then drops the library's `globs`.
5. The measure, in `briefs/C2c-report.md`: every linked module that imports `MachCSL.WpDev`
   and neither `MachCSL.Power` nor `MachCSL.Adequacy`, with its result; and the 13 modules
   that task C2b could not build (`MachCSL.UMemMisPlan` and what imports it), now that
   `Xv6.UmodeArith` is linked.  Give the totals for the whole base so far: linked modules
   that re-check unchanged, files replaced, files that fail, with the diff statistics of
   each replaced file against the main tree's.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.WpDevDisk +MachCSL.WpWire
  +MachCSL.UMemMisPlan` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.
- The hypothesis this task tests: the device rules keep their statements but for the
  forked threads' weakest precondition.  It is refuted by each further statement that had
  to change; list it with the reason.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- The replaced files must not import Iris-Lean's `Iris.ProgramLogic.WeakestPre`,
  `Lifting` or `Adequacy`, nor anything that does (the name clash with Lantana's language
  file).  Do not build `+MachCSL.Power`, `+MachCSL.Adequacy` or anything above them.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what builds; the statements that changed and why; the files replaced; the
totals of the measure; the statement of `wpDevAt_lift_gen` as built; what the power
thread's rule and adequacy need from this file.
