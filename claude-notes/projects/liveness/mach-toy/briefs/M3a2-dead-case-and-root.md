# Task M3a, continued: the step accessors take the dead case; then the root

You remove the obstruction you found, in the first of your two ways: an accessor that a
step runs may answer "this era is over", and the rule refutes it against the state
interpretation.  You build it as variants in new files, so that no existing file changes
while the base is being changed elsewhere.  Then you finish M3a as your report designs it.

Terms as in `briefs/M3a-uart-root-under-its-promise.md` and in your report.  The *dead
case* is the answer `genDead g` of the era's registry when it is opened: the group has
crashed.  It cannot occur at a step of a live thread, but only the generation's authority,
which the state interpretation holds, refutes it.

## The decision

The integrator takes your first change: the step accessors take the dead case, as
ToyMach's rules do.  The second (the cut hands the dead group's link to a client hook)
changes the cut's statement and every client's hooks for a case that never runs.  The
first asks nothing of a client that does not open the registry in a step.

It is built as variants for now.  The base lemmas `wpHartAt_lift_gen` and
`wpDevAt_lift_gen` are being changed on the line of stage M2, and `devWriteAU` is a
definition of a linked file.  So: new accessor forms that may answer dead, and new rules
through them, proved from the lower lemmas (`lwp_hart_step`, `lwp_dev_step`), in new
files.  When the line of stage M2 lands, the dead case is folded into the two base lemmas
and the variants shrink to wrappers; say in your report what that fold is.

## What to produce

1. **The device side**: the rule for a local device's root at a bill (item 1 of M3a's
   brief), built on `lwp_dev_step`, with the client's accessor allowed to answer
   `genDead genId` at a step.
2. **The hart side**: an accessor for a store to a device register that may answer dead,
   and the machine-mode byte store through it: the step of a hart whose callback may
   answer dead (from `lwp_hart_step`), the event rule, the leaf, the stage, the
   execute-stage fact, and the instruction's rule at a bill by the cycle schema.  Each is
   its existing neighbour with the dead case passed down; say how many lines are copies.
   The word store and the reads follow the same pattern; do not build them unless the toy
   needs them, but say which of the toy's steps will (the primary's poll of the disk reads
   through the disk's invariant, which is in no link).
3. **Items 2 to 5 of M3a's brief**, as your report designs them: the pinned invariant with
   a quarter of the mirror, the root's current promise and the waiter's stamp; the root
   under `pops b`, renewing in front of its restart and of the transmit arm's step; what
   the waiting primary gets; the boot's part for the UART.  The primary's three stores
   keep the link through the accessor of item 2 and `toyLink_store`.

If the root's theorem does not close after three serious attempts, stop and report where.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules is green, and
  the files of item 1 of the theorem (`Slots`, `Boot`, `Safe`) still build.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- The hypothesis this task tests: with the dead case in the step accessors, the root
  keeps its standing promise and the primary's stores keep the link, and no statement of
  an existing file changes.  It is refuted by each existing statement that had to change;
  say which and why, and do not change it without reporting first.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Start with `git merge
  agent/mach-toy`: it brings task M2c (`toy/MachCSL/WpMmodeWait.lean`, `WpMmodeWait2.lean`,
  `toy/MachToy/FlagWait.lean`) and a rename in `toy/MachCSL/WpAt.lean`
  (`execSpecPP.frameRes`).
- The line of stage M2 is changing `toy/MachCSL/Ledger.lean`, `Bills.lean`, the base
  lemmas of `Wp.lean`, `WpDev.lean`, `WpAt.lean`, `Power.lean`, `Adequacy.lean`.  Do not
  touch them.  Your variants use `lwp_hart_step` and `lwp_dev_step` as they are today;
  keep each use in one lemma, so that their change reaches one proof.
- Another prover is building the flag's invariant with its promise and the secondary's
  proof (`toy/MachToy/FlagLive.lean` and after); leave `Flag.lean` and `FlagWait.lean`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Extend `briefs/M3a-report.md` on your branch: the two accessor forms and the rules through
them, with their statements; how many lines are copies of a neighbour; the fold into the
base lemmas; then what M3a's brief asks.
