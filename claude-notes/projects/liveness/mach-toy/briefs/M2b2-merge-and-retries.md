# Task M2b, continued: the line on the whole base, then the ledger's retries

You bring the line of stage M2 onto the lane's branch as it is now, with the power
thread's rule and adequacy, so that the line can be merged; then you build the ledger's
payment of blocked retries, with the change to the progress assumption that closes the gap
you found, on a commit of its own that the owner has yet to approve.

Terms as in `briefs/M2b-thread-and-retries.md` and in your report.

## The review of M2b

Accepted: the thread in the ambient instance, with every linked module unchanged, and the
passage lemmas.  The gap of milestone 3 is exact, and it is the owner's to close: the
first way changes a trusted definition of the machine, the second a declared assumption.
The integrator's note for the owner is `decision-blocked-retries.md`; it recommends the
second way (`Hart.pending` without `ramBytes`), because it touches nothing under the
safety proofs.  The ledger's change is the same under the first and the second way but
for one lemma, so it goes on now.

## Two milestones

Commit each when it is green.

**1. The line on the whole base, ready to merge.**  `git merge agent/mach-toy`.  It
brings:
- task P1b: `toy/MachCSL/Power.lean` and `Adequacy.lean` are regular files (in
  `toy/REPLACED`), and `toy/MachCSL/PowerSpec.lean` is deleted, folded into them.  Your
  passage lemmas, which you put in `PowerSpec.lean`, move to `Power.lean`.
- task S2: `toy/MachToy/Readings.lean` and `ItemsOnTraces.lean`, which need nothing of you.

Make P1b's two files build on your base: `MachGS.ofEra` sets the thread; the power-on's
client builds each hart's instance at its thread.  Keep the statements of `powerOn`,
`powerCut`, `powerRule`, `powerAdequacy`, `riscvPowerAdequacy` as they are; for
`wp_power_noPromise`, `riscvPowerAdequacy_noPromise`, `wpLoop_ofEra` and `hartWP_loop`,
whose boot premise speaks of a hart's weakest precondition at every thread, say exactly
what changed and why.  The toy's hart proofs are stated at any instance, so a boot client
can use them at each thread's instance; check it on `primary_safe` with a small lemma, if
it costs little.  The gate of this milestone is the lane's:
`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt +MachCSL.Ledger
+MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.Power +MachCSL.Adequacy
+MachCSL.WpMmodeDev4 +MachCSL.WpMmodeShared2 +MachCSL.DiskImgRange`.  Report the commit
at once when it is green, by a message to the integrator if you can go on, or by stopping:
the integrator merges the line at this commit, and the toy's boot client is cut from it.

**2. The ledger pays blocked retries.**  First, as one commit that does nothing else: the
progress assumption covers every pending store and exclusive read (`Hart.pending` without
`ramBytes`, in `MachCSL/Liveness/Fairness.lean`), with the lemmas of the family and of
`Owned.lean` proved again.  This is a file of the main package: `lake build MachCSL` in
the tree's root must stay green, and so must the overlay.  Do not change `Dma.pending` in
this task; say what the device's side will need.  Then the ledger's change, as your report
designs it: the hart's entry with the count of `hart j`, the witness and its package, the
reserve; the rank's fuel scaled; the base lemma's three changes; `retriesPaid` and
`noBlocked` gone from `swp` and from every rule above.  Keep "a blocked step is an attempt
of `hart i`" as one named lemma, so that the other way of closing the gap changes that
lemma alone.

The stop rule stands: after three serious attempts that fail, stop and report where.

## Accepted when

- Milestone 1: the gate above is green; no linked file's statement changed.
- Milestone 2: the same gate, the rest of the 286 linked modules, and `lake build MachCSL`
  in the root, green; `swp` and the rules at a bill carry no condition on the bill.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  A raised heartbeat or recursion limit is reported with its place and value.

## Rules

- Work in your worktree, on the M2 line.  Milestone 1 stays under `toy/` and the notes
  directory.  Milestone 2's first commit changes `MachCSL/Liveness/Fairness.lean` and what
  depends on it in `MachCSL/Liveness/`; nothing else outside `toy/`.  Never edit a
  lakefile, a manifest or Lantana.
- One `lake build` at a time across the tree's root and the overlay: they are one tree.
- `LEAN_NUM_THREADS=4`; other provers are building.  If a build is killed, lower the
  threads to 2 and say so.
- Commit as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

For milestone 1: the commit; what changed in P1b's two files and in the four statements
named above.  For milestone 2: the commit of the assumption's change with the statement
of `Hart.pending` before and after; the ledger's entry and the base lemma's statement; the
measure; what was refuted; what the next task (floor receipts and the `ld` with a wait)
and the toy's hart proofs need to know.
