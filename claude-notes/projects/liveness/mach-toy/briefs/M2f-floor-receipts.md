# Task M2f: the base keeps a receipt of the floor for every grant of visibility

You remove the last case that a hart's wait on the visibility of a store cannot handle:
a refused load whose witness reports a grant before this load.  The base keeps, beside a
hart's counts, a receipt of the hart's floor for every grant of the visibility assumption
it has made, and hands the receipts to a step's callback; the load with a witness then
refutes the case.  It is a task of stage M2 of lane `mach-toy`, the last change to the
hart's base lemma that the stage plans.

Terms.  A hart's *floor* for a byte is the least view at which it may still read the byte;
it only rises within an era, and a *receipt* (`floorLb`) is a persistent lower bound of it.
The *visibility assumption* `fresh i t a` is granted by a plain load of `a` by thread `i`
that leaves the floor of `a` at or past `t`.  A *count* says how often an assumption was
granted.  A fairness witness allocated at the count `e` reports, at a refused attempt,
either a credit or that the count has passed `e`: a *stale grant*.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. The log's entry for the merge of task M2c, and that task's files:
   `toy/MachCSL/WpMmodeWait.lean` (`waitOut`, `memModel_floorLb_load`, `waitOut_rcpt`,
   `swp_sail_mem_read_plain_auv_wit`), `toy/MachCSL/WpAtThread.lean` (`swp_memRead_wit`),
   `toy/MachToy/FlagWait.lean` (`flag_spin_wait`, `flag_wait_phase2`, which hands the
   stale case to its caller).  Its prover's specification of this task: `wpHartAt` holds
   `□ ∀ t a, ⌜1 ≤ c (.fresh i t a)⌝ → floorLb cpu a t`; the base adds a receipt at each
   grant of `fresh i t a`, which happens only at a plain load of `a` at a view at or past
   `t` (`LoadMoves`, `MachCSL/Liveness/Owned.lean`), from `memModel_load_floor` and
   `floorLbAt_le`; `wpHartAt_lift_gen` gives its callback the receipts at the counts
   before the step.
3. Your own base lemma as it is now (`briefs/M2b2-report.md`).

## What to produce

1. **The receipts in the hart's weakest precondition**: `wpHartAt` and `hartWPAt` take
   them beside the counts; the base lemma keeps them at every step and hands them to the
   callback.  At a fork and at a power-on the counts are zero, so the receipts are free.
   No statement of a linked file changes; say which statements of the overlay's files
   change, and keep `Power.lean`, `Adequacy.lean` and the toy's `Boot.lean`, `Safe.lean`
   building.
2. **The load with a witness without the stale case**: `swp_memRead_wit`, the leaf at the
   Sail primitive, `waitOut`, `wpIn_m_ld_wait`, `wpIn_m_lhu_wait`: a refused load gives
   the credit, with no other case.
3. **The toy's second phase closed**: `flag_spin_wait`, `flag_lap_wait` and
   `flag_wait_phase2` with no stale case handed to the caller.
4. **The measure**: the lane's gate and the rest of the 286 linked modules, as in your
   earlier reports.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
  +MachCSL.WpAt +MachCSL.WpMmodeWait +MachCSL.WpMmodeWait2 +MachCSL.Ledger
  +MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.WpMmodeDev4
  +MachCSL.WpMmodeShared2 +MachCSL.DiskImgRange +MachCSL.HartCustody +MachCSL.LiftMupd` is
  green, and so is the rest of the 286 linked modules.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  A raised heartbeat or recursion limit is reported with its place and value.
- The hypothesis this task tests: the receipts enter the base with no change to a linked
  file's statement, and the wait's rules lose their stale case.  It is refuted by each
  linked statement that changed and each rule that kept the case; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Start with
  `git merge agent/mach-toy-next`: that is the branch your line was merged into; the
  lane's branch `agent/mach-toy` stays without the assumption's change until the owner
  decides.
- Two other provers are working against the base as it was before your ledger change:
  one on variants of the step lemmas whose accessor may answer that the era is over (from
  `lwp_hart_step` and `lwp_dev_step`), one on a secondary hart's proof under its promise
  (it uses `flag_wait_phase2` and the rules at a bill).  They will merge
  `agent/mach-toy-next` and adapt.  Keep the changes of this task to what the receipts
  need, and list every statement you change, as your last report did.
- A change to `Wp.lean` rebuilds everything above.  Batch your edits.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/M2f-report.md` on your branch: the definition of the receipts and where
the base keeps them; every statement that changed; the wait's rules as they are now; the
measure; what was refuted; what is left of the hart's base for xv6's switch (the dead case
in the step lemmas, the compressed-instruction schema at a bill, the device side).
