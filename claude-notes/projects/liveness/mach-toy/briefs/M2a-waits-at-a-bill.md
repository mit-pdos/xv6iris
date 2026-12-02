# Task M2a: the rules a waiting hart needs that ask no change of the base

You build, on your branch of task D2, the two pieces of a hart's wait that need no change
to the base lemma: sub-computation rules at one thread and its bill, and a cycle schema at
a bill whose boundary names obligation witnesses.  It is the first task of stage M2 of
lane `mach-toy` after your experiment.  The base changes your note recommends (the ledger
pays blocked retries; floor receipts in the hart's weakest precondition) are the next two
tasks; they wait for task P1a, which is changing the same proofs.

Terms.  A *witness* is the handle by which a thread waits.  An *obligation witness* is one
of another thread's obligation at a lower layer; a step that names it gets a credit, which
refills the waiter's fuel from the witness's *package*.  A *fairness witness* is one of a
declared assumption at a count; a refused attempt gives it a credit.  `swp` is the weakest
precondition of a sub-computation of a hart's cycle, at every thread and every bill.

## The review of D2

Accepted, with your three judgments: the ledger pays blocked retries from a witness of
`hart i`; `wpHartAt` carries floor receipts for the grants of `fresh` it has seen; a schema
at a bill takes obligation witnesses at the boundary.  The owner has the note and the
integrator's recommendation (`checkpoint-M2.md`).  Your branch is now the line of stage
M2: its tasks are chained on it, and it reaches the lane's branch when `retriesPaid` is
gone.

## What to produce

1. **`swp` at one thread and its bill**, the form a rule with a fairness witness needs,
   because a witness of `fresh i t a` names the thread: the definition, its laws (the
   return, the bind, monotonicity, the frame, whatever `swp` has and a stage lemma uses),
   and the passage from `swp` to it.  State the stage specifications' counterpart at one
   thread so that a stage built from uniform parts and one leaf at a thread is one
   composition, and a cycle schema at a bill that takes an execute-stage fact at one
   thread.  Check the design on the load: with `wpHartAt_load_wit` as the leaf's step,
   state the `ld` instruction with a wait at exact counts as far as today's base allows,
   and say precisely which hypothesis the floor receipts will remove.
2. **The boundary with obligation witnesses**: a cycle schema at a bill whose boundary
   step names a set of obligation witnesses and hands their credits to the instruction's
   premises.  With it, the lemma a waiting loop uses each lap: from a credit of an
   obligation witness and the witness's package, the large units that pay the lap's
   instructions.  State it for a lap of any fixed number of instructions.
3. A short addition to `briefs/D2-design.md`, or a new note `briefs/M2a-report.md`: the
   statements, and what the secondary's proof of item 4 will look like with them, lap by
   lap, in both phases (the flag not stored yet: the wait on the primary's promise; the
   flag stored: the wait on the visibility assumption).  Say what fuel the secondary's
   promise must hold at the power-on.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.
- The hypothesis this task tests: both pieces are built from `wpHartAt_lift_gen` as it is
  stated today, with no change to `Wp.lean` above the section "Sub-computation WPs", to
  `Ledger.lean`, `Bills.lean` or `Resources.lean`.  It is refuted by each such change you
  needed; say which and why, and do not make it: it belongs to the next task.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Task P1a is changing `toy/MachCSL/Resources.lean`, the base lemmas of `Wp.lean` above
  "Sub-computation WPs", `Bills.lean`, `HartCustody.lean`, `WpDev.lean`, `WpDevDisk.lean`
  and `PowerSpec.lean`.  Do not touch them in this task.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the definitions and statements in full; what was refuted; the secondary's
proof in outline with its fuel; what the two base tasks must deliver for it to close.
