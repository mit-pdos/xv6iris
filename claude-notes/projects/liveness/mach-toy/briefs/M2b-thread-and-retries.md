# Task M2b: the thread in the ambient instance, and the ledger pays blocked retries

You make the two changes to the base that let every rule hold at a bill with no condition:
the ambient instance carries the thread's id, so that a rule can name a witness of its own
thread; and the ledger pays a blocked retry from a witness of the hart's progress
assumption.  After it `retriesPaid` is gone and the line of stage M2 can be merged into
the lane's branch.  It is the second task of stage M2 of lane `mach-toy`.

Terms.  The *ambient instance* is `MachGS`, which every rule takes; it carries the era's
names and the generation, so that a rule speaks of "the hart of this era".  A *blocked
retry* is a step of a hart whose store or exclusive read another hart's reservation
blocks; the term does not change.  The hart's *progress assumption* is `hart i`: a hart
with a pending access infinitely often steps with it unblocked.  A witness's *package* is
the fuel its credits pay out.

## Before you build: the wait on a fairness witness

Your report recommends that the base keep the witnesses its thread waits on.  The
integrator's objection: the credit of a refused load then arrives inside the base, between
two uniform rules, and the loop's proof must know at its next boundary that it arrived, to
pay the lap.  A rule that is uniform in what the base keeps cannot tell it.  The credit
has to reach the proof at the load's step, as in ToyMach.

So the integrator takes the second row of your table: the thread joins the ambient
instance.  If you see how the proof learns at the boundary that the lap's load left a
credit, say so in two paragraphs at the top of your report and build your way instead of
milestone 2; otherwise build milestone 2.

## Four milestones

Commit each when it is green; go on without waiting for a review.

**1. The base.**  `git merge agent/mach-toy`.  It brings task P1a (`briefs/P1a-…`, the
log's entry): the state interpretation's fourth conjunct, `MachGS` below the state
interpretation with the client's group, the fork lemma, `lwp_hart_step` changed in seven
lines.  Run `toy/tools/relink.sh`; make your files build on it.

**2. The thread in the ambient instance.**  `MachGS` gains the id of the thread the
instance speaks of.  `swp`, `wpHart`, `wpLoop` and what is defined on them are at that
thread.  The explicit forms (`wpHartAt i c B`, `wpHartIn i B`) stay.  No statement of a
linked file changes; every rule, stated at any instance, holds at any thread.  Give the
passage a client needs at a power-on and at a fork: from a proof at an instance to the
weakest precondition at a given generation, era and thread (`hartWPAt`, `devWPAt` of
`toy/MachCSL/PowerSpec.lean`).  Decide what becomes of `swpAt` and the stage
specifications at a thread, and say.  The measure: all 286 linked modules and the toy's
proofs re-check with no change.

**3. The ledger pays blocked retries**, as your design note says: for each hart with a
bill, the ledger's entry holds a witness of `hart i` at its count, with the count itself,
and pays a blocked retry from the witness's credit; a granted access frees what the next
witness's package needs.  `retriesPaid` and `noBlocked` go from `swp` and from every rule
above; `swp` is then at any bill with no condition.  The base lemma `wpHartAt_lift_gen`
may change its statement; say how.  The ledger's operations for a client (`bill_obl_new`,
`bill_erase_discharged`, `ledger_append`) keep their statements where they can; say what
changed.  A general lemma that Lantana lacks goes in the section "For Lantana" of
`Bills.lean`, with the file of Lantana it belongs in.

**4. The measure and the merge's readiness.**  The base merge's command and the rest of
the 286 linked modules, as in your D2 report; `relink.sh`'s counts; the three instruction
rules at a bill without `retriesPaid`.

If milestone 3 does not close after three serious attempts, stop and report exactly where
it fails and what Lantana would have to provide.  Do not build a fallback; the integrator
decides it with the owner.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt +MachCSL.Ledger
  +MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.PowerSpec` is green,
  and so is the rest of the 286 linked modules.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  A raised heartbeat or recursion limit is reported with its place and value.
- The hypothesis this task tests: with the thread in the ambient instance and the retries
  paid by the ledger, no statement of an event rule, a stage specification or an
  instruction rule changes, and no rule carries a condition on the bill.  It is refuted by
  each statement that changed and each condition that stayed; list them.

## Rules

- Work in your worktree, on the M2 line, under `toy/` and the notes directory only.  Never
  edit through a link; never edit a lakefile, a manifest or Lantana.
- Task P1b is writing `toy/MachCSL/Power.lean` and `Adequacy.lean` on its own branch,
  against today's `ledger_append`, `hartWPAt`, `devWPAt` and `MachGS`, and will add
  `MachGS.ofEra`.  It is told that you change the ledger's entry and the counts a hart
  holds.  Keep those names.  When P1b's files land on the lane's branch during your task,
  do not merge them in the middle of a milestone; at the end, merge the lane's branch and
  make its two files build on your base, or say precisely what in them must change and
  leave it.
- Stage M5's line touches no file of the base.
- A change to `Resources.lean` or `Wp.lean` rebuilds everything above.  Batch your edits
  and use the lean-lsp tools between builds.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch and the milestone commits; your answer to the objection; what `MachGS` gained
and the passage lemmas' statements; the ledger's entry as it is now and the base lemma's
statement; the measure; what was refuted; what the next task (floor receipts and the `ld`
instruction with a wait as an ordinary rule) and the toy's hart proofs need to know.
