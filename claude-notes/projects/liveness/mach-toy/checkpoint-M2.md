# Checkpoint M2: a hart that owes a promise, through the instruction rules

The instruction rules carry a bill as they are stated.  With `swp` quantified over the
thread and its bill, all 286 linked modules re-check with no change, and an instruction
under a bill is one cycle schema at a bill applied to the instruction's existing
execute-stage fact.  Two things do not come for free: a blocked retry of a store, and a
wait at exact counts.  Each needs a change to the base, and this note says which change the
integrator recommends.  It is the hand-off's checkpoint "the start of M2".

Written by the integrator on 2026-12-02.  The experiment and its note are by
`lean-prover-1` (task D2): `briefs/D2-design.md` here, the code on branch
`agent/sub-agent-a89c1be325c500e9b` at `bfb721ea6`, not merged.  The numbers below are the
prover's; the integrator has not re-run its builds.

Terms.  A thread's *bill* is the set of obligations it pays one unit of fuel for at each
of its steps.  A *large unit* `ℵ` pays a step that does not land on a subterm of the hart's
Sail term.  A *count* says how often a declared fairness assumption was granted.  A
*witness* is the handle by which a thread waits for a grant; a refused attempt gives it a
*credit*, which refills fuel from the witness's *package*.  A hart's *floor* for a byte is
the least view at which it may still read the byte.

## What the experiment shows

| question | answer |
|---|---|
| Q3, how a bill passes through the rules | `swp` holds at every thread and every bill; 1 definition and 8 proofs of `Wp.lean` change, 0 of its 109 statements; the 251 event rules, the stage specifications and the 370 instruction rules are untouched |
| what an instruction under a bill costs | in fuel, one large unit of each obligation, at the cycle boundary; in proof, nothing per instruction: `wpIn_m_li` is one term |
| the cycle schemas | each is proved once more at a bill (68 lines for `wpLoop_m_base`); xv6 has 9 of them |
| Q4, where the counts live | every rule is uniform in the counts; exact counts exist only at one step of the base lemma |
| Q6, the load with a wait | `wpHartAt_load_wit`: on a granted load the view read at is at or past the store; on a refused one the witness gets its credit.  It is a rule for one step, not yet for the `ld` instruction |

## What does not come for free

**A blocked retry.**  A store or an exclusive read that another hart's reservation blocks
is retried in place.  The retry does not land on a subterm, so it costs a large unit of
each obligation, and it is due before the step's later, where no rule's caller can pay.  In
the experiment `swp` therefore asks, at a bill that is not empty, that no event of the hart
is ever blocked (`retriesPaid`).  That holds in the toy but cannot be proved without a new
ghost protocol on reservations, and it is false in xv6, whose locks use AMOs.

**A wait at exact counts.**  A refused attempt yields the credit only if the count of the
assumption is still the witness's.  The rules between the cycle boundary and the load are
uniform in the counts, so the proof cannot say that the count stayed.

## The recommendation

1. **The ledger pays blocked retries.**  For each hart with a bill, the ledger holds a
   witness of the hart's progress assumption (`hart i`) with its count, and pays a blocked
   retry from the witness's credit.  No statement changes, `retriesPaid` goes, and xv6's
   locks are covered.  It moves what ToyMach's primary does at its store into the base
   lemma.  Cost: a new part of the ledger's entry, a rank that frees a package at each
   granted access, and the count of `hart i` held by the ledger in place of the thread.
   The alternatives: prove that no hart is ever blocked (toy only), or give every store
   rule a witness and a reserve (changes the statement of every store rule and of what
   stands on it).
2. **A hart's weakest precondition carries a floor receipt for every grant of the
   visibility assumption it has seen.**  Then a refused attempt always yields the credit
   or the fact that the floor is already past the store, and uniform counts suffice.  The
   load with a witness becomes a rule at one thread, and the `ld` instruction with a wait
   is the schema at a bill applied to it.  The alternative, exact counts through every
   instruction of a waiting loop, proves every rule those instructions use a second time.
3. **A cycle schema at a bill that names obligation witnesses at the boundary**, for a
   wait on another thread's promise: the secondary's wait for the primary's store, and
   xv6's lock spins.  No base change.

Judgment: the first is the largest and the one that may fail; if it does, the toy can
still be closed with the reservation protocol, and xv6's question stays open and is said
so in the findings.  All three keep every rule's statement, which is the lane's rule for
the base.

## What proceeds without the owner

The third point and the rules at one thread need no base change and are handed out now,
on the experiment's branch.  The first two change the base lemma's proof, which task P1a
is also changing, so they start when P1a is merged.  The experiment's branch is merged into
the lane's branch when `retriesPaid` is gone.

## Addendum, after task M2a: the wait on a fairness witness

Added by the integrator on 2026-12-02, after `briefs/M2a-report.md`.

Point 3 of the recommendation is built and works: a cycle schema at a bill names
obligation witnesses at its boundary, and one credit pays a lap of any fixed number of
instructions.  The secondary's wait for the primary's store is covered.

Point 2 needs one more thing than floor receipts.  The load with a wait must name a
witness of the visibility assumption, and that witness names a thread.  `swp` holds at
every thread, so no rule stated with it can name the witness: run at another thread, the
witness gives nothing, and the rule's continuation cannot tell.  A parallel set of rules
at one thread was built (`swpAt`), but the main tree's stage proofs cannot be reused for
it, because their symbolic-execution tactic works only on `swp` goals.

Three ways out, from the prover's report:

| way | cost |
|---|---|
| teach the tactic the rules at one thread | a change to `MachCSL/Tactics.lean`, a file of the main tree, and about 30 rules in a second form |
| the thread joins the ambient instance: `MachGS` carries the thread's id, as it carries the era, and `swp` is at that thread | a field of `MachGS`; every rule is stated at any instance, so it holds at any thread, with no statement changed; the load with a wait is then an ordinary rule |
| the base keeps the witnesses its thread waits on and names them at every step | a change to `wpHartAt` and to the base lemma; no rule at a thread is needed |

The prover recommends the third.  The integrator does not see how it closes: the credit
of a refused load would arrive inside the base, between two uniform rules, and the proof
of the loop must know at its next boundary that it arrived, to pay the lap.  A rule that
is uniform in what the base keeps cannot say that.  The credit has to reach the proof at
the load's step, as it does in ToyMach.

Judgment: the second.  It is the same device as the ambient era, it keeps every statement,
and it lets the tactic and the stage proofs work as they are.  It fits the power-on of
task P1a, where the client is told each forked thread's id before it owes the thread's
weakest precondition.  The prover is asked to confirm or refute the objection to the third
way before it builds.

The order of M2's base tasks is now: the thread in the ambient instance; the ledger pays
blocked retries; floor receipts and the `ld` instruction with a wait.
