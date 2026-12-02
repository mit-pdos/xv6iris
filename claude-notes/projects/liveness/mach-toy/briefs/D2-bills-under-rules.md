# Task D2: a hart that owes a promise, through the instruction rules (a design experiment)

You find out how a proof of a hart that owes an obligation can use MachCSL's instruction
rules, and you try the answer on three instructions of the toy kernel.  It is the lane's
main question (Q3, with Q4 and Q6 of `HANDOFF.md` §5.2) and opens stage M2.  The result is
a design note with numbers, which the owner reads before the harts' liveness proofs are
built, and an experiment in Lean on your branch.

Terms.  A thread's *bill* is the set of obligations it pays one unit of fuel for at each of
its steps.  The *ledger* holds, for each obligation of a hart's bill, fuel at the *rank* of
the hart's remaining Sail term; a step to a subterm is paid from the rank.  A step that
does not land on a subterm costs a *large unit* `ℵ` per obligation: the cycle boundary, and
a blocked retry of a store.  A *count* says how often a declared fairness assumption was
granted; a hart holds the counts of the assumptions it owns, and a step that may be a
granted attempt hands them in.  A *witness* is the handle by which a thread waits for a
grant; a refused attempt gives it a credit, which refills fuel.  A thread never waits on
its own fuel: it burns fuel at every step of its own and waits only on witnesses.

## The problem

The base is on Lantana (`toy/MachCSL/Wp.lean`).  `wpHartAt i c B cpu m` is a hart's weakest
precondition at a thread id, counts and a bill.  The uniform form
`wpHart cpu m := ∀ i c, wpHartAt i c ∅ cpu m` is what every existing rule is stated on, at
the empty bill: `swp`, the 251 rules for single events, the stage specifications, the
cycle schemas and the 370 instruction rules.  They all re-check unchanged.

A hart that owes a promise has a bill that is not empty, so none of those rules applies to
it as stated.  Lantana's toy machine restated each of its seven rules at a bill
(`Lantana/ToyMach/RulesAt.lean`).  That does not scale to 370.

## Read first

1. `claude-notes/projects/liveness/WRITING.md`; it governs comments, docstrings and the note.
2. `claude-notes/projects/liveness/mach-toy/HANDOFF.md` §5.2, Q2 to Q6, and the log's
   entries for G1, C2b, R2 and the merge of the base in `log.md`.
3. Lantana at `.lake/packages/lantana`: `docs/toymach.md` §3.3, §5, §6 and §8;
   `Lantana/ToyMach/RulesAt.lean`, `Wait.lean` and `Harts.lean`: what a proof under a bill
   looks like when the rules are restated, the wait on a fairness witness, and the reserves.
4. `toy/MachCSL/Wp.lean` whole: `wpHartAt`, `wpHartAt_lift_gen`, the uniform lemmas, then
   `swp`, `swp_bind`, and how the event rules below are proved from `wpHart_lift`.  Count
   how many theorems apply `wpHart_lift` or `wpHart_lift_obs` directly and how many only
   use `swp`'s laws and other rules.
5. `toy/MachCSL/Ledger.lean` (who pays a step), `toy/MachCSL/Bills.lean`,
   `MachCSL/Liveness/Owned.lean` (the moves of a hart's steps: which events attempt and
   grant which assumptions).
6. One level up: `MachCSL/WpCycleDefs.lean` (the stage specifications `fetchSpec`,
   `execSpec…` are statements about `swp`), `MachCSL/WpCycle.lean` (the cycle schemas
   `wpLoop_m_base`, `wpLoop_m_rvc`, `wpLoop_m_instr…`), `MachCSL/WpTick.lean` and the
   restart at the boundary.  Then the toy's rules: `toy/MachCSL/WpMmodeShared.lean`
   (`wp_m_ld_auv`, `wp_m_sd_au`) and the report on what the load's rule still lacks for a
   wait (the log's entry for R2).

## The direction to try first

1. **Make `swp` parametric in the thread and its bill, and uniform in its counts**, without
   changing its laws or the statement of any rule about it.  Inside an instruction every
   step of a register event, a choice or a silent event lands on a subterm and grants
   nothing, so the ledger pays it at any bill.  Only the event rules that are proved
   directly from the base lemma change, and only in their proofs.  Everything stated with
   `swp` above them should then re-check unchanged and hold at any bill.
2. **The events that are not free at a bill** get what they need, and no more:
   - a store to RAM may be blocked and retried, and a retry costs a large unit; under a
     bill the store's rule takes a fairness witness of the hart's progress assumption and
     a reserve, as ToyMach's primary does;
   - a plain load is an attempt of the visibility assumption for the bytes it covers.  Where
     the hart does not wait, the load is uniform in the counts.  Where it waits (the spin),
     the rule is stated at exact counts with a witness, and it must give the proof what
     question Q6 asks: on a granted load, the view the load read at is at or past the store.
3. **The cycle boundary** costs a large unit per obligation.  Give the few cycle schemas a
   form at a bill that takes that payment, so that an instruction under a bill is one
   application of a schema at a bill and the instruction's existing execute-stage fact.

If the first point fails, say exactly where, and weigh the other two candidates of the
hand-off: the budget on a resource every rule already takes and returns (`clockCells`), and
the thread and its bill in the ambient instance.  The fallback is to restate the toy's few
rules at a bill; if you take it, say what one rule cost.

## What to produce

1. On your branch, in the overlay: the changed `toy/MachCSL/Wp.lean`, and a new
   `toy/MachCSL/WpAt.lean` with the schemas at a bill and three instruction rules at a bill
   for the toy: `li` (registers only), the store of the flag, the load of the flag with a
   wait.  State the three so that the harts' liveness proofs could use them as they are.
2. The measure: after your change to `swp`, build the toy library and the linked modules
   that the base's merge measured (the log gives the command), and count what still
   re-checks unchanged.
3. `briefs/D2-design.md`, for the owner: the answer to Q3 and Q4 in the first paragraph;
   then, with numbers: how many proofs of `Wp.lean` changed and how many statements; what
   one instruction under a bill costs in fuel and in proof; where the counts live; what the
   wait's rule gives for Q6; what does not work and why; what the switch of xv6's proofs
   would have to do.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.
- The hypothesis this task tests: with `swp` parametric in the thread and its bill, no
  statement of an event rule, a stage specification or an instruction rule changes, and an
  instruction under a bill is one schema at a bill plus the existing execute-stage fact.
  It is refuted by each statement that had to change and each rule that had to be proved a
  second time; list them.  A clear refutation with its reason is a result.

## Rules

- This is an experiment on your branch.  The integrator merges it only after the owner has
  read the note.  Work under `toy/` and the notes directory only; never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Another prover is designing the power thread's rule and does not touch `Wp.lean`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the answer to Q3 and Q4 in two sentences; the numbers; what was refuted; the
three rules' statements; what is left.
