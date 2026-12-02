# Task M2c: the `ld` instruction with a wait

You prove the instruction rule that a hart uses to wait on the visibility of a store: a
plain load of a shared word that names a fairness witness, and hands its continuation
either the fact that the load read at or past the store, or the witness's credit.  Its
statement exists (`LdWaitAt`, `toy/MachCSL/WpAt.lean`); the leaf at the level of the
memory event exists (`swp_memRead_wit`, `toy/MachCSL/WpAtThread.lean`).  What is missing
is the path between them, and the toy's use of the rule at the flag.  It is a task of
stage M2 of lane `mach-toy`.

Terms.  A plain load reads at a *view*, a position of the store order between the hart's
*floor* for the bytes and the top; it may so read a value older than a store that has
happened.  The *visibility assumption* `fresh i t a` says that hart `i`, loading byte `a`
infinitely often after the store at position `t`, infinitely often reads at or past `t`.
A *fairness witness* of it, allocated at a count `e`, is the handle by which the hart
waits: a load that is refused (it read before `t`) gives the witness a *credit*, which
pays for the lap; a load that is granted read at or past `t`.  `swp` is the weakest
precondition of a sub-computation of a hart's cycle, at the thread of the ambient
instance (`threadId`) and at any bill.  A *cycle schema at a bill* turns an instruction's
execute-stage fact into the instruction's rule for a hart that owes obligations.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `briefs/D2-design.md` ("What the wait's rule gives"), `briefs/M2a-report.md` and
   `briefs/M2b-report.md` ("What the next task and the toy's hart proofs need to know").
3. `toy/MachCSL/WpAtThread.lean` (`swp_memRead_wit`) and `toy/MachCSL/WpAt.lean`
   (`wpLoopIn_m_base`, its wrappers, `wpIn_m_ld_auv`, `LdWaitAt`, `wpIn_m_branchz_obl`,
   the lap's fuel).
4. The path of the load without a wait, which is the model: in
   `toy/MachCSL/WpMmodeShared.lean`, the accessor `readAUv`, the leaf
   `swp_sail_mem_read_plain_auv`, the stage `swp_checked_mem_read_load8_M_auv`,
   `execSpec_ld_auv` and `wp_m_ld_auv`; and the tactic `swp_run` (`MachCSL/Tactics.lean`).
5. `toy/MachToy/Flag.lean`: the flag's invariant, the record `flagRec` of the store's
   position, and `flag_spin`, the accessor of the secondaries' load.
6. Lantana's ToyMach, for the wait as a proof uses it: `Lantana/ToyMach/Wait.lean` and
   `spin_wait_inv` in `Harts.lean`.

## What to produce

New files under `toy/MachCSL/` for the rule and under `toy/MachToy/` for its use.

1. **The leaf at the Sail primitive with a witness**, beside
   `swp_sail_mem_read_plain_auv`: the plain read of `n` bytes through `readAUv`, naming a
   witness of `fresh threadId t aw` for a byte `aw` of the footprint and a store `t` that
   exists.
2. **The stage and the execute-stage fact**: the main tree's scripts for the 8-byte load
   run again with the leaf of item 1; `execSpec…` as a statement of its own.
3. **The rule**: `LdWaitAt` as a theorem, by the cycle schema at a bill.  Its refused case
   is `Fair.cred kw 1 ∨ Fair.granted (fresh threadId t aw) (e + 1)`.  The second disjunct
   is a grant that happened before this load.  A later task makes the base keep a receipt
   of the hart's floor at every grant, and then that disjunct contradicts the refusal.
   State and prove now the lemma that will do it: from the floor's receipt for `aw` at or
   past `t`, a load of `aw` reads at or past `t`; and say exactly what the base must hand
   the leaf for the disjunct to go.
4. **The toy's use**: the secondary's load of the flag with a wait, as one lemma on the
   flag's invariant and the rule: with the store recorded at `t` (`flagRec`), the load
   either reads 1, and the hart holds a receipt of its floor at or past `t`, or it reads 0
   and the continuation holds the credit (or the stale grant, until item 3's lemma can
   remove it).  State it so that the secondary's second phase is this lemma and the
   branch, lap after lap.
5. If it costs little, the same rule for the halfword load (`lhu`), which the primary's
   poll of the disk will need when it waits there; otherwise say what it would take.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules
  (`+MachCSL.<name>`) is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  The neighbours raise `maxHeartbeats` and `maxRecDepth` on the stage lemmas; you may do
  the same where a neighbour does, and you report each place and value.
- The hypothesis this task tests: with the thread in the ambient instance, the scripts of
  the load without a wait run again with the new leaf and need no other change.  It is
  refuted by each script that needed a different proof and each lemma of an existing file
  that had to change; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Another prover is changing the base on the line of stage M2: `toy/MachCSL/Ledger.lean`,
  `Bills.lean`, the base lemmas of `Wp.lean` above "Sub-computation WPs", `WpDev.lean`,
  `Power.lean`, `Adequacy.lean`.  Do not touch them, and do not change `WpAt.lean` or
  `WpAtThread.lean` beyond turning `LdWaitAt` into its theorem; put new material in new
  files.  Every rule at a bill that is not empty takes `retriesPaid B cpu` until that
  line lands; keep it as a premise.
- A third prover is building the toy's group and the link (`toy/MachToy/Group.lean`).
  Your lemma on the flag needs the flag's invariant and record only.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the statements of the leaf, the execute-stage fact, the rule and the toy's
lemma in full; the options raised; what was refuted; what the base must hand the leaf for
the stale-grant disjunct to go; what the secondary's proof needs beyond this.
