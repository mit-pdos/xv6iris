# Task H2: the driver's two rules and the primary's driver code

You bring the line of stage M5 onto the lane's current base, prove the two machine-mode
rules the disk's driver lacks, and prove the primary hart safe through the driver's code:
the six stores, the poll, the third byte and the halt.  After it the toy library builds
again on the line, with the longer kernel.  It is a task of stage M5 of lane `mach-toy`.

Terms as in your design (`briefs/D5-design.md`) and in D6's brief.  An *execute-stage
fact* is the statement of an instruction's execute stage as a sub-computation (`execSpec…`),
from which a cycle schema gives the instruction's rule.

## Three milestones

Commit each when it is green; go on without waiting for a review.

**The base.**  Merge the lane's branch into the line: `git merge agent/mach-toy`.  It
brings task P1a: the state interpretation has a conjunct for the eras' groups, the ambient
class `MachGS` carries the client's group, and in `toy/MachCSL/WpDev.lean` the fork is a
base lemma of its own while the rules that fork keep their statements.  Run
`toy/tools/relink.sh` and build your modules again.  The hypothesis: every proof of K2 and
D6 re-checks with no change.  Say what changed if one did not.

**The rules** (the brief `briefs/R3-word-store-and-halfword-load.md`, which you follow for
this part; it was written for another prover and is yours now).  `wp_m_sw_dev` and
`wp_m_lhu_auv`, each with its execute-stage fact as a statement of its own, in new files
under `toy/MachCSL/`.  Their accessor premises are the forms of `drvStore_au` and
`poll_au`.  `RulesCheck.lean`'s seven marks become checks against the rules.

**The driver.**  In a new file under `toy/MachToy/`:
1. The driver's lemma: the primary at `pcDisk`, with what `primary_safe` holds there after
   the flag's store, the disk's invariant `diskReqInv γ` and the stage token at 0, is safe
   to the halt.  One rule per instruction.  The poll's loop is by Löb induction; its
   fall-through arm holds `sectorDone`.  The store of the third byte takes its accessor as
   a premise of the lemma, in the form `wp_m_sb_dev` asks, with `sectorDone` at hand: the
   pinned UART of stage M3 will supply an accessor that asks for `sectorDone`, and today's
   trivial one (`uart0_thr_au`, `toy/MachToy/Devices.lean`) does not.
2. `primary_safe` in `toy/MachToy/Harts.lean` for the longer kernel: as today to the
   flag's store, then the driver's lemma with today's accessor of the first UART.  Its
   statement gains the disk's invariant and the stage token; say exactly what it gains.
   `secondary_safe` does not change.
3. State the driver's lemma and `primary_safe` so that a proof of the primary under a
   bill can reuse them: the code after the flag's store runs at the empty bill, so the
   liveness proof of stage M2 will end with "the primary at `pcDisk` is safe" as a premise
   in the uniform form (`wpLoop`), which the driver's lemma discharges.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules is green on the
  line, with the longer kernel, and `toy/MachToy.lean` imports the line's new modules
  (`Durable`, `DiskReq`, `DiskServe`, the driver's file).
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- The hypotheses: K2 and D6 re-check unchanged on P1a's base; each rule is its neighbour
  with the width changed; the driver's proof is one rule per instruction and needs no fact
  about the disk beyond the two accessors.  Each is refuted by what you had to change or
  add; list it.

## Rules

- Work in your worktree, on the M5 line, under `toy/` and the notes directory only.  Never
  edit through a link; never edit a lakefile, a manifest or Lantana.
- Other provers are changing `toy/MachCSL/Wp.lean` (the sub-computation rules and, soon,
  the base lemma), `WpAt.lean`, `Ledger.lean`, `Bills.lean`, `Power.lean` and
  `Adequacy.lean`.  Do not touch them.  `toy/MachToy/Boot.lean`, `Slots.lean` and
  `Safe.lean` stay out of the root; the boot's assembly is a later task.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch and the three milestone commits; what the merge changed in K2's and D6's
proofs; the two rules' statements and their execute-stage facts; the driver's lemma and
the new `primary_safe` in full; the options raised; what was refuted; what the tasks after
M3 (the third byte on the pinned UART, the trace predicate's clause, the boot's assembly)
need to know.
