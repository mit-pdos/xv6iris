# Task P1b: the power thread's rule and adequacy, proved

You prove the four statements of `toy/MachCSL/PowerSpec.lean`: the power-on, the cut, the
power thread's rule, and adequacy.  With them the base of MachCSL is whole on Lantana, and
the toy's first item can be closed.  It is the last base task of stage M1 of lane
`mach-toy`.

Terms.  An *era* is the time from a power-on to the next cut.  The *late lifting lemma* is
Lantana's `lwp_lift_step_gen_si_late_owned`, which returns the state interpretation before
its model update.  The *power mirror* is the ghost variable over the generation and the
power bit (`powerVar`).  *Stage 2* of adequacy is the theorem that builds the fixed record
from the pre-instance `MachGpreS` and takes the client's slots and hooks as parameters;
the main tree's is `riscvPowerAdequacy`.

Read first: `claude-notes/projects/liveness/WRITING.md`; your own report on P1a ("What the
next tasks need to know"); the main tree's `MachCSL/Power.lean` and `MachCSL/Adequacy.lean`,
which the two files you write replace.

## Where you start

Your branch is merged into the lane's branch.  Merge the lane's branch back first:
`git merge agent/mach-toy` (notes only beyond your work).

## Two milestones

Commit each when it is green; go on to the second without waiting for a review.

**The rule.**  `toy/MachCSL/Power.lean`, a regular file in place of the link (add it to
`toy/REPLACED` and run `toy/tools/relink.sh`).
1. Everything of the main tree's file that the rule and a client need, with its names and
   statements: the allocation lemmas, `powerBootRes`, `memCells`, `powerEv`, `powerYield`,
   `MachGS.ofEra` (now with the registry's names and the group), `wpLoop_ofEra`.  The
   definitions that `PowerSpec.lean` restates under primed names become these; the primes
   go.
2. The power-on and the cut proved, at the statements `PowerOnRule` and `PowerCutRule`,
   and the power thread's rule from them, at `PowerRule`.  The lemma your report names as
   missing (with the power off, the threads a power-on forks are exactly the next ids) is
   part of this.
3. A corollary for a client that makes no promise, with the boot premise in the main
   tree's form: from the boot resources, the forked threads' weakest preconditions in the
   uniform forms (`wpHart` at the cycle boundary and `wpDev` of the roots, at an era), with
   no registry and no bill in sight.  The toy's boot client of task T1d
   (`toy/MachToy/Boot.lean`, `toyBoot`) and xv6's at the switch should apply to it with
   the change of names only.  Say what in `toyBoot`'s statement would have to change.

**Adequacy.**  `toy/MachCSL/Adequacy.lean`, a regular file in place of the link.
4. The core proved, at the statement `PowerAdequacy`, from Lantana's
   `lwp_adequacy_temporal_notStuck_si_late`.
5. Stage 2 on Lantana: the main tree's `riscvPowerAdequacy` with its parameters and hooks
   as they are, plus the client's group; in place of the final observation `phi` and
   `Hphi`, the trace specification and the client's global formula; its conclusion is the
   core's: the run satisfies the client's trace property and no thread is ever stuck.
   Give also the form for a client with no promise and no trace claim, whose conclusion is
   "no thread is ever stuck" alone, on the corollary of item 3.
6. The helpers of the main tree's stage 3 (`obsPredAt` and its lemmas, `backId`,
   `powerHook_emp` and their neighbours) with their statements, so that a client's slots
   written against them carry over.

When both are proved, `PowerSpec.lean` is no longer needed as a file of statements: fold
what is left of it into the two files and delete it, or keep it as a short index of the
base's top statements that only quotes them.  Say which you did.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger +MachCSL.WpDevDisk
  +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.Power +MachCSL.Adequacy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  A raised heartbeat or recursion limit is reported with its place and value.
- `#print axioms` of the four theorems shows only `propext`, `Classical.choice`,
  `Quot.sound` and `bv_decide` certificates of the linked files.  Report what it prints.
- The hypothesis this task tests: the four statements are provable as P1a left them.  It
  is refuted by each statement that had to change; say what changed and why, and state
  the changed form in full in your report.  A statement that got stronger for the client
  counts too.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Two other lines of work stand on the base.  Stage M2's next task will change the
  ledger's entry and the counts a hart holds (the ledger will hold the count of the
  assumption `hart i` with a witness of it), and the definition of `wpHartAt` (it will
  carry floor receipts).  So reach the ledger only through `ledger_append` and its
  neighbours, and the threads' weakest preconditions only through `hartWPAt`, `devWPAt`
  and the uniform forms; do not unfold them where a lemma will do.  Stage M5's line works
  on the disk's device proofs and does not touch the base.
- `toy/MachToy/Boot.lean`, `Slots.lean` and `Safe.lean` stay as they are; the next task
  ports them.
- A change to `Resources.lean` rebuilds everything above it.  You should not need one; if
  you do, batch it and say why.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch and the two milestone commits; the statements of the four theorems, of the
no-promise corollary and of stage 2 in full; what `#print axioms` prints; what was
refuted; the sizes of the two files against the main tree's; what the toy's client (its
group with no tag, its boot hook, item 1 from stage 2) needs to know.
