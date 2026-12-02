# Task P1a: the era's group in the base

You make the changes to the replaced files of the base that task P0's statements rest on,
so that the definitions `toy/MachCSL/PowerSpec.lean` states under primed names become the
base's own, and you prove the first of the five statements: the forking device step.  The
power-on, the cut and adequacy are the next tasks, and they start from your result.  It is
part of stage M1 of lane `mach-toy`.

Terms.  An *era* is the time from a power-on to the next cut; its threads share a
generation.  A *group* is the set of threads one step crashes together; here an era's
threads.  Its *members* are the threads whose nodes the group's registry holds.  The
*outer half* of the record of the members is the half the registry does not hold; whoever
holds it may add a member or crash the group.  A *stand-in* is a definition of
`PowerSpec.lean` under a primed name that replaces a definition of a replaced file.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `briefs/P0-design.md`, above all "The changes to the replaced files" and the risks, and
   `toy/MachCSL/PowerSpec.lean`.
3. The log's entry for the merge of the base (`log.md`, 2026-12-02) and
   `briefs/C2c-report.md`: what `WpDev.lean` is now, and where the forked threads' nodes
   are dropped.

## Where you start

Merge the lane's branch into your worktree: `git merge agent/mach-toy`.  It holds the base
with task C2c's `WpDev.lean` and `WpDevDisk.lean`, the toy's twelve thread proofs, and task
P0's two files.  Then run `toy/tools/relink.sh`; it must print `289 linked, 6 replaced,
8 new`.

## What to produce

1. **`toy/MachCSL/Resources.lean`**, the changes of the design note's table: the era's
   names with its registry's names; the cameras and the name of the power mirror in the
   record and in `MachGpreS`; the state interpretation with the conjunct for the eras'
   groups; after the state interpretation, the readings, the client's class for the
   groups, the era's `Spec`, the eras' always formula; the certificate with the registry;
   the ambient class carrying the group, moved below.  The names lose their primes.
2. **The base lemmas frame the new conjunct**, with their statements unchanged:
   `lwp_hart_step`, `wp_dead` and `wpHartAt_lift_gen` in `Wp.lean`; the model updates of
   `Bills.lean`; `HartCustody.lean`; the device's in `WpDev.lean` and `WpDevDisk.lean`.
   State once, as lemmas, that a step of a hart or of a device thread that forks nothing
   keeps the pool's generations and the threads of each generation, and that a fork appends
   exactly the new thread's id.
3. **The forking device step** as a base lemma of its own in `WpDev.lean`, proved.  It is
   `DevForkRule`, with one refinement.  The forking thread must be able to make a promise
   under the new thread within the fork's step, so that a link that says "the new task's
   promise is pending" holds from the task's first moment (`HANDOFF.md` §12, "Promises made
   by a thread at its first step").  So, after the step, in a model update at the full
   mask, the caller is handed the new thread's children's record and half of the record of
   its bill, and gives back half of the record at a bill of its choice with the new
   thread's weakest precondition at that bill, as `forkedWPs` does for a power-on.  The
   form at the empty bill is a corollary.  `wpDevAt_lift_gen` then covers the programs that
   are not at a fork and hands its caller no node.  The rules that fork keep their
   statements and derive from the new lemma; the comment at the dropped nodes goes.
4. **`toy/MachCSL/PowerSpec.lean`** without the stand-ins: the weakest preconditions at a
   generation and an era (`hartWPAt`, `devWPAt`), with `wpHartAt` and `wpDevAt` as their
   ambient cases, by definition or by a lemma; what a power-on hands the client; the hooks;
   and the four statements that are left (`PowerOnRule`, `PowerCutRule`, `PowerRule`,
   `PowerAdequacy`), on the base's own definitions, still definitions in `Prop`, with
   `powerRule_of_on_cut` proved.  If a statement must change against P0's, say what and
   why in your report; do not weaken one silently.
5. **The measure**: the command under "Accepted when" builds every linked module below the
   power thread's rule.  Report how many linked modules re-check unchanged and whether any
   toy proof changed.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Ledger +MachCSL.WpDevDisk
  +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.PowerSpec` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  `Resources.lean` inherits one from the main tree
  (`set_option synthInstance.checkSynthOrder false in`, on `MachGS.mem`); say whether the
  move of the ambient class keeps it, drops it or needs another.
- The hypothesis this task tests: the era's group enters the base with no change to the
  statement of any definition or theorem that a linked file or one of the toy's files
  `Kernel`, `RulesCheck`, `Devices`, `Disk`, `Flag`, `Harts`, `Spec` uses.  It is refuted
  by each statement that had to change and each linked file that no longer builds; list
  them with the reason.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Another prover is changing `swp` and the proofs below it in `toy/MachCSL/Wp.lean`, on its
  own branch (task D2).  Keep your changes to that file above the section "Sub-computation
  WPs", so that the two branches merge.
- `toy/MachToy/Boot.lean`, `Slots.lean` and `Safe.lean` are out of the library's root and
  do not build until the power thread's rule is proved; leave them as they are.
- A change to `Resources.lean` rebuilds everything above it: about 8 minutes of wall time
  at 4 threads.  Batch your edits and use the lean-lsp tools on the file between builds.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; another prover is building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what changed in each replaced file, in lines added and removed; the fork
lemma's statement in full; the statements of `PowerSpec.lean` that differ from P0's; the
measure; what was refuted; what the next tasks (the power-on, the cut, adequacy) need to
know.
