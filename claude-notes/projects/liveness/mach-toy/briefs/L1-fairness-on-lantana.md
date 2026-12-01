# Task L1: `MachCSL/Liveness/Fairness.lean` on Lantana's theory

You re-implement the first file of xv6's liveness directory on Lantana's theory of fairness
and trace properties, and delete xv6's own copy of that theory.  It is the first task of
stage L of lane `mach-toy`.

The owner's rule, 2026-12-01: Lantana is the theory of fairness and trace properties that
xv6's verification builds on.  xv6 keeps no theory of its own, and no bridge between two
theories: where Lantana has a notion, xv6 uses it.

Read first, in this order:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/liveness-on-lantana-map.md`: what is duplicate,
   what is restated, what Lantana lacks, and the stuck-thread mismatch.
3. `claude-notes/projects/liveness/lantana-fairness/MAP-fairness-theory.md`: the older map of
   names, to be checked against the tree.
4. Lantana, fetched at `.lake/packages/lantana`: `docs/temporal.md`, `docs/fairness.md` §1,
   `docs/program-logic.md` §1, `docs/activity.md` §1; `Lantana/Temporal/` (all of it),
   `Lantana/ProgramLogic/Configuration.lean`, `Language.lean`, `Fairness.lean`,
   `OwnedActions.lean` lines 1 to 107.  `Lantana/ToyMach/Lang.lean`, `Fairness.lean` and
   `Runs.lean` show how a machine with eras instantiates all of it.
5. `MachCSL/Liveness/FairnessTheory.lean` (to know what goes) and
   `MachCSL/Liveness/Fairness.lean` (what you rewrite); `MachCSL/Lang.lean` from line 336.

Work only in your worktree, in the main package (not in `toy/`).  Do not change a lakefile
or a manifest, and do not change Lantana (`.lake/packages/lantana` is read-only for you).

## What to produce

1. `MachCSL/Liveness/FairnessTheory.lean` deleted.
2. `MachCSL/Liveness/ForLantana.lean`, new: the general lemmas that Lantana lacks and that
   xv6 needs, in namespace `Lantana`, each with a line saying which file of Lantana it
   belongs in.  Known candidates: the response form of an action and its lemmas (xv6 states
   the Progress Axiom with it, `Fairness.lean:970`, `:1010`); weak fairness from fair
   scheduling when a grant is certain (`Thread.wf_of_certain`, used by `Dev.wf`).  Add a
   lemma here only when `Fairness.lean` needs it.  Follow Lantana's naming
   (`docs/naming.md`).  Nothing specific to MachCSL goes into this file.
3. `MachCSL/Liveness/Fairness.lean`, rewritten:
   - **The instance.**  A `Lantana.Crash` instance for MachCSL's language: a hart or a
     device thread is crashed when its generation is not live (`¬ threadLive g gen`), the
     power thread always.  With it, `Lantana.Cfg.Active i c` says what `liveAt i c` said.
     Remove `liveAt` and use `Cfg.Active`; prove the characterisation once (active iff the
     thread is a hart or a device thread of a live generation).
   - **Steps and runs.**  Remove `Cfg`, `Step` and the `Pool` instance: the configurations
     are `Lantana.Cfg Expr GState`, a thread's real step is `Lantana.ThreadStep`, and a run
     is a `Lantana.Trace` that satisfies `Lantana.isBehavior`.  In Lantana a stuck thread
     stutters, and a hart can be stuck (`hartStep` at a Sail error is `False`).  State a
     step-level fact on `ThreadStep`.  State a run-level fact so that it is true of
     Lantana's behaviours: a monotonicity fact holds across a stutter as it is; a fact that
     needs a real step takes `Cfg.NotStuck` at the positions concerned, or has a stutter
     case.  If Lantana has no name for "a real step of thread `i` with some events", use
     `∃ es, ThreadStep i c es c'` and say so in your report; do not define a new step
     relation.
   - **Eras, the store order and the floors, the threads' shapes** (§2 to §4 today): xv6's
     own facts, restated in that vocabulary.  Their content does not change.
   - **The actions** (§5 today).  Each family keeps its enabling condition and its grant as
     they are, up to the vocabulary, and becomes a `Lantana.Fairness.Action`.  Its strong
     fairness is `Action.strongFair`, its own view `Action.own`, and the lemmas about it
     are instances of Lantana's (`OwnGrant`, `persists_of_stable`,
     `strongFair_iff_own_holds`, the counters).  Keep an instantiation only if a later file
     or the audit's list uses it and it is more than one application of a Lantana lemma;
     otherwise drop it and let the user apply Lantana's lemma.  Fair scheduling (5.7) is
     Lantana's `fairScheduling`; keep only xv6's own facts about it (the power thread is
     never active; activity is stable, persists and is convex along a run).
   - Keep xv6's root namespace `Fairness` and its sub-namespaces (`Era`, `Mem`, `Tick`,
     `Arm`, `Fresh`, `Hart`, `Dev`, `Dma`, `Sched`).  Do not write `open Lantana` at the
     top of the file: name Lantana's declarations in full or open them selectively, so that
     `Fairness.X` never becomes ambiguous.
4. `MachCSL.lean`: the import of `FairnessTheory` removed.  The four later files
   (`Cycle`, `Gates`, `DiskProtocol`, `Spec`) still use the old theory; remove their imports
   too, with a comment that tasks L2 and L3 restore them.  Leave those four files as they
   are.
5. `claude-notes/projects/liveness/mach-toy/briefs/L1-fates.md`: a table with one row per
   declaration of the old `Fairness.lean` and its fate: kept (new name if renamed), restated
   (how), or dropped as an instance of a named Lantana lemma.  The audit's list
   (`tools/audit/liveness.txt`) is updated from it later; do not edit that list.

## Accepted when

- `LEAN_NUM_THREADS=4 lake build MachCSL` is green.
- `grep -rn "FairnessTheory" MachCSL/Liveness/Fairness.lean MachCSL/Liveness/ForLantana.lean
  MachCSL.lean` finds nothing but prose.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: `Fairness.lean`'s content can be stated on Lantana's
  theory with no general lemma beyond the response forms and weak fairness from a certain
  grant.  It is refuted by each further general lemma you need; put it in `ForLantana.lean`
  and name it in your report.

## Report

Your branch; what you changed; what builds; the general lemmas in `ForLantana.lean`; the
declarations you dropped, in one line each or by pointing at `L1-fates.md`; every place
where a statement had to change in content and not only in vocabulary; what is left.
