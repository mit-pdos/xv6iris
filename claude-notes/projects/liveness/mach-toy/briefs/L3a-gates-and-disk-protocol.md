# Task L3a: `Gates.lean` and `DiskProtocol.lean` on Lantana's theory

You move the two disk files of xv6's liveness directory onto Lantana's theory of fairness
and trace properties.  Their content is xv6's own: what the disk's programs and gates do,
and the facts of its protocol along a run.  Only the vocabulary for steps, runs and fairness
changes.  It is part of stage L of lane `mach-toy`, and it runs beside task L2, which moves
`Cycle.lean`.

The owner's rule, 2026-12-01: Lantana is the theory of fairness and trace properties that
xv6's verification builds on.  xv6 keeps no theory of its own, and no bridge.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/liveness-on-lantana-map.md` (the rows for
   `Gates.lean` and `DiskProtocol.lean`, and the stuck-thread section), and
   `briefs/L1-fates.md`.
3. The new `MachCSL/Liveness/Fairness.lean`, whole: it is the precedent.  Note how it states
   a step (`∃ es, Lantana.ThreadStep i c es c'`), a run (a `Lantana.Trace` with
   `Lantana.isBehavior`, facts taking `τ.pos ≤ n` and handling a stuck thread's stutter),
   activity (`Lantana.Cfg.Active`), an action and its `ownGrant`, `stable`, `persists`, and
   what it dropped as an instance of a Lantana lemma.  `MachCSL/Liveness/ForLantana.lean`
   holds the general lemmas Lantana lacks.
4. Lantana at `.lake/packages/lantana`: `docs/temporal.md`, `Lantana/Temporal/Fairness/`
   (`Action.lean`, `OwnView.lean`, `Scheduling.lean`), `Lantana/Temporal/LeadsTo.lean`.
5. `MachCSL/Liveness/Gates.lean` and `MachCSL/Liveness/DiskProtocol.lean`, which still use
   the deleted theory (`MachCSL/Liveness/FairnessTheory.lean` is gone; `git show
   e05287966:MachCSL/Liveness/FairnessTheory.lean` prints it if you need a definition).

Work in the main package, not in `toy/`.  Do not change a lakefile, a manifest or Lantana.
`MachCSL.lean` does not import the liveness files; build yours as module targets.

## What to produce

1. `MachCSL/Liveness/Gates.lean` on Lantana.  The step effects, the programs, the disk's
   guards, fields and latch are xv6's own and keep their content.  The gates' fairness items
   (`SF`, `certain`, the `*_persists` and `*_sf` groups) become instances of Lantana's
   lemmas; keep one only if a later file uses it and it is more than one application.
2. `MachCSL/Liveness/DiskProtocol.lean` on Lantana.  Its 21 theorems that take `PoolRun σ`
   are restated on behaviours.  Say for each run-level fact whether it handles a stutter in
   its proof or takes `Lantana.Cfg.NotStuck`.
3. `briefs/L3a-fates.md`: the fate of every declaration of the two files, in the form of
   `briefs/L1-fates.md`.
4. A general lemma that Lantana lacks goes into `MachCSL/Liveness/ForLantana.lean`, at the
   end, under its own heading, with a line saying which file of Lantana it belongs in.
   Another prover may add to that file at the same time; keep your addition in one block.

`Gates.lean` imports `Fairness.lean` only.  If a fact needs something of `Cycle.lean`, which
task L2 is rewriting, do not copy it: stop at that fact, leave it out with a note, and
report it.

## Accepted when

- `LEAN_NUM_THREADS=4 lake build MachCSL.Liveness.Gates MachCSL.Liveness.DiskProtocol` is
  green, and `lake build MachCSL` still is.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: the two files change in vocabulary only.  It is refuted
  by each statement whose content must change; list them with the reason.

## Rules

- Keep xv6's root namespace `Fairness` and its sub-namespaces; do not write `open Lantana`
  at the top of a file.
- A file of `MachCSL/Liveness/` must not import `MachCSL.Resources`, `MachCSL.Wp` or
  anything else that imports Iris-Lean's weakest precondition: it clashes with Lantana's
  language file on one name.
- Do not edit `Cycle.lean`, `Spec.lean`, `Fairness.lean`, `Idx.lean` or
  `tools/audit/liveness.txt`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, `Gates.lean` first, with clear messages that end in the
  line `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what builds; the declarations dropped, by pointing at the fates file; every
statement whose content changed; the lemmas added to `ForLantana.lean`; what is left.
