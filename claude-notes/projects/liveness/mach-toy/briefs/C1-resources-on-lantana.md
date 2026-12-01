# Task C1: MachCSL's ghost state on Lantana's worlds (an experiment)

You replace the first file of MachCSL's base, `Resources.lean`, in the overlay, so that its
ghost-state record carries Lantana's invariants and model in place of Iris-Lean's invariant
world, and you measure how many linked files re-check unchanged.  It is the first task of
stage M1 of lane `mach-toy`, and it is an experiment: its result decides how the rest of
the base is cut.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md`: the lane, the overlay, decision 3
   ("faithful").
3. `claude-notes/projects/liveness/lantana-machine/HANDBACK-integrator.md` §3: what Lantana
   offers to proofs written against Iris-Lean.
4. Lantana at `.lake/packages/lantana`: `Lantana/BaseLogic/FUpd.lean`, `Invariants.lean`,
   `CInvariants.lean`, `LaterCredits.lean` (headers and class declarations),
   `Lantana/BaseLogic/Model/MUpd.lean` lines 30 to 60 (`ModelGpreS`, `ModelGS`),
   `Lantana/ProgramLogic/TemporalClass.lean` (`TemporalGS`),
   `Lantana/ProgramLogic/HistoryInterp.lean` (`StateInterp`),
   `Lantana/Trace/Adequacy/Temporal.lean` lines 30 to 40 (`TemporalGpreS`), and how
   `Lantana/ToyMach/Resources.lean` declares its classes and its state interpretation
   (lines 160 to 200 and 1120 to 1135).
5. `MachCSL/Resources.lean` of the main tree, whole.

## The hypothesis

MachCSL's files say `open Iris …` inside `namespace MachCSL` and use Iris-Lean's invariants
by their plain names (`inv`, `inv_acc`, `InvGS`, …).  Lantana has the same library under the
same names in namespace `Lantana`, over its own fancy update, which is registered as an
instance of Iris-Lean's update classes.  Lean resolves a plain name to a declaration of the
current namespace before it looks at opened namespaces.  So:

> If the fixed ghost-state record `MachFixedGS` carries Lantana's worlds, and namespace
> `MachCSL` holds declarations with Iris-Lean's names that stand for Lantana's, then the
> linked files below `Wp.lean` re-check with no change.

It is confirmed if `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Ctx +MachCSL.SailFree
+MachCSL.SailMem` is green with only `Resources.lean` replaced and one new file of names.
It is refuted by a linked file that fails for a reason no same-named declaration can fix.
Either result is a result: report it with the file, the line and the error.

## What to produce

To replace a linked file: delete the link under `toy/MachCSL/`, write the regular file, add
its path to `toy/REPLACED`, run `toy/tools/relink.sh`.  Never edit through a link.

1. `toy/MachCSL/Resources.lean`: a copy of the main tree's file, changed only where Lantana
   forces it.
   - The imports of Iris-Lean's invariants and weakest precondition become Lantana's, and
     `MachCSL.Liveness.Idx` is imported (the index type of MachCSL's declared fairness
     assumptions, `Fairness.Idx`).
   - `MachGpreS` no longer extends Iris-Lean's `InvGpreS`; it carries
     `Lantana.TemporalGpreS Fairness.Idx Expr GState Obs GF`, which contains Lantana's model
     and its invariant world.
   - `MachFixedGS` carries `Lantana.ModelGS Fairness.Idx GF` and
     `Lantana.TemporalGS Expr GState Obs GF` in place of `invGS`.  Make `Lantana.InvGS GF`
     reachable by instance search from `[MachFixedGS GF]`.  Every other field stays, with
     its name and type.
   - The history of observations.  Lantana hands the state interpretation the events so far,
     so the record's field `obsTotal` (the run's whole trace) goes, and `obsInterp` takes
     the state and the events so far: the events are well formed for the state (`obsWf`)
     and the machine's half of the history ghost is at them.  Keep `obsAuth`, `obsHalf`,
     `obsFrag`, `obsHistLb`, `obsInv` and their lemmas, names and statements.
   - The two Iris-Lean instances at the end of the section (`StateInterp GState Obs GF` and
     `instIrisGS`) become one `Lantana.StateInterp Expr GState Obs GF`.  For this task it is
     `powerInterp g ∗ obsInterp g es` and ignores the pool; a later task adds the ledger of
     the threads' bills.  Say so in a comment at the instance.  Do not declare
     `Lantana.LantanaGS` yet: it needs the instance of crashed threads, which another task
     is writing.
   - `MachCSL/Resources.lean:472` has `set_option synthInstance.checkSynthOrder false in`.
     Try the copy without it.  Keep it only if the file fails without it, and report which.
2. `toy/MachCSL/LantanaNames.lean`, new, imported by `Resources.lean`: inside
   `namespace MachCSL`, the declarations that make Iris-Lean's names stand for Lantana's.
   Add a name only when a linked file needs it.  Prefer the lightest form that works:
   `export Lantana (…)` if the elaborator then picks Lantana's declaration without
   ambiguity, otherwise a reducible definition or a restated theorem of the same name.
   Say for each name which form you used and why.
3. `claude-notes/projects/liveness/mach-toy/briefs/C1-report.md`:
   - the names in `LantanaNames.lean`;
   - every linked module whose imports do not reach `MachCSL.Wp` (find them from the import
     lines), with the result of building it in the overlay: re-checks, or fails with its
     cause;
   - `git diff --no-index --stat` of the main tree's `Resources.lean` against yours, and a
     list of the changes by kind;
   - what `Wp.lean` will need from this file that is not there yet.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Do not edit a file of
  the main tree's `MachCSL/`, a lakefile, a manifest or Lantana.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building.
- Do not build `+MachCSL.Wp` or anything above it: it will fail until `Wp.lean` is replaced.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; whether the hypothesis is confirmed; the counts (linked modules below `Wp.lean`
that re-check, that fail); the names you had to add; the option at line 472; what is left.
Keep it short and point at `C1-report.md` for the tables.
