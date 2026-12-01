# Task C2a: the state interpretation with the ledger, and Lantana's program-logic instance

You finish the replaced `Resources.lean` of the overlay: its state interpretation gains the
ledger of the threads' bills, and MachCSL's language and ghost state become an instance of
Lantana's program logic.  It continues task C1 and is part of stage M1 of lane `mach-toy`.

Terms.  A thread's *bill* is the set of obligations it pays for at each step.  The *ledger*
(`toy/MachCSL/Ledger.lean`, task G1) holds, for every thread of the pool, its bill and fuel
for it, and the counts of the fairness assumptions owned by threads not yet forked.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md` (decision 3, "faithful") and the log's
   entries for C1 and G1 in `log.md`.
3. Task C1's result, which is on a branch that is not merged:
   `agent/sub-agent-adc967fa18140b7e1`.  **Your first step is
   `git merge agent/sub-agent-adc967fa18140b7e1`** in your worktree.  The only conflict to
   expect is in `toy/REPLACED`, where both sides add a line; keep both.  Then read
   `briefs/C1-report.md`, above all its last section, and the replaced
   `toy/MachCSL/Resources.lean`.
4. `toy/MachCSL/Ledger.lean`, whole.
5. Lantana at `.lake/packages/lantana`: `Lantana/ToyMach/Resources.lean` lines 1115 to 1135
   (its state interpretation and its `LantanaGS` instance), `Lantana/ToyMach/Lang.lean` (the
   trivial evaluation contexts of a machine), `Lantana/ProgramLogic/WeakestPre.lean` lines
   40 to 60 (`LantanaGS`), `docs/program-logic.md` §2.1.
6. `MachCSL/Liveness/Fairness.lean` §1: the instance of crashed threads, `Fairness.instCrash`.

## What to produce

1. In `toy/MachCSL/Resources.lean`:
   - `MachGpreS` and `MachFixedGS` carry the ledger's ghost state (`LedgerGpreS`,
     `LedgerGS` of `Ledger.lean`): the camera in the first, the camera and the name in the
     second, so that `LedgerGS GF` is found from `[MachFixedGS GF]`.
   - The state interpretation is `powerInterp g ∗ obsInterp g es ∗ ledger tp`.  Update
     `stateInterp_eq`.
   - The instance `Lantana.LantanaGS Expr GState Obs Val GF`: its temporal layer is
     `MachFixedGS.temporalGS`, its state interpretation the one above, and the postcondition
     of a forked thread is `True`.  It needs the crashed threads, so the file imports
     `MachCSL.Liveness.Fairness`.
2. `toy/MachCSL/LantanaLang.lean`, new, imported by `Resources.lean`: the trivial evaluation
   contexts of MachCSL's language, an instance of Iris-Lean's `EvContext Expr Unit` whose
   `fill` is the identity, as ToyMach's.  MachCSL's threads sequence inside their Sail
   terms, so the language has no evaluation contexts of its own.
3. Check again that the linked modules below `Wp.lean` that depend on `Resources.lean`
   re-check unchanged (C1's report lists the 14), and add to `toy/MachCSL/LantanaNames.lean`
   only what a linked file needs.
4. Append a section to `briefs/C1-report.md`, "After C2a", with the diff statistics of
   `Resources.lean` against the main tree's and the list of names.

Do not start on `Wp.lean`.  Lantana's weakest precondition and its model update take
MachCSL's declared fairness assumptions as an instance, which task L2 is writing; nothing in
this task may need it.  If something does, stop there and report what.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Resources +MachCSL.Ctx +MachCSL.CtxLaws
  +MachCSL.WireInv +MachCSL.CrashPermInv +MachCSL.KMap +MachCSL.WordPointsTo
  +MachCSL.AdequacyDisk +MachCSL.Ledger` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  The inherited option on `MachGS.mem` stays as C1 left it.
- The hypothesis this task tests: the ledger and Lantana's program-logic instance enter
  `Resources.lean` without changing a statement that a linked file uses.  It is refuted by
  each linked file below `Wp.lean` that stops re-checking.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Do not edit a linked
  file, a lakefile, a manifest or Lantana.
- `lake build MachToy` fails on your branch, and that is expected: the toy's code facts
  import files above `Wp.lean`, which fail in the overlay until `Wp.lean` is replaced.  Do
  not build it, and do not build `+MachCSL.Wp` or anything above it.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what you changed; what builds; the names added; whether any statement used by
a linked file changed; what `Wp.lean` still needs.
