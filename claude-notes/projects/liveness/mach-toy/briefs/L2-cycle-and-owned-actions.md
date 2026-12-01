# Task L2: `Cycle.lean` on Lantana, and MachCSL's declared assumptions as actions owned by threads

You move the second file of xv6's liveness directory onto Lantana and declare MachCSL's five
families of fairness assumptions to Lantana, as actions owned by threads.  The declaration
is on the lane's critical path: Lantana's weakest precondition takes it as an instance, and
the move of MachCSL's base onto that weakest precondition waits for it.

The owner's rule, 2026-12-01: Lantana is the theory of fairness and trace properties that
xv6's verification builds on.  xv6 keeps no theory of its own, and no bridge.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/liveness-on-lantana-map.md`, and
   `briefs/L1-fates.md` with the header of the new `MachCSL/Liveness/Fairness.lean`: how
   task L1 restated the first file, and which vocabulary it settled.
3. Lantana at `.lake/packages/lantana`: `docs/fairness.md` §1 ("Actions owned by threads")
   and §4; `Lantana/ProgramLogic/OwnedActions.lean` lines 1 to 107 (the class
   `Fairness.OwnedActions`, its two laws, `toAssumptions`, `hold_of_strongFair`,
   `grantsOnly_move`); `Lantana/ToyMach/Fairness.lean` (a machine's declaration, with the
   move of each kind of step).
4. `MachCSL/Liveness/Idx.lean` (the index `Fairness.Idx` and `Idx.owner`),
   `MachCSL/Liveness/Cycle.lean` (what you rewrite), `MachCSL/Liveness/Spec.lean` §4 (the
   declared arms).

Work in the main package, not in `toy/`.  Do not change a lakefile, a manifest or Lantana.
`MachCSL.lean` does not import the liveness files (a name clash between Lantana and
Iris-Lean, explained in its comment and in `lakefile.toml`); build your files as module
targets, for example `LEAN_NUM_THREADS=4 lake build MachCSL.Liveness.Cycle`.  The
integrator adds them to the library's `globs` at the merge.

## What to produce, in this order; commit after each

1. `MachCSL/Liveness/Cycle.lean`, re-implemented on Lantana with the vocabulary of the new
   `Fairness.lean`.  Its content is xv6's own (what each step does, cycles, what a hit and a
   miss are, the `X.changes` lemmas) and does not change.  Drop the six sole-owner lemmas of
   3.6: Lantana's law `grant_changes` takes their place.  A run-level fact is stated so that
   it is true of Lantana's behaviours, in which a stuck thread stutters: with a stutter
   case, or with `Lantana.Cfg.NotStuck` at the positions concerned; say which you chose for
   each.  If §5 needs strong fairness from the response form, add that lemma to
   `MachCSL/Liveness/ForLantana.lean`, where the response form already is.
2. `MachCSL/Liveness/Arms.lean`, new: the declared device arms, moved out of `Spec.lean` §4
   (`ArmDecl`, the PLIC's inner nodes, `declaredArms`, and the lemmas about them that do not
   speak of runs).  Leave `Spec.lean` as it is; task L3 rewrites it.
3. `MachCSL/Liveness/Owned.lean`, new: the instance
   `Lantana.Fairness.OwnedActions Fairness.Idx Expr GState`.
   - `owner` is `Fairness.Idx.owner`, by `rfl`: the ledger of the base is stated with it.
   - `action`: `tick i` is `Tick.action i`; `fresh i t a` is `Fresh.action i t a`; `hart i`
     is `Hart.action i`; `dma i tid` is `Dma.action i .virtio tid`; `arm i k` is the action
     of the `k`-th declared arm for the thread at `i`, and for `k` past the list's end the
     action that is never enabled and never granted.
   - The two laws, from the families' `ownGrant` and `changes` lemmas.
   - Then the facts every proof of a step will want, as ToyMach has them: for each kind of
     step of a hart and of a device thread, which assumptions it attempts and which it
     grants (the move), stated with `Fairness.Assumptions.move`.  At least: a step of a
     thread that is not active grants nothing; a hart's event that is no memory access and
     no cycle boundary grants nothing; the cycle boundary's move on `tick`; a plain load's
     move on `fresh` (granted up to the view it reads at, refused above); a store's or an
     exclusive read's move on `hart`; a device root's `choose` on `arm`; the power thread's
     steps grant nothing.  If a move needs more than a day, state what you have and stop.

Report to the integrator as soon as item 3's instance (with its two laws) builds, even if
the moves are not done: the base waits for the instance.  Then continue with the moves.

## Accepted when

- `LEAN_NUM_THREADS=4 lake build MachCSL.Liveness.Cycle MachCSL.Liveness.Arms
  MachCSL.Liveness.Owned` is green, and `lake build MachCSL` still is.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: MachCSL's five families satisfy the two laws of
  `OwnedActions` with the facts `Cycle.lean` already proves.  It is refuted if a law needs
  a new fact about the machine; then say which family and which fact.

## Rules

- Keep xv6's root namespace `Fairness`; do not write `open Lantana` at the top of a file.
- If you add or delete a file under `MachCSL/`, run `toy/tools/relink.sh` and commit the
  changed links.
- Extend `briefs/L1-fates.md` with a section for `Cycle.lean`, or write `briefs/L2-fates.md`
  in the same form.  Do not edit `tools/audit/liveness.txt`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what builds; the instance and where each law comes from; the moves you proved,
by name; every statement whose content changed; lemmas added to `ForLantana.lean`; what is
left.
