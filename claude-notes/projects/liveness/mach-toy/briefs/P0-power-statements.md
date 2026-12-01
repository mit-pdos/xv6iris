# Task P0: the power thread on the crash registry, as statements

You design the last part of MachCSL's base on Lantana and state it in Lean without proving
it: the rule of the power thread (the power-on and the cut), with each era a group of
Lantana's crash registry, and adequacy.  The owner reads these statements before their
proofs are built, so the deliverable is a set of definitions and statements that
typecheck, and a short design note.

Terms.  An *era* is the time from a power-on to the next cut; its threads share a
generation.  A *promise* is an obligation with an until, made through the crash registry.
The registry of a *group* of threads holds the threads' *nodes* and what a crash needs to
discharge every pending promise of the group; its *link* is a resource that ties the
registered promises to the state; its *members* are the threads whose nodes it holds.  The
*killer* is the thread whose step crashes the group: here the power thread, at a cut.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments, docstrings and the note.
2. `claude-notes/projects/liveness/mach-toy/plan.md` and `log.md` (the entries for C2b and
   R2, and "Q5" in `HANDOFF.md` §5.2).
3. Lantana at `.lake/packages/lantana`: `docs/crash-registry.md`, whole; `docs/toymach.md`
   §3.2, §4.1, §4.2 and §7; `docs/program-logic.md` §3 on the late lifting lemma;
   `docs/adequacy.md` §5 to §7.  Then the two clients of the registry:
   `Lantana/ToyMach/EraRegistry.lean`, `EraCut.lean`, `Programs.lean`, `World.lean` (fixed
   members, the killer holds their record), and `LantanaTest/CrashGroup/` (members that come
   and go, their record in an invariant with a branch for the dead group).
4. `claude-notes/projects/liveness/lantana-machine/CHECKPOINT-M5.md` and `FINDINGS.md` §3
   and §4.
5. The main tree's `MachCSL/Power.lean` (`powerBootRes`, `wp_power` and its hooks) and
   `MachCSL/Adequacy.lean` to line 480 (`adeqBirth`, `powerAdequacyCore`,
   `riscvPowerAdequacy`).
6. The base so far, on the branch you merge (below): `toy/MachCSL/Resources.lean`,
   `Wp.lean`, `Bills.lean`, `Ledger.lean`, and `briefs/C2b-report.md`.

## Where you start

Merge the base so far into your worktree first: `git merge agent/sub-agent-a913cecf043fb288a`
(tasks C1, C2a, C2b; conflicts only in `toy/REPLACED`, keep every line; then run
`toy/tools/relink.sh`).  Another prover is replacing `toy/MachCSL/WpDev.lean` on the same
base; do not touch that file, and state what you need of a device thread's weakest
precondition by the names the hart's has (`wpDevAt i c B d tid m`, `wpDev d tid m`).

## The design direction, to confirm or correct

Each point is the integrator's proposal.  Check it against the registry's rules; where it
does not work, say why and propose the nearest thing that does.

1. **The client's group is a slot of the fixed ghost-state record.**  As the record already
   carries the client's trace predicate and crash predicate, it carries the type of the
   client's tags and, for each generation, the group's `CrashRegistry.Spec`.  The dead state
   of era `g`'s group is `genDead g`.
2. **The era's registry is part of the era's certificate.**  The names of the era's
   registry sit in the era's record of ghost names, and the persistent certificate that
   every thread of the era carries (`genCert`) includes the registry.  So every thread
   reaches its era's registry, and a rule of the base may open it without a new premise in
   its statement.
3. **Members come and go.**  A device may fork a task during an era, and the cut must hand
   in the node of every thread it crashes.  So the outer half of the members' record sits in
   an invariant of the era with a branch for the dead group, and the state interpretation
   mirrors the set of the era's threads: every thread of the pool that belongs to the live
   generation is a member.  A fork adds the forked task to both, inside the base lemma for a
   forking step.
4. **The power-on** is one step on the late lifting lemma.  It allocates the era's ghost
   state as today, gives the ledger the forked threads' bills, takes their counts out of
   it, starts the era's registry with the forked threads' nodes, lets the client make its
   first promises under the forked threads, registers, and hands the client what
   `powerBootRes` hands today.  The client owes the forked threads' weakest preconditions
   at their thread ids, counts and bills.  The client's promises are a parameter, as `Hboot`
   is today.
5. **The cut** is `crash_open` before the step and `crash_close_si` after it, with
   `genDead g` as the fact that meets every goal.
6. **The hooks of xv6 stay** where Lantana does not replace them: the crash predicate's
   projection and swap, the user-boundary permits.  The trace hook's job, moving the
   client's half of the history at a power event, stays too; the run's whole trace as a
   constant is gone.
7. **Adequacy** is one theorem from Lantana's `lwp_adequacy_temporal_notStuck_si_late`: the
   initial state interpretation with the ledger of the pool `[Expr.power]`, the counts of
   every declared assumption, and the client's global formula.

## What to produce

1. `toy/MachCSL/PowerSpec.lean`, new: the definitions the statements need (the era's
   group as slots, the members' invariant, the mirror of the era's threads, the certificate
   with the registry) and the statements, each as a definition in `Prop` with a docstring:
   the power-on, the cut, the rule of the power thread that loops over the two, the base
   lemma for a forking device step as it must become, and adequacy.  Everything must
   typecheck.  Prove nothing but small lemmas you need to state the rest.
   If a definition has to change a replaced file of the base (the record's slots, the
   certificate, the state interpretation), do not edit that file: state the new definition
   in your file under a primed name and say which definition it replaces.
2. `briefs/P0-design.md`: for each of the seven points, confirmed or corrected, in a few
   sentences; the list of changes to the replaced files; what the toy's client must supply
   for item 1 of its theorem (no promise at all) and later for its three kinds of promise;
   the risks you see, in order.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.PowerSpec` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- Every statement has a docstring that says it in words a reader can check against the
  Lean.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Your file must not import Iris-Lean's weakest precondition, lifting or adequacy, nor
  `MachCSL.WpDev`, `MachCSL.Power` or `MachCSL.Adequacy`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; each of the seven points, confirmed or corrected, in one line; the statements
by name; the changes the replaced files need; the first risk.
