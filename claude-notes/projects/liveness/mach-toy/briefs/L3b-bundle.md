# Task L3b: the hypotheses of the liveness theorems, on a run with events

You state the bundle of hypotheses under which MachCSL's liveness theorems hold, on
Lantana's runs with events, and prove that it gives the two hypotheses of Lantana's adequacy
theorems.  It is the proposal for the bundle that xv6's liveness theorem will use, and the
last piece of stage L's checkpoint with the owner, who reads the definitions.

The owner's rule, 2026-12-01: Lantana is the theory of fairness and trace properties that
xv6's verification builds on.  xv6 keeps no theory of its own, and no bridge.

Terms.  A *run with events* is a `Lantana.Trace (Lantana.EventCfg Expr GState Obs)`: each
position holds a configuration and the events of the step that led to it.  The fairness
notions read the configurations only, through `τ.map EventCfg.cfg`.  The *declared
assumptions* are MachCSL's five families, the instance `Fairness.instOwnedActions`.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/liveness-on-lantana-map.md` ("What Lantana
   lacks", item 3).
3. `MachCSL/Liveness/Owned.lean` (the instance, `hold_of_strongFair`), and the new
   `MachCSL/Liveness/Fairness.lean` §1, §2 and §5.7.
4. The old bundle: `git show e05287966:MachCSL/Liveness/Spec.lean`, sections 2, 3, 6 and 7
   (`boot`, `Hyps`, the lemmas `first_step`, `ramHist`, the era-locality lemmas).  It is on
   the deleted theory; take its content, not its vocabulary.
5. Lantana at `.lake/packages/lantana`: how its toy machine states and uses the same
   hypotheses, `Lantana/ToyMach/Liveness.lean` (`toy_theorem`,
   `toy_theorem_of_strongFair`); `Lantana/ProgramLogic/Configuration.lean` (runs, events,
   `fairScheduling` on a run and on its configurations, `EventCfg.isBehavior_map`);
   `Lantana/Trace/Adequacy/Temporal.lean` and `Safety.lean` for the exact hypotheses of the
   adequacy theorems (`lwp_adequacy_temporal_notStuck_si_late` is the one the toy uses).
6. `toy/MachToy/Spec.lean`: the toy theorem's five items, `ToySpec`.

## What to produce

1. `MachCSL/Liveness/Hyps.lean`, new, in the main package, namespace `Fairness`:
   - `Hyps τ`, a structure in `Prop` on a run with events `τ`:
     the run is a behaviour; it starts at position 0, from the pool `[Expr.power]` with the
     generation 0 and the power off; it is fairly scheduled (`Lantana.fairScheduling τ`);
     every declared action is strongly fair on the run's configurations.
     Nothing of xv6 (its disk image, its MMIO discipline) goes into it; task L3c adds those
     as an extension when it rewrites `Spec.lean`.
   - The theorem that the bundle gives what Lantana's adequacy asks: fair scheduling of the
     run, and `Lantana.Fairness.Assumptions.hold` of its configurations.
   - The facts of such a run that the old file proved and later stages need, restated: the
     first step is the power-on (`first_step`); from then on every RAM byte has a history;
     a generation ends only by a cut, in the form "from a position where era `g` is live,
     eventually `g < gen` gives eventually the power is off" (ToyMach's
     `leadsTo_or_powerOff_of_leadsTo_or_gen_lt`, `Lantana/ToyMach/Runs.lean`), which turns
     a goal "or generation `g` is over" into the era form.
   - If a lemma that carries fair scheduling from a run with events to its configurations
     is needed and Lantana lacks it, put it in `MachCSL/Liveness/ForLantana.lean`, at the
     end, under its own heading.
2. In `toy/MachToy/Spec.lean`: the toy theorem's statement as a definition,
   `ToyTheorem : Prop := ∀ τ, Fairness.Hyps τ → ToySpec τ`, with a docstring.  Do not prove
   it.

## Accepted when

- `LEAN_NUM_THREADS=4 lake build MachCSL.Liveness.Hyps` and `lake build MachCSL` are green
  in the root, and `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: the bundle is four lines on Lantana's notions and
  MachCSL's declaration, and it implies both hypotheses of Lantana's adequacy.  It is
  refuted by each further field the bundle needs; name it and say why.

## Rules

- Keep xv6's root namespace `Fairness`; do not write `open Lantana` at the top of a file.
- A file of `MachCSL/Liveness/` must not import `MachCSL.Resources`, `MachCSL.Wp` or
  anything that imports Iris-Lean's weakest precondition (a name clash with Lantana's
  language file).
- If you add a file under `MachCSL/`, run `toy/tools/relink.sh` and commit the new link.
  Do not edit a lakefile; the integrator adds the module to the library's `globs`.
- Another prover is rewriting `Gates.lean` and `DiskProtocol.lean`; do not edit them, nor
  `Spec.lean`, `Cycle.lean`, `Owned.lean`, `Fairness.lean`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the structure `Hyps` as built, field by field; the theorem's name and
statement; the facts of runs, by name; lemmas added to `ForLantana.lean`; what is left.
