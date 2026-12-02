# Task A4: the toy's theorem from its boot hook

You prove the toy's theorem, all six items, from one hypothesis: the boot hook of the
client with promises.  Everything else of the final assembly is yours: the client's
group and slots at stage 2 of adequacy, the trace specification and its global formula,
the functor list.  The boot hook itself is proved by a later task, when the primary's
proof under its promises has landed.  It is a task of stage M4 of lane `mach-toy`.

Terms.  *Stage 2* of adequacy (`riscvPowerAdequacy`, `toy/MachCSL/Adequacy.lean`) builds
the machine's fixed record from the pre-instance and takes the client's slots and hooks as
parameters, among them its group, a trace specification `G` with a trace property `R`
that `G` implies, a global formula that guarantees `G` (`HG`), and the *boot hook*
(`Hboot`): what the client does at each power-on, namely make its first promises and owe
each forked thread's weakest precondition at its bill.  The toy's *group* is `toyGroup`
(`toy/MachToy/Group.lean`); its trace specification is `toyG`
(`toy/MachToy/ItemsOnTraces.lean`); its trace predicate is `toyObsPred`
(`toy/MachToy/TracePred.lean`); its crash predicate is `writeCrash`
(`toy/MachToy/Durable.lean`).

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `toy/MachToy/Safe.lean`, `Slots.lean`, `Boot.lean`: the same assembly for the client
   that makes no promise, which closes item 1 (`toy_safe_closed`); and the log's entries
   for tasks P1b and T1e on how a client meets stage 2 (the record's shape equation, the
   model's instance as a binder, the functor list `toyGF`).
3. `toy/MachCSL/Adequacy.lean`: `riscvPowerAdequacy` with its parameters; `bootFixedGS`;
   the stage-3 helpers.  `toy/MachCSL/Power.lean`: `BootHook`, `PowerHooks`, `TraceHook`,
   `forkedRecs`, `forkedWPs`.
4. `toy/MachToy/ItemsOnTraces.lean` (`toyG`, `ToyItems`, `toyG_external_subset`,
   `toyTheorem_of_items`), `TracePred.lean` (`toyObsPredAt` with its birth and hooks,
   `toyGlobal`, `toyObsPred_bootFixedGS`), `Group.lean` (`toyGroup`), `Durable.lean`
   (`writeCrash` and its hooks), `Spec.lean` (`ToyTheorem`).

## What to produce

New files under `toy/MachToy/`, imported by `toy/MachToy.lean`.

1. **The slots of the client with promises**: the group `toyGroup` at stage 2's record,
   the trace slot with `toyObsPredAt` and its hooks, the crash slot with `writeCrash` and
   its hooks, the mirror and the sync slots.  Reuse `Slots.lean` where the two clients
   agree.
2. **The global formula**: stage 2's premise `HG` at `toyG`, from `toyGlobal`.
3. **The functor list** of the client with promises: `toyGF` with the group's two cameras
   at the toy's tags, and whatever the promises' proofs allocate that the pre-instance
   does not already hold; say what you found.
4. **The theorem from the boot hook**: one statement, `ToyTheorem` under the hypothesis
   that the boot hook holds at stage 2's record with the toy's slots.  State that
   hypothesis exactly as stage 2's `Hboot` takes it, so that the later task proves it and
   nothing else.  Its proof: stage 2 at `toyG` and `ToyItems`, `toyG_external_subset`, and
   `toyTheorem_of_items`.
5. **What the boot hook must do**, in your report, as the list the later task works from:
   what stage 2 hands the hook, which promises it makes under which forked thread, the
   link at their tags, and the weakest precondition and bill it owes for each of the
   twelve threads, with the lemma that exists for each (`secondary_hartWPAt`,
   `root_start`, `uart_boot`, `leaves_new`, `flagP_alloc`, `diskReq_setup`,
   `disk_req_safe` and the others) or the gap.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- `#print axioms` of the theorem from the boot hook: report what it prints.
- The hypothesis this task tests: with the readings, the trace predicate and the group
  as they are, the theorem follows from the boot hook alone.  It is refuted by each other
  premise the theorem needed; say which and why.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Do not change a statement of
  `toy/MachToy/Spec.lean`.
- Two other provers are at work on `agent/mach-toy-next`: one proves the primary under
  its promises (new files under `toy/MachToy/`), one changes the base
  (`toy/MachCSL/Wp.lean`, `WpDev.lean`, `WpAtPromise.lean`, `WpMmodeDevDead.lean`,
  `WpDevDead.lean`, `Power.lean`: `hartWPAt` gains receipts of the floor and `forkWPAt` is
  at zero counts).  Do not touch those files.  Your theorem takes the boot hook as a
  hypothesis, so it should not depend on the shape of a hart's weakest precondition; say
  if it does.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/A4-report.md` on your branch: the theorem's statement in full, with the
boot hook's hypothesis; the functor list; what `#print axioms` prints; what was refuted;
the list of item 5.
