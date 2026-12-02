# Task B6: the boot hook with promises, and the theorem closed

You prove the last hypothesis of the toy's theorem: the boot hook of the client with
promises.  At each power-on it makes the era's first promises under the forked threads,
hands back the registry at their tags with the link, and owes each of the twelve threads
its weakest precondition at its bill.  With it the theorem is closed: all six items, on
every run of the bundle.  It is the last proof task of lane `mach-toy`.

Terms.  The *boot hook* (`BootHook`, `toy/MachCSL/Power.lean`) is what the power thread's
rule asks of a client at a power-on.  It is handed the trace invariant, the boot resources
of the fresh era, the era's registry opened with no promise, and for each forked thread
the registry's record of its children and half of the record of its bill.  In a model
update it makes its promises and gives back the registry opened at their tags with the
link at those tags.  Then, given the era's certificate, it gives each forked thread's
weakest precondition at its thread id, at zero counts and at the bill it chose.  The
*link* is `toyLink` (`toy/MachToy/Group.lean`).

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Your own `briefs/M2e-report.md` (what the boot hook must assemble) and
   `briefs/M3a-report.md`; `briefs/M2d-report.md` and `briefs/G2-report.md` (the boot
   hook's promises and the link at their tags).
3. `toy/MachCSL/Power.lean`: `BootHook`, `forkedRecs`, `forkedWPs`, `powerBootRes0`,
   `powerBootRes_of_0`, `powerOn`; `bootHook_noPromise`, the same hook for a client that
   makes no promise.
4. `toy/MachToy/Boot.lean`: `toyBoot`, the boot client of item 1, with the carving and the
   set-up lemmas it stands on; `Slots.lean`; `HartsAtThread.lean`.
5. The boot's parts that exist: `primary_promises_new` and `primary_hartWPAt`
   (`PrimaryBoot.lean`), `leaves_new` and `secondary_hartWPAt` (`BootPromise.lean`),
   `uart_boot` and `root_start` (`UartRoot.lean`), `flagP_alloc` (`FlagPromise.lean`),
   `diskReq_setup` and `disk_req_safe` (`DiskServe.lean`), the set-up of the second UART
   and of the interrupt controller under the toy's trace predicate (`UartPinned.lean`,
   `Devices.lean`), `promise_new_under` (`toy/MachCSL/WpAtPromise.lean`).
6. Task A4's files, when the integrator tells you they are merged: the slots of the
   client with promises and the theorem from the boot hook, whose hypothesis is the
   statement you prove.

## What to produce

New files under `toy/MachToy/`.

1. **The era's first promises**: from the opened registry and the forked threads' records,
   in one model update at the mask the hook is given: `stores`, `sends 0` and `sends 1`
   under the primary; `leaves x` under each of the seven secondaries; `pops 0` under the
   first UART's root; each with the reserve its thread's proof needs.  The registry opened
   at their tags.
2. **The link at those tags**: the flag's part (a promise `stores` is registered), the
   secondaries' part, the UART's part from its mirror at reset.
3. **The twelve threads**: each hart at its thread's instance and bill
   (`primary_hartWPAt`, `secondary_hartWPAt`); the first UART's root from `root_start`,
   in the form the hook owes; the second UART, the interrupt controller and the disk at
   the empty bill.  With the carving of the boot resources, as `toyBoot` does it, and the
   set-ups of the flag's invariant with its promise, the UART's invariant for the link,
   the disk's invariant, the kernel's text.
4. **The boot hook**: the statement that task A4's theorem takes as its hypothesis,
   proved.
5. **The theorem closed**: `ToyTheorem` with no hypothesis, at a concrete functor list.
   `toy/MachToy.lean` imports it.

Do the first three now; they do not depend on task A4.  Do the last two when A4 is merged.
If a part does not close after three serious attempts, stop and report exactly where.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.HartCustody
  +MachCSL.WpMmodeWait2 +MachCSL.UMemMisPlan` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- `#print axioms` of the closed theorem shows only `propext`, `Classical.choice`,
  `Quot.sound` and `bv_decide` certificates of the linked files.  Report what it prints.
- The hypothesis this task tests: the boot hook is an assembly of lemmas that exist, and
  no thread's proof, no statement of the base and no statement of
  `toy/MachToy/Spec.lean` changes.  It is refuted by each statement that had to change
  and each lemma that was missing; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Start with
  `git merge agent/mach-toy-next`.
- Another prover is finishing task A4 (the slots of the client with promises, the global
  formula, the functor list, the theorem from the boot hook), in new files.  Do not write
  those; if you need a slot's definition before A4 is merged, state your lemma over an
  instance variable and say so.
- `toy/MachToy/Slots.lean`, `Boot.lean` and `Safe.lean` close item 1 for the client
  without promises; they stay and must keep building.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; another prover is building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/B6-report.md` on your branch: the boot hook's statement and the closed
theorem's, in full; what `#print axioms` prints; the functor list; the reserves handed to
each promise; what was refuted.
