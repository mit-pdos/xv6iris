# Task U3: the first UART with pinned bytes, and the trace predicate with its guarantee

You prove the resource side of items 2 and 6 of the toy's theorem.  The first UART's
invariant pins the bytes it may hold and send; the client's trace predicate holds the
facts of the two items about the events so far; and the predicate guarantees the reading
you defined in task S2 (`traceReading`).  Everything here is at the empty bill and needs
no change to the base.  It is a task of stages M3 and M5 of lane `mach-toy`; it does the
plan's tasks U3 and O3 together.

Terms.  The *trace predicate* is the client's resource in the trace invariant `obsInv`; it
owns the client's half of the history of events (`obsFrag`).  A *step permit* is what a
device's observed step needs from the client to append its event to the history.  The
*durable fact* is `sectorDone` (`toy/MachToy/Durable.lean`).  An *accessor* is how a rule
takes a resource out of an invariant around one step.  A *guarantee* `P ⊨ₜ G` says that
the resource `P`, beside the state interpretation, gives the trace formula `G` at every
position where it is owned; a guarantee cannot open an invariant.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Your own `briefs/S2-report.md`: what the first UART's invariant must add, and how the
   events tie to the wire through `obsWf`.
3. `briefs/D5-design.md`, "Where the durable fact lives" (steps 5 and 6) and "The third
   byte's permit" and "Item 6 as one always formula".
4. `toy/MachToy/Devices.lean`: today's `uartInv` (no fact about the state), `uart_safe`,
   `stepPermit_triv`, `uart_thr_au`, `uart0_thr_au`, `devices_setup`; and the log's entry
   for task T1a on what changes when the bytes are pinned.  `toy/MachCSL/WpDev.lean`:
   `devInvR`, `devStepPermit`, `wpDev_localO`.
5. `toy/MachToy/Driver.lean`: `thirdAU` and `driver_safe`, which takes the third byte's
   accessor as a premise.  `toy/MachToy/Harts.lean`: `primary_safe`.
6. `toy/MachCSL/Adequacy.lean`: stage 2's parameters for the trace predicate (`Pt`, `HPt`,
   `Hobs`, `Hback`, `HuserExit`, `HuserEnter`) and the stage-3 helpers for a trace
   predicate with a resource indexed by the history (`obsLedgerAt` and its lemmas).
   `toy/MachCSL/Power.lean`: `TraceHook`, `PowerHooks`.
7. Lantana: `Lantana/Trace/GuaranteeRules.lean` (`guar_stateEvents`),
   `TemporalFormulaRules.lean` (`alwaysIGuar_register`, `guar_alwaysIGuar`).

## Where you start

Merge the lane's branch into your worktree: `git merge agent/mach-toy`.  It brings the
power thread's rule and adequacy (`Power.lean`, `Adequacy.lean` are regular files of the
overlay now).  Run `toy/tools/relink.sh` and build once.

## What to produce

New files under `toy/MachToy/`, imported by `toy/MachToy.lean`.  Leave `Devices.lean`,
`Harts.lean` and `Driver.lean` as they are: another task is porting the boot's assembly on
them.  Your pinned forms stand beside the trivial ones.

1. **The first UART's invariant with pinned bytes.**  Beside the device's mirror half: a
   counter of the bytes the primary has stored in this era, half here and half with the
   primary; the state's facts at that count (loopback is off; the bytes on the wire
   followed by the queue are the first bytes of `toyBytes`); and, once `0x43` is among
   them, the durable fact.  Only the holder of the counter's other half may store to the
   UART's registers, and only the next byte to the transmit register.
2. **The primary's three stores**, as accessors in the form `wp_m_sb_dev` takes
   (`devWriteAU`): the store of byte `j` moves the counter from `j` to `j + 1`; the third
   asks for `sectorDone`, so it gives `thirdAU` of `Driver.lean`.
3. **The root's safety** from the pinned invariant, with a step permit for the observed
   arms that keeps the trace predicate.
4. **The trace predicate**: the client's half of the history at events that are well
   formed (`EventsWellFormed`), with the durable fact once the third byte is among them.
   Its birth and its hooks, in the forms stage 2 of adequacy takes: the power events, the
   return path, the user boundary (which the toy never crosses).
5. **The guarantee**: the trace predicate guarantees `traceReading`.  With it, the lemma
   that registers the trace invariant as an "always" formula and gives the global formula
   of items 2 and 6: `obsInv ⊢ |={⊤}=>m ∃ P, (P ⊨ₜ □ₛ traceReading) ∗ P` or the form
   stage 2's premise `HG` needs.
6. **The primary's proof with the pinned UART**, beside `primary_safe`: the same code,
   with the pinned accessors and the counter's half in place of `uartInv .uart0`.  And the
   set-up of the pinned UART at a power-on, beside `devices_setup`.
7. **A note for stage M3**, in your report: where a share of the UART's mirror for the
   link would be split off; what the root's proof under its standing promise `pops b`
   must do at each arm; how a waiting primary learns the current `pops` promise's
   identifier and layer from the invariant.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green with your modules.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- `#print axioms` of the guarantee and of the pinned primary's proof: report what it
  prints.
- The hypothesis this task tests: the pinned bytes and the two items' guarantee need no
  change to the base: `devInvR`, `devStepPermit`, `wpDev_localO`, the hooks' forms and
  Lantana's guarantee rules suffice.  It is refuted by each lemma of a replaced or linked
  file that had to change; name it and do not change it, but say what is missing.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Another prover is changing the base on the line of stage M2 (`Resources.lean`: the
  ambient instance gains the thread's id; `Wp.lean`, `WpDev.lean`, `Ledger.lean`,
  `Bills.lean`, `Power.lean`, `Adequacy.lean` follow).  Do not touch those files.  Its
  first milestone will be merged into the lane's branch during your task; do not merge the
  lane's branch again until your report, and state your lemmas at any instance, as the
  toy's other proofs are.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the invariant, the trace predicate and the guarantee in full; the statements
of the three accessors, of the root's safety, of the hooks and of the pinned primary's
proof; what `#print axioms` prints; what was refuted; the note for stage M3.
