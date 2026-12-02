# Task S2: the toy's promises as readings, and its items on traces

You define how the toy's promises are read on traces, and you prove that the readings give
the toy's items: from "at every position the current era's group satisfies its reading"
the three liveness items follow, and from the trace predicate's reading the two items on
the events.  This is the half of the toy's theorem that needs no program logic.  It fixes
what the proofs of the threads must establish: the tags, the goals and the link.  It is a
task of stages M2 to M4 of lane `mach-toy`.

Terms.  A *promise* is an obligation with an until "`P` until `Q`", made through the
era's crash registry.  Its *tag* names its kind and fixes how its two sides are read on
traces: the *readings* `left` and `goal`.  The *link* is the group's resource that ties
the registered tags to the state; its reading, `linkSpec`, is what lets a property of the
form "whenever the trigger holds, a promise is pending" enter the guarantee.  The
*readings* of a client (`EraReadings`) are trace formulas free of ghost state, one family
per generation.  `erasReading Rd` says, at a position: the power is off, or it is on at
some generation `g` and from here on era `g`'s group satisfies its reading.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `toy/MachToy/Spec.lean`: the six items, and `MachCSL/Liveness/Spec.lean`: the generic
   `BootSpin` with `flagStoredAt`, `seen`, `writerStores`, `leavesSpin`, `eraForm`.
3. Lantana at `.lake/packages/lantana`: `docs/crash-registry.md` §1, §5 and §8;
   `Lantana/Trace/CrashRegistry/Traces.lean` (`eventually_of_spec`, `leadsTo_of_groups`);
   and how ToyMach does this very step for its three items: `Lantana/ToyMach/Spec.lean`,
   `Liveness.lean`, `EraRegistry.lean` (`eraReadings`), `Device.lean` (the device's
   standing promise and its link).
4. `claude-notes/projects/liveness/lantana-machine/FINDINGS.md` §4, above all §4.2 on a
   standing promise registered at a bound and not at the exact count.
5. `toy/MachCSL/Resources.lean`: `EraReadings`, `EraReadings.era` (the dead state is read
   as "the generation is past `g`"), `erasReading`.  `MachCSL/Liveness/Hyps.lean`:
   `Era.leadsTo_or_powerOff_of_leadsTo_or_gen_lt` and its neighbour.
6. `briefs/P0-design.md`, "What the toy's client supplies", and `briefs/M2a-report.md`,
   "The secondary's proof of item 4, in outline": who makes which promise, at which layer,
   and when it is discharged.

## What to produce

New files under `toy/MachToy/`, in namespace `MachToy`, imported by `toy/MachToy.lean`.

1. **The tags and the readings.**  The type of the toy's tags: the primary's promise that
   the flag is stored; each secondary's promise that it is past the spin; the first UART's
   standing promise that it sends one more byte, registered at a bound of the bytes sent.
   Their layers.  `toyReadings : EraReadings Tag GF`: each goal reads "the goal, or
   generation `g` is over" (`HANDOFF.md` §12, "A goal that speaks of the live era alone");
   the link's reading is three clauses on the state, one per item: where the item's
   trigger holds in the live era `g`, a promise of the right tag is registered.  For the
   secondaries the trigger is "has not seen the stored flag" (`seen`); for the UART it is
   "the queue is not empty and `n` bytes are sent".
2. **Items 3 to 5 on traces.**  From `□ (erasReading toyReadings)` in its external
   reading: `primaryStores`, `leavesSpin` and `bytesLive`.  By Lantana's two lemmas and
   `Era.leadsTo_or_powerOff_of_leadsTo_or_gen_lt`, as ToyMach's `Liveness.lean` does.
3. **Items 2 and 6 on traces.**  The reading of the client's trace predicate: at every
   position the events so far are well formed and, if the third byte is among them, the
   sector is written.  From it, `eventsWellFormed` and `writeDurable`.
4. **The premise of adequacy.**  The trace specification `toyG` whose external reading
   gives items 2 to 6 of `ToySpec`, in the form adequacy's premise `G.external ⊆ R` takes
   (`PowerAdequacy` in `toy/MachCSL/PowerSpec.lean`), with the theorem that it does.  Item
   1 is adequacy's own conclusion.
5. **A note for the proofs of the threads**, in your report: for each clause of the link's
   reading, which resource the link must hold to guarantee it against the state
   interpretation, and what that asks of the flag's invariant and of the first UART's
   invariant.  For the UART's clause the link must know the device's state, whose mirror
   half sits in the UART's invariant today; say what you see as the ways to give the link
   that knowledge, and what ToyMach's device does.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green with your modules.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The theorems of items 2 to 5 rest on Lean's three axioms only; report `#print axioms`.
- The hypothesis this task tests: the three liveness items follow from the readings by
  Lantana's two lemmas on traces and MachCSL's lemma on eras, with no new general lemma
  about traces.  It is refuted by each general lemma you needed; put it in
  `MachCSL/Liveness/ForLantana.lean`'s manner in a file of the overlay, and say which file
  of Lantana it belongs in.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Do not change a statement of
  `toy/MachToy/Spec.lean`; if an item cannot be proved as stated, stop and say why.
- Two other provers are changing the base (`toy/MachCSL/Resources.lean`, `Wp.lean`,
  `Ledger.lean`, `Bills.lean`, `Power.lean`, `Adequacy.lean`).  Do not touch those files.
  Your files need the readings' definitions of `Resources.lean` only, which those tasks
  keep.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the tags, their layers and `toyReadings` in full; the statements of the five
theorems and of `toyG`'s; what `#print axioms` prints; what was refuted; the note of item
5.
