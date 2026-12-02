# Task G2: the toy's group: the link, its guarantee, and how each thread keeps it

You define the toy's instance of the client's class for the eras' groups (`MachGroupGS`):
the tags and readings of task S2, their layers, and the link as a resource, with the proof
that the link guarantees its reading.  And you state and prove the lemmas by which each
thread's proof re-establishes the link when it changes the tags or the state.  It is the
piece that the harts' proofs under their promises (stage M2) and the UART's root under its
standing promise (stage M3) both stand on.

Terms.  An era's *group* is its threads with their crash registry.  The *link* is the
group's resource, kept in the registry while it is closed, that ties the registered tags
to the state; whoever opens the registry gets the link at the current tags and must give
it back at the tags it leaves.  The link *guarantees its reading*: beside the state
interpretation it gives the state fact `LinkAt g tags σ` of task S2.  A guarantee cannot
open an invariant, so whatever the link must know of the state it must hold as a resource
that agrees with the state interpretation.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Your own reports, `briefs/S2-report.md` (what the link must hold for each clause) and
   `briefs/U3-report.md` (the note for stage M3).
3. `toy/MachCSL/Resources.lean`: `MachGroupGS`, `eraSpec`, `eraRegistered`, the era's
   interpretation `eraInterp`, the heap's points-to at an era, the floor receipts, the
   devices' mirror (`devFragAt`, `devAuthAt`).  Lantana's `docs/crash-registry.md` §1, §3
   and §6: the link at a creation and at a discharge, and the fact `get? tags k = none`.
4. `toy/MachToy/Flag.lean` (the flag's invariant, `flag_store`, `flag_spin`, the record
   `flagRec`), `UartPinned.lean`, `Readings.lean`.
5. ToyMach's link: `Lantana/ToyMach/EraRegistry.lean` (`eraSpec`, the link's lemmas such
   as `eraSpec_link_of_get?`), `Device.lean`.

## What to produce

A new file `toy/MachToy/Group.lean` (more if it grows), imported by `toy/MachToy.lean`.

1. **The link**, a separating conjunction of three parts, one per clause of
   `toyReadings.linkSpec`, each built from the base's resources of era `g`, which the link
   finds through the persistent `eraRegistered g E`:
   - the flag's store: a promise `stores` is registered, or a persistent share of the
     flag's bytes in era `g`'s heap shows the store's entry;
   - each secondary: a promise `leaves x` is registered, or a receipt of `x`'s floor of
     the flag's bytes at or past the store, with the same knowledge of the store;
   - the first UART: a share of its mirror at a state with the pinned facts, and for
     every byte stored and not yet sent, a promise `sends j` registered.
   Timeless.  `pops b` has no clause, and the link must not notice its tags.
2. **The guarantee**: `link g tags ⊨ₜ toyReadings.linkSpec g tags`, and "generation `g`
   is over" guarantees every goal.  With them, `toyGroup`, the instance of `MachGroupGS`
   (given the two cameras of the registry at the toy's tags).
3. **How each thread keeps the link**, as lemmas on the link's parts, stated so that a
   proof that has opened the registry applies one of them and closes:
   - a promise `pops b` is inserted or deleted: the link is unchanged;
   - `stores` is deleted at the flag's store, with the persistent share;
   - `leaves x` is deleted when `x` has read 1, with the receipt;
   - `sends j` is inserted before byte `j` is stored, and deleted once more than `j`
     bytes are sent;
   - the primary stores byte `j`, and the root sends a byte: the UART's part at the new
     state, with the mirror's shares joined for the step.
4. **What it asks of the invariants**, proved where it costs little and stated otherwise:
   that the flag's invariant can give up a persistent share of the store's entry at the
   store (how the share is split or discarded); that the pinned UART's invariant can hold
   one share of the mirror while the link holds the other (what changes in `uartPinR`).
   Do not change `Flag.lean` or `UartPinned.lean` in this task unless the change is small
   and keeps their statements; list what a later task must change.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green with your modules.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- `#print axioms` of the guarantee and of `toyGroup`'s laws: report what it prints.
- The hypothesis this task tests: the link can be built from the base's resources of the
  era alone, with no ghost name of the client's, and its guarantee holds against the state
  interpretation as it is.  It is refuted by each clause that needs a name of the client's
  or a change to the base; say which, and what the smallest change would be.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Do not change `Readings.lean`'s
  statements; if a clause of the reading cannot be guaranteed as stated, stop and say why.
- Another prover is changing the base on the line of stage M2 (`Ledger.lean`, `Wp.lean`,
  `Bills.lean`, `WpDev.lean`, `Power.lean`, `Adequacy.lean`: the ledger's entry and the
  counts a thread holds).  Do not touch those files.  A third is porting the toy's boot
  client (`Slots.lean`, `Boot.lean`, `Safe.lean`); leave those too.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/G2-report.md` on your branch: the link in full; the statements of the
guarantee and of each lemma of item 3; what `#print axioms` prints; what was refuted; what
item 4 asks of the flag's invariant and of the UART's; what the boot hook must do to make
the era's first promises and hand the link at their tags.
