# Task D5: the durable write, as a design: the kernel's new bytes and item 6's statement

You design stage M5 of lane `mach-toy`: the toy kernel writes one sector of the disk
durably and then sends a third byte on the first UART, and the toy's theorem gains an item
that says the write survives every later power cut.  The owner reads the kernel's new
bytes and the item's statement before any proof of the stage is built.  So the result is a
design note, the new image with its decode facts, and the statement in Lean, on your
branch.  You prove no thread safe in this task.

Terms.  The disk's *image* is the part of its state that a power cut keeps
(`VirtioState.disk`); everything else of the machine is reset at a power-on.  A written
sector sits first in a volatile cache; the disk's root thread *drains* it into the image.
A *request* is what the driver hands the disk: three descriptors (a header, 512 bytes of
data, a status byte) and an entry of the available ring.  The *used index* is the word the
disk writes when it has completed a request.  The *crash predicate* is the client's
resource in an invariant that outlives the eras; it owns the fragments of the disk's image.
The *trace predicate* is the client's resource in the trace invariant; it owns the client's
half of the history of events.  An *"always" formula* is an invariant of Lantana whose
content guarantees a trace property at every position of the run.

## The stage, as planned

The plan's item 6 (`plan.md`, "The theorem"): at every position, if the first UART has
sent the third byte in any era so far, the disk's sector holds the kernel's data.  The
third byte is sent only after the write has completed, so the item says that an
acknowledged write survives every later cut.  The stage also proves item 1 again for the
longer kernel, and item 2 with three bytes in place of two.

The write comes after the store of the flag and before the primary's halt, so that the
primary's promise (item 3) is discharged before the driver's code and the driver runs
under the empty bill, with the rules as they are.  Whether the write completes is a
liveness property that this stage does not prove.

## Read first

1. `claude-notes/projects/liveness/WRITING.md`; it governs comments, docstrings and the note.
2. `claude-notes/projects/liveness/mach-toy/durability-facts.md`, whole: what survives a
   cut, the smallest durable write, how the logic carries durable state, what a client
   supplies.  It was written from a read of the main tree; check each fact you rely on.
3. `plan.md` ("The kernel", "The theorem") and `briefs/K1-kernel-bytes.md`: how the image
   and the decode facts were built.
4. The model: `MachCSL/Dev/Virtio.lean`; `MachCSL/Lang.lean` (`bootShape`, the device
   writes to RAM, `Obs`); `MachCSL/DiskOf.lean`.
5. The logic of the disk: `toy/MachCSL/WpDevDisk.lean` (the derivation system `LeaseD`,
   `stepD`), `MachCSL/DiskPermit.lean` (`diskWritePermit`), `MachCSL/CrashPermInv.lean`,
   the files of the DMA leases, `MachCSL/DiskImg.lean`; and how xv6 uses them:
   `Xv6/DiskInv.lean` and the driver's proofs, as the model only (they cannot be imported
   in the overlay).
6. The toy today: `toy/MachCSL/KernelElf.lean`, and under `toy/MachToy/`: `Kernel.lean`,
   `Addrs.lean`, `RulesCheck.lean`, `Spec.lean`, `Disk.lean` (the idle disk), `Devices.lean`
   (the UART's permit `stepPermit_triv`, and its report in the log on what changes when the
   bytes are pinned), `Harts.lean`, `Flag.lean`, `Slots.lean` (the crash predicate of a
   client that writes nothing).
7. The machine-mode rules: `MachCSL/WpMmode*.lean`, `MachCSL/WpStore.lean`, and the
   overlay's `toy/MachCSL/WpMmodeBranch.lean`, `WpMmodeDev.lean`, `WpMmodeShared.lean`.
8. Lantana, for the item's reading on traces: `.lake/packages/lantana/Lantana/Trace/
   TemporalFormulaRules.lean` (`alwaysIGuar_register` turns an invariant that exists into
   an "always" formula; `guar_alwaysIGuar`) and `GuaranteeRules.lean` (`guar_stateEvents`:
   the content, beside the state interpretation, gives a fact of the state and the events
   so far).

## What to produce

1. **The kernel**, on your branch in `toy/MachCSL/KernelElf.lean`, `toy/MachToy/Addrs.lean`
   and `Kernel.lean`.  No instruction before `0x80000038` moves or changes.  From
   `0x80000038` on: the driver's stores to the disk's registers, a loop that polls the
   used index, the third byte (`0x43`) to the first UART, and the halt.  The request's
   bytes sit in the boot image, so that each boot submits the same write again; the data
   is a recognisable pattern of the image.  The used ring and the status byte are RAM that
   the image leaves zero.  For each new instruction the decode fact, in the form the
   existing ones have; for the request, the facts about the image's bytes that the proofs
   will need.  `RulesCheck.lean` extended: for each new instruction, the rule that covers
   it, or a clear mark that none exists yet.
2. **The statement**, in `toy/MachToy/Spec.lean`: item 6 as a trace property, stated on
   the events so far and the state, with the predicates it needs ("the first UART has sent
   the third byte in some era so far", "the disk's sector holds the kernel's data");
   item 2 with three bytes; `ToySpec` with the new item.  With vacuity lemmas in the manner
   of the file's others: the trigger can hold, and the conclusion is false at the disk's
   first image, so that the item cannot be true for an idle kernel.
3. **The design note**, `briefs/D5-design.md`, for the owner.  First paragraph: the answer,
   that is, how many instructions, what the item says, and whether the stage needs anything
   new in the model or the base.  Then:
   - the kernel as a table (address, instruction, word, what it does) and the layout of the
     request in the image;
   - the item's statement in Lean and in words;
   - the proof plan, each part with its size as a judgment and what it rests on: the
     disk's root and its serving task with one request (the invariant; the derivation; the
     write permit); the memory the disk reads and writes (which leases, held by whom); the
     primary's driver code (which rules; the poll's load of a word that the disk writes);
     the crash predicate, its projection at a boot and its swap; the third byte's permit,
     which must ask for the fact that the write is complete; the reading of item 6 on
     traces as one "always" formula, and what its content owns so that it knows both the
     history and the disk's image;
   - the order of proof tasks you would cut, and which can run beside the liveness stages
     (M2, M3), which work on the harts' and the UART's proofs under a bill;
   - what the stage leaves out, and what the liveness of the write would need.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build +MachToy.Kernel +MachToy.RulesCheck
  +MachToy.Spec` is green.  `toy/MachToy/Harts.lean` may fail on your branch at the
  primary's old halt; say exactly what fails, and change no proof.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: the smallest durable write needs no change to the
  machine's model, and every new instruction is covered by a machine-mode rule that exists
  or by one that differs from an existing rule only in width or in the mode.  It is
  refuted by each instruction or device step that needs a rule of a new kind, and by any
  fact of `durability-facts.md` that turns out false; list them.

## Rules

- This is a design on your branch.  The integrator merges it only after the owner has read
  the note.  Work under `toy/` and the notes directory only; never edit through a link;
  never edit a lakefile, a manifest or Lantana.
- Two other provers are changing the base (`toy/MachCSL/Resources.lean`, `Wp.lean`,
  `WpDev.lean` and their neighbours).  Do not touch those files.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building, so
  build only the targets above.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the number of new instructions and the kernel's table; item 6's statement in
full; the rules that are missing; what was refuted; the proof tasks in order with sizes.
