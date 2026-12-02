# Task K2: the durable fact, the crash predicate and the write permit

You build the resource that carries the toy's durable write across every power cut, and
the two things that hold and make it: the crash predicate of a client that writes one
sector, and the write permit of the drain.  It is the first proof task of stage M5 of lane
`mach-toy`, cut from your design (`briefs/D5-design.md`, "Where the durable fact lives" and
"The proof plan").

Terms.  The disk's *image* is the part of its state that a power cut keeps.  The image's
*ghost map* has its authority in the state interpretation (`diskFixedInterp`) and its
fragments with the client.  A *discarded* fragment is persistent: it fixes its byte in the
authority for ever.  The *crash predicate* is the client's resource in an invariant that
outlives the eras; it owns the fragments of the image.  A *write permit* is the client's
view shift from the authority at one image to the authority at the next, which the disk's
root runs when it drains a sector.

## Where you start

Your branch holds the longer kernel and item 6's statement.  It is now the line of stage
M5: the tasks of the stage are chained on it, because the longer kernel breaks the
primary's proof until the driver's lemma exists, and the lane's branch must stay green.
Merge the lane's branch into it first: `git merge agent/mach-toy` (notes only since you
started).

## What to produce

New files of the overlay; choose the names and say them in your report.

1. **The ghost map's lemmas** that `MachCSL/DiskImg.lean` lacks, stated generally, in a
   file of their own under `toy/MachCSL/`: a write of a range of bytes under the sized
   authority, from the range's fragments; the discard of a range's fragments; the agreement
   of a range's discarded fragments with the authority.
2. **The durable fact**, `sectorDone`: the 512 bytes of the kernel's sector as discarded
   fragments at the kernel's data.  Persistent and timeless.  With the authority at an
   image it gives that the image's sector holds the data; state that also in the form the
   guarantee of item 6 will use, beside `diskFixedInterp g`, with `sectorWritten g` as the
   conclusion.
3. **The crash predicate** of the toy with the write: the sector's full fragments at some
   bytes or `sectorDone`, and the swap counter's authority.  With its birth from the full
   fragments that adequacy allocates, its projection and its swap hook, in the forms that
   `toy/MachToy/Slots.lean` gives them for the client that writes nothing (on the raw
   ghost names, as the adequacy theorem takes them).  Do not import `MachCSL.Power`,
   `MachCSL.Adequacy` or `MachCSL.PowerSpec`: the first two do not build on this base, and
   the third is being rewritten.  Restate what you need of `Slots.lean`, and say what the
   boot's assembly (the stage's last task) will have to connect.
4. **The write permit**, a closed lemma: the drain of the kernel's sector with the
   kernel's data is permitted, and hands back `sectorDone`.  It holds whether the crash
   predicate has the full fragments (the first drain, which updates and discards them) or
   `sectorDone` already (a later drain, which leaves the image as it is,
   `diskWrite_toyData_self`).

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build` of your new modules (`+MachCSL.<name>`,
  `+MachToy.<name>`) is green, with `+MachToy.Kernel +MachToy.RulesCheck +MachToy.Spec`.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: the durable fact is a persistent fragment, and the write
  permit of every drain is one closed lemma.  It is refuted if the permit needs a resource
  that is not timeless or a channel from a hart to the disk (`MachCSL/CrashPermInv.lean`),
  or if a discarded fragment blocks a step the disk must take; say which.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Two other provers are changing the base (`toy/MachCSL/Resources.lean`, `Wp.lean`,
  `WpDev.lean`, `WpDevDisk.lean`, `PowerSpec.lean` and their neighbours).  Do not touch
  those files, and do not rely on the internals of `diskFixedInterp` beyond what
  `DiskImg.lean` and the rules of `WpDevDisk.lean` already expose; if you must, say where.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building, so
  build only your targets.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the files and the names; the statements of `sectorDone`'s agreement, of the
write permit and of the three hooks in full; what was refuted; what the next task (the
disk's invariant and its root's derivation) needs to know.
