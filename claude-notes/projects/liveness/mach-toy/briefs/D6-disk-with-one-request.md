# Task D6: the disk with one request, safe

You prove the disk's two threads safe for the toy kernel that drives it: the root, which
pops the kernel's one request, forks its serving task and drains the sector, and the
serving task, which fetches the request, captures the data, waits for the drain and
completes.  It is the second proof task of stage M5 of lane `mach-toy`, cut from your
design (`briefs/D5-design.md`, "The disk with one request") and from your report on K2.

Terms.  The disk's *root* is its thread that loops over the arms pop, drain and idle.  The
*serving task* is the thread the root forks for a popped request.  The *stage token* is a
ghost variable, half in the disk's invariant and half with the primary hart, that pins
the disk's configuration to how many of the driver's six stores have happened.  The
*durable fact* is `sectorDone` of task K2.  A *derivation* is a proof in the system
`DevM.LeaseD` of `toy/MachCSL/WpDevDisk.lean`, through which every program of the disk is
proved.

## Two milestones

Commit each when it is green; go on to the second without waiting for a review.

**D6a: the invariant and the root.**
1. The disk's invariant for the kernel with the write, per era, beside the disk's mirror
   half: the stage token's half and what each stage says of the configuration; the
   request's state (popped or not, its phase, the cache holding only the kernel's sector
   with the kernel's data, the used index at most 1); the clause that hands out the
   durable fact once the request is captured and its sector has left the cache; the byte
   histories that the disk writes, with the clause on the used index that the primary's
   poll will read ("if the disk has written it, `sectorDone`").
2. What the primary hart needs of it, as lemmas with their statements settled now, because
   the driver's proof (task H2) is cut from them: for each of the six stores, the accessor
   in the form the store's rule takes (`devWriteAU`), moving the stage token; for the
   poll, the read accessor whose result is "read 0, or `sectorDone`".  State them even if
   a proof has to wait for the rule `wp_m_lhu_auv`; say which are proved.
3. The root's derivation: the pop (the reads of the available ring through the read-only
   image bytes, the guard that takes the status byte's and the used entry's histories out
   of the invariant, the fork that hands them to the task), the drain in its two phases
   with `writePermit`, the idle arm.

**D6b: the serving task and the disk's safety.**
4. The task's derivation: the three descriptors and the header's fields, the capture, the
   status byte, the completion gate (where it takes `sectorDone`), the used entry, the
   used index's write with the completion.
5. The disk's safety from its invariant, in the form `disk_safe` has in
   `toy/MachToy/Disk.lean`, and its set-up from a power-on's resources: the disk's mirror
   half at reset, the era's memory cells of the request and of the zero RAM the disk
   writes, the stage token.  State the set-up on the pieces a power-on hands out, as
   `disk_setup` and the lemmas of `Boot.lean` do, so that the boot's assembly can call it.

The idle disk's file `Disk.lean` stays as it is; your invariant and proofs go in new files.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build` of your new modules with `+MachToy.Durable
  +MachToy.Kernel +MachToy.RulesCheck +MachToy.Spec` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  If a neighbour's heartbeat or recursion limit must be raised, as the rules of
  `WpMmodeShared.lean` do, say where and to what.
- The hypothesis this task tests: every step of the disk's two threads for one request
  goes through an arm of `DevM.LeaseD` that exists, and the invariant needs no fact about
  the driver beyond the stage token.  It is refuted by each arm you had to add to the
  derivation system and each fact about the hart's code the invariant had to state; list
  them.

## Rules

- Work in your worktree, on the M5 line, under `toy/` and the notes directory only.  Never
  edit through a link; never edit a lakefile, a manifest or Lantana.
- Another prover is changing the base under the device's rules: in
  `toy/MachCSL/WpDev.lean` the fork becomes a base lemma of its own, and the rules that
  fork keep their statements.  Do not touch the replaced base files (`Resources.lean`,
  `Wp.lean`, `WpDev.lean`, `WpDevDisk.lean`, `PowerSpec.lean`).  If the derivation system
  lacks something, put the addition in a new file and list it.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; two other provers are building, so
  build only your targets.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch and the two milestone commits; the invariant's definition in full; the
statements of the six stores' accessors and of the poll's accessor; `disk_safe`'s and the
set-up's statements; what was refuted; what the driver's proof (H2) and the boot's
assembly (B5) need to know.
