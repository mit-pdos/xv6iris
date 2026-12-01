# Task T1b: the disk that nobody drives, safe

You prove that the machine's disk is safe to run for ever under the toy kernel, which never
touches it.  It is the fourth device thread of stage M1 of lane `mach-toy`; task T1a did
the two UARTs and the interrupt controller.

Terms.  The disk's root thread runs its program for ever: at each round it may pop a
request (only when a driver has made the queue live), drain one cached sector into the
durable image, or idle.  A popped request is served by a task that the root forks.  The
disk's durable image is the one part of the machine that survives a power cut; the logic
keeps its authority in the state interpretation and its fragments in the client's *crash
predicate*, an invariant that outlives the eras.  A device's *mirror* is a ghost variable
in two halves that follows its state.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/durability-facts.md`: what survives a cut, how
   the logic carries the disk's image, what a client must supply, what is ready.
3. The model, `MachCSL/Dev/Virtio.lean`.  The logic: `MachCSL/WpDev.lean`
   (`wpDev_lift_obs_disk`, and from line 400 the generic device rules),
   `MachCSL/WpDevDisk.lean` (the derivation system `DevSig.LeaseD`, its step forms, the
   root's rule `wpDev_dmaD_root`, `Virtio.serve_keepsDisk`), `MachCSL/DiskOf.lean`,
   `MachCSL/DiskPermit.lean`, `MachCSL/CrashPermInv.lean`.
4. How xv6 proves the disk's threads against its driver: `Xv6/DiskInv.lean` and
   `Xv6/DiskInvDefs.lean`.  Take the structure; the toy has no driver, no request and no
   write.
5. `toy/MachToy/Devices.lean`: task T1a's invariants, theorems and set-up lemma for the
   other three devices, which yours should sit beside in the same style.

## What to produce

One new file of the overlay, `toy/MachToy/Disk.lean`, in namespace `MachToy`, imported by
`toy/MachToy.lean`.

1. `diskInv`: the invariant of the idle disk.  It holds the disk's half of its mirror and
   the facts that keep it idle: no driver has made the queue live, no request is in flight,
   the write cache is empty.
2. `disk_safe`: the disk's root thread is safe from its boundary,
   `wpDev .virtio rootTask (pure ())`, from `diskInv` and whatever else the rules need.
   Find the smallest set of premises.  In particular find out whether the proof needs the
   crash predicate at all: an idle disk never drains a sector, so its image never moves.
3. A set-up lemma from what a power-on hands: the disk's half of its mirror at its reset
   state.  State it on that piece, as `devices_setup` is stated.
4. If the rules ask for a proof of the serving task's program even though the idle root
   never forks one, give it, and say so.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: a disk that nobody drives is safe by an invariant that
  says it stays idle, with no use of the crash predicate and no fact about a driver.  It is
  refuted by each premise beyond `diskInv` that `disk_safe` needs; name it and say what
  supplies it.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file, a lakefile, a
  manifest or Lantana.
- State everything on what the linked files export today.  The base under them is being
  moved onto another weakest precondition with the same statements; unfold `wpDev` only
  through `wpDev_of_cert` of `toy/MachToy/Devices.lean`, and never `devWP`.
- Do not import Lantana or `MachToy.Spec`: the base you stand on still reaches Iris-Lean's
  weakest precondition, which clashes with Lantana's language file on one name.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; `diskInv` in one line; `disk_safe` with its premises; whether the crash
predicate was needed; what a power-on must hand; what a later stage must change when the
kernel writes a sector; what is left.
