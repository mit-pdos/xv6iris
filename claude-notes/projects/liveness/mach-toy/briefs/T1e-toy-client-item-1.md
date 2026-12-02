# Task T1e: the toy's client with no promise, and item 1 on Lantana

You port the toy's boot client, slots and closed safety theorem from the main tree's base
to the base on Lantana, for the 30-instruction kernel, and close item 1 of the toy's
theorem: on every run that satisfies the bundle of hypotheses, no thread is ever stuck.
The client makes no promise yet.  It is the task that ends stage M1 of lane `mach-toy`,
and it does the boot's assembly of stage M5 for the disk with a request.

Terms.  The *boot client* is what the power thread's rule asks of a client at each
power-on: from the fresh era's resources, the weakest precondition of each forked thread.
The *slots* are the client's entries in the machine's fixed record: its trace predicate,
its crash predicate, the hooks the power thread runs.  *Stage 2* of adequacy builds the
fixed record from the pre-instance and takes the slots and hooks as parameters;
`riscvPowerAdequacy_noPromise` is its form for a client that makes no promise.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Your own report on P1b, "What the toy's client (T1e) needs", and the log's entries for
   T1d (the boot client on the main tree's base), for the merge of stage M5's line, and
   for H2 and D6 ("What the boot's assembly needs to know").
3. `toy/MachToy/Boot.lean`, `Slots.lean`, `Safe.lean`: task T1d's files, written for the
   main tree's base and the 15-instruction kernel; they are in the directory and out of
   the library's root.
4. The toy as it is now: `toy/MachToy/Harts.lean` (`primary_safe` with the disk's
   invariant, the stage token and the cells of `x29` to `x31`; `secondary_safe`),
   `Driver.lean`, `DiskReq.lean` and `DiskServe.lean` (`diskReq_setup`, `disk_req_safe`,
   `fieldCells_of_boot`, `zeroCells_of_boot`), `Durable.lean` (`writeCrash` with its
   birth, projection and swap hook; `writePermit`'s premise on the record's crash
   predicate), `Kernel.lean` (`request_layout`, the image facts), `Devices.lean`.

## Two milestones

Commit each when it is green.

**1. What does not depend on a hart's thread.**  On the lane's branch as it is
(`git merge agent/mach-toy` first):
- `Slots.lean` on the new stage 2: the client's group with the tag type `Empty`; the crash
  predicate of the client that writes one sector (`writeCrash`) with its hooks, in place
  of T1d's `toyCrash`; the trivial trace predicate with its hooks; the mirror; the sync
  slots.
- `Boot.lean`'s carving and set-up lemmas for the longer kernel and the disk with a
  request: each hart's boot configuration, clock cells, running token, program counter
  and registers, with `x29` to `x31` for the primary; the kernel's text; the flag; the
  request's read-only fields and the zero RAM the disk writes; the three simple devices;
  the disk's invariant, stage token and root through `diskReq_setup` and `disk_req_safe`.
  State them on the pieces of a power-on's resources, as T1d did.

**2. The assembly and the theorem.**  The line of stage M2 puts the thread's id in the
ambient instance: a hart's proof is then at its thread's instance, and the client builds
each hart's instance at the id the power-on reports.  Its first milestone will be merged
into the lane's branch while you work; the integrator tells you when.  Then merge the
lane's branch and finish:
- `toyBoot`, the boot client, in the form `riscvPowerAdequacy_noPromise` takes;
- `Safe.lean`: the closed theorem at a concrete functor list: for every run `τ` with
  `Fairness.Hyps τ`, `noStuck τ` (`toy/MachToy/Spec.lean`), with nothing else assumed
  beyond what the bundle carries.  If stage 2's premise on the initial state (the run
  starts at a given `g`) needs anything the bundle does not give, say what;
- `toy/MachToy.lean` imports `Slots`, `Boot` and `Safe` again.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green with the three modules in
  the root.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- `#print axioms` of the closed theorem shows only `propext`, `Classical.choice`,
  `Quot.sound` and `bv_decide` certificates of the linked files.  Report what it prints.
- The hypothesis this task tests: the twelve thread proofs fit the power-on on Lantana
  with no change, and T1d's carving and slots carry over with the change of names and the
  additions for the disk.  It is refuted by each thread proof whose statement had to
  change and each lemma of the base that was missing; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  `toy/MachCSL/Power.lean` and
  `Adequacy.lean` are yours from P1b, but the line of stage M2 is changing them now (the
  thread in the instance); do not edit them in milestone 1, and in milestone 2 only after
  the merge.
- Another prover is building the first UART with pinned bytes and the toy's trace
  predicate beside the trivial ones (`briefs/U3-…`), in new files.  This task keeps the
  trivial trace predicate and today's `primary_safe`; item 1 needs no more.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch and the two milestone commits; the closed theorem's statement in full and its
axioms; the boot client's statement; the functor list; what was refuted; what the final
assembly of the theorem (the client with promises, the pinned UART, items 2 to 6) will
have to change in these three files.
