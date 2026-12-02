# Task M2e: the primary under its promises

You prove the last thread of the toy's theorem under promises: the primary hart, which
owes that the flag is stored and that each byte it stores to the first UART is sent.  It
runs its 23 instructions under a bill, discharges `stores` at the flag's store, keeps the
link at each byte store, and in its two loops waits on the standing promise of the UART's
root until its bytes have left.  It is the thread side of items 3 and 5, a task of stages
M2 and M3 of lane `mach-toy`.

Terms.  The toy's promises (`toy/MachToy/Readings.lean`): `stores` (the primary: the flag
is stored; layer 0), `sends j` (the primary: more than `j` bytes are sent; layer 1),
`pops b` (the UART's root: more than `b` bytes are sent or the queue is empty; layer 0),
`leaves x` (a secondary).  A thread's *bill* is the set of obligations it pays fuel for at
each step; an instruction costs `hartLarge` of each at its boundary.  An *obligation
witness* of a promise at a lower layer gives a credit at a step that names it while the
promise is pending; a credit pays out the witness's *package*.  The *link* is the group's
resource (`toyLink`); the UART's *invariant for the link* is `uartLinkInv`.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Your own `briefs/M3a-report.md` (what the waiting primary gets; `uart_store_au`;
   `uart_boot`) and `briefs/S2-report.md`.
3. `briefs/M2d-report.md` and its files, the model for a hart under a promise:
   `toy/MachCSL/WpAtPromise.lean` (the registry's operations in front of a step),
   `toy/MachToy/ToyHart.lean` (the hart's instance with the toy's group; the discharging
   resource of `stores`), `FlagPromise.lean` (`flagPInv`, `stores_discharge`),
   `SecondaryPromise.lean` (the proof's shape, the fuel's split), `BootPromise.lean`.
4. `briefs/M3h-report.md` and `toy/MachCSL/WpMmodeDevDead.lean` (`wpIn_m_sb_dev_dead`),
   `toy/MachToy/UartStoreDead.lean` (`uart0_writeAUd`, `primary_sbA_dead`).
5. `toy/MachCSL/WpAt.lean`: the schemas at a bill, `wpIn_m_branchz_obl`, `lapPackage`,
   `lap_refill`, `lapPackage_fill`.  The execute-stage facts of the driver's
   instructions: `execSpec_sw_dev` (`toy/MachCSL/WpMmodeDev4.lean`), `execSpec_lhu_auv`
   (`WpMmodeShared2.lean`), and those of `lui`, `addi`, `li`, `j`.
6. `toy/MachToy/Harts.lean` (`primary_safe`) and `Driver.lean` (`driver_safe`,
   `poll_safe`, `third_safe`): the same code at the empty bill.  `DiskReq.lean`
   (`drvStore_au`, `poll_au`).

## What to produce

New files under `toy/MachToy/`.  The files of item 1's client (`Harts.lean`,
`Driver.lean`, `Boot.lean`, `Safe.lean`) stay as they are.

1. **What the primary holds of its promises**, and their fuel: for `stores` and for each
   `sends j`, the registry's records and a reserve.  Say the reserve of each as a sum
   with its reason: the instructions it runs while the promise is pending, and the
   packages of its waits.
2. **From the kernel's entry to the flag's store**, under the bill of `stores`, `sends 0`
   and `sends 1`: one schema per instruction; the two byte stores through
   `wpIn_m_sb_dev_dead` and `uart_store_au`, which keep the link; the flag's store with
   `stores_discharge`.
3. **The driver under the bill of the bytes' promises that are still pending**: the
   straight-line code to the poll; the poll's loop, where in front of each lap the primary
   discharges a `sends j` whose byte is known sent (`uart_peek`, `guar_sendsR`,
   `toyLink_delete_sends`), or names the root's current `pops` and is paid by its credit,
   and where it follows the root's promise when it is found discharged
   (`uart_seen_discharged`); the loop at the empty bill when nothing is pending.  The
   poll's exit holds `sectorDone`.
4. **The third byte and the halt**: the primary makes `sends 2` in a model update in
   front of the third store, stores `0x43` with `sectorDone`, and waits in the halt's
   loop until every `sends j` is discharged; then the halt at the empty bill.
5. **The theorem**: at the primary's instance (`ToyHart`), from its boot resources, the
   kernel's text, the flag's invariant with its promise, the UART's invariant for the
   link with the counter at 0, the disk's invariant and stage token, the era's
   certificate, and its promises with their reserves: the hart's weakest precondition at
   their bill, from the kernel's entry.  No premise that cannot be discharged, unless you
   find one; then say which and why.
6. **The boot's part**: the lemmas by which the boot hook makes `stores`, `sends 0` and
   `sends 1` under the primary's records with these reserves, and the weakest
   precondition it owes for the primary.

If the theorem does not close after three serious attempts at one of its parts, stop and
report exactly where; a part that is done stays committed.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules is green, and
  `Slots`, `Boot`, `Safe` still build.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- `#print axioms` of the theorem: report what it prints.
- The hypothesis this task tests: a hart that owes several promises at two layers, makes
  one on the way and waits for a device runs on the rules that exist: one schema per
  instruction, the registry's operations in front of a step, the store with the dead
  case, the boundary that names obligation witnesses.  It is refuted by each lemma of an
  existing file that had to change and each rule of a new kind; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Start with
  `git merge agent/mach-toy-next`: it has your M3a and task M3h.
- Another prover is adding receipts of the floor to `wpHartAt` and the base lemma
  (`toy/MachCSL/Wp.lean`, task M2f); do not touch the base's files.  Your proof stands on
  the schemas and rules, which keep their statements; say if a step of yours unfolds
  `wpHartAt`.
- A third prover is writing `toy/README.md`; leave it.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/M2e-report.md` on your branch: what the primary holds and the reserves;
the theorem in full; the statements of the lemmas for the boot; what `#print axioms`
prints; what was refuted; what the boot hook with promises must assemble from this task,
M2d's and M3a's (the era's first promises, the link at their tags, the forked threads'
weakest preconditions at their bills).
