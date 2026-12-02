# Task M2d: the flag with its promise, and a secondary under its promise

You prove the thread side of item 4 of the toy's theorem: a secondary hart, which owes the
promise that it will be past the spin, keeps it.  It waits first on the primary's promise
that the flag is stored, then on the visibility of that store, and discharges its promise
at `0x80000014`.  For that the flag's invariant must carry the primary's promise and give
out the knowledge of the store that the group's link needs.  It is the first proof of a
thread under a promise on MachCSL's rules, a task of stage M2 of lane `mach-toy`.

Terms.  A *promise* is an obligation with an until, made through the era's crash
registry; the toy's are `stores` (the primary: the flag is stored, layer 0) and
`leaves x` (secondary `x`: it is past the spin, layer 1).  A thread's *bill* is the set of
obligations it pays fuel for at each step; each instruction costs one *large unit* of each.
An *obligation witness* of another thread's promise at a lower layer gives a credit at
every step that names it while the promise is pending; a *fairness witness* gives a credit
at a refused attempt; a credit pays out the witness's *package*.  The *link* is the
group's resource (`toyLink`, task G2); a thread that opens the registry gives it back at
the tags it leaves.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `briefs/M2a-report.md`, "The secondary's proof of item 4, in outline" and the fuel;
   your own M2c files (`toy/MachToy/FlagWait.lean`: `flag_spin_wait`, `flag_lap_wait`,
   `flag_wait_phase2`, `wpLoopB_fresh_wit`); `briefs/G2-report.md` (what the flag's
   invariant must give up; `toyLink_open`, `toyLink_close`, `toyLink_delete_leaves`,
   `storeKnown`, `seenKnown`).
3. Lantana's ToyMach, which proves the same thread for its machine:
   `Lantana/ToyMach/Harts.lean` (`storeInv_alloc`, `storesSnap_of_discharged`,
   `spin_wait_flagStored`, `spin_wait_inv`, the secondary's theorem), `docs/toymach.md` §5
   and §6, and `docs/crash-registry.md` §6 (the members' operations).
4. `toy/MachCSL/WpAt.lean`: the schemas at a bill, `wpLoopIn_restart_obl` and
   `wpIn_m_branchz_obl` (the boundary that names obligation witnesses), `lapPackage`,
   `lap_refill`, `lapPackage_fill`.  `toy/MachCSL/Bills.lean`: `bill_obl_new`,
   `bill_erase_discharged`.  `toy/MachCSL/Resources.lean`: `eraSpec`, `genCertAt`.
5. `toy/MachToy/Flag.lean`, `Harts.lean` (`secondary_safe`, the same code at the empty
   bill), `HartsAtThread.lean` (the toy's instance at a thread), `Group.lean`,
   `Readings.lean`.

## What to produce

New files under `toy/MachToy/`; `Flag.lean`, `FlagWait.lean` and `Harts.lean` stay as they
are, because item 1's client stands on them.

1. **The flag's invariant with its promise**, beside `flagInv`.  Before the store: the
   flag's bytes at the boot value, and the record of the primary's promise `stores`, so
   that the promise found discharged contradicts this state; with it what a waiter needs
   to name the promise (its identifier, its layer).  After the store: the record of the
   store's position, and the knowledge of the store's entry that the link takes
   (`storeKnown`), persistent.  Its set-up at a power-on from the flag's cells and the
   promise the boot hook made.
2. **The accessors**: the secondaries' load, without and with a wait, which on reading 1
   hands out the knowledge of the store with the receipt of the hart's floor
   (`seenKnown`); and the primary's store, as the lemma the primary's proof will use: the
   store's step discharges `stores` and leaves the invariant in its second state.  For the
   primary's side, state what the discharge needs of the primary's records and keep the
   link (`toyLink_delete_stores`); the primary's whole proof is another task.
3. **The secondary under its promise**: at its thread's instance, with the toy's group,
   from its boot resources, the flag's invariant, the era's certificate and its promise
   `leaves x` with its fuel: the hart's weakest precondition at the bill of that promise,
   from the kernel's entry.  The prelude; the first phase, lap after lap on the credit of
   the witness of `stores`; the passage when `stores` is found discharged; the second
   phase with `flag_wait_phase2`; at `0x80000014` the discharge of `leaves x` with
   `toyLink_delete_leaves`, and the halt at the empty bill.
4. **Its premises that are not yet dischargeable**, kept explicit and few: `retriesPaid`
   at the secondary's bill, which the ledger's change removes; and the case of a grant
   before the load, which the floor's receipts remove.  State the theorem so that each
   goes by deleting a premise.
5. **The boot's part**: the lemma by which the boot hook makes `leaves x` under a
   secondary's records with the fuel the proof needs, and what it must hand the hart.

If the secondary's theorem does not close after three serious attempts, stop and report
exactly where.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- `#print axioms` of the secondary's theorem: report what it prints.
- The hypothesis this task tests: a hart keeps a promise on MachCSL's rules with one
  schema per instruction, the two kinds of wait, and the registry's operations in model
  updates in front of a step; nothing of the base changes.  It is refuted by each lemma of
  an existing file that had to change and each step that needed a rule of a new kind; list
  them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Start with `git merge
  agent/mach-toy`: it brings task G2 (`toy/MachToy/Group.lean`) and a rename in
  `toy/MachCSL/WpAt.lean` (`execSpecPP.frameRes`, which clashed with the main tree's
  `execSpecPP.frame`).
- The line of stage M2 is changing `toy/MachCSL/Ledger.lean`, `Bills.lean`, the base
  lemmas of `Wp.lean`, `WpDev.lean`, `WpAt.lean`, `Power.lean`, `Adequacy.lean`.  Do not
  touch them.  Another prover is building the first UART's side (`UartPinned.lean`, new
  rules for device stores); leave those.
- A registry opened inside a step's accessor may answer that the era is over, and the
  accessor cannot refute it today.  Open the registry in a model update in front of a
  step, where the dead case ends the proof by the rule for a dead hart, unless a step
  truly needs it open; if one does, stop and say which.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/M2d-report.md` on your branch: the invariant in full; the accessors'
statements; the secondary's theorem with its premises; the fuel of `leaves x`; what
`#print axioms` prints; what was refuted; what the primary's proof (its promise `stores`
and its bytes' promises, with the driver's code at a bill) can reuse and what it needs.
