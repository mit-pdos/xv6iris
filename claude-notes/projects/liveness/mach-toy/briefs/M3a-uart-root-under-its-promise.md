# Task M3a: the first UART's root under its standing promise

You prove the device side of item 5 of the toy's theorem: the first UART's root thread,
which owes a standing promise `pops b` ("more than `b` bytes are sent, or the queue is
empty"), keeps it for ever: it discharges it at a send or at an empty queue, makes it
anew, and while the queue is not empty and its transmit arm is not chosen it waits on the
fairness of that arm.  For that the lane needs a rule for a device thread at a bill, which
does not exist yet.  It is the first task of stage M3 of lane `mach-toy`, and the device
side's counterpart of the harts' tasks D2 to M2b.

Terms.  A device's *root* is its thread that loops over the device's body; the body of a
UART chooses an *arm* (transmit, receive, idle) and runs it.  The *arm assumption*
`arm i k` says that the root at its choice infinitely often takes arm `k` infinitely
often.  A *local device* is one whose steps touch only its own state and emit
observations (`DevSig.LocalO`); `wpDev_localO` is its rule today, at the empty bill and
uniform in the thread.  A thread's *bill* is the set of obligations it pays fuel for at
each step; a step that lands on a subterm of the device's program is paid by the ledger,
and any other (the root's restart of its body) costs a *large unit* of each obligation.
The *link* is the group's resource of task G2; its UART part holds a quarter of the
device's mirror.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Your own reports: `briefs/G2-report.md` (the gap at the root's arms; what the pinned
   invariant must become; the boot hook), `briefs/U3-report.md` (the root under `pops b`
   at each arm; how a waiting primary finds the current `pops`), `briefs/S2-report.md`.
3. The harts' side, for the pattern: `briefs/D2-design.md`, `briefs/M2a-report.md` (the
   boundary that names obligation witnesses; the fuel of a lap), `briefs/M2b-report.md`.
4. `toy/MachCSL/WpDev.lean`: `wpDevAt i c B d tid m` (a device thread's weakest
   precondition at a thread, exact counts and a bill), the base lemma `wpDevAt_lift_gen`
   (who pays a step; the witnesses it names; the counts after the move), `wpDevAt_bill`,
   `devInvR`, `devStepPermit`, `wpDev_localO` and how it is proved.  `toy/MachCSL/
   Ledger.lean` (`DevBelow`, `ledgerEntry_dev_*`), `Bills.lean`.
5. `MachCSL/Liveness/Fairness.lean` §5 (the family `Arm`), `Arms.lean` (the declared
   arms), `Owned.lean` (`chooseMoves_move`: which arm a choice attempts and grants).
6. Lantana's ToyMach: `Lantana/ToyMach/Device.lean`, the device's standing promise with
   its wait, and `docs/toymach.md` §5.
7. `toy/MachToy/UartPinned.lean`, `Group.lean`, `Readings.lean`.

## What to produce

1. **A rule for a local device's root at a bill**, in a new file under `toy/MachCSL/`,
   proved from `wpDevAt_lift_gen` as it is stated: at a thread, exact counts and a bill;
   the device's invariant holds a share of the mirror, and at each step the client's
   accessor supplies the rest and runs its protocol (so that the link's quarter can
   join); the client names obligation and fairness witnesses at a step and gets their
   credits and outcomes; a step that lands below is paid by the ledger, and the restart
   of the body by a large unit of each obligation, which the client hands in.  State it
   for any local device; prove what the UART needs.
2. **The pinned UART's invariant for the link**, in `UartPinned.lean`: its share of the
   mirror is a quarter; it records which `pops` promise is the root's current one (its
   identifier and bound, half with the root) with what a waiter needs (its layer, its
   persistent part), and a persistent record of how many bytes are known sent.  The
   primary's three stores then open the invariant and the registry and keep the link
   (`toyLink_store`).  Say what changes in the statements of task U3 (`uart0_*_au`,
   `uart0_safe_pinned`, `devices_setup_pinned`, `primary_safe_pinned`) and keep the
   empty-bill forms working.
3. **The root under its promise**: from the pinned invariant, the era's registry and the
   root's records of its current promise, the root's weakest precondition at its thread
   and the bill of that promise, at its loop head.  At the transmit arm with a byte
   queued it sends, discharges `pops b` and makes `pops (b + 1)`; with the queue empty it
   discharges and makes `pops b` anew; at another arm with a byte queued it is paid by
   the credit of the transmit arm's witness.  Say what fuel a `pops` promise is made
   with.
4. **What the waiting primary gets**, as lemmas on the invariant, for stage M2's proof of
   the primary: at any of its steps, either byte `j` is known sent (so it can discharge
   `sends j` with `toyLink_delete_sends`), or it learns the root's current promise with
   its layer, to name as an obligation witness; and when that promise is found discharged,
   what held.
5. **The boot's part for the UART**, as a lemma for the boot hook: from the UART's mirror
   half at reset, the pinned invariant, the link's quarter, the counter's half for the
   primary, and the root's first promise `pops 0` made under the root's records.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  A raised heartbeat or recursion limit is reported with its place and value.
- The hypothesis this task tests: a device root keeps a standing promise with one new
  rule for a local device at a bill, built from `wpDevAt_lift_gen` as stated, and with no
  change to a replaced file of the base.  It is refuted by each such change you needed;
  say which and why, and do not make it without reporting first.

If item 3 does not close after three serious attempts, stop and report exactly where.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- The line of stage M2 is changing the base: `toy/MachCSL/Ledger.lean`, `Bills.lean`, the
  base lemmas of `Wp.lean`, `WpDev.lean` (the counts a thread holds may exclude one
  index), `Power.lean`, `Adequacy.lean`.  Do not touch them.  Keep your use of
  `wpDevAt_lift_gen` in the one new rule, so that its change reaches one proof.
- Another prover is proving the `ld` instruction with a wait and uses
  `toy/MachToy/Flag.lean`; leave that file.  `toy/MachToy/Slots.lean`, `Boot.lean` and
  `Safe.lean` close item 1 with the trivial UART; leave them, they must keep building.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/M3a-report.md` on your branch: the rule's statement in full; the
invariant as it is now; the root's theorem; the lemmas for the primary and for the boot;
the fuel; what changed in U3's statements; what was refuted; what xv6's devices (the
disk's root with its pop and drain arms, a DMA write that a reservation blocks) would need
beyond this.
