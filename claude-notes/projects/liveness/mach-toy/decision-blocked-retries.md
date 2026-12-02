# A decision for the owner: the blocked retry of an access that is not wholly in RAM

A hart that owes a promise cannot pay for a blocked retry of a store whose footprint is
not wholly in RAM, because the machine blocks such a store and the declared progress
assumption does not cover it.  Closing the gap needs a change to the machine's definition
or to the assumption, and both are the owner's to decide.  The integrator recommends the
change to the assumption.  Until the owner decides, the work goes on with that change on a
branch of its own, not merged into the lane's branch.

Written by the integrator on 2026-12-02, from `briefs/M2b-report.md` ("Milestone 3: where
it fails").

Terms.  A hart's store or exclusive read is *blocked* while another hart's reservation
overlaps its footprint; the hart then steps in place, a *blocked retry*.  A thread that
owes a promise pays fuel at each of its steps, and a step in place is paid by a credit of a
*witness* of a fairness assumption, here the hart's *progress assumption* `hart i`: a hart
with a pending access infinitely often steps with it unblocked.

## The gap

| definition | where | what it says |
|---|---|---|
| `blockedStep` | `MachCSL/Lang.lean:530` | a write, or an exclusive read, is blocked when another hart's blocking reservation overlaps its footprint, wherever the footprint lies |
| `Hart.pending` | `MachCSL/Liveness/Fairness.lean:915` | the enabling condition of `hart i`: the hart's head event is a store or an exclusive read whose footprint is in RAM (`ramBytes pa n`) |

So a store whose footprint straddles the boundary of RAM can be blocked and retried, and
that retry is not an attempt of `hart i`.  No witness gets a credit, and the retry cannot
be paid.  Verified code never makes such an access: once it is unblocked it is stuck, and
every rule for a store asks that its footprint is in RAM or in a device.  But the two
generic rules that allow a blocked retry (`swp_event_step_dep` and its neighbour) do not
know their event's footprint, so the base cannot tell.  The same gap exists for a device's
DMA write (`Dma.pending`).

Without a fix, every rule at a bill that is not empty keeps the condition `retriesPaid`:
no event of the hart is ever blocked.  That condition cannot be proved in the toy without a
new ghost protocol, and it is false in xv6.

## The three ways to close it

| way | file | what changes | cost |
|---|---|---|---|
| 1. The machine blocks only an access whose footprint is in RAM; a straddling access is stuck at once | `MachCSL/Lang.lean` | a trusted definition of the machine | proofs that case on `blockedStep` in five files of the main tree (`DiskOf`, `ObsTrace`, `DecodeBridge`, `URunRW`, `Liveness/Cycle`), on the main tree's base as well |
| 2. The progress assumption covers every pending store and exclusive read, in RAM or not (`Hart.pending` without `ramBytes`; the same for `Dma.pending`) | `MachCSL/Liveness/Fairness.lean` | a declared assumption, so the hypothesis of every liveness theorem | the lemmas of the two families; nothing outside `MachCSL/Liveness/` |
| 3. The generic rules ask their caller, at a blocked step, that the footprint is in RAM | `Wp.lean` and five linked files | six statements of the base's generic rules, and the proofs of eleven leaves | five more files replaced in the overlay; at the switch, eleven proofs edited |

The prover recommends the first: the language then matches the assumption, and no rule
changes.

Judgment, the integrator's: the second.  It touches nothing that the safety proofs of
MachCSL and xv6 stand on, where the first changes the machine's definition under all of
them.  The assumption it states is the same axiom of progress, read for every access that
the machine can block, and it differs from today's only on accesses that verified code
never makes.  The third needs no decision of the owner, but it changes statements of the
base for a case that cannot occur, which is what the lane's rule for the base avoids.

## What goes on meanwhile

The ledger's change (it holds a witness of `hart i` for each hart with a bill and pays a
blocked retry from its credit) is the same under the first and the second way; they differ
in one lemma, "a blocked step is an attempt of `hart i`".  So that task goes on, with the
second way's change of `Hart.pending` as one commit on the task's branch.  The lane's
branch does not take that commit before the owner has decided.  If the owner chooses the
first or the third way, the commit is dropped and the one lemma is proved the other way.

## Addendum: the second way as built

Added by the integrator on 2026-12-02.  The ledger's change is done with the second way,
and both are on branch `agent/mach-toy-next`, which the lane's branch `agent/mach-toy`
does not contain.  All later work of the lane is on `agent/mach-toy-next`.

The change of the assumption is commit `da3dd7b05`.  `Hart.pending` loses `ramBytes pa n`.
What followed from it in `MachCSL/Liveness/`:

- `Hart.served_of_unblocked` and `Hart.exists_served` take `ramBytes pa n` as a
  hypothesis.
- `Hart.pending_of_blocked` and `enabled_of_blocked_step` take that the footprint is not
  on devices: the device arm of an event's step does not look at reservations.
- `enabled_until_hit`, `progressOrCut_of_strongFair`, `strongFair_iff_progressOrCut`,
  `response_of_strongFair` and `strongFair_iff_response` take a new invariant at the
  behaviour's start: `resvRam`, every reservation lies in RAM.  It is proved of a booted
  state and kept by every step (`MachCSL/Liveness/Cycle.lean` §4b).
- Six theorems of `tools/audit/liveness.txt` change statement; no name changes.
- `lake build MachCSL` in the root is green, 737 jobs.

If the owner chooses the first or the third way: `da3dd7b05` is reverted, and
`blockedStep_drop` (`toy/MachCSL/Wp.lean`), the lemma "a blocked step is an attempt of
`hart i`", is proved the other way.  Nothing else of the ledger's change depends on the
choice.
