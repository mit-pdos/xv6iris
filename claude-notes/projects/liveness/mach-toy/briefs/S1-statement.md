# Task S1: the toy theorem's statement, as trace properties over the language

You write the five items of the toy kernel's theorem as trace properties of Lantana, over
MachCSL's language and the toy's addresses alone: no ghost state, no weakest precondition,
no proof of the items.  The owner reads these definitions before the proofs are built, so
they must be short, plain and checked against vacuity.

Terms.  An *era* is the time from a power-on to the next cut; its threads share a
generation.  A liveness item has the *era form*: whenever a trigger holds, later a goal
holds or the power is off.  A hart's *floor* of an address is the oldest position of the
store order that its next plain load of the address may read from; it only rises within an
era.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md`: "The kernel" and "The theorem".
   `claude-notes/projects/liveness/mach-toy/trigger-kinds.md`: why item 4's trigger is on
   memory.
3. How Lantana's toy machine states its theorem, at `.lake/packages/lantana`:
   `docs/toymach.md` §4, `Lantana/ToyMach/Spec.lean`, `SpecNoStuck.lean`, `SpecBytes.lean`,
   and the theorem's statement in `Lantana/ToyMach/Liveness.lean`.  `docs/temporal.md` and
   `Lantana/Temporal/LeadsTo.lean` for the operators; `docs/program-logic.md` §1 for runs
   with events (`EventCfg`, `Trace.events`).
4. The machine: `MachCSL/Lang.lean` from line 336 (expressions, observations, the state);
   `MachCSL/TsoMem.lean` for the memory's histories, the store order and `HRead.coh`;
   `MachCSL/Dev/Uart.lean` for the UART's state (`tx`, `wire`); `MachCSL/ObsTrace.lean` for
   how MachCSL already reads a list of observations (the eras of a trace, the bytes a UART
   has sent).
5. The new `MachCSL/Liveness/Fairness.lean` §1 and §2 (the crashed threads, activity, eras
   and generations on Lantana's behaviours), and how xv6's first target states the same
   notions for xv6's kernel: `git show e05287966:MachCSL/Liveness/Spec.lean`, sections 1
   and 9 (`EraLive`, `flagStored`, `pcOf`, `atSpinLoad`, `pastSpin`, and the lemmas that
   the facts hold at boot).  That file still uses the deleted theory; take its definitions
   of state predicates, not its temporal vocabulary.
6. `toy/MachToy/Kernel.lean`: the toy's addresses (`flagAddr`, `pcPastSpin`, …).

## What to produce

One new file of the overlay, `toy/MachToy/Spec.lean`, in namespace `MachToy`, imported by
`toy/MachToy.lean`.  It may import `MachCSL.Lang`, `MachCSL.ObsTrace`,
`MachCSL.Liveness.Fairness`, `MachToy.Kernel` and Lantana's temporal layer, configurations
and whatever module states "no thread is stuck".  It must not import `MachCSL.Resources`,
`MachCSL.Wp` or anything above them.

A run is a `Lantana.Trace (Lantana.EventCfg Expr GState Obs)`.  A state predicate reads a
position's configuration; an event predicate reads the events so far.

1. The state predicates, each a short definition with a docstring that says it in words:
   - the power is on; the power is off;
   - `flagStored`: the flag's history holds a store by hart 0 of the value 1, at a positive
     position of the store order (state it for the flag's first byte, as xv6's target
     does, and say why one byte suffices);
   - `seen x`: the flag is stored at some position and hart `x`'s floor of the flag's
     address is at or past it;
   - `pastSpin x`: hart `x`'s program counter is `pcPastSpin`;
   - the first UART's queue is not empty; the first UART has sent `n` bytes.
2. The event predicate `EventsWellFormed es`: power-on and power-off alternate, starting
   with a power-on, and in each era the bytes the first UART has sent are a prefix of
   `0x41, 0x42`.  Use MachCSL's own reading of a trace if `ObsTrace.lean` has one that
   fits; say which.
3. The era form, defined once with Lantana's leads-to: `T ⇝ₜ (B ∨ₜ off)`.
4. The five items as trace properties:
   1. no thread is ever stuck;
   2. always, the events so far are well formed;
   3. the era form of (the power is on and the flag is not stored) and (the flag is stored);
   4. for every hart `x` other than hart 0: the era form of (the power is on and `x` has not
      seen the stored flag) and (`pastSpin x`);
   5. for every `n`: the era form of (the first UART's queue is not empty and it has sent
      `n` bytes) and (it has sent more than `n`).
   And `ToySpec τ`, their conjunction.
5. The corollary's statement, as a definition: on a run whose power stays on from some
   position, there is a position from which items 3 to 5 hold in the plain form, without
   "or the power is off".
6. Checks against vacuity, as proved lemmas.  At least: in a state that satisfies
   `bootFacts` with the power on, the flag is not stored and no hart has seen it, so the
   triggers of items 3 and 4 hold right after every power-on; `seen x` and `flagStored`
   are not contradictory; `pastSpin x` and "the flag is not stored" can hold of different
   states of one hart (state what you can prove cheaply and say what you could not).

Do not state the theorem itself: its hypotheses are a bundle that another task is writing.
Do not prove any item.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- Every definition has a docstring a reader can check against the plan's sentence for it.
- The hypothesis this task tests: the five items can be stated over the language alone,
  with Lantana's operators and MachCSL's existing reading of traces.  It is refuted by a
  notion you had to define that Lantana or MachCSL should have had; list each.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file, a lakefile, a
  manifest or Lantana.  Do not define a temporal operator: use Lantana's.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; each definition's name with its statement in one line; which reading of traces
you took from `ObsTrace.lean`; the vacuity lemmas; anything you had to define that belongs
elsewhere; what is left.
