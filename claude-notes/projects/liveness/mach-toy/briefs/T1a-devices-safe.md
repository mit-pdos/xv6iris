# Task T1a: the toy's UARTs and interrupt controller, safe

You prove that three of the machine's four devices are safe to run for ever under the toy
kernel: the two UARTs and the interrupt controller (PLIC).  Nobody drives the second UART
or the PLIC, and the first UART receives two bytes from hart 0.  It is part of stage M1 of
lane `mach-toy`, whose first theorem is "no thread is ever stuck".  The disk is a separate
task.

Terms.  Every device is a set of threads; its root thread runs the device's program for
ever.  A device's *mirror* is a ghost variable in two halves that follows its state: the
state interpretation holds one half, a proof or an invariant the other (`devFrag d s`).  A
device's step that emits an event (a byte on the wire, a byte from outside) needs the
client's consent, a *permit*, because the events' history is shared with the client's trace
predicate.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md`: "The kernel", "The theorem".
3. The device framework, `MachCSL/WpDev.lean` from line 400 to the end: `devFrag`,
   `devInv`, `devInvR`, `devObsPermit`, `DevSig.LocalO`, `devStepPermit`, `wpDev_localO` and
   the rules after it.  The models: `MachCSL/Dev/DevLang.lean`, `Dev/Uart.lean`,
   `Dev/Plic.lean`, `Dev/Fabric.lean`.  The pins the PLIC drives: `MachCSL/WireInv.lean`,
   `MachCSL/WpWire.lean`.
4. How xv6 proves the same threads against its drivers: `Xv6/UartInv.lean` and
   `Xv6/PlicInv.lean`.  Take their structure; the toy's invariants are far simpler, since
   it has no driver.
5. What a hart needs from a device: `toy/MachCSL/WpMmodeDev.lean` (`wp_m_sb_dev` and its
   premise `devWriteAU`), `MachCSL/SmodeDevDefs.lean`, and `toy/MachToy/RulesCheck.lean`.
6. The trivial trace predicate and its permits: `MachCSL/Resources.lean` (`obsPredTriv`,
   `obsInv`, `hartObsPermit_triv`) and `MachCSL/Adequacy.lean` from line 500
   (`obsPredAt` and its lemmas).

## What to produce

One new file of the overlay, `toy/MachToy/Devices.lean`, in namespace `MachToy`, imported
by `toy/MachToy.lean`.

1. For each of the two UARTs and for the PLIC: an invariant that holds the device's half
   of its mirror, with what the proof needs about the state and no more.  For this task the
   client's trace predicate is the trivial one, which accepts every event.
2. For each of the three: the theorem that the device's root thread is safe from its
   boundary, `wpDev d rootTask (pure ())`, from the invariant and the permits.  Use the
   generic rule for a device whose program is local (`wpDev_localO`) if it fits; say if it
   does not.
3. For the first UART: the premise of `wp_m_sb_dev`, that a hart may store a byte to the
   transmit register (offset 0), from the UART's invariant.  Then extend
   `toy/MachToy/RulesCheck.lean`, or add a lemma in your file, to show that the toy's two
   `sb` instructions step with it.
4. A lemma that sets the three invariants up from what a power-on hands the client: each
   device's half of its mirror at its reset state, the invariant of the pins, the trace
   invariant.  Read `powerBootRes` in `MachCSL/Power.lean:354` for what that is, and state
   your lemma on those pieces, not on `powerBootRes` itself, so that it survives the
   rewrite of the power thread's rule.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: a device that nobody drives is safe by the generic local
  rule, with an invariant that says nothing of a driver, and the first UART accepts the
  toy's two bytes under the same invariant.  It is refuted by each fact about a driver or a
  protocol that a proof needs; name it.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file (a file under
  `toy/MachCSL/` that is a symbolic link is the main tree's file), a lakefile, a manifest
  or Lantana.
- State everything on what the linked files export today (`wpDev`, `devFrag`, the
  permits).  The base under them is being moved onto another weakest precondition with the
  same statements; do not unfold `wpDev` or `devWP`.
- Do not import Lantana or `MachToy.Spec`: the base you stand on still reaches Iris-Lean's
  weakest precondition, which clashes with Lantana's language file on one name.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; each invariant in one line; each theorem's statement in one line; which
permits you used and where they come from; what the power-on must hand; what a later task
must change when the trace predicate stops being trivial; what is left.
