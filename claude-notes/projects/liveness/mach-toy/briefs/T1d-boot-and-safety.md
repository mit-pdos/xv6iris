# Task T1d: the toy's boot client, and its closed safety theorem on today's base

You assemble the toy's twelve thread proofs into the client of a power-on, and close a
first theorem: every finite run of the machine with the toy kernel has no stuck thread.  It
is stated on MachCSL's base as it is in the main tree today, before the base moves onto
Lantana, and so checks every proof of the toy end to end.  It is part of stage M1 of lane
`mach-toy`.

Terms.  At every power-on the power thread forks 8 harts and the root threads of 4
devices, and hands the *boot client* the resources of the fresh era (`powerBootRes`): each
hart's register cells, every byte of memory at the boot image, the devices' mirror halves,
and more.  The boot client owes the forked threads' weakest preconditions.  The client
also fills the slots of the machine's fixed ghost-state record: its trace predicate, its
crash predicate, and the hooks the power thread runs at power events.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/durability-facts.md`, "What a client must
   supply, and what is ready".
3. The main tree's `MachCSL/Power.lean` (`powerBootRes`, `wp_power` and its hooks,
   `wpLoop_ofEra`) and `MachCSL/Adequacy.lean` (`riscvPowerAdequacy` with its parameters,
   `obsPredAt` and its lemmas, `backId`, `powerHook_emp`).
4. How xv6 builds its boot client from the same resources: `Xv6/SystemBootEra.lean`,
   `Xv6/BootHart.lean`, `Xv6/BootCarveHart.lean`, `Xv6/BootConfig.lean`,
   `Xv6/BootSharedDev.lean`, `Xv6/BootBridge.lean`, and its slots, `Xv6/SystemSlot.lean`,
   `Xv6/AppIface.lean`.  They cannot be imported in the overlay; read them as the model.
5. The toy's pieces, all under `toy/MachToy/`: `Kernel.lean` (`toyText`), `Flag.lean`
   (`flag_alloc`), `Devices.lean` (`devices_setup`, `devFrags_reset`), `Disk.lean`
   (`disk_setup`), `Harts.lean` (`primary_safe`, `secondary_safe` and the list of resources
   each takes).

## What to produce

New files of the overlay under `toy/MachToy/`, in namespace `MachToy`, imported by
`toy/MachToy.lean`.

1. `Boot.lean`: the boot client.  From a power-on's resources at a booted machine it gives
   the weakest precondition of each of the 8 harts at its cycle boundary and of each of the
   4 device roots, in the form `wp_power`'s premise `Hboot` asks.  Inside, it carves each
   hart's boot configuration, clock cells, running token, program counter and registers
   out of the register cells; builds `toyText` and the flag's invariant from the memory
   cells; sets the four devices up; and applies `primary_safe` and `secondary_safe`.
   State the carving lemmas on the pieces of `powerBootRes`, so that they survive the
   rewrite of the power thread's rule.
2. `Slots.lean`: the slots of a client that claims nothing of its trace and writes nothing
   to its disk: the trivial trace predicate with its power hook and its user-boundary
   hooks; a crash predicate that owns the disk's fragments and the swap counter, with its
   projection and its swap hook; the mirror; the sync slots.  Use the ready trivial pieces
   where they exist, and say which you had to write.
3. `Safe.lean`: the closed theorem, from `riscvPowerAdequacy`: for every run of any length
   from the pool `[Expr.power]` with the generation 0 and the power off, every thread of
   the reached configuration can step.  Its only hypotheses are those on the initial state
   that the adequacy theorem asks.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- `#print axioms` of the closed theorem shows only `propext`, `Classical.choice`,
  `Quot.sound` and `bv_decide` certificates.  Report what it prints.
- The hypothesis this task tests: the twelve thread proofs fit a power-on's resources with
  no change to any of them.  It is refuted by each thread proof whose statement had to
  change; say which and why.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file, a lakefile, a
  manifest or Lantana.  If one of the toy's own files needs a small change, make it and
  list it.
- The base is being moved onto another weakest precondition.  `Boot.lean`'s carving and
  set-up lemmas and `Slots.lean`'s slots are meant to survive that move; `Safe.lean` will
  be proved again from the new adequacy theorem.  Keep what depends on the form of
  `wp_power` and `riscvPowerAdequacy` in `Safe.lean` and at the end of `Boot.lean`.
- Do not import Lantana or `MachToy.Spec`: the base you stand on reaches Iris-Lean's
  weakest precondition, which clashes with Lantana's language file on one name.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the closed theorem's statement in full and its axioms; the boot client's
statement; the slots you wrote and the ones you reused; any thread proof that had to
change; what is left.
