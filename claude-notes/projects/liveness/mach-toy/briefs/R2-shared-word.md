# Task R2: a shared word in machine mode, and the toy's flag

You prove the two machine-mode rules the toy kernel still lacks, a plain load of a shared
word and a store to a shared word, and the invariant of the toy's flag that uses them.  The
flag is the word that hart 0 stores and every other hart loads in a loop; under the
machine's weak memory a load may read a stale value.  It is part of stage M1 of lane
`mach-toy` and prepares stage M2.

Terms.  The memory keeps, per byte, the history of its stores, ordered by position in the
*store order*.  A hart's plain load reads at a *view*, a position between the hart's floor
and the top of the order, and may so read an old value.  A hart's *floor* of an address
only rises within an era; a load leaves a persistent *receipt* of it (`floorLbAt`,
`MachCSL/Ctx.lean:72`).  An *accessor* is how a rule takes a resource out of an invariant
around one step.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md`: "The kernel".
   `claude-notes/projects/liveness/xv6-liveness-spec/target-1.md` §5 item 3 and §6: xv6's
   spin on `started` is the model, and the liveness proof will need the load's rule to hand
   the receipt of the floor it reached.
3. xv6's shared flag, which is the same pattern in supervisor mode: `Xv6/StartedInv.lean`
   (the invariant, `started_readAUr`, the absorbing lemmas), `MachCSL/ReadAUr.lean`
   (`readAUr`), the load `wp_s_lw_aur` (`MachCSL/WpSmodeFenceFloor.lean:515`), the load of a
   lock word that returns a floor receipt, `wp_s_lw_lockword` (`MachCSL/WpLock.lean:128`),
   the bridge `memModel_load_floor` (`MachCSL/Wp.lean:1547`), and how the primary stores
   `started` (find the rule its proof uses; `Xv6/MainStarted.lean` and the secondary's spin
   in `Xv6/MainSecondaryParts.lean` show both sides).
4. The machine-mode neighbours: `wp_m_ld` and `wp_m_sd` (`MachCSL/WpStore.lean`), which take
   the word owned; `toy/MachCSL/WpMmodeBranch.lean` and `WpMmodeDev.lean`, the rules task R1
   added; `toy/MachToy/RulesCheck.lean`.
5. `toy/MachToy/Kernel.lean` and `Addrs.lean`: `kSpin` is `ld t2, 0(t1)` at `pcSpin`,
   `kStore` is `sd t2, 0(t1)` at `pcStore`, the flag is the 8 bytes at `flagAddr`.

## What to produce

1. `toy/MachCSL/WpMmodeShared.lean`, new, in namespace `MachCSL`: generic rules of the
   framework, stated as their neighbours are.
   - A machine-mode plain load of a word through a read accessor: the caller supplies the
     accessor around the load's step; the continuation gets the value read, what the
     accessor says about it, and the receipts of the hart's floor at the view the load read
     at, for the bytes of the word.  Cover 8 bytes; cover the other widths if it costs no
     more.
   - A machine-mode store to a word through an accessor that hands the word's bytes for the
     store's step and takes them back with the new entry.  A store may be blocked by another
     hart's reservation and retried; treat that as `wp_m_sd` does.
2. `toy/MachToy/Flag.lean`, new, in namespace `MachToy`, imported by `toy/MachToy.lean`:
   - `flagInv`: the invariant of the toy's flag, after `Xv6/StartedInv.lean`.  Before the
     store the flag's bytes have only the boot image's entry; after it they have one more
     entry, hart 0's, with the value 1, at a position that a persistent resource names.
   - The step of the secondaries' load (`pcSpin`): it reads 0 or 1; it gets the floor's
     receipt at its view; and if a store at position `t` is recorded and the view is at or
     past `t`, it reads 1.
   - The step of the primary's store (`pcStore`): it moves the invariant to its second
     state and returns the persistent record of the store's position.
   - A lemma that sets `flagInv` up from the flag's bytes as a power-on hands them (each
     byte's history holds the boot image's zero; `flag_bootByte` in `Kernel.lean`).
3. Say in your report what the liveness proof of stage M2 will still need from the load's
   rule beyond the receipt: there the hart holds the count of the visibility assumption for
   the flag, and a load that is granted must be known to have read at or past the store.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpMmodeShared` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  Say which proofs raise the heartbeat limit, if any.
- The hypothesis this task tests: the supervisor-mode pattern of a shared flag carries to
  machine mode with the existing accessors and stage lemmas.  It is refuted by each new
  stage lemma or new accessor you need; name it.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file, a lakefile, a
  manifest or Lantana.
- State everything on what the linked files export today.  The base under them is being
  moved onto another weakest precondition with the same statements; do not unfold `wpLoop`,
  `wpHart` or `swp` beyond what the neighbouring rules do.
- Do not import Lantana or `MachToy.Spec`: the base you stand on still reaches Iris-Lean's
  weakest precondition, which clashes with Lantana's language file on one name.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; each rule and each step with its statement's shape in one line; `flagInv` in
words; new stage lemmas or accessors; what stage M2 needs beyond this; what is left.
