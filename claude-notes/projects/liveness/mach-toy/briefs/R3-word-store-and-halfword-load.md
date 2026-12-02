# Task R3: a word stored to a device register and a halfword loaded from a shared word

You prove the two machine-mode rules that the toy kernel's disk driver lacks.  Each
differs from a rule that exists only in the width or in the mode.  It is a task of stage
M5 of lane `mach-toy`; it does not depend on the stage's longer kernel, so it is done on
the lane's branch and merged there.

Terms.  An *accessor* is how a rule takes a resource out of an invariant around one step:
the caller supplies it, and the rule runs it at the event's step.  `devWriteAU d off n w Ψ`
(`MachCSL/SmodeDevDefs.lean:40`) is the accessor of a store of the `n` bytes `w` to
device `d`'s register at offset `off`, returning `Ψ`.  `readAUv cpu pa n K ts Φ`
(`toy/MachCSL/WpMmodeShared.lean:53`) is the accessor of a plain load of `n` bytes at `pa`,
whose result `Φ` may depend on the value and on the view the load read at.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. The two rules' neighbours, which are the models: `toy/MachCSL/WpMmodeDev.lean`
   (`swp_checked_mem_write_dev1_M`, `wp_m_sb_dev`: a byte to a device register in machine
   mode) with `MachCSL/WpSmodeDev4.lean` (`swp_checked_mem_write_dev4_S`, `wp_s_sw_dev`:
   a word to a device register in supervisor mode, with the device leaf `devWordOk`); and
   `toy/MachCSL/WpMmodeShared.lean` (`wp_m_ld_auv`: an 8-byte plain load through `readAUv`
   in machine mode, with its stage `load8` and the leaf `swp_sail_mem_read_plain_auv`) with
   `MachCSL/WpSmodeFenceFloor.lean:337` (`wp_s_lhu_aur`: a halfword in supervisor mode).
3. `briefs/R1-mmode-rules.md` and `briefs/R2-shared-word.md`, and the log's entries for R1
   and R2: how those rules were built and what they cost.

## What to produce

New files of the overlay under `toy/MachCSL/`, in namespace `MachCSL`; do not edit the
existing rule files unless a lemma there must be generalised, and then say which.

1. `wp_m_sw_dev`: `sw rs2, imm(rs1)` in machine mode to a device register, through
   `devWriteAU d off 4 w Ψ`, stated as `wp_m_sb_dev` is with the width 4.  With the
   execute-stage fact as a statement of its own (`execSpec…`), as the neighbours have it,
   because a hart that owes a promise applies a cycle schema at its bill to that fact.
2. `wp_m_lhu_auv`: `lhu rd, imm(rs1)` in machine mode, a plain load of two bytes through
   `readAUv cpu pa 2 K ts Φ`, zero-extended, stated as `wp_m_ld_auv` is with the width 2.
   With its execute-stage fact as a statement of its own.
3. A check that the two fit their use.  On the stage's line (branch
   `agent/sub-agent-a92e400b91e76bea3`, read it with `git show`; do not merge it) the
   driver's accessors are `drvStore_au : diskReqInv γ ∗ stageTok γ k ⊢ devWriteAU .virtio
   (drvOff k) 4 (drvWord k) (stageTok γ (k + 1))` and `poll_au : diskReqInv γ ⊢ readAUv cpu
   (reqUsed + 2#64) 2 K [] (fun w _ => iprop(⌜w = 0#16⌝ ∨ sectorDone))`
   (`toy/MachToy/DiskReq.lean`), and the instructions are `sw t5, 0x80(t4)` and
   `lhu t2, 2(t5)` with their decode facts in `toy/MachToy/Kernel.lean` there.  Say in
   your report that your rules' accessor premises are these forms exactly, or what differs.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules
  (`+MachCSL.<name>`) is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  The neighbours raise `maxHeartbeats` to 4,000,000 and some raise `maxRecDepth`; you may
  do the same where a neighbour does, and you report each place and value.
- The hypothesis this task tests: each rule is its neighbour with the width changed, built
  from stage lemmas and leaves that exist.  It is refuted by each new leaf or new accessor
  you needed; name it.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Other provers are changing `toy/MachCSL/Wp.lean`, `WpAt.lean`, `Ledger.lean`,
  `Bills.lean`, `Power.lean` and `Adequacy.lean`.  Do not touch them.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the two rules' statements and their execute-stage facts in full; the options
raised; what was refuted; the answer to item 3.
