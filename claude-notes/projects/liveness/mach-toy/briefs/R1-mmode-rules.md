# Task R1: the machine-mode rules the toy kernel lacks that need no bill

You prove three instruction rules for machine mode that MachCSL does not have and the toy
kernel needs: the plain jump, the conditional branch, and a byte stored to a device
register.  They are part of stage M1 of lane `mach-toy`.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md`, "The kernel".
3. How an instruction rule is built today: `MachCSL/WpCycleDefs.lean` (`execSpec`,
   `execSpecP`, `execSpecClk`, `fetchSpec`, `pcIs`), `MachCSL/WpCycle.lean`
   (`wpLoop_m_instr`, `wpLoop_m_instr_tok`), then one small worked pair:
   `execSpec_jalr_x0` and `wp_m_jalr_x0` in `MachCSL/WpMmodeCtl.lean`.  `wp_m_jal` is in
   `MachCSL/WpMmode.lean:417` and asks `rd ≠ 0`.  `wp_m_sd` in `MachCSL/WpStore.lean:188`
   is a machine-mode store to RAM.  `Xv6/ProofEntry.lean` shows a proof that chains rules.
4. The supervisor-mode counterparts, for what the execute stage of each instruction does:
   `wp_s_j` and `wp_s_jal` (`MachCSL/WpSmodeRules.lean:406`), the supervisor-mode branch
   rules in the same file, and `wp_s_sb_dev` (`MachCSL/WpSmodeDev.lean:510`) with the
   device definitions it uses (`MachCSL/SmodeDevDefs.lean`, `MachCSL/WpDev.lean` for the
   device mirrors and the permit of an observed step).
5. `MachCSL/Tactics.lean` for `swp_run` and the other tactics of the leaf proofs, and
   `claude-notes/optimization.md` for what keeps such a proof fast.

## What to produce

New files of the overlay, under `toy/MachCSL/`, in namespace `MachCSL`.  They are generic
rules of the framework, not facts about the toy, and the switch keeps them.  State each as
its neighbours are stated: an `execSpec…` lemma for the execute stage, proved by running
the Sail term, and a `wp_m_…` rule derived from the cycle schema.

1. `toy/MachCSL/WpMmodeBranch.lean`:
   - `wp_m_j`: `jal x0, imm`.  The next program counter is `pc + signExtend imm`; no
     register is written.
   - `wp_m_beq` and `wp_m_bne`, for two registers that are not `x0`, and the forms the toy
     uses, with the second register `x0`: `wp_m_beqz` and `wp_m_bnez`.  The next program
     counter is the target if the condition holds and `pc + 4` otherwise; state it with an
     `if` on the decidable condition, as the supervisor-mode rules do.  If one statement
     covers all six conditions of `BTYPE` at no extra cost, prove that and derive the four.
2. `toy/MachCSL/WpMmodeDev.lean`:
   - `wp_m_sb_dev`: `sb rs2, imm(rs1)` in machine mode to a register of a UART.  Follow
     `wp_s_sb_dev` for the device side (the mirror of the UART's state, the permit when the
     store is observed) and `wp_m_sd` for the machine-mode side.  The toy stores to offset 0
     of the first UART, the transmit register; the rule should cover every register of both
     UARTs if that costs no more.
3. If the toy kernel's bytes have landed in your worktree (`toy/MachToy/Kernel.lean` states
   its decode facts), add a file `toy/MachToy/RulesCheck.lean` that instantiates each new
   rule at the toy's instruction of that kind, to show that the rule's premises fit the
   decode facts.  If they have not, skip this.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.WpMmodeBranch +MachCSL.WpMmodeDev` is
  green (and `lake build MachToy` if you added item 3).
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  `set_option maxHeartbeats … in` on a leaf proof is what the neighbours do and is allowed;
  say which proofs needed it and how much.
- The hypothesis this task tests: the three kinds of rule follow from the existing schema
  and stage lemmas, with no new stage lemma.  It is refuted by each lemma about the cycle
  or about a stage that you have to add; put it beside the rule and name it in your report.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a file of the main tree's
  `MachCSL/` (a file under `toy/MachCSL/` that is a symbolic link is the main tree's file),
  a lakefile, a manifest or Lantana.
- The rules are stated on the base as it is today (Iris-Lean's weakest precondition).  The
  base is being moved onto Lantana with the same statements, so use only what the linked
  files export; do not unfold `wpLoop`, `wpHart` or `swp` beyond what the neighbours do.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the rules with their statements' shapes in one line each; what builds and the
time of each file; the heartbeat options; any stage lemma you added; what is left.
