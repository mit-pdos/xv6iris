# Task T1c: the toy kernel's two hart programs, safe

You prove that the toy kernel is safe to run on a hart, from the hart's boot state: hart 0
through its eleven instructions to its halt, and any other hart through the spin to its
halt.  It is part of stage M1 of lane `mach-toy`, whose first theorem is "no thread is ever
stuck".  Liveness comes later; here a loop is closed by Löb induction.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md`: "The kernel".
3. A proof that chains instruction rules from a hart's boot state: `Xv6/SpecEntry.lean` and
   `Xv6/ProofEntry.lean` (the contract of `_entry` and its proof), with `MachCSL/Boot.lean`
   and `MachCSL/MConfBoot.lean` for the boot configuration `mBoot` and `bootConfOf`.
4. A spin closed by Löb induction over a shared flag: `Xv6/MainSecondaryParts.lean`
   (`ms_spin`), for the shape only.
5. What the toy has already, all under `toy/`:
   - `MachToy/Kernel.lean`, `MachToy/Addrs.lean`: the instructions, `toyText`, `text_instr`;
   - `MachToy/RulesCheck.lean`: every kind of rule applied once at a toy instruction;
   - `MachCSL/WpMmodeBranch.lean` (`wp_m_j`, `wp_m_beqz`), `MachCSL/WpMmodeDev.lean`
     (`wp_m_sb_dev`), `MachCSL/WpMmodeShared.lean` (`wp_m_ld_auv`, `wp_m_sd_au`);
   - `MachToy/Devices.lean`: `uartInv`, `step_sbA`, `step_sbB`;
   - `MachToy/Flag.lean`: `flagInv`, `flagPrim`, `flag_spin`, `flag_store`.
   The existing rules `wp_m_auipc`, `wp_m_lui`, `wp_m_li`, `wp_m_csrr_mhartid` are in
   `MachCSL/WpMmode*.lean`.

## What to produce

One new file of the overlay, `toy/MachToy/Harts.lean`, in namespace `MachToy`, imported by
`toy/MachToy.lean`.

1. `primary_safe`: hart `cpu` whose `mhartid` is 0, at `pcEntry` in the boot configuration,
   with the kernel's text, the flag's invariant and the primary's token of it, the first
   UART's invariant and the registers the program touches (`t0`, `t1`, `t2`, `t3`), is safe
   to run: `wpLoop cpu`.  It runs `auipc`, `csrr`, the branch taken, `lui`, the two bytes
   to the UART, the store of the flag, and then loops at `pcHalt` for ever.
2. `secondary_safe`: the same for a hart whose `mhartid` is not 0, without the primary's
   token and the UART: `auipc`, `csrr`, the branch not taken, the spin on the flag (a load
   that reads 0 goes round again; a load that reads 1 falls through), `j sechalt`, and the
   loop at `pcSecHalt` for ever.
3. State both in the continuation style of `Xv6/SpecEntry.lean` only if a later stage
   needs a continuation; otherwise as closed safety statements, which is what item 1 of
   the theorem needs.  Say which you chose and why.
4. A short section at the end, in the file's header or in your report: the list of
   resources each theorem takes, in the order a boot client must supply them, so that the
   task that builds them from a power-on's resources has its target.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: the toy's two programs are proved by chaining one rule
  per instruction, with no symbolic execution of the model in this file and no rule beyond
  those listed above.  It is refuted by each rule or lemma about the model that is
  missing; name it.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file, a lakefile, a
  manifest or Lantana.  If one of the toy's own files needs a small change (a lemma
  generalised, an implicit made explicit), make it and list it.
- State everything on what the linked files export today.  The base under them is being
  moved onto another weakest precondition with the same statements; do not unfold `wpLoop`,
  `wpHart` or `swp`.
- Do not import Lantana or `MachToy.Spec`: the base you stand on still reaches Iris-Lean's
  weakest precondition, which clashes with Lantana's language file on one name.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the two statements in full; the resources each takes; missing rules or
lemmas; changes to the toy's other files; what is left.
