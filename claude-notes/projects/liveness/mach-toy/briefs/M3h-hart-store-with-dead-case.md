# Task M3h: a hart's store to a device register whose accessor may answer that the era is over

You build the hart-side rule that lets a hart's store to a device register keep a link
that holds a share of the device's mirror: the store's accessor may answer "this era is
over", and the rule refutes that answer against the state interpretation.  It was item 2
of task M3a (`briefs/M3a2-dead-case-and-root.md`); it is cut out so that it runs beside
the device side.  It is a task of stage M3 of lane `mach-toy`.

Terms.  An *accessor* is how a rule takes a resource out of an invariant around one step.
`devWriteAU d off n w Ψ` (`MachCSL/SmodeDevDefs.lean`, a linked file) is the accessor of a
store of `n` bytes to device `d`'s register at `off`.  The *dead case* is the answer
`genDead g` of the era's crash registry when it is opened: the group has crashed.  At a
step of a live thread it cannot occur, but only the generation's authority, which the
state interpretation holds, refutes it.  A hart that keeps a link whose part holds a
quarter of a device's mirror must open the registry inside the store's accessor, so its
accessor must be allowed that answer.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `briefs/M3a-report.md` ("Where it fails", "The smallest changes") and
   `briefs/M3a2-dead-case-and-root.md` (the decision).
3. The byte store's path today, bottom-up: `lwp_hart_step` and `wpHartAt_lift_gen` in
   `toy/MachCSL/Wp.lean` (as the ledger's change left them; `briefs/M2b2-report.md` says
   how they changed), the event rules (`wpHartIn_lift_obs`, `swp_event_step_dep`), the
   device leaf `swp_sail_mem_write_dev` (`MachCSL/WpSmodeDev.lean`), the machine-mode stage
   `swp_checked_mem_write_dev1_M`, the execute-stage fact and `wp_m_sb_dev`
   (`toy/MachCSL/WpMmodeDev.lean`); the schemas at a bill (`toy/MachCSL/WpAt.lean`).
4. Your own `toy/MachCSL/WpAtPromise.lean`: the dead answer in front of a step.
5. How ToyMach's rules take the dead case: `wpDevAt_pop_acc_mupd` and its neighbours in
   `Lantana/ToyMach/RulesAt.lean`.

## What to produce

New files under `toy/MachCSL/`; no existing file changes.

1. **The accessor that may answer dead**: `devWriteAU`'s form with the alternative
   `genDead genId`, and the passage from `devWriteAU` to it.
2. **The path with the dead case**, each lemma its neighbour with the case passed down:
   a hart's step whose callback may answer dead (from `lwp_hart_step`, refuting the
   answer with the generation's authority); the event rule; the device leaf; the
   machine-mode stage for a byte; the execute-stage fact; the instruction's rule at a
   bill by the cycle schema, and its form at the empty bill.  Say how many lines are
   copies of a neighbour.
3. **A check that it fits its use**: the primary's store of a byte to the first UART,
   with an accessor that opens the UART's invariant and then the registry, takes the
   link's quarter of the mirror (`toyLink_store`, `toy/MachToy/Group.lean`) and answers
   dead if the registry does.  The pinned invariant with a quarter of the mirror is
   another prover's task and is not merged; state the check against what `Group.lean` has
   today, with the invariant's side as a premise, far enough to show that the accessor
   can be built.
4. **The fold**: what changes in `wpHartAt_lift_gen` and in the main tree's `devWriteAU`
   and leaves to have the dead case with no variant, as a list for the lane's hand-back.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` with your new modules
  (`+MachCSL.<name>`) is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
  The neighbours raise `maxHeartbeats` and `maxRecDepth` on the stage lemmas; you may do
  the same where a neighbour does, and you report each place and value.
- The hypothesis this task tests: the dead case passes from the base to the instruction's
  rule with no existing statement changed, each lemma a copy of its neighbour with one
  case added.  It is refuted by each existing statement that had to change and each lemma
  that needed a different proof; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.  Your branch already has
  `agent/mach-toy-next`; merge it again first (it has your M2d).
- Another prover is adding receipts of the floor to `wpHartAt` and the base lemma
  (`toy/MachCSL/Wp.lean`, task M2f); do not touch that file.  Keep your use of
  `lwp_hart_step` in one lemma, and say what M2f's change will ask of it.
- A third prover has the device side of the same decision (`wpDevAt_localD`, the first
  UART's invariant and root); do not build the device side, and leave
  `toy/MachToy/UartPinned.lean`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/M3h-report.md` on your branch: the accessor and the statements of the
path; the count of copied lines; the check of item 3; the fold; what was refuted.
