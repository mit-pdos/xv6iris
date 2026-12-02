# Task M2g: the receipts joined with the threads' proofs, and the dead case folded into the base

You bring your task M2f (the receipts of the floor) together with the three tasks that
were merged while you worked, and you fold the dead case into the two base lemmas, so
that the variants written beside the base shrink to wrappers.  After it the hart's base is
in the state the lane hands back.  It is a task of stages M2 and M3 of lane `mach-toy`.

Terms.  The *dead case* is the answer `genDead genId` that a step's accessor may give
when it opens the era's registry: the era is over.  A base lemma that has found the state
at the thread's generation refutes it with the generation's authority.  The *variants*
are the copies of the base lemmas with that case, written by tasks M3h and M3a in new
files while the base was being changed.

## The review of M2f

Accepted as it is: the receipts beside the thread's counts, handed to the callback at the
counts before the step and kept at each grant; the wait's rules with the credit alone;
`forkWPAt` at zero counts, since a fork always gives zero counts.  Your measure stands
for your branch; the integrator's gate follows this task's merge.

## What landed on `agent/mach-toy-next` while you worked

- **M2d** (`briefs/M2d-report.md`): `toy/MachCSL/WpAtPromise.lean` (a hart's operations
  on its era's group as model updates in front of a step; it unfolds `wpHartAt`),
  `toy/MachToy/ToyHart.lean`, `FlagPromise.lean`, `SecondaryPromise.lean`
  (`secondary_promise`, with the premise `noStaleWait` and copies of M2c's second-phase
  lemmas over the flag's invariant with its promise), `BootPromise.lean`.
- **M3h** (`briefs/M3h-report.md`): `toy/MachCSL/WpMmodeDevDead.lean`: `devWriteAUd`,
  `wpHartAt_lift_gen_dead` (262 of its 266 lines are your base lemma's),
  `wpHartIn_lift_paid_dead`, `swp_event_step_dead`, the device leaf, the stage,
  `execSpec_sb_dev_dead`, `wpIn_m_sb_dev_dead`, `wp_m_sb_dev_dead`;
  `toy/MachToy/UartStoreDead.lean`.
- **M3a** (`briefs/M3a-report.md`): `toy/MachCSL/WpDevDead.lean`: `wpDevAt_localD` on
  `lwp_dev_step` with the dead case, `wpDevAt_mupdD`, `wpDevAt_wit_allocD`;
  `toy/MachToy/UartRoot.lean`.

## What to produce

1. **The join.**  `git merge agent/mach-toy-next` into your line, and everything builds
   again: `WpAtPromise.lean` and the dead-case variant take the receipts;
   `secondary_promise` loses `noStaleWait`, and its copies of the second-phase lemmas
   follow `flagWaitOut` as it is now.
2. **The fold on the hart's side.**  `wpHartAt_lift_gen`'s callback may answer
   `genDead genId`, and the lemma refutes it.  Its existing callers keep their
   statements.  `wpHartAt_lift_gen_dead` goes, or is one line; the lemmas of
   `WpMmodeDevDead.lean` keep their statements, and you say how many lines of the file
   are left.
3. **The fold on the device's side.**  The same for `wpDevAt_lift_gen`, and
   `wpDevAt_localD` stands on it, if that makes it shorter; say what you did and why.
4. **The measure**: the lane's gate, the rest of the 286 linked modules, `lake build
   MachCSL` in the root.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy
  +MachCSL.WpAt +MachCSL.WpAtPromise +MachCSL.WpMmodeDevDead +MachCSL.WpDevDead
  +MachCSL.WpMmodeWait +MachCSL.WpMmodeWait2 +MachCSL.Ledger +MachCSL.WpDevDisk
  +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.WpMmodeDev4 +MachCSL.WpMmodeShared2
  +MachCSL.DiskImgRange +MachCSL.HartCustody +MachCSL.LiftMupd` is green, and so is the
  rest of the 286 linked modules.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.  A raised heartbeat or recursion limit is reported with its place and value.
- `secondary_promise` has no premise that cannot be discharged.  Report its statement and
  what `#print axioms` prints for it.
- The hypothesis this task tests: the fold changes no statement that a linked file or a
  thread's proof uses, and the variants shrink to what is new in them (the accessor with
  the dead case, the byte store at a bill, the rule for a local device's step).  It is
  refuted by each such statement that changed; list them.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- Another prover is proving the primary under its promises (task M2e), in new files under
  `toy/MachToy/`, on `agent/mach-toy-next` as it is now.  It uses `wpIn_m_sb_dev_dead`,
  `WpAtPromise.lean`, the schemas of `WpAt.lean`, `uart_store_au` and the lemmas of
  `UartRoot.lean` and `FlagPromise.lean`.  Keep the statements of those; if one must
  change, say so before you change it.
- A third prover is writing `toy/README.md`; leave it.
- A change to `Wp.lean` or `WpDev.lean` rebuilds everything above.  Batch your edits.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  If a
  build is killed, lower the threads to 2 and say so.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

As a file `briefs/M2g-report.md` on your branch: what the join changed in each file; the
two base lemmas' statements as they are now; the sizes of the two variant files before
and after; `secondary_promise`'s statement and axioms; the measure; what was refuted.
