# Task L3c: `Spec.lean` on Lantana, and the audit's list

You move the last file of xv6's liveness directory onto Lantana: the statement of xv6's
liveness theorem and its first target.  With it the directory is wholly on Lantana's theory
of fairness and trace properties, and xv6's own copy of that theory is gone.  You also
bring the audit's list of liveness theorems up to date.

The owner's rule, 2026-12-01: Lantana is the theory of fairness and trace properties that
xv6's verification builds on.  xv6 keeps no theory of its own, and no bridge.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/liveness-on-lantana-map.md` (the row for
   `Spec.lean`), the fates files `briefs/L1-fates.md`, `L2-fates.md`, `L3a-fates.md`, and
   `claude-notes/projects/liveness/mach-toy/trigger-kinds.md`.
3. The files that are on Lantana already: `MachCSL/Liveness/Fairness.lean`, `Cycle.lean`,
   `Arms.lean`, `Owned.lean`, `Gates.lean`, `DiskProtocol.lean`, and `Hyps.lean`, the bundle
   of hypotheses on a run with events.
4. `MachCSL/Liveness/Spec.lean`, which is still on the deleted theory, and
   `claude-notes/projects/liveness/xv6-liveness-spec/target-1.md`, which explains its
   last section.
5. `toy/MachToy/Spec.lean`: the toy theorem's statement, with the state predicates
   `flagStoredAt`, `loadFloor`, `seen`, `pastSpin` and the era form.

Work in the main package.  Do not change a lakefile, a manifest or Lantana.

## What to produce

1. `MachCSL/Liveness/Spec.lean` on Lantana.
   - §1, the temporal vocabulary (`Always`, `Eventually`, `LeadsTo`, `EraLive`,
     `EvAlwaysOn`, `live_of_eraLive` and their lemmas): delete it.  Lantana's `□ₜ`, `◇ₜ`,
     `⇝ₜ` and the lemmas of `Lantana/Temporal/LeadsTo.lean` take its place.  Keep one
     definition for the era form, "whenever `T`, later `B` or the power is off", as an
     abbreviation on Lantana's leads-to, and let `toy/MachToy/Spec.lean` use it in place of
     its own `eraForm`.
   - §4, the declared arms: delete the copies; they live in `Arms.lean`.
   - §2, §5 and §6: xv6's bundle is the machine's bundle `Fairness.Hyps` extended by xv6's
     two own hypotheses, the disk's image at the start and the kernel's discipline on the
     disk's registers while a request is in flight.  State it so.
   - §3 and §7: keep a fact only if it is more than one application of a lemma of Lantana
     or of the files above; otherwise drop it and note the replacement.
   - §8, the shapes of the theorem: on Lantana's traces.
   - §9, the first target.  The owner decided on 2026-12-01 that its trigger is on memory:
     "the power is on and the hart has not seen the stored flag", in place of "the hart is
     at the load" (`trigger-kinds.md` has the reason).  State the predicates generic in the
     flag's address, the stored byte, the storing hart and the program counter past the
     loop; give xv6's constants as the instance; keep the lemmas that the facts hold at
     boot.  Then restate `flagStoredAt`, `loadFloor`, `seen` and `pastSpin` of
     `toy/MachToy/Spec.lean` as the toy's instance of the same generic predicates, keeping
     their names, their docstrings' content and every vacuity lemma of that file.
2. `briefs/L3c-fates.md`: the fate of every declaration of the old `Spec.lean`.
3. `tools/audit/liveness.txt`: the list brought up to date from the four fates files.  A
   name that was dropped is removed; a renamed one is renamed; the main theorems of the new
   files are added, as the list's header asks of an author.  Do not change
   `tools/audit/Audit.lean` or any script.  The tool loads the roots `Xv6` and `MachCSL`
   into one environment, and `MachCSL.lean` cannot import the liveness files while the base
   is on Iris-Lean's weakest precondition, so the tool will not find the names until that
   ends; say in your report exactly what the tool would need to check them now.

## Accepted when

- `LEAN_NUM_THREADS=4 lake build MachCSL.Liveness.Spec` and `lake build MachCSL` are green
  in the root; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green.
- `grep -rn "FairnessTheory\|PoolRun\|liveAt" MachCSL/Liveness/` finds nothing but history
  sentences in headers.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: with `Spec.lean` moved, nothing of xv6's own theory of
  fairness or trace properties is left in the tree.  It is refuted by each definition of a
  general notion that you had to keep; list it with the reason.

## Rules

- Keep xv6's root namespace `Fairness`; do not write `open Lantana` at the top of a file.
- A file of `MachCSL/Liveness/` must not import `MachCSL.Resources`, `MachCSL.Wp` or
  anything that imports Iris-Lean's weakest precondition.
- If you add or delete a file under `MachCSL/`, run `toy/tools/relink.sh` and commit the
  changed links.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what builds; the new statement of the first target, in full; xv6's bundle as
built; what you dropped; any general notion you kept; what the audit's tool needs.
