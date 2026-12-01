# Lane `mach-toy`: log

One entry per merge, gate run and decision of the owner, newest last.  The plan is `plan.md`
beside this file.

## 2026-12-01: the lane opens

The session is Claude (Fable 5.2), as integrator.  The owner asked for a study of the plan
and the code first, and a list of decisions; no code is written yet.

The worktree is `/work/wt/xv6iris-lean-mach-toy`, on the new branch `agent/mach-toy`, made
by `/work/bin/wt-new xv6iris-lean mach-toy` from `lean-lantana` at `050cf0808`.

The baseline is green.

```
cd /work/wt/xv6iris-lean-mach-toy
LEAN_NUM_THREADS=8 lake build MachCSL
```

Result: `Build completed successfully (671 jobs)`, 0.45 s wall, no warning, no `sorry`.
Every job was replayed from the build outputs that `wt-new` copied, so this run measures no
compile time.  A timed build of the overlay's cone is M0's.

Facts of the hand-off checked against the code at `050cf0808` and Lantana `d5b9b18`:

| claim | result |
|---|---|
| 251 `swp_*`, 119 `wp_s_*`, 38 `wp_m_*` theorems in `MachCSL/` | exact |
| only `Lang.lean`, `Resources.lean`, `Wp.lean`, `Adequacy.lean` import Iris-Lean's language, invariants, weakest precondition, lifting or adequacy | exact |
| `bootImage` is used by `Lang.lean`, one lemma of `Resources.lean` (`mmOk_boot`) and two under `Liveness/` (`Cycle.lean:1005`, `Spec.lean:873`) | exact; the kernel's bytes enter through `BootImage.lean` alone |
| 8 harts, 4 devices, reset vector `0x80000000`, RAM from `0x80000000` to `0x88000000`, first UART at `0x10000000`, transmit queue of 16 bytes | exact |
| Lantana and xv6iris-lean pin the same Iris-Lean (`439abbbb`), Lean `v4.34.1`, batteries and Qq | exact |
| machine-mode rules exist for `auipc`, `lui`, `li`, `csrr mhartid`, `sd`, `ld`, `jal`; none for a conditional branch, a byte stored to a device, a store to a shared cell, a load of a shared cell | exact; `wp_m_sd` takes the cell owned |

Found in the study, not in the hand-off:

1. Item 4's goal holds for one cycle, so the registry's link for a secondary must say "the
   promise is registered, or the hart is not at the load".  ToyMach's goal was stable and
   its link's second case was the goal.  MachCSL has no shared resource that says where a
   hart's program counter is not.
2. `MachCSL/Resources.lean:472` carries `set_option synthInstance.checkSynthOrder false in`,
   older than this lane.  The file is one the overlay replaces.  Its comment says the option
   dates from a parameter that no longer exists; the replaced copy will be tried without it.
3. `MachCSL/Liveness/` rests on `FairnessTheory.lean`, a stand-in for Lantana's theory of
   fairness that Lantana's lane was to delete.

No `sorry`, no axiom and no option was added.

## 2026-12-01: the owner's decisions

The owner answered the opening questions.  `plan.md`, "The owner's decisions", has them in
full: no limit of hours or iterations; the overlay, with Lantana from GitHub; faithful base
files; the notes in `claude-notes/projects/liveness/`; a pinned program counter tried in the
toy if xv6 needs one; `MachCSL/Liveness/` re-implemented on Lantana's theory, which is the
only theory of fairness and trace properties under xv6; durability wanted in the toy.

## 2026-12-01: the second study

Three read-only research agents (Opus 5.5) read the trees; their reports are the three
notes beside this file.

| question | answer | note |
|---|---|---|
| How much of `MachCSL/Liveness/` duplicates Lantana? | about 1,520 of 9,400 lines duplicate it, 1,270 are restated, 6,260 are xv6's own; Lantana lacks four general things; a stuck thread stutters in Lantana and cannot step in xv6's runs | `liveness-on-lantana-map.md` |
| Does the toy test durability, and what would? | no: it never touches the disk, the one thing that survives a cut; six register stores and a request in the boot image write one sector durably | `durability-facts.md` |
| Does xv6 need a pinned program counter? | two planned properties have a trigger on a code position, and both can be stated on memory | `trigger-kinds.md` |

Checked by the integrator:

- `git ls-remote https://github.com/mit-pdos/lantana` answers from the container without
  credentials; `agent/machine` is at `d5b9b18d07195d37ad25faff208813c9d158ead2`.
- The model writes the register `PC` at one point of a cycle
  (`model/Lean_RV64D/LeanRV64D/PcAccess.lean:239`) and at reset.  `pcIs` is named in 59
  files of `MachCSL/` and 623 of `Xv6/`.
- `tools/ci/toolchain_check.sh` compares every git requirement of the main lakefile with
  the manifest, so a requirement on Lantana needs no change to the script.

The documents of the project were copied from `local-plan/` of the main checkout into
`claude-notes/projects/liveness/`: 17 files, listed in that directory's `README.md`.  The
originals are untouched: the session's harness refuses changes to the main checkout.  For
the same reason the pointer to this lane that `local-plan/liveness/HANDOFF.md` §2 would
carry is not written; the copy of that hand-off here is the one kept current.

Four questions went back to the owner (`plan.md`, "Open with the owner").  No code is
written, and no `sorry`, axiom or option was added.
