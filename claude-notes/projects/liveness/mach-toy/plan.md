# Lane `mach-toy`: the plan

The lane verifies a small kernel on MachCSL's real machine with Lantana, end to end: one
theorem with safety items, liveness items and, by the owner's wish, a durability item.  It is
the probe before the switch, the move of MachCSL's and xv6's proofs from Iris-Lean's weakest
precondition onto Lantana's.  It also moves `MachCSL/Liveness/` onto Lantana's theory of
fairness and trace properties, which the owner has made the only such theory.

State on 2026-12-02: the theorem is closed, `MachToy.toy_theorem_closed`
(`toy/MachToy/TheoremClosed.lean`), on branch `agent/mach-toy-next`; every stage below is
done.  It rests on a change of a declared assumption that waits for the owner
(`decision-blocked-retries.md`).  `HANDBACK.md` is the hand-back.

The lane started from `HANDOFF.md` beside this file.  Where this plan and the hand-off
differ, this plan holds; the last section lists the differences.  Terms are those of the
hand-off's §13.

## Where things are

| what | where |
|---|---|
| the worktree | `/work/wt/xv6iris-lean-mach-toy`; branch `agent/mach-toy`, from `lean-lantana` at `050cf0808`, holds everything but the change of the progress assumption; branch `agent/mach-toy-next`, since 2026-12-02, holds that change (`da3dd7b05`) and all work after it, until the owner decides (`decision-blocked-retries.md`) |
| the code | `toy/` of the worktree, the overlay of the hand-off's §4; `MachCSL/Liveness/` once the owner has said where its new version lives |
| the notes | this directory, tracked in git |
| Lantana | `https://github.com/mit-pdos/lantana` at `d5b9b18d07195d37ad25faff208813c9d158ead2`, the tip of `agent/machine`, required by git; not changed by this lane |

## The owner's decisions

Decided on 2026-12-01, in answer to the lane's opening questions:

1. No limit of hours or iterations.  The lane stops at its checkpoints and at the hand-off's
   stop conditions (§10).
2. The overlay, as the hand-off recommends.  Lantana is required from GitHub, not from the
   local path.
3. The replaced base files stay faithful: they keep every definition and statement that the
   linked files use, and change only what Lantana forces.
4. Notes and documents live in `claude-notes/projects/liveness/`.
5. No program counter is pinned.  xv6's verification will not need the pin: its liveness
   properties whose trigger reads a code position are stated on memory instead
   (`trigger-kinds.md`).  Item 4 takes the memory trigger.
6. Lantana is the theory of fairness and trace properties under xv6.  `MachCSL/Liveness/` is
   re-implemented on it, in the main package, and xv6's duplicate theory is removed.  The
   main lakefile requires Lantana.
7. The toy covers durability under a crash, as a stage after the five items.  The toy is a
   probe of xv6's verification and should explore as many of its nontrivial features as it
   can.
8. The documents copied from `local-plan/` are removed there (done 2026-12-01; a `MOVED.md`
   in `local-plan/` points here).
9. The session is the integrator: it hands tasks to Opus 5.5 subagents, reviews and merges
   their results, and works in the loop of `/work/AGENT-LOOP.md` with one worktree per task.

Earlier, in the hand-off: a small kernel on the real machine; the temporary pin of Lantana's
unmerged tip; a fresh branch.

With the owner: `checkpoint-M1.md`, the statements of the base on Lantana and the choices
in them; `briefs/D5-design.md`, the kernel's new bytes and item 6's statement for stage M5;
`checkpoint-M2.md` with `briefs/D2-design.md`, how a hart that owes a promise uses the
instruction rules, and the two changes to the base that the integrator recommends.
`decision-blocked-retries.md`: a gap between the machine's blocking and the progress
assumption, which needs the owner's choice among three ways; the integrator recommends
changing the assumption.

## The kernel

Every hart starts at `0x80000000` in machine mode.  Hart 0 is the primary.  The layout puts
the primary's code last, so that the disk write of stage M5 is appended without moving an
instruction that a proof names.  It differs from the hand-off's table in order only; the
owner sees the bytes at M0's end.

| address | instruction | what it does |
|---|---|---|
| `80000000` | `auipc t1, 0x1` | `t1` is `0x80001000`, the flag's address |
| `80000004` | `csrr t0, mhartid` | |
| `80000008` | `beqz t0, primary` | the primary leaves; the secondaries fall through |
| `8000000c` | `ld t2, 0(t1)` | `spin`: a plain load of the flag; it may read a stale 0 |
| `80000010` | `beqz t2, spin` | |
| `80000014` | `j sechalt` | past the spin, for one cycle |
| `80000018` | `j .` | `sechalt` |
| `8000001c` | `lui t3, 0x10000` | `primary`: `t3` is the first UART |
| `80000020` | `li t2, 0x41` | |
| `80000024` | `sb t2, 0(t3)` | a byte to the UART |
| `80000028` | `li t2, 0x42` | |
| `8000002c` | `sb t2, 0(t3)` | a second byte |
| `80000030` | `li t2, 1` | |
| `80000034` | `sd t2, 0(t1)` | stores the flag |
| `80000038` | `j .` | the primary's halt; stage M5 inserts the disk write before it |

## The theorem

On every run with events from the powered-off machine with the power thread alone, fairly
scheduled and with the five declared families strongly fair:

1. No thread is ever stuck.
2. Power-on and power-off alternate, and in each era the bytes the first UART has sent are a
   prefix of `0x41, 0x42`.
3. Whenever the power is on and the flag is not stored, later the flag is stored or the
   power is off.
4. For every secondary: whenever the power is on and the hart has not seen the stored flag,
   later its program counter is `0x80000014` or the power is off.  "Seen" is defined in
   `trigger-kinds.md`.  The hand-off's form had the trigger "the hart is at the load"; the
   owner chose the memory trigger on 2026-12-01.
5. For every `n`: whenever the first UART's queue is not empty and it has sent `n` bytes,
   later it has sent more than `n` or the power is off.
6. Stage M5: at every position, if the first UART has sent the third byte in any era so far,
   the disk's sector holds the kernel's data.  The third byte is sent only after the write
   has completed, so the item says that an acknowledged write survives every later cut.

A corollary gives the plain forms of items 3 to 5 from some position on, for a run whose
power stays on.

## The stages

Each stage ends in a closed theorem and a green gate.

| stage | content | accepted when | to the owner |
|---|---|---|---|
| M0 | the overlay; the kernel's bytes; Lantana fetched from GitHub | `MachCSL.Lang` builds in the overlay without rebuilding the model; a file that imports it and Lantana compiles; the lean-lsp tools work on a linked file; baseline times recorded | the overlay as it builds, the kernel's bytes, or the fallback |
| L | `MachCSL/Liveness/` on Lantana: the stand-in theory deleted; the crashed threads, the five families as actions owned by threads, the runs with events and the bundle of hypotheses; then the machine's facts restated, the disk's last | the six files' successors build; no name of the stand-in theory is left; the general lemmas Lantana lacks sit in one file marked for Lantana | the instance, the families with their laws and the bundle, as Lean, before the proofs |
| M1 | safety on Lantana's weakest precondition: the state interpretation with the ledger, the base lemmas, the era's registry with no promise, the power-on and the cut, the four devices, the kernel's proof with uniform rules | item 1; the count of files replaced against files linked | the statements of the base lemmas, the power-on and the cut, before the proofs |
| M2 | obligations under instruction rules, then the harts' promises | items 3 and 4 | a design note with an experiment on three rules, at the start |
| M3 | the first UART's standing promise, and the events | items 2 and 5 | |
| M4 | the theorem and its corollary; the findings | the hand-off's §11 | the finished theorem |
| M5 | durability: the disk write and the third byte; the disk's threads with a request; the crash predicate | item 6, and item 1 again for the longer kernel | the kernel's new bytes and the item's statement, at the start |

Stage L's first half (the theory, the families, the bundle) comes before M1, which needs
them.  Its second half (the gates and the disk's protocol, 4,600 lines that the first five
items do not use) runs beside M1.

Stage M1 already has to prove the disk's root thread and fill the crash slots, for a disk
that nobody drives: no trivial instance exists (`durability-facts.md`).  M5 replaces that
proof by one with a request.

Not planned, and proposed to the owner at M5's checkpoint, since the toy should explore what
xv6 needs: the liveness of the disk write (xv6's fourth target in small: the root's promises
for its pop and drain arms, a promise made at a device's fork, a hart that waits for a
device); a hart that holds a reservation.  A pinned program counter is not built.

## The loop

The integrator plans a stage, cuts it into tasks that one prover can finish, writes a brief
per task under `briefs/`, commits, and spawns the provers (`lean-prover-1`, `-2`, `-3`, on
Opus 5.5, at most three at once and at most two that build).  A prover works in its own
worktree `/work/wt/sub-<name>` on branch `agent/sub-<name>`, which starts from the
integrator's commit with its build outputs copied.  When a prover returns, the integrator
reads the diff, merges the branch with `--no-ff`, runs the gate, logs the merge, removes the
prover's worktree and branch, and ends the processes left in it.  The integrator alone
changes a lakefile or a manifest.

Each task states, before it starts, what result confirms it and what refutes it.  Three
tasks in a row without progress on one question stop the loop and go to the owner.

| task | stage | what | state on 2026-12-02 |
|---|---|---|---|
| I0, K1 | M0 | Lantana required in the main package; the overlay; the toy kernel's image and decode facts | merged; M0 complete |
| I1, L1, L2, L3a, L3b, L3c | L | `MachCSL/Liveness/` on Lantana: the index, `Fairness`, `Cycle`, the declaration `Owned`, `Gates`, `DiskProtocol`, the bundle `Hyps`, `Spec`; `FairnessTheory` deleted; the audit's list | merged; stage L complete |
| S1 | M4 | the toy theorem's statement, `toy/MachToy/Spec.lean` | merged |
| G1 | M1 | the ledger, `toy/MachCSL/Ledger.lean` (question Q2) | merged |
| R1, R2 | M1 | the machine-mode rules the kernel lacked: jump, branch, byte to a device; load of and store to a shared word; the flag's invariant | merged |
| T1a, T1b, T1c | M1 | the four devices and the kernel's two hart programs, safe | merged |
| C1, C2a, C2b, C2c | M1 | the base on Lantana below the power thread: `Resources.lean`, `Wp.lean`, `HartCustody.lean`, `Bills.lean`, `WpDev.lean`, `WpDevDisk.lean` (question Q1) | merged |
| T1d | M1 | the toy's boot client and slots; the closed safety theorem on the main tree's base | merged; the theorem is kept on branch `agent/mach-toy-safe-iris` |
| P0 | M1 | the power thread on the crash registry, as statements (`toy/MachCSL/PowerSpec.lean`) | merged; with the owner as `checkpoint-M1.md` |
| P1a | M1 | the era's group in the replaced base files; the forking device step proved | merged |
| P1b | M1 | the power-on, the cut and the power thread's rule proved (`Power.lean` replaced), with the corollary for a client with no promise; then adequacy, the core and stage 2 (`Adequacy.lean` replaced) | merged (`d3823c975`); the base is whole on Lantana |
| T1e | M1 | the toy's client with no promise on the new rule, for the 30-instruction kernel: its group with no tag, the slots with the crash predicate of the write, the boot hook with the disk's set-up, item 1 from stage 2 | merged (`79a1e9c7e`); `toy_safe_closed`; stage M1 complete |
| D2 | M2 | a hart under a bill through the instruction rules: the experiment and the design note (questions Q3, Q4, Q6) | returned; with the owner as `briefs/D2-design.md` and `checkpoint-M2.md`; its branch is the line of stage M2 |
| M2a | M2 | sub-computation rules at one thread and its bill; a cycle schema at a bill that names obligation witnesses at the boundary | returned, on the M2 line; the wait on a promise works, the wait on a fairness witness needs the thread in the ambient instance (`briefs/M2a-report.md`) |
| M2b | M2 | the thread in the ambient instance (merged into the lane's branch, `5ebd8be86`); the ledger pays blocked retries, with the change of the progress assumption that `decision-blocked-retries.md` puts to the owner | the second part merged into `agent/mach-toy-next` only |
| M2f, M2g | M2, M3 | the base keeps a receipt of the floor for every grant of visibility; the receipts joined with the threads' proofs; the dead case folded into the two base lemmas | merged into `agent/mach-toy-next`; `secondary_promise` has no open premise |
| M2c | M2 | the `ld` instruction with a wait, as an ordinary rule at the instance's thread, and the secondary's load of the flag with it | merged; the floor's receipts in the hart's weakest precondition, which remove the rule's stale-grant case, follow the M2 line's ledger |
| M2d | M2 | the flag's invariant with its promise; a secondary under its promise `leaves x` with its two waits (item 4's thread side) | merged into `agent/mach-toy-next`; `secondary_promise`, with one premise that M2f removes |
| M2e | M2, M3 | the primary under its promises: `stores` to the flag's store, `sends j` with its waits on the root's promise in the poll and halt loops, the driver's code at a bill (items 3 and 5's hart side) | merged into `agent/mach-toy-next`; `primary_promise` |
| D5 | M5 | the durable write as a design: the kernel's new bytes, item 6's statement, the proof plan | merged with the line; with the owner as `briefs/D5-design.md` |
| K2 | M5 | the durable fact (a persistent fragment of the disk's ghost map), the crash predicate, the write permit | merged with the line |
| D6 | M5 | the disk with one request: its invariant, root and serving task, safe | merged with the line |
| H2 | M5 | the line on P1a's base; the two missing rules (a word store to a device register, a halfword load of a shared word); the primary's driver, from the flag's store to the halt | merged with the line (`be65231a5`) |
| S2 | M2 to M4 | the toy's promises as readings (tags, goals, the link's reading); items 3 to 5 from the eras' reading and items 2 and 6 from the trace predicate's, on traces; the premise of adequacy | merged |
| G2 | M2, M3 | the toy's group: the link from the base's resources of the era, its guarantee of `toyReadings`' link clause, the lemmas by which each thread keeps it | merged (`675c76776`) |
| M3a | M3 | the first UART's root under its standing promise `pops b`: the device-side rule with the dead case, the invariant for the link, the root's proof, what the waiting primary gets, the boot's part | merged into `agent/mach-toy-next` (`319b2cf28`); `root_loop` |
| M3h | M3 | a hart's store to a device register whose accessor may answer that the era is over: the accessor, the path from the step to the instruction's rule at a bill | merged into `agent/mach-toy-next` |
| W1 | M4 | the document of the overlay, `toy/README.md` | merged into `agent/mach-toy-next` |
| A4 | M4 | the toy's theorem from its boot hook: the slots and the group at stage 2, the global formula, the functor list | merged into `agent/mach-toy-next`; `toyTheorem_of_bootHook` |
| B6 | M4 | the boot hook with promises: the era's first promises, the link at their tags, the twelve threads' weakest preconditions at their bills; the theorem closed | merged into `agent/mach-toy-next` (`8931e59ed`); `toy_theorem_closed` |
| W2 | M4 | `toy/README.md` brought up to the closed theorem | handed out |
| U3 | M3, M5 | the first UART with pinned bytes; the toy's trace predicate with its guarantee of items 2 and 6 (the plan's U3 and O3) | merged (`fea095678`) |
| B5 | M4, M5 | the boot's assembly with promises, the pinned UART and the toy's trace predicate; adequacy at `toyG`; the theorem | after T1e, M2d and M3a |

The base depended on stage L at one point: Lantana's weakest precondition takes the
declared assumptions as an instance.  The index type alone was enough for the ghost state,
which is why I1 was split off, and the instance was merged from L2 ahead of the task's end.

The base below the power thread is on the lane's branch since 2026-12-02.  The linked
`Power.lean` and `Adequacy.lean` do not build on it until tasks P1b and P1c replace them,
so the toy's `Boot.lean`, `Slots.lean` and `Safe.lean` are out of the library's root until
task T1e.

Stage M2 has a line of its own, the branch of task D2.  Its `swp` carries a condition on
blocked retries that task M2b removes; the line reaches the lane's branch then.

Stage M5's line (the branch of task D5) is merged since 2026-12-02: the lane's kernel is
the longer one, with 30 instructions, and `ToySpec` has six items.  The liveness proofs of
M2 end the primary's proof at the driver's first instruction, where `driver_safe` takes
over at the empty bill.

## The gate

On every tip that is reported:

- `lake build MachToy` in `toy/`, and `lake build MachCSL` in the worktree's root;
- no `sorry`, `admit`, `axiom`, `native_decide` or check-disabling `set_option` in a new or
  replaced file; an option that a replaced file inherits is reported when the file is copied;
- `#print axioms` of the theorem shows only what the main tree allows (`README.md`, "What is
  proved");
- `git diff lean-lantana --stat` shows nothing outside `toy/`, this directory,
  `MachCSL/Liveness/`, `MachCSL.lean`, `lakefile.toml`, `lake-manifest.json` and
  `tools/audit/liveness.txt`.

Builds: one `lake build` per tree at a time, `LEAN_NUM_THREADS=8` for the integrator and 4
for a prover.  Proofs go to `lean-prover-1`, `-2` and `-3` on Opus 5.5, at most three at
once, each with a brief under `briefs/` here.

## Rules carried from the hand-off

Lantana is not changed.  A general lemma that Lantana lacks is proved in one file of its
own, and the hand-back lists it as belonging in Lantana; four are known
(`liveness-on-lantana-map.md`).  A change to a trusted definition (`MachCSL/Lang.lean` and
what it imports) needs the owner.  Every `sorry`, new axiom and check-disabling option is
reported when it is added.  The owner reads the Lean definitions at each checkpoint.

## Differences from the hand-off

1. Lantana comes from GitHub, not from `/work/lantana`.
2. The notes are tracked, here, and not in `local-plan/mach-toy/`.  The gate's last line
   changes with it.
3. `MachCSL/Liveness/` is re-implemented on Lantana.  The hand-off kept it and planned a
   bridge.
4. Stage L is new, and takes M1's first checkpoint.
5. Stage M5 is new.  The hand-off left the disk out.
6. The kernel's layout puts the primary last and gives the secondaries a halt of their own.
7. Item 4's trigger is on memory.
8. The main lakefile and manifest require Lantana, and `MachCSL/Liveness/` changes in the
   main package.  The hand-off kept every tracked file outside `toy/` unchanged.
