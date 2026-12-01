# Lane `mach-toy`: the plan

The lane verifies a small kernel on MachCSL's real machine with Lantana, end to end: one
theorem with safety items, liveness items and, by the owner's wish, a durability item.  It is
the probe before the switch, the move of MachCSL's and xv6's proofs from Iris-Lean's weakest
precondition onto Lantana's.  It also moves `MachCSL/Liveness/` onto Lantana's theory of
fairness and trace properties, which the owner has made the only such theory.

The lane started from `HANDOFF.md` beside this file.  Where this plan and the hand-off
differ, this plan holds; the last section lists the differences.  Terms are those of the
hand-off's §13.

## Where things are

| what | where |
|---|---|
| the worktree | `/work/wt/xv6iris-lean-mach-toy`, branch `agent/mach-toy`, from `lean-lantana` at `050cf0808` |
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
5. If xv6's verification needs a pinned program counter, the toy tries it.  The lane's
   answer, with the evidence in `trigger-kinds.md`, is that xv6 needs none if two properties
   are stated on memory; the owner's word on that is open (below).
6. Lantana is the theory of fairness and trace properties under xv6.  `MachCSL/Liveness/` is
   re-implemented on it and xv6's duplicate theory is removed.
7. The toy should cover durability under a crash.

Earlier, in the hand-off: a small kernel on the real machine; the temporary pin of Lantana's
unmerged tip; a fresh branch.

## Open with the owner

| # | question | the lane's judgment |
|---|---|---|
| A | Does the new `MachCSL/Liveness/` live in the main package, whose lakefile then requires Lantana, or in the overlay until the switch? | in the main package |
| B | Is durability a stage after the five items, as a safety item across cuts, with the liveness of the disk write left for a later word? | yes |
| C | Are item 4, xv6's first target and "locks are acquired" stated on memory, so that no program counter is pinned? | yes; one pinned instruction can still be measured in M2 if wanted |
| D | The originals of the copied documents are still in `local-plan/` of the main checkout, where this session may not write. | the owner removes them, or tells the lane to |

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
   `trigger-kinds.md`.  This form waits for the owner's word on question C; the hand-off's
   form has the trigger "the hart is at the load".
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

Not planned, and built only at the owner's word: the liveness of the disk write (xv6's
fourth target in small: the root's promises for its pop and drain arms, a promise made at a
device's fork, a hart that waits for a device); a pinned program counter; a hart that holds
a reservation.

## The gate

On every tip that is reported:

- `lake build MachToy` in `toy/`, and `lake build MachCSL` in the worktree's root;
- no `sorry`, `admit`, `axiom`, `native_decide` or check-disabling `set_option` in a new or
  replaced file; an option that a replaced file inherits is reported when the file is copied;
- `#print axioms` of the theorem shows only what the main tree allows (`README.md`, "What is
  proved");
- `git diff lean-lantana --stat` shows nothing outside `toy/`, this directory and, if the
  owner chooses the main package for question A, `MachCSL/Liveness/`, `MachCSL.lean`,
  `lakefile.toml`, `lake-manifest.json` and `tools/audit/liveness.txt`.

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
7. Item 4's trigger is on memory, if the owner agrees (question C).
