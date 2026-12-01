# Weak — RVWMO over the Sail RISC-V model

`Weak/` proves small RISC-V programs correct under the RISC-V weak memory model (RVWMO), with the Sail RISC-V model
(`model/Lean_RV64D`) as the instruction semantics.  It is the first step toward xv6 under weak memory: the closed
xv6 theorems (`Xv6/`, `MachCSL/`) are proved over a TSO machine, and nothing in them imports `Weak`.

Every module is in `Weak/Prom/` and is imported from the root `Weak.lean`.  The executable driver
`Weak/Prom/LitmusOracle.lean` is the exception: it is not imported.

## The layers

| Layer | Files | What it is |
|---|---|---|
| Machine v2 | `Machine.lean`, `Base.lean` | The Promising-RISC-V machine (Pulte et al., PLDI'19; uncertified). One append-only message log, per-agent views and promise sets, one `memStep` arm per label. Instruction fetch and FENCE.I follow Ziccid ([OWN.P22], `MachZiccidCyc.lean`). Each arm is marked FAITHFUL, WEAKER, STRONGER or INERT against the ISA manual. |
| Sail emission | `Emit.lean`, `BaseSail.lean` | `pstepV2`: one hart step of the real Sail model (`riscvStep`), turned into machine-v2 labels with syntactic dependency sources. |
| Sail hart kit | `SailK*.lean`, `SailS0*.lean` | Symbolic per-instruction lemmas over the real Sail model (loads/stores of every width, fences, ALU, branches, `jal`, `lui`, `addiw`), and the kernel walker they are proved with. |
| Sail-level logic | `SailLLogic.lean`, `SailLAdeq.lean`, `SailLWalk.lean`, `SailLRules.lean`, `SailLLeaf.lean`, `SailLView.lean` | One base logic (`wp`) over `PF.validRun pstepV2`, its adequacy, and the leaf rules. |
| Examples | `LitProg.lean`, `SailLProg.lean`, `SailLMp.lean`, `SailLLb.lean`, `SailLLoop.lean` | Three litmus programs in a small syntax (`MI`, `MProg`), assembled into Sail binaries and proved on them. |
| RVWMO reference | `Ref*.lean`, `LitmusParse.lean`, `LitmusOracle.lean` | `rvwmoRef`: RVWMO as an axiomatic model, written from `rvwmo.adoc`, over a small RV64 litmus ISA with syntactic dependencies. It comes with a checker proved complete and an oracle run against the herd verdicts of `litmus-tests-riscv`. |
| Completeness | `Cmp*.lean`, with `Core*.lean`, `Mach*.lean`, `OwnA*.lean`, `HartLift.lean` | Every consistent `rvwmoRef` execution is a machine-v2 run, so machine v2 is at least as permissive as RVWMO on the litmus ISA. The `Core` logic and the label-level `Mach` explorer are what the completeness proof goes through. |

## The headline theorems

These are listed in `tools/ci/roots-weak.txt`, and `tools/ci/audit.sh --weak` audits them against
`tools/audit/baseline-weak.json`.

* `Weak.Prom.SailL.sail_adequacy` / `sail_adequacy_text`: the logic is sound for every valid run of machine v2 over
  the Sail model.
* `Weak.Prom.SailL.sail_mpFF`: in message passing with `fence w,w` / `fence r,rw`, the reader cannot see flag 1 and
  then data 0.
* `Weak.Prom.SailL.sail_lbdd`: in load buffering with data dependencies, both loads cannot return 1.
* `Weak.Prom.SailL.sail_mpLoop`: in message passing in a loop, every data load after a flag load of 1 returns 1, over
  all runs including infinite ones.

The three litmus verdicts have no premise. Each theorem's axioms are `propext`, `Classical.choice` and `Quot.sound`.
The two Sail-model reservation parameters that the xv6 baseline also lists appear too, as do counted `bv_decide`
certificates.

## Known differences from RVWMO

* Machine v2 admits a torn aligned same-size word load that RVWMO forbids (`MachTornWit.lean`). On that point it is
  WEAKER, which is sound for proving programs correct.
* Ziccid fetch ordering is STRONGER than the Zifencei-only letter of the manual (`notes/progress/MachZiccid.md`).
* Scope: programs that never enable address translation ([OWN.P3]).

## Building

`lake build Weak` takes about 23 minutes from scratch on a 36-core machine, and much less incrementally.
`notes/development.md` has the build rules. The records of each stage (S-0 … S-2, the reference, the completeness
proof, the machine fixes) are in `notes/progress/`.

## History

`Weak/` used to also hold the Rocq-era weak line, ported to Lean: the event language, sRVWMO, AxSL, the promise-free
and first promising machines, the robustness theorems, and Mini (a minimal stack on its own small language). All of
that was deleted when `Weak/` was cut down to the Sail line. The jj bookmark `weak-archive` keeps the tree as it was.
