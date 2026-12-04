# Weak — RVWMO over the Sail RISC-V model

`Weak/` proves small RISC-V programs correct under the RISC-V weak memory model (RVWMO), with the Sail RISC-V model
(`model/Lean_RV64D`) as the ONLY instruction semantics.  It is the first step toward xv6 under weak memory: the closed
xv6 theorems (`Xv6/`, `MachCSL/`) are proved over a TSO machine, and nothing in them imports `Weak`.

Every module is in `Weak/Prom/` and is imported from the root `Weak.lean`, except the executable oracle driver
`Weak/Prom/SailOracle.lean` (listed in `tools/ci/lint_allow.txt`).  The current structure is stage series U
(`notes/progress/U-final.md`: what was built, the trusted base, the scope, what is open).

## The layers

Each layer uses only the ones above it.

| Layer | Files | What it is |
|---|---|---|
| Sail model | `model/Lean_RV64D` (generated), `SailExec.lean`, `SailCyc.lean` | the model's hart cycle `riscvStepP P` at a reservation predicate `P` (`riscvStep` at the model's own opaque `xv6_resv_matches`), the boot pins |
| Emission | `Emit.lean`, `EmitProps.lean`, `Base.lean`, `BaseSail.lean`, `PInv.lean` | `pstepV2P P` / `pstepV2`: one hart step of the Sail free monad turned into machine-v2 labels (`PLabel`) with syntactic dependency sources (`Dsrc`, from the trusted table `v2Roles`/`depsOfBits`), under six TRUSTED emission guards (A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL, each removing only behaviour Sail never produces; the Emit.lean header); `HL.sailErr` (havoc) |
| Machine v2 | `Machine.lean`, `MachWf.lean`, `MachSolo.lean`, `MachFactor.lean`, `MachInval.lean`, `MachZiccidCyc.lean`, `ProgRun.lean`, `Run.lean` | the Promising-RISC-V machine (Pulte et al., PLDI'19; uncertified promises): one append-only message log, per-agent views and promise sets, one `memStep` arm per label, the AMO as a split `amoLd`/`amoSt` pair; Ziccid fetch ordering ([OWN.P22]).  Runs: `PF.validRun pstep img d0 ps M run`, `progRun`, `TsBlind`, `PF.lastByte` |
| Programs | `SEnc.lean`, `SProg.lean`, `SAsm.lean`, `SLitmus.lean` | THE program `Prog.SProg` (the model's own `instruction`s, at physical RAM addresses), THE encoder `Prog.enc` (the model's `encdec_forwards`), the mnemonics, and the catalogue `Prog.Lit.<test>` |
| The spec over streams | `Ref.lean`, `RefStream.lean`, `RefSail.lean` | `Ref.rvwmoRef`, RVWMO as an axiomatic model written from `rvwmo.adoc`, over `Ref.execOf img Ls g`: the execution built from the harts' label streams (per-event program order) and a global memory order.  `Ref.RvwmoExec` (the RVWMO executions of a Sail program's own streams) and `Ref.InScope`.  `RefStream` is Sail-free |
| Completeness | `CplBase/Ref/Run/Inv/SimR/SimW.lean`, `CplMain.lean`, `CplSail.lean`, `CplCor.lean` | every RVWMO-consistent execution of the streams is a machine-v2 run: generic over any timestamp-blind program step, with Sail as one instance; the corollaries that move a machine verdict to the spec |
| Sail hart kit | `SailS0Walk*.lean`, `SailS0b*.lean`, `SailS0Solo.lean`, `SailK*.lean`, `TraceKit.lean`, `ViewKit.lean` | THE walker `wkX` (symbolic execution of one hart cycle of the real model), one class lemma per instruction class (`<class>_classP`: loads and stores of every width, ALU, branches, `jal`, `lui`, `addiw`, fences, FENCE.TSO, LR, SC, AMO), the program covers (`ProgCover`, `cover_runs`, `NoErrF`) and the walk ↔ step lemmas (`walk_inv_step`, `progRun_walk`, `walk_run`) |
| SailL logic | `SailLLogic.lean`, `SailLAdeq.lean`, `SailLAdeqPi.lean`, `SailLWalk.lean`, `SailLRules.lean`, `SailLLeaf.lean`, `SailLExcl.lean`, `SailLTso.lean`, `SailLView.lean`, `SailLHart.lean`, `SailLRowKit.lean`, `SRow.lean` | one base logic `wp` over `PF.validRun pstepV2`, its adequacy (`sail_adequacy`, with escapes `sail_adequacy_g`, with a byte protocol `sail_adequacy_pi`), the leaf rules, and the verdict shapes `SailForbidden`/`NoErrF` with the outcome vocabulary (`obsL`, `doneL`, `memVal`) |
| Rows | `SailLMp.lean`, `SailLLb.lean`, `SailLLoop.lean`, `SailLRow{F,Co,D,A,X,H}.lean`; `CplStep/Scope/Exec/Rows.lean` | 41 litmus verdicts at the Sail level (`sail_<row>`), 40 at the spec level (`ref_<row>`), the machine non-vacuity witnesses (`<row>_mach`) and three allowed witnesses |
| Oracle | `SailOracle.lean` (driver, not imported) | the allowed-verdict oracle: herd's litmus tests through `wkX` → `execOf` → `refCoreB`.  Differential evidence, not theorems (`notes/progress/U-G.md`) |

## The headline theorems

`tools/ci/roots-weak.txt` lists all 139; `tools/ci/audit.sh --weak` audits them against
`tools/audit/baseline-weak.json`.  Names are under `Weak.Prom`.

* `Ref.rvwmo_complete`: for any timestamp-blind program step, every RVWMO-consistent execution of the label streams
  the program half can produce (in scope) is a valid run of machine v2 with the same streams.  Its proof does not
  depend on the Sail model: `tools/ci/cone_weak.sh` checks that its whole cone has no `LeanRV64D`/`Sail` constant and
  no `bv_decide` certificate.
* `rvwmo_complete_sail` / `rvwmo_completeP`: the instance at the Sail step `pstepV2` / `pstepV2P P`.
* `rvwmo_forbid_of_sail` (`…P`), `Prog.refForbidden_of`: a machine-level verdict transfers to the RVWMO spec over
  the program's Sail streams; `memF_eq` ties the two final memories.
* `SailL.sail_adequacy`, `sail_adequacy_g`, `sail_adequacy_text`, `sail_adequacy_pi`: the logic is sound for every
  valid run of machine v2 over the Sail model.
* `SailL.sail_<row> : Prog.SailForbidden Prog.Lit.<row> O_<row>` for 41 rows: over every valid run of machine v2 over
  the Sail emission of the program the forbidden outcome does not occur, and no hart ever reaches a Sail error
  (`NoErrF`, the havoc half).  `Prog.ref_<row> : Prog.RefForbidden …` for 40 of them: RVWMO itself forbids the outcome
  over the program's Sail streams.  `Prog.<row>_mach`: a machine run in which every hart ran to its end exists.
* `Prog.ref_mp_allowed`, `ref_lb_allowed`, `ref_sb_allowed`: MP, LB and SB without fences can show their relaxed
  outcome.

Each root's axioms are `propext`, `Classical.choice` and `Quot.sound`, plus the two Sail-model reservation parameters
`xv6_resv_matches` / `xv6_resv_is_valid` that the xv6 baseline also lists, and counted `bv_decide` certificates.

Fallback names: addrpo ships as `sail_addrpo_valid` (no `NoErrF`: the walker cannot follow an arbitrary pointer) and
`ref_addrpo_valid_inScope`; mixSca (mixed size) has no `ref_`; mpPtr is a recorded loss.

## Scope

Every verdict is about programs with no FENCE.I, whose fetches return the image's bytes (no self-modifying code),
with single-size accesses (NA-6), no devices or cache-block operations, M-mode with Bare translation ([OWN.P3]), and
no AMO write whose address depends on its own read (`Ref.amoSrcOk`).  The LR/SC verdicts are at the model's own
opaque reservation predicate (their covers at every predicate).  Zalasr is not in the model; the label-level
annotations are kept, so the completeness theorem covers Zalasr streams too.

## The trusted base

The Sail model and the lean-sail runtime; MachCSL's boot and platform; the emission `pstepV2P` with its six guards
and its dependency table `v2Roles`/`depsOfBits`; the encoder and the program image; the stream builder
(`RefStream`); `Ref.rvwmoRef`; machine v2; the reservation opaques; the `bv_decide` checker
(`tools/audit/Audit.lean`).  `notes/progress/U-final.md` §3 gives the evidence for each, why per-event program order
is faithful, and how each guard is re-confirmed.

## Known differences from RVWMO

* Machine v2 admits a torn aligned same-size word load that RVWMO forbids (shown at U-base by MachTornWit.lean,
  jj change `uvsxwtovlovs`).  On that point it is WEAKER, which is sound for proving programs correct.
* Ziccid fetch ordering is STRONGER than the Zifencei-only letter of the manual (`notes/progress/MachZiccid.md`).
* Possibly WEAKER on the trap path (not proved; U-final.md §3.5): it affects no current row but matters for xv6.

## Building and checking

* `lake build Weak` takes about 23 minutes from scratch on a 36-core machine (12–14 on the 96-core build VM), and
  much less incrementally.  `notes/development.md` has the build rules.
* `tools/ci/audit.sh --weak [--build]`: the roots' axioms against the baseline.
* `tools/ci/cone_weak.sh [--build]` (or `make cone-weak`, `tools/ci/run_all.sh cone-weak`): the completeness theorem
  is Sail-free.
* `tools/ci/lint.sh`: no `sorry`/`axiom`/`native_decide`, and `roots-weak.txt` names exactly the audited theorems.
* The oracle: `lake env lean --run Weak/Prom/SailOracle.lean <litmus-repo> <herd.logs> <shard> <shards>` (U-G.md).

## History

* Stage series U (2026-12): this structure.  Plan, decisions and record: `notes/progress/U-plan.md`,
  `U-decisions.md`, `U-final.md`; the old verdicts and their successors: `U-ledger.md` (§13, the closure); the oracle:
  `U-G.md`.  The tree before U (the small litmus ISA, the Core logic, the label-level explorer, the first
  completeness proof) is jj change `uvsxwtovlovs` (U-base), where every old verdict still checks.
* The stages before (S-0 … S-2, the reference, the machine fixes) are recorded in `notes/progress/`.
* `Weak/` used to also hold the Rocq-era weak line, ported to Lean: the event language, sRVWMO, AxSL, the promise-free
  and first promising machines, the robustness theorems, and Mini.  All of that is on the jj bookmark `weak-archive`.
