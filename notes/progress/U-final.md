# U-final: Weak/Prom rebuilt on RISC-V through the Sail model only (stage series U)

Lane F, 2026-12-03.  This closes stage series U: the plan of record rev 2 (`U-plan.md`, copied here) under the owner
decisions and the Rev 3 deltas (`U-decisions.md`, which override the plan), carried out by the lanes whose reports
are summarised below.  It is the record plan §1.8 item 4 and §4 item 7 ask for: the one-construct table, the trusted
base, the scope, the fallback-named rows and the losses, the ledger closure, the oracle's agreement, and what stays
open.

- **U-base** (the old tree, every old verdict kernel-checked): jj change `uvsxwtovlovs` (commit `47fc0756a058`).
  `U-ledger.md` lists its 359 verdict and supporting theorems; `U-verdicts.md` its herd comparison.
- **Integration head M4**: jj change `ntzomkrxmlts` (C4 with C3, every row lane, A6 through D0b/A2–A4, and the G
  oracle).  **Lane F** is its single child (this commit; acceptance below).
- The Rocq-era weak line and everything deleted before U is on the jj bookmark `weak-archive`.

## 1. What was built: the headline theorems

All names are under `Weak.Prom`; `tools/ci/roots-weak.txt` lists the 139 audited roots.

| Theorem | Says | Module |
|---|---|---|
| `Ref.rvwmo_complete` | for ANY timestamp-blind program step `pstep` (`TsBlind`), every RVWMO-consistent execution (`rvwmoRef (execOf img Ls g)`) of label streams `Ls` the program half can produce (`progRun`), in scope (`StreamOk`, `singleSize`), is a valid run of machine v2 (`PF.validRun pstep img d0 ps (memOf X) run`) whose traces equal the streams up to answer timestamps.  **Sail-free**: `tools/ci/cone_weak.sh` checks that its full cone has no `LeanRV64D`/`Sail` constant and no `bv_decide` certificate | CplMain |
| `rvwmo_complete_sail`, `rvwmo_completeP` | its instance at THE Sail step `pstepV2` (resp. `pstepV2P P`): every `Ref.RvwmoExec` ∧ `Ref.InScope` execution of a Sail program from boundary states is a machine-v2 run | CplSail |
| `rvwmo_forbid_of_sail` (`…P`) | a machine-level verdict (no valid run satisfies `O`) transfers to the spec: no in-scope RVWMO execution over the program's own Sail streams satisfies `O` (for erase-invariant `O`) | CplCor |
| `Prog.refForbidden_of` | `SailForbidden P O` + `EraseInv O` + `InScope` wherever `O` holds ⇒ `RefForbidden P O` | CplCor |
| `memF_eq` | THE final-memory tie: `PF.lastByte img (memOf X) x = Ref.finalByte X x` | CplCor |
| `SailL.sail_adequacy`, `sail_adequacy_g`, `sail_adequacy_text`, `sail_adequacy_pi` | the one base logic `wp` over `PF.validRun pstepV2` is adequate; `_g` adds per-hart escapes and exports every hart's fetch guard (`fetchesOk`); `_text` is its `E := False` instance; `_pi` adds a byte protocol `π` (value domains), with `_g`'s statement re-derived as its `π := True` instance (`sail_adequacy_g_of_pi`) | SailLAdeq, SailLAdeqPi |
| `SailL.sail_<row>` (41) | `Prog.SailForbidden Prog.Lit.<row> O_<row>`: no valid machine-v2 run of the Sail program satisfies the forbidden outcome, AND no program-half run with faithful fetches reaches a Sail error node (`NoErrF`, the havoc half) | SailLMp, SailLLb, SailLLoop, SailLRow{F,Co,D,A,X,H} |
| `Prog.ref_<row>` (40) | `Prog.RefForbidden Prog.Lit.<row> O_<row>`: the same outcome is forbidden by `rvwmoRef` over the program's Sail streams | CplRows |
| `Prog.<row>_mach` (39) + `mpLoop_exec` | non-vacuity: a kernel-checked in-scope RVWMO execution in which every hart ran to its end `j .` (`<row>_exec`), fed to `rvwmo_complete_sail`: a valid machine-v2 run in which every hart ran to its end | CplRows |
| `Prog.ref_{mp,lb,sb}_allowed`, `tpl_mpFF_forbidden` | the three allowed witnesses (MP, LB, SB without fences CAN show their relaxed outcome, in scope, over the programs' own streams) and the C0 sanity stream re-derived from the walk templates | CplRows |
| `SailK.mpFF_noErrF`, `SailL.{lbLrsc,lrScSc}_noErrFP` | `NoErrF` from a program cover; the LR/SC covers at EVERY reservation predicate | SailKCoverMp, SailLRowX |

Every root rests on `propext`, `Classical.choice`, `Quot.sound`, the two Sail-model reservation opaques
`xv6_resv_matches` / `xv6_resv_is_valid`, and counted `bv_decide` certificates — nothing else
(`tools/audit/baseline-weak.json`, generated from the audit's own output; §9).  The rows are: lbdd, oota42, lbCtrls,
mpFF, mpLoop; mpFFrr, sbFF, isa2F, wrcF, iriwF, w22F; coWW, coWR0, coWR, coRW1, coRW2, coRR, coRR2 (the last four with
herd's FULL conditions); lbDatas, mpFAddr, datarfi, addrpo (fallback, §6), mixSca (no `ref_`); mpAmoRlAq, mpFAmo,
mpAmoCtrl, amoStorePart, mpAmoData, parInc; lbLrsc, lrScSc; and lane H's lbCtrlsBeq, wsub, armWeak, coh, seqT, lbfd59,
rng, lbAcq, lbRel, ramAq.

## 2. The one-construct table (plan §1, as built)

| Concept | THE construct, as built | Home | Deleted | Deviation from the plan |
|---|---|---|---|---|
| Program | `Prog.SProg`: per hart the model's own `instruction`s, GPRs, bytes; `j .` end idiom; `codeBase h = 0x80400000 + 0x10000·h` | SProg | `Weak.Mini` `MI`/`MProg`, `Ref.Instr`/`Test`, `XI` | — |
| Encoding | `Prog.enc i := (runRead (mPin false) (encdec_forwards i)).map (·.1)`; one arm-form `enc_<C>U` lemma per class (one `bv_decide` each) | SEnc | `encF`, `asmInstr`/`asmProg`, every `*Enc` builder, `ldF3`/`stF3` | none: arm form at ratio 0.98 (U0.1), no Q11 fallback |
| Semantics | `pstepV2P P` (the reservation predicate a parameter) and `pstepV2`, its instance at `xv6_resv_matches` (`pstepV2P_opaque`, by `rfl`); `racc : List (BitVec 8)`; six emission guards (§3.2); F5′ dropped | Emit, EmitProps, Base | `litStep`/`litStepF`, `stepI`/`symRun`, `MachSail.sNext`, `reachH`, `translationOff` | the two families are elaborated from ONE text (a local macro), not `def pstepV2 := pstepV2P …`, so existing `simp only [hstep]` proofs were unchanged (E2) |
| Walker | `SailS0.wkX` (threads the SC outcome `sc`), the only walker; `walk_inv_step` the one pure inversion | SailS0WalkX, SailS0WalkRun | `wk`, `wk_eq_wkX`, `wk_bridge`/`bridge_cont`/`bridge_sil` | relational `pstepV2` and functional `wkX` are tied by proved lemmas (§8 item 5) |
| Per-instruction facts | `SailK.KStepX`/`KStep` and their platform forms `KStepXP`/`KStepP`; one `<class>_classP` per class at a free `P` (42 base classes + LR, SC, AMO with symbolic op, FENCE.TSO), the fixed-hook `<class>_class` derived by `kfix%` | SailKKit, SailK* | `aluVal`/`brCond`/`*_ref`, the four fence lemmas, S-0b's four-walk `lw_class` | branches: one lemma per operation with the model's condition (6, not 12 taken/not-taken); one `fence_class` with `hnp` (excludes `pause`) |
| Program-level stream facts | `SailK.Cover`/`ProgCover`, `cover_runs`, `noErrF_of_cover`; `KStepI`/`kstepI_sound` (the 42 base classes); `progRun_walk` (with the fetch guard, `¬ sailErr`); `walk_run` (the converse) | SailKCover, SailKStepI, SailS0WalkRun | — | no generic `wp_of_progRun`: `wp_walk`/`progRun_walk` are a sanctioned pair, both thin over `walk_inv_step` (A1b item 4); `KStepI` has no LR/SC/AMO/TSO arm (§8) |
| Havoc | `HL.sailErr`; `Prog.NoErrF P` (FETCH-GUARDED) | PInv, SRow | — | `NoErr` → `NoErrF` (§5 item 2) |
| Memory model | machine v2 `memStep`/`pmStep`/`validRun` without `LRmw`/`memStep.rmw`; AMO = `amoLd` … `amoSt` | Machine (+ MachWf, MachSolo, MachFactor, MachInval, MachZiccidCyc) | `PLabel.LRmw`, `memStep.rmw` (spike U0.5's `rmw_split` first) | — |
| Runs, observations | `PF.PFRun`, `PF.validRun` (a sanctioned wrapper, P15), `obsLoad`, `exU`, `anyFab`, `PF.lastByte`, `leVal` | Run, ProgRun | `Mach.finalMem`, `MachSolo.sep`/`validRun_solo`, `bytesVal`/`byteList`, `toBytes`/`bv8`, `PFRun.done` (lane F: unused) | — |
| Stream vocabulary | `progRun`, `PLabel.erase`, `TsBlind`, `PLabel.cmpOk` | ProgRun (imports `Machine` only) | — | — |
| Spec | `Ref.rvwmoRef` (unchanged) over `Ref.execOf img Ls g` (the builder `bStep`/`bClose`; per-event program order; the AMO pushed at `LAmoLd` and upgraded in place); `shapeOk := shapeE ∧ amoSrcOk`, `StreamOk`; `Ref.RvwmoExec(P)`, `Ref.InScope` | Ref, RefStream (Sail-free), RefSail | RefProg/RefCheck/RefTests/RefLitmus*/RefX, `Cmp.refFinalMem`/`refRow`/`refObsLoad`/`machRow` | `InScope` has a third conjunct `amoSrcOk` (§4 item 5); `pstepV2_shape` concludes `shapeE` |
| Completeness | `Ref.rvwmo_complete` (generic), `rvwmo_complete_sail`/`rvwmo_completeP`; the kernel CplBase/CplRef/CplRun, the invariant CplInv (frozen at C2b slice 1), the per-label simulations CplSimR/CplSimW, the dispatcher `Cpl.simLab`, the solo run `Cpl.soloRun` | Cpl* | `CmpMain.rvwmo_complete`, every `sim_<instr>`, `streamStep`, `validRun_lift`, all 26 Cmp* | no separate `mem_complete`; `pstepV2_tsBlind`/`_fab`/`_shape` live in EmitProps/RefSail |
| Verdict shape | `Prog.SailForbidden P O`, `Prog.RefForbidden P O` (+ `RefForbiddenP`, `RefForbiddenValid`), ONE `O_<row>` per row; `EraseInv` | SRow, CplCor, row files | `lit_*`, `refFromLit_*`, `refLit_*`, the duplicate `sail_mpFF` proofs | — |
| Logic | SailL: `wp`, `wpH_lift`, `wp_doom`, `sail_adequacy`, `sail_adequacy_g` (+ `_text`, `_textF`), `sail_adequacy_pi`, `wp_walk`, `wp_KX` (`wp_K` its instance), leaves `wp_load`/`store`/`alu`/`br`/`jal`/`fence` (D0a), `wp_lr`/`wp_sc`/`wp_amo` + `wp_Klr`/`wp_Ksc`/`wp_bndSC`/`wp_Kamo` (D0b), `wp_fenceTso` (A6) | SailL* | Core `wpPF`/`PF.adequacy`/`kitAdeq`, track (a) OwnA*, HartLift | `sail_adequacy_g` and `sail_adequacy_pi` are both proved from `sail_adequacy` (`_g_of_pi` re-derives `_g`'s statement), not one from the other; the logic is at the FIXED hook (§8 item 4) |
| Memory entries | `SailL.memEvS`; `isMemL` includes `LExFail` | SailLRules | `memEv`/`keepE`/`quietL`, `memEv_of_memEvS` | — |
| Quiet posts | `SailL.qpost`/`qWs` | SailLRules | `PF.regWP`/`instrR`/`ctrlP`/`qPost`/`qPosts`, `HL.quietLab` | — |
| "Hart done" | `Prog.doneL n L := n ≤ (memL L).length` | SRow | `PFRun.done`, `atEnd`/`wp_spinE` | for non-vacuity "ran to its end" is `ranL` (fetched `j .` at `endPC`): a static memory count is wrong for branchy programs (C4) |
| Final memory | `PF.lastByte img M`, `Ref.finalByte X`, `memF_eq`, `memVal` | Run, Ref, CplCor, SRow | `Mach.finalMem`, `Cmp.refFinalMem` | `memF_eq` takes `rvwmoRef X` (a store's data length) |
| Allowed verdicts | the oracle `SailOracle` (`wkX` → `execOf` → `lins` → `refCoreB`) + 3 kernel witnesses | SailOracle.lean (driver, not imported) | MachCerts, `exists_sound` rows, MachExplore/Sound/Complete/Sail | FENCE.TSO walked over `splitTso` (unproved; §7) |
| Non-vacuity, scope | `Cor.exec_ran(P)`/`mach_ran(P)` (`walk_run` + `refCoreB`, by `decide +kernel`); `Cor.inScope_of_scope` (one generic scope cover `covS` + the kernel check `scopeB`) | CplStep, CplScope, CplExec, CplRows | — | one generic scope cover instead of the rows' `ProgCover`s (C4) |

## 3. The trusted base (plan §1.8 item 4)

What a reader must trust for the headline statements to mean what they say, with the evidence for each.  The proofs
are checked by Lean's kernel; the axioms are audited (`tools/ci/audit.sh --weak`, §9).

### 3.1 The base items

| Item | Where | Evidence |
|---|---|---|
| The Sail RISC-V model (generated) and the lean-sail runtime | `model/Lean_RV64D`, `vendor/lean-sail` | the model's known bugs and owner rulings, `notes/riscv-model-bugs.md`; the oracle agrees with herd on 3760/3763 Sail-scope tests (§7) |
| MachCSL boot and platform | `MachCSL.bootLand`, `bootPMA`; `SProg.file` | the M-mode pins are a THEOREM for all eight CPUs (`SProg.file_agree`, one kernel evaluation of the boot program per CPU) |
| THE emission `pstepV2P P` (the hart dispatch over the Sail free monad, the boundary `bndStep`), with its six guards (§3.2) | Emit.lean | each label arm cites the model; the guards are re-confirmed by the class walks as §3.2 says |
| THE dependency table: `v2Roles` (Emit.lean:156) over `depsOfBits` (Base.lean:323) and `depsCtrl`/`depsAddr`/`depsVsrc`/`depsRd` (Base.lean:107–166) | Emit, Base | the one place where syntactic dependencies are decided, from the announced instruction BITS (decisions Q6: kept as THE trusted table, a second, bit-level decoder; re-keying it on `instruction` is deferred).  F5′ is dropped (`depsRd (ORload rd _) = [.DLdRes]`; the address sources are on the label); `sret`/`mret` give no control source (rvwmo.adoc:242–246).  Each class lemma evaluates the table on the model's own encoded word (`s_roles`, `l_roles`, …), so a row's labels carry exactly the table's sources for the instruction the model executes; that the table names the registers the model's `execute_*` actually reads is NOT proved (it is read off the ISA's encodings); the oracle's agreement with herd covers the corpus |
| Programs: `Prog.enc`, `SProg.img`/`text`/`start`/`file` | SEnc, SProg, SLitmus | `enc` IS the model's encoder (`encdec_forwards`); kernel agreement with the old assembler (U0.1); the 18 catalogue programs with a herd file encode exactly as the file (oracle `rows` mode) |
| The stream builder `bStep`/`bClose`/`evsOf`/`execOf` (which events and dependencies the spec sees) | RefStream (Sail-free) | the label table in its header (plan §1.4) with decisions 4, 5; per-event program order (§3.3); the oracle runs THIS builder on the corpus |
| THE spec `Ref.rvwmoRef` | Ref.lean:439 | written from rvwmo.adoc; agreed with herd on 7863 tests (`notes/riscv-model-bugs.md:59-60`); the new pipeline agrees with every one of the 3763 U-base verdicts (§7) |
| Machine v2 | Machine.lean | the memory model the verdicts are about; its arms are marked FAITHFUL/WEAKER/STRONGER/INERT; known differences in §3.5 |
| The reservation opaques `xv6_resv_matches`, `xv6_resv_is_valid` | model/Xv6Extras.lean:90–91 | parameters (Rocq `Parameter`s), pinned per root by the audit; see the reservation caveat (§4) |
| The `bv_decide` checker | tools/audit/Audit.lean, `isBvCertName` / `bvCertShapeOk` | each certificate is an axiom `Std.Tactic.BVDecide.Reflect.verifyBVExpr e cert = true`, i.e. trust in Lean's compiled LRAT checker (`Lean.ofReduceBool`); the audit COUNTS them per root and checks each one's shape, so a hand-written axiom with that name fails |
| Lean's kernel and `propext`, `Classical.choice`, `Quot.sound` | — | standard |

### 3.2 The emission guards (TRUSTED: each removes only behaviour the Sail model never produces)

Each is a guard on a step of Emit's dispatch, documented with model citations in the Emit.lean header (section
"Emission assumptions").

| Guard | Says | Why Sail never violates it | Re-confirmed by |
|---|---|---|---|
| **A-AMO** | the AMO write half follows THIS instruction's AMO read of the same `n` bytes at the same address, once | `execute_AMO` reads once, then writes once at the same `addr`/`width`; misaligned AMOs trap | the walker's AMO write arm checks it; lane A3's eight head walks (every op but AMOCAS, both widths, all aq/rl) pass it |
| **A-AMO-rd** | an AMO read finds the slot fresh (`amoRd = none`, `amoWr = false`) | one `mem_read` per `execute_AMO`, before its write | the walker's AMO read arm; A3's walks |
| **A-AMO-wb** | the failed-AMOCAS write-back writes ≥ 1 byte | its bytes are the one read's, `0 < width` | NOT walked: AMOCAS is out of scope (Q10; `amoSrcOk`, §4) |
| **A-AMO-adj** | while an AMO read is pending, only `LSilent`/`LRegW`/`LCtrl`/`LAmoSt`/`LInstr` | between `execute_AMO`'s read and write there are only register reads and pure computation | the walker's `amoBusy` check on every non-quiet arm; A3's walks |
| **A-SC** | at most one exclusive write per SC instruction (`amoWr` set by either answer) | `execute_STORECON` calls `vmem_write` once, never split, no write on a reservation mismatch | the walker's SC arm; lane A4's six walks |
| **A-EXAL** (two clauses) | an LR/SC access is aligned to its width; an LR finds its instruction's exclusive-write flag clear | `vmem_read_addr`/`vmem_write_addr` trap on a misaligned reserved access before any access; an LR instruction issues no write | PARTLY: the walker does NOT check A-EXAL (lane C4); the LR/SC class walks (A2, A4) are at aligned addresses (`KAddr`) from a fresh channel, consistent with both clauses, and `walk_run` takes them from the instance (`ExOkL`).  Open (§8) |

A-AMO is plan §1.2's; A-AMO-wb, A-AMO-adj, A-SC are decisions Rev 3 delta 6; A-AMO-rd was added by lane E2 (without
it the spec's shape is false of the dispatch) and A-EXAL by lane C3 (without it machine v2 is STRONGER than
`rvwmoRef` on a misaligned LR/SC pair or an LR after an SC's write in one window).  Integrator sign-off: both are
accepted here as TCB items.  What the six give over Emit's own state is EmitProps §3 (`pstepV2P_foot`,
`pstepV2P_lrFresh`), and from it `pstepV2_shape` (RefSail).

### 3.3 Per-event program order (decision 4) and why it is faithful

The spec's program order is the LABEL ORDER: the builder's `ii` advances per pushed event, not per `LInstr`.  The
manual's program order is per instruction.  The two coincide on the streams the theorems are about:
- On a Sail stream of in-scope instructions, each instruction yields at most ONE memory-access event: a load, a store,
  an LR, an SC (`sc`, or `scFail` from `LExFail`, exactly one per SC window: `bStep_oneSc`), or an AMO, which is ONE
  event (the read pushed at `LAmoLd`, upgraded in place at `LAmoSt`, decision 5).  Accesses are aligned and never
  split (the walker refuses splittable accesses; NA-6).  Fetches produce no event (fetch-image-only).
- The only instruction with two events is FENCE.TSO, whose two events are FENCES (`LFence r r`, then the parked
  `LFence rw w`); fences are not memory accesses, and the ppo rules relate memory accesses through a fence by its
  sets alone (rule 4), so the order of two fences of one instruction changes no ppo edge.
- No ppo rule distinguishes events WITHIN one instruction (there is at most one memory access per instruction).

So per-event po equals the manual's per-instruction po on in-scope programs.  It makes the generic completeness
theorem true as stated (it quantifies over all streams) and makes C2's "past ⇒ po-earlier" free.

### 3.4 The dependency sources

The label carries the syntactic sources (`Dsrc`: `DReg r`, `DLdRes`) computed by the table of §3.1: the address
sources of a load/store/LR/SC/AMO (`depsAddr`), its data sources (`depsVsrc`), a branch's or indirect jump's control
sources (`depsCtrl`, through `LCtrl`), and each register write's sources (`depsRd`, through `LRegW`).  The builder
replays them as RVWMO's `addr`/`data`/`ctrl` dependencies (rvwmo.adoc:232–246); machine v2 replays them as views.
The table is the same object on both sides, so a mistake in it would change both the machine and the spec of a
stream alike; what it must get right is the model's operand roles.  The class walks compute the table on each
class's encoded word, but nothing proves it equal to the registers the model's `execute_*` reads: that is the
trusted part (decisions Q6).

### 3.5 Known differences between machine v2 and RVWMO (not hypotheses: facts about the model)

- **Torn word (WEAKER).** Machine v2 admits a torn aligned same-size word load that RVWMO forbids (`mach_torn`,
  `ref_torn` of MachTornWit.lean, deleted at PURGE, kernel-checked at U-base; Q9).  WEAKER is sound for proving
  programs correct.  Restating the witness as a `pstepV2` run is future work.
- **Ziccid fetch ordering (STRONGER)** than the Zifencei-only letter of the manual (`notes/progress/MachZiccid.md`):
  hence no FENCE.I in scope.
- **A POSSIBLE gap on the trap path (WEAKER; lane D2-P's reading, NOT proved).**  `vcap` grows only at performed
  accesses and at `LCtrl` (Machine.lean:367–453, :638); a faulting access emits no label, and a load's `LCtrl` from
  its `nextPC` write carries no source.  So a load-buffering cycle through a trap handler, which RVWMO forbids by
  rule 13 (a faulting instruction with an address dependency on load `a` orders `a` before every later store), may be
  allowed by machine v2.  It affects no current row (no row traps) and does not touch completeness (which needs the
  machine to be at least as permissive); it matters for xv6, whose kernel takes traps.

## 4. Scope disclosures (every headline docstring states them)

1. **No FENCE.I** (`LFenceI` is not `cmpOk`): machine v2's fetch ordering is stronger than RVWMO+Zifencei.
2. **Fetch-image-only**: every fetch returns the image's bytes (`fetchOk` in `RvwmoExec`, the fetch guard of
   `NoErrF`, `fetchesOk` exported by `sail_adequacy_g`): no self-modifying code.
3. **Single size (NA-6)**: `Cmp.singleSize` — every pair of overlapping accesses has the same base and size.  mixSca
   is mixed-size, so it has `sail_mixSca` but no `ref_` (Q5).
4. **No devices, no CMOs** (`LDev`, `LCmo` are not `cmpOk`); M-mode with Bare translation ([OWN.P3]).
5. **NEW (lane C3): no AMO write whose address depends on its own read** (`Ref.amoSrcOk`, the third conjunct of
   `Ref.InScope`).  Real Sail streams can violate it: AMOCAS (Zacas is in the model) with a failed compare and
   `rd = rs1` writes `rd` before the boundary's optional write-back, whose label then names `rs1`; on that stream
   machine v2 is stronger than `rvwmoRef`.  AMOCAS is out of scope anyway (Q10); every `ref_` row but addrpo
   discharges `amoSrcOk` through `inScope_of_scope`.
6. **Zalasr is not in the model** (unreserved aq/rl loads/stores trap, [OWN.P9]).  The label-level aq/rl fields,
   `bStep`'s mapping and the Zalasr simulations (`simStoreRl`, the aq load) are kept (Q1): the generic theorem covers
   Zalasr streams; on Sail streams they never occur.  Ref's `aqPc`/`rlPc` are deliberate spec generality (P20).
7. **The reservation caveat (Q3).**  Emit is `pstepV2P P`, and the kit is `∀ P` (`<class>_classP`).  The base logic,
   `SailForbidden`, `RefForbidden` and most rows are at the FIXED hook `pstepV2 = pstepV2P xv6_resv_matches`, the
   model's own opaque predicate; the LR/SC rows' covers are stated `∀ P` (`lbLrsc_noErrFP`, `lrScSc_noErrFP`), and
   their forbidden halves never inspect the predicate (each SC gate is a free Boolean, both values handled), so they
   are parametric in substance though stated at the hook.  The LR/SC non-vacuity witnesses are at chosen predicates
   (`fun _ => true`: lbLrsc's SC succeeds; `fun _ => false`: lrScSc's SCs fail), since the kernel cannot run the opaque.

## 5. Decisions taken during the waves

1. **Per-event program order** (decision 4; C0′): §3.3.
2. **`NoErr` → `NoErrF`** (decisions Rev 3 delta 3): the plan's unguarded `NoErr` is unprovable — a fetch may be
   answered with arbitrary bytes, so a program-half run can reach any instruction.  THE definition is the
   fetch-guarded `Prog.NoErrF P := ∀ h s L q, P.start[h]? = some s → progRun (anyFab pstepV2) () s L q →
   (∀ l ∈ L, fetchOk P.txt l) → ¬ sailErr q`; `progRun_walk` carries the same guard, and `sail_adequacy_g` exports
   every hart's `fetchesOk`, so a valid run's harts are exactly the guarded ones.
3. **The reservation predicate** (delta 2; E2, A1b, D0b): `pstepV2P P`, with `pstepV2` its instance by `rfl`
   (`pstepV2P_opaque`); the kit is `∀ P` (`<class>_classP`, the fixed-hook `<class>_class` derived, no second walk,
   cost ratio 1.00); the base logic and most rows at the fixed hook; the LR/SC covers `∀ P` (§4 item 7).
4. **Emission guards in the TCB**: A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL (two clauses): §3.2.
5. **Scope**: no FENCE.I, fetch-image-only, single size (NA-6), no devices/CMOs, and NEW `amoSrcOk` (lane C3): §4.
6. **InScope of every row is discharged by ONE generic scope cover** (C4): `inScope_of_scope` from a kernel check
   `scopeB` of the program against a pin table, instead of the row lanes' covers (which do not expose templates).
7. **"Ran to its end" is `ranL`** for non-vacuity (C4), and mpLoop (whose harts loop forever) is witnessed for one
   pass of each loop (`doneL 2`).

## 6. Fallback-named rows and losses

| Row / item | What ships | Why |
|---|---|---|
| addrpo | `sail_addrpo_valid` (the valid-run half of `SailForbidden`), `ref_addrpo_valid_inScope` (`InScope` a hypothesis), `addrpo_exec`/`_mach` | `NoErrF addrpo` needs the walker to follow a load through an ARBITRARY pointer: device-range reads, split accesses and the trap path (plan Q13 (a), lane A1c, not done); its scope depends on the loaded pointer, which the program check cannot see |
| mpPtr | nothing: **LOSS** (lane D2-P killed; `lit_mpPtr` stays checked at U-base) | the walker cannot follow hart 0's junk-pointer branch; the generic byte-protocol adequacy `sail_adequacy_pi` was delivered.  D2-P also found that plan §1.7's `O_mpPtr` (a fetch outside the code) does not express the row's claim (the pointer domain) |
| mixSca | `sail_mixSca` only, no `ref_` | mixed size (Q5, NA-6) |
| plan Q7's 8 extra forbidden rows (addrpoR, mix26a/b/c/dNot/h/i, disjLists) | oracle rows only: addrpoR is decided (`HAND/LB+fence.r.rw+addr-po`: Never = herd = U-base); the other 7 were NOT run (mixed size, or no herd file) | Q7 decision under the owner's "do the whole plan"; the 7 are recorded losses pending follow-up 8 (§8) |
| allowed verdicts (Q12) | 3 kernel witnesses + oracle rows; the 29 litStep machine certificates are lost | Q12 |
| MachTornWit (Q9), `ref_ioAq` (Q10), `iriwCtrlFi` (Q2) | losses; evidence at U-base | owner decisions |
| plan §1.7 count | 41 `sail_` rows (the plan's 31 + mpLoop + lane H's 10, minus mpPtr), 40 `ref_` (every `sail_` row but mixSca; addrpo fallback-named) | — |

## 7. The ledger closure and the oracle

**Closure** (`U-ledger.md` §13, generated and checked by a script that every one of the 359 ledger theorems is
mapped, and that every successor named exists in the tree): 234 map to a successor THEOREM, 13 to a lane G ORACLE
ROW, 10 are RECORDED LOSSES by owner decision or lane kill, 41 are dropped by design or not needed, and **61 are
losses because their planned oracle row was not run** (G ran only the Sail-scope corpus; follow-up 8).

**The oracle** (`U-G.md`, lane G; `SailOracle.lean` drives THE walker `wkX` one instruction at a time, enumerates
load answers and SC outcomes, builds `execOf`, enumerates gmo by `lins`, decides by THE reference's `refCoreB`):
- all **4068** Sail-scope tests decided, **0** intractable;
- **3763 / 3763** agree with the U-base reference verdicts (the old pipeline: small ISA, litStep);
- **3760** agree with herd (stored 2018 log); **3** differ, the known H2 tests (herd forces an SC to a different
  address than its LR to fail; the manual allows success; U-base agrees with us); 305 have no herd verdict;
- validation: a no-cut rerun on 10% of the corpus changes no verdict; the walk cache changes none; the 18 catalogue
  programs with a herd file encode exactly as the file and get herd's verdict.
Its verdicts are differential evidence, not theorems.  The driver is uncertified (parser, answer domain, cut, stop
heuristic); `execOf` and `refCoreB` are the reference's own.

## 8. Open follow-ups

1. **`KStepI` has no AMO arm** (lane A3 open 1; nor LR/SC/FENCE.TSO arms, D0b open 7): exclusive and TSO rows reach
   their class lemmas directly through `walkC_of_KStepP`.  An AMO arm needs an end channel per arm (`ixA`).
2. **Walker arms for device reads, split accesses and the trap path** (plan Q13 (a), lane A1c, not done).  They would
   give `NoErrF` for pointer programs (addrpo's `sail_addrpo`, `ref_addrpo`; mpPtr with a pointer-domain outcome via
   `sail_adequacy_pi`), and let the oracle decide addrpo.
3. **A POSSIBLE machine-v2 fidelity gap on the trap path** (§3.5; lane D2-P's reading, not proved): a faulting access
   with an address dependency may not raise `vcap`, so an RVWMO-forbidden load-buffering cycle through a trap handler
   (rule 13) might be allowed.  It affects no current row; it matters for xv6.  Needs a proof or a counterexample
   run, and, if real, a machine fix (an owner decision: completeness lanes must not change a `memStep` arm).
4. **D0b's rules are at the fixed hook**: the logic (`hstep`, `wp_walk`, `sail_adequacy*`, `SailForbidden`) is over
   `pstepV2`, so the LR/SC forbidden halves are stated at the model's opaque predicate (parametric in substance).
   Generalising needs `hstep`/`wpH_lift`/`wp_walk`/adequacy over `pstepV2P P` and a `SailForbiddenP` layer (D0b open 1).
5. **The owner's open question: should `pstepV2` be DEFINED from the walker `wkX`?**  Today the relational
   `pstepV2` (Emit's dispatch, what machine runs and the spec use) and the functional `wkX` (what the kit walks) are
   two definitions tied by proved lemmas: `walk_inv_step` (one emission step with a faithful fetch is one walk step),
   `progRun_walk` (a program-half run from a walkable node is a template prefix or instance, never at an error node)
   and `walk_run` (a template instance is a program-half run).  The owner considers "two similar definitions +
   equivalence proofs" a code smell.  Options: define `pstepV2` as `wkX`'s one-step relation (then the guards live in
   one place, and A-EXAL is enforced by construction); or keep the pair and make `wkX` total on the guards.
6. **A-EXAL is not mirrored in `wkX`** (§3.2; C4 open 3): `walk_run` takes it from the instance (`ExOkL`), and a
   memory-level SC failure (`LExFail` with `.Err ()`) cannot be replayed by `walk_run` (its label has no address).
   **AMOCAS** has no class walk (A-AMO-wb unconfirmed; out of scope).  **SC with `rl = true`** is not covered (A4, D0b).
7. **The oracle**: FENCE.TSO tests are walked over `splitTso`, which is unproved; lane A6 has since added the parked
   arms to `wkX` (the oracle was built on A1b), so a rerun of the 86 TSO tests on the bare walker would remove the
   need for it.  A fresh herd log (herd7 with the appendix model and `-variant LrScDiffOk`) would resolve the 3 H2
   differences and give the 305 tests without a herd verdict an external comparison.
8. **The 61 ledger entries whose planned oracle row was not run** (U-ledger.md §13): 7 of Q7's forbidden rows
   (mix26a/b/c/dNot/h/i, disjLists) and 17 allowed tests (hand tests without a herd file, mix26d–g, lbMisa) with
   their certificates.  Each needs an `SProg` (mixed-size ones: the oracle beyond NA-6; lbMisa: a `csrr` class) and a
   `SailOracle` run, or an explicit owner sign-off as a loss.  Their evidence today is the U-base proofs.
9. **Smaller items**: `wp_walk`/`progRun_walk` stay a sanctioned pair (A1b item 4); the P-forms
   `KStepXP`/`RvwmoExecP`/`RefForbiddenP` are separate definitions with `_opaque` lemmas; mpLoop has no `_mach`; the
   examples' cones carry the full certificate set of the 42 base classes (their covers dispatch through
   `kstepI_sound`); MachTornWit's witness could be restated over `pstepV2`.

## 9. Acceptance (plan §4 "Final acceptance")

All run on lane F's tree (integration head M4 + lane F), on the build VM, 2026-12-03.

| # | Check | Result |
|---|---|---|
| 1 | `lake build Xv6 MachCSL Weak` | **green**: `Build completed successfully (2883 jobs)`, VB EXIT 0, 522 s.  Incremental, not cold: lane F's edits to `Run.lean` and `Emit.lean` rebuilt every Weak module that imports them (nearly all of Weak); Xv6/MachCSL were up to date.  (A preempted earlier build had left a 0-byte `SailKSd.olean` on the VM tree; it was removed and rebuilt.) |
| 2 | `tools/ci/lint.sh` | **green**: layering; sorry/axiom/native/options/drift over 3013 files; toolchain; roots (15 Xv6/MachCSL, **139 Weak**, each list equal to its baseline's) |
| 3a | `tools/ci/audit.sh --weak` | **PASS**: the 139 roots, each EXACTLY `propext`/`Classical.choice`/`Quot.sound` + its opaques + counted `bv_decide` certificates; tree-wide 20133 declarations of MachCSL/Xv6/Weak as imported, 0 depend on `sorryAx`, 548 certificates declared, no axiom outside the baseline kinds |
| 3b | `tools/ci/audit.sh` | **PASS**: the 15 Xv6/MachCSL roots unchanged; 89085 declarations, 0 `sorryAx` |
| 4 | no `sorry`/`admit`/`native_decide` token | lint's token check (comments excluded) and the audit's tree-wide `sorryAx` check: none |
| 5 | axioms within the allowed set; `Ref.rvwmo_complete`'s cone has no Sail constant | the baseline was GENERATED from the audit's own `audit.json` (a run against a placeholder listing the 139 roots with empty axioms), after checking each root's set: 134 roots have both reservation opaques, the P-forms `rvwmo_completeP`/`rvwmo_forbid_of_sailP` only `xv6_resv_is_valid` (they never reach the fixed predicate), `tpl_mpFF_forbidden` only `xv6_resv_matches`, and `Ref.rvwmo_complete` and `memF_eq` NONE.  Certificates: 0 for 12 roots (completeness, its corollaries, the adequacy theorems, the template sanity stream), up to 503 (`wsub_mach`).  **`tools/ci/cone_weak.sh`: PASS** — statement cone 914 declarations; FULL cone (proofs included) 6517 constants, **0** `LeanRV64D`/`Sail` constants, **0** `bv_decide` certificates (3 s).  Controls (the same check must fail elsewhere): `rvwmo_complete_sail` FAILS with 3027 forbidden constants; `SailK.sw_classP` FAILS with 3039 and 8 certificates |
| 6 | the deletion grep | 0 code hits (§10; the one hit at M4, `PFRun.done`, was deleted) |
| 7 | this file | — |

The cone check is `tools/ci/cone_weak.sh` (new): `tools/cone/Cone.lean` (rewritten from the S-2 statement-cone tool:
`--full` follows proofs and `opaque` values, `--forbid P,Q` fails on any constant whose name or module has a listed
prefix and on any `bv_decide` certificate, `--count` replaces the old `Weak.Mini` counter, `--quiet`) run on the
theorem in full mode with `--forbid LeanRV64D,Sail`.  It is the `cone-weak` step of `tools/ci/run_all.sh` (outside
the default sequence, like `dead-imports`: CI does not build Weak) and `make cone-weak`.  Output:

```
CONE Weak.Prom.Ref.rvwmo_complete lines=6020 counted=1315 decls=914 mode=statement
CONE Weak.Prom.Ref.rvwmo_complete lines=21213 counted=5250 decls=3875 mode=full
FORBID Weak.Prom.Ref.rvwmo_complete consts=6517 forbidden=0 bv_decide=0 OK
cone_weak.sh: PASS (Weak.Prom.Ref.rvwmo_complete is Sail-free and bv_decide-free)
```

(The full mode's informational `ALIEN` lines name only `MachCSL.StdppMap`/`StdppSet`, the stdpp-style finite maps
and sets machine v2 uses.)

## 10. Grep evidence (plan §4 item 6)

The grep is generated from the "What is deleted" column of plan §1 (and §4 item 6's list), widened to every deleted
module name and the deleted verdict families.  It is token-level (`(?<![\w.])TOKEN(?![\w])`) over CODE only: Lean
comments, docstrings and string literals are blanked first, `.md` files are not read.  Files: every `.lean` under
`Weak/` (the oracle driver included), `Weak.lean`, `tools/ci/*.sh`, `tools/cone/Cone.lean`, `tools/audit/Audit.lean`.
Script: `/tmp/xv6iris-unify/final/scripts/delgrep.py` (scratch).

Tokens (117, plus the two phrases `def wk ` and `theorem sep`): `litStep`, `litStepF`, `Weak.Mini`, `Ref.Instr`, `RefProg`, `asmInstr`, `asmProg`, `encF`, `MProg`, `wpPF`, `PF.adequacy`, `OwnA*`, `HartLift`, `wpHP`, `aluVal`, `brCond`, `memEv_of_memEvS`, `memEv`, `keepE`, `quietL`, `quietLab`, `qPost`, `qPosts`, `instrR`, `ctrlP`, `regWP`, `ldF3`, `stF3`, `lEnc`, `sEnc`, `aEnc`, `rEnc`, `bEnc`, `jEnc`, `uEnc`, `wEnc`, `fenceEnc`, `lwEnc`, `wk_eq_wkX`, `wk_bridge`, `bridge_cont`, `bridge_sil`, `sNext`, `validRun_solo`, `reachH`, `translationOff`, `refFinalMem`, `refRow`, `refObsLoad`, `machRow`, `streamStep`, `validRun_lift`, `LRmw`, `finalMemOf`, `Mach.finalMem`, `toBytes`, `bytesVal`, `byteList`, `bv8`, `drefM`, `stepI`, `symRun`, `XI`, `fence_ww`, `fence_r_rw`, `fence_rw_rw`, `fence_r_r`, `atEnd`, `wp_spinE`, `PFRun.done`, `litDone`, `MachExplore`, `MachSound`, `MachComplete`, `MachSail`, `MachCerts`, `MachCert`, `MachNota`, `MachTornWit`, `LitProg`, `SailLProg`, `LitmusOracle`, `LitmusParse`, `RefCheck`, `RefTests`, `RefLitmus`, `RefLitmus2`, `RefX`, `RefOps`, `CoreKit*`, `CoreLit*`, `CoreDefs`, `CoreRun`, `CoreAdeq`, `kitAdeq`, `sim_*`, `lit_*`, `refFromLit*`, `refLit_*`, `refChk*`, `memStep.rmw`, `SailS0Fetch`, `SailS0Mp`, `SailS0Run`, `SailS0Emit`, `SailKMp`, `sail_mpFF_K`, `wk_frame`, `imgF`, `psF`, `txF`, `exists_sound`, `forbid_sound`, `probe_sound`, `certOk_sound`, `explorerStep_sound`, `promisesFirst`.

Output at M4: ONE hit, a defect, fixed by lane F (an unused definition; no proof touched):

```
Weak/Prom/Run.lean:60: [PFRun\.done] def PFRun.done (pdone : P → Option V) (run : PFRun P D) (h : Nat) (v : V) : Prop :=
delgrep: 103 files, 119 tokens, 1 code hit(s)
```

Output at lane F (after deleting `PFRun.done`, which nothing used; "hart done" is `Prog.doneL`):

```
delgrep: 103 files, 119 tokens, 0 code hit(s)
```

Comments may still name deleted modules as PROVENANCE ("ported from … at U-base", "the deleted CoreLitA `qAR`");
lane F reworded the ones that cited a deleted module as if it existed (Ref, RefStream, SEnc, SProg, SLitmus,
SailLLogic, SailCyc, SailLRowKit, CplInv's C2b-era open-problem section, Run, Emit's guard paragraph, lakefile.toml,
tools/audit/Audit.lean).
