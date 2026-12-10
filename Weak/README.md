# Weak — RVWMO over the Sail RISC-V model

`Weak/` proves small RISC-V programs correct under the RISC-V weak memory model (RVWMO), with the Sail RISC-V model
(`model/Lean_RV64D`) as the ONLY instruction semantics.  It is the first step toward xv6 under weak memory: the closed
xv6 theorems (`Xv6/`, `MachCSL/`) are proved over a TSO machine, and nothing in them imports `Weak`.

Every module is in `Weak/Prom/` and is imported from the root `Weak.lean`, except the executable oracle driver
`Weak/Prom/SailOracle.lean` (listed in `tools/ci/lint_allow.txt`).  The current structure is stage series U
(`notes/progress/U-final.md`: what was built, the trusted base, the scope, what is open), with items 1-6 of the
agreed plan on top (no Sail error through adequacy: `notes/progress/I1.md`; one reservation story, every verdict at
every reservation policy: `notes/progress/I2.md`; one emission definition: `notes/progress/I3.md`; the remaining
duplicates merged and the dead code deleted: `notes/progress/I4.md`; the ledger closed with the litmus runner:
`notes/progress/I5.md`; and the trap path and rule 13: [OWN.P6] kept provisionally, its consequences proved on two
Sail programs: `notes/progress/I6.md`).

## The layers

Roughly bottom-up.  The order is not strict: Emit imports `Machine`, EmitProps imports `Run`, SailCyc imports
`SailS0Walk`, SProg imports `SailKKit` and `SailLAdeq` (tools/check_layering.sh checks only the Xv6/MachCSL
Spec/Proof/Link discipline).

| Layer | Files | What it is |
|---|---|---|
| Sail model | `model/Lean_RV64D` (generated), `SailExec.lean`, `SailCyc.lean` | the model's hart cycle at a reservation policy `P`, `riscvStepP P` (the `subst_cone%` copy of `MachCSL.riscvStep` with the SC's reservation hook replaced by `P`; at the model's own opaque `xv6_resv_matches` it IS `riscvStep`: `riscvStepP_opaque`), the boot pins |
| Emission | `Emit.lean`, `EmitProps.lean`, `Base.lean`, `BaseSail.lean`, `PInv.lean` | `pstepV2P P`: one hart step of the Sail free monad at reservation policy `P` (the only emission: since item 2 there is no fixed-hook copy) turned into machine-v2 labels (`PLabel`) with syntactic dependency sources (`Dsrc`, from the trusted table `v2Roles`/`depsOfBits`), under six TRUSTED emission guards (A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL, each removing only behaviour Sail never produces; the Emit.lean header); each is one function of Emit §3 (`lrscGuard`, `amoRdGuard`, `amoWrGuard`, `amoWbGuard`; A-AMO-adj is `amoAdj` over `SailS0.amoBusy`), and the walker evaluates the same `Bool` functions (`lrscGuard`, `amoRdGuard`, `amoWrGuard`, and A-AMO-adj's state `SailS0.amoBusy`), not `amoWbGuard` (the boundary is not walked); `HL.sailErr` (havoc) |
| Machine v2 | `Machine.lean`, `MachWf.lean`, `MachSolo.lean`, `MachFactor.lean`, `MachInval.lean`, `MachZiccidCyc.lean`, `ProgRun.lean`, `Run.lean` | the Promising-RISC-V machine (Pulte et al., PLDI'19; uncertified promises): one append-only message log, per-agent views and promise sets, one `memStep` arm per label, the AMO as a split `amoLd`/`amoSt` pair; Ziccid fetch ordering ([OWN.P22]).  Runs: `PF.validRun pstep img d0 ps M run`, `progRun`, `TsBlind`, `PF.lastByte` |
| Programs | `SEnc.lean`, `SProg.lean`, `SAsm.lean`, `SLitmus.lean`, `SLitmusTrap.lean` | THE program `Prog.SProg` (the model's own `instruction`s, at physical RAM addresses), THE encoder `Prog.enc` (the model's `encdec_forwards`), the mnemonics, and the catalogue `Prog.Lit.<test>`; (item 6) the trap-path programs `Lit.trapLb`, `Lit.trapOota` and the Zicsr mnemonics |
| The spec over streams | `Ref.lean`, `RefStream.lean`, `RefSail.lean`, `RefTrap.lean` | `Ref.rvwmoRef`, RVWMO as an axiomatic model written from `rvwmo.adoc`, over `Ref.execOf img Ls g`: the execution built from the harts' label streams (per-event program order) and a global memory order.  `Ref.RvwmoExecP P` (the RVWMO executions of a Sail program's own streams at policy `P`) and `Ref.InScope`.  `RefStream` is Sail-free; (item 6) `RefTrap`: rule 13's two readings on fixed label streams, Sail-free |
| Completeness | `CplBase/Ref/Run/Inv/SimR/SimW.lean`, `CplMain.lean`, `CplSail.lean`, `CplCor.lean` | every RVWMO-consistent execution of the streams is a machine-v2 run: generic over any timestamp-blind program step, with Sail as one instance; the corollaries that move a machine verdict to the spec |
| Sail hart kit | `SailS0Walk*.lean`, `SailS0b*.lean`, `SailS0Solo.lean`, `SailK*.lean`, `CplStep.lean`, `TraceKit.lean`, `ViewKit.lean` | THE walker `wkX` (symbolic execution of one hart cycle of the real model; it tests the channel through Emit's own guard functions), one class lemma per instruction class, at a free policy `P` (`<class>_classP`: loads and stores of every width, ALU, branches, `jal` with `rd = x0`, `lui`, `addiw`, fences, FENCE.TSO, LR, SC with `rl = false`, AMO; no `auipc`, `jalr`, CSR, M-extension or compressed class), the per-form dispatch (SailKStepI: `store_classP`, `load_classP`, `itype_classP`, `shift_classP`, `rtype_classP`, `btype_classP`, each form split by width or operation once) and THE instruction dispatch `Cor.kstepU` (CplStep.lean: one split on the instruction's constructor reaching every class lemma, FENCE.TSO included; it imports only class modules, below the logic), the program cover (since item 4 ONE cover construction, the phased `Cor.CoverO`/`cover_auxO`/`cover_labelsO` of SailKCover; `Cover`, `ProgCover`, `cover_labels` are its constant-phase case through `Cover.toO`: the scope cover `covS` uses it, F16's outcome-pinned `covO`, `CplScope.lean` §5, the phased form) and the walk ↔ step lemmas (`walk_inv_step`, `progRun_walk`, `walk_run`; since item 3 `walk_run` takes nothing from the instance) |
| SailL logic | `SailLLogic.lean`, `SailLAdeq.lean`, `SailLWalk.lean`, `SailLRules.lean`, `SailLLeaf.lean`, `SailLExcl.lean`, `SailLTso.lean`, `SailLView.lean`, `SailLHart.lean`, `SailLRowKit.lean`, `SRow.lean` | one base logic `wp Pr` over `PF.validRun (pstepV2P Pr)` (the policy is a field of the hart world, `HW.Pr`; the logic may STOP a hart anywhere, `hstep.stop`; the wp's postcondition is the stop condition `notErr`: at no Sail error node unless the hart's invariant is already vacuous there, `doomed`), its adequacy (`sail_adequacy`; THE escape adequacy `sail_adequacy_pi`, with per-hart escapes and a byte protocol, whose `π := True` instance is `sail_adequacy_g`; since item 4 all in SailLAdeq), the leaf rules (the fixed-width `wp_sw`/`wp_lw`/`wp_addi` are instances of the generic `wp_store`/`wp_load`/`wp_alu`; `wp_br` is the generic branch leaf), and the verdict shapes `SailForbidden Pr`/`NoHavoc Pr` with the outcome vocabulary (`obsL`, `memL`, `doneL`, `memVal`) |
| Rows | `SailLRowTk.lean` and SailLHart §3 (the shared row toolkit: since item 4 one `LowSt`, the write predicate `LowL`/`LowW`, ONE wrapper `Hart.adeq_row`, the width-generic `hartS`, the op-generic `hartLC`), `SailLMp.lean`, `SailLLb.lean`, `SailLLoop.lean`, `SailLRow{F,Co,D,A,X,H}.lean`; `CplScope/Exec/Rows.lean`; `CplClosed.lean` | 40 litmus verdicts at the Sail level (`sail_<row>`) plus addrpo's outcome half, each at every reservation policy, 39 at the spec level (`ref_<row>`) plus addrpo's outcome half (`ref_addrpo_valid`; its scope from the outcome-pinned check, `CplScope.lean` §5), the machine non-vacuity witnesses (`<row>_mach`) and three allowed witnesses (spec and machine level; item 6's trap-path theorems are not allowed verdicts: Known differences); (item 6) `CplClosed`: closed runs, concrete executions whose every cycle the kernel walks, and item 6's trap-path tripwires and literal twins |
| Oracle | `SailOracle.lean` (driver, not imported) | the allowed-verdict oracle: herd's litmus tests through `wkX` → `execOf` → `refCoreB`; its `ledger` mode runs the U-ledger rows that have no theorem (U-base's programs and conditions, over every execution and over the completeness scope `Ref.InScope`; `notes/progress/I5-verdicts.tsv`).  Differential evidence, not theorems (`notes/progress/U-G.md`, `notes/progress/I5.md`) |

## The headline theorems

`tools/ci/roots-weak.txt` lists all 155 (series U had 144; item 1 changed the set: `Ref.rvwmo_complete_ends`,
`rvwmo_noHavoc_of_sail` and `Prog.NoHavoc.ever` added, `SailK.mpFF_noErrF`, `SailL.lbLrsc_noErrFP` and
`SailL.lrScSc_noErrFP` removed, `Prog.ref_addrpo_valid_inScope` replaced by `Prog.ref_addrpo_valid`; item 2 removed the
fixed-hook instances `rvwmo_complete_sail` and `rvwmo_forbid_of_sail` and added the model tie `riscvStepP_opaque`; items
3 and 4 changed no root; item 6 added the twelve trap-path roots, listed under Known differences, not here: they are not
verdicts); `tools/ci/audit.sh --weak` audits them against `tools/audit/baseline-weak.json`.  Names are under
`Weak.Prom`.  Since item 2 every verdict and every adequacy theorem is stated for every reservation policy
`Pr : BitVec 64 → Bool` (the SC's platform hook; Scope below).

* `Ref.rvwmo_complete`: for any timestamp-blind program step, every RVWMO-consistent execution of the label streams
  the program half can produce (in scope) is a valid run of machine v2 with the same streams.  Its proof does not
  depend on the Sail model: `tools/ci/cone_weak.sh` checks that its whole cone has no `LeanRV64D`/`Sail` constant and
  no `bv_decide` certificate.  `Ref.rvwmo_complete_ends` is the same for GIVEN end states of the harts'
  program-half runs, which the run keeps; `rvwmo_complete` is derived from it, so the check covers both.
* `rvwmo_completeP`: THE Sail instance, at the Sail step `pstepV2P P`, for every reservation policy `P`.
* `rvwmo_forbid_of_sailP`, `Prog.refForbidden_of`: a machine-level verdict transfers to the RVWMO spec over the
  program's Sail streams, at the same policy (`refForbidden_of` takes `InScope` of every execution: the havoc half
  needs it);
  `rvwmo_noHavoc_of_sail` transfers the havoc half (no hart of a valid machine run ends at a Sail error node ⇒ no
  program-half run producing a hart's stream of an in-scope RVWMO execution does); `memF_eq` ties the two final
  memories.
* `riscvStepP_opaque : riscvStepP xv6_resv_matches = MachCSL.riscvStep` (`rfl`): THE TIE of the verdicts' cycle to the
  model (item 2).  The kernel never unfolds the opaque hook, so the `rfl` holds uniformly in it: `riscvStepP Pr` is the
  model's cycle with the hook replaced by `Pr`.  At `Pr := xv6_resv_matches` every verdict below is the one stated
  before item 2 (`notes/progress/I2.md` §9).
* `SailL.sail_adequacy`, `sail_adequacy_g`, `sail_adequacy_text`, `sail_adequacy_pi`: the logic is sound for every
  valid run of machine v2 over the Sail model, at every reservation policy (`{Pr}`, read off the run).
  `sail_adequacy` also exports every started hart's final STOP CONDITION (`notErr`).  `sail_adequacy_pi` is THE
  escape adequacy (per-hart escapes and a byte protocol `π`); `sail_adequacy_g` is its `π := True` instance and
  `sail_adequacy_text` an instance of `_g` (item 4: until then `_g` and `_pi` were two copies of one skeleton).  In
  their non-escape branch they export, given a text byte and an escape that no non-reading entry triggers, that no
  started hart ends at a Sail error node (`NoHavocRun`).
* `SailL.sail_<row> (Pr : BitVec 64 → Bool) : Prog.SailForbidden Pr Prog.Lit.<row> O_<row>` for 40 rows: at every
  reservation policy `Pr`, over every valid run of machine v2 over the Sail emission of the program the forbidden
  outcome does not occur, AND `Prog.NoHavoc Pr` (the havoc half): no started hart of a valid run ends at a Sail
  error node, so none is ever at one (error nodes are absorbing: `Prog.NoHavoc.ever`).  Both halves come from the
  row's one adequacy call, i.e. from its logic proof.
  `Prog.ref_<row> (Pr) : Prog.RefForbidden Pr …` for 39 of them: `RefForbiddenValid` (RVWMO itself forbids the
  outcome over the program's Sail streams) and `RefNoHavoc` (no program-half run producing a hart's stream of an
  RVWMO execution ends at a Sail error node).  `Prog.<row>_mach (Pr) : MachRanP Pr …`: a machine run in which every
  hart ran to its end exists, at every policy (the two LR/SC ones, `lbLrsc_mach`/`lrScSc_mach`, at one chosen policy
  each: Scope).
* `Prog.ref_mp_allowed`, `ref_lb_allowed`, `ref_sb_allowed`: RVWMO allows MP, LB and SB without fences to show their
  relaxed outcome (spec-level witnesses over the programs' own streams); `Prog.mp_allowed_mach`, `lb_allowed_mach`,
  `sb_allowed_mach`: so does machine v2 (a valid run showing it).  All six at every policy.

Each root's axioms are within `propext`, `Classical.choice` and `Quot.sound` (plus counted `bv_decide`
certificates).  Its opaque constants: every Sail-touching root lists exactly the model's `xv6_resv_is_valid`, except
the tie `riscvStepP_opaque`, which also reaches the reservation hook `xv6_resv_matches` (both are Sail-model
reservation parameters that the xv6 baseline also lists: opaques, not axioms); `Ref.rvwmo_complete`, `_ends`,
`memF_eq`, `tpl_mpFF_forbidden` and the six label-level `Ref.rs_*` of RefTrap (item 6) have none.
`tools/ci/lint.sh` checks that no other root reaches the hook and that every `sail_`/`ref_` root binds
`(Pr : BitVec 64 → Bool)` and uses it.

Fallback names: addrpo ships as `sail_addrpo_valid` (the outcome half only: `NoHavoc Pr addrpo` is not proved, and
not known false; a valid run can dereference `y`'s initial value 0, a PMA fault whose trap path the KIT cannot
follow: no class lemma for a faulting access or a CSR write, and the M-mode trap breaks the pins; the walker itself
walks a trap cycle: item 6's closed runs, `CplClosed.lean`) and `ref_addrpo_valid (Pr) : Prog.RefForbiddenValid Pr
addrpo O_addrpo` (the outcome half, with no `InScope` hypothesis: follow-up 16, item 1's lane F16; where `O_addrpo`
holds, hart 1's pointer load answered `&z`, and the outcome-pinned scope check `scopeO` of `CplScope.lean` §5 gives
`InScope` there); mixSca (mixed size) has no `ref_`; mpPtr is a recorded loss (its per-hart wp is provable since item
1, but refuting its escape at the run level needs the device and misaligned paths walked (the walker refuses device
and split accesses, SailS0WalkX.lean:106, :127, :138, :155) and the trap path covered by the kit (the walker walks
it: item 6)).  addrpo waits for the kit only, mpPtr for both (`notes/progress/I1.md`, `notes/progress/I6.md`).

## Scope

* The Sail-level verdicts `sail_<row>` are about M-mode programs (Bare translation, [OWN.P3]) over every valid run
  of machine v2.  Their havoc half `NoHavoc` is about VALID runs: a run in which a hart reaches a Sail error with its
  own promise outstanding is not a valid run (that hart is stuck), so it is not covered (HAVOC-PROM, an open owner
  question; `notes/progress/I1.md` Q1).  Nothing else restricts them.
* A statement about valid runs says something only where non-trivial valid runs exist (the empty run is always
  valid).  The `<row>_mach` witnesses (mpLoop: `mpLoop_exec`, through completeness) show them for every row but
  mixSca, which has no witness: both halves of `sail_mixSca` rest on valid runs that are never witnessed.  The SC-free
  witnesses hold at every reservation policy (the kernel evaluates them with the policy a free variable).  The two
  LR/SC witnesses are at one chosen policy each, inside the verdicts' range: lbLrsc's at `fun _ => true` (its SC
  succeeds, as its outcome needs); lrScSc's at `fun _ => false`, which shows only that its valid runs exist: its
  outcome needs an exclusive store, which no SC makes when every reservation check fails.  So decisions Rev 3 delta
  2's "non-vacuity at `fun _ => true`" remains an exception for lrScSc (`notes/progress/I2.md` Q4).
* The spec-level verdicts `ref_<row>` build fetch-image-only (no self-modifying code) into `Ref.RvwmoExecP Pr`;
  `Ref.InScope` (no FENCE.I, no devices or Zicbom cache-block operations, single-size accesses NA-6, no AMO write
  whose address depends on its own read, `Ref.amoSrcOk`) is PROVED for every execution of every `ref_` program; for
  addrpo's `ref_addrpo_valid`, for every execution in which its outcome holds (`inScopeOP_of_scope`).
* The completeness theorems ASSUME `InScope`.  It admits `cbo.zero` (Zicboz), misaligned plain accesses that Sail
  splits, and AMOCAS streams that satisfy `amoSrcOk` (AMOCAS has no class walk; its write-back guard is trusted).
* Every verdict, the LR/SC rows' included, is stated for every reservation policy (item 2; the deviation from
  decisions Rev 3 delta 2 recorded until then is CLOSED for the verdicts).  "Every reservation policy" means every
  predicate `Pr : BitVec 64 → Bool` of the physical address (the model's hook type): one per run, shared by all harts,
  constant in time; the reservation STATE is machine v2's (`LExFail`/`LExStore`).  A hook that depends on the hart,
  the time or the reservation state is outside the model, as it was before.  At `Pr := xv6_resv_matches` each verdict
  is the pre-item-2 one (`I2.md` §9).  Zalasr is not in the model; the label-level annotations are kept, so the
  completeness theorem covers Zalasr streams too.

## The trusted base

The Sail model and the lean-sail runtime; MachCSL's boot and platform; the model's cycle at a policy, `riscvStepP Pr`
(the `subst_cone%` copy of `MachCSL.riscvStep`, tied to it by the root `riscvStepP_opaque` and by lint's hook guard);
the emission `pstepV2P` with its six guards (since item 3 each a function of Emit §3; A-AMO-adj's state
`SailS0.amoBusy`, which the walker also evaluates, is now Emit text and so trusted), its structural stuck arms and its
dependency table `v2Roles`/`depsOfBits`; the verdict statements (`SailForbidden` and `NoHavoc` with the outcome
vocabulary `obsL`/`memL`/`doneL`/`memVal`; `RefForbidden`, `RefForbiddenValid`, `RefNoHavoc` over `Ref.RvwmoExecP`; each
row's `O_<row>`; item 6's trap-path programs and mnemonics (`Lit.trapLb`, `Lit.trapOota`, `Asm.csrw`, `Asm.csrr`,
`Asm.csrMtvec`, `Asm.csrMtval`; SLitmusTrap), the closed-run builder and literal view its witnesses name (`cRun`,
`cRunH`, `cpuOf`, `runsC`, `cycL`, `runsLit`, `cycLit`, `afSrcs`, `addrCause`, the answer vectors; CplClosed) and
RefTrap's hand streams (`rsFault`, `rsSwD`, `rsLbTrap`, `rsOotaTrap`, `rsScFail`, `rsLbScFail`); the non-vacuity
statements `ExecRanP`/`MachRanP` with `ranL`); the encoder and the program image; the
stream builder (`RefStream`); `Ref.rvwmoRef`; machine v2; the reservation opaques; the `bv_decide` checker
(`tools/audit/Audit.lean`).  `NoHavoc` reads the run's final configuration (`run.cfg.pcAgs[h]`, the hart's `paSt`), so
machine vocabulary is part of a verdict statement.  The audit pins axioms and opaques, not statements: nothing
machine-checks these definitions.  `notes/progress/U-final.md` §3 gives the evidence for each, why per-event program
order is faithful, and how each guard is re-confirmed.

## Known differences from RVWMO

* Machine v2 admits a torn aligned same-size word load that RVWMO forbids (shown at U-base by MachTornWit.lean,
  jj change `uvsxwtovlovs`).  On that point it is WEAKER, which is sound for proving programs correct.
* Ziccid fetch ordering is STRONGER than the Zifencei-only letter of the manual (`notes/progress/MachZiccid.md`).
* STRONGER on a failed AMOCAS with `rd = rs1` and a write-back (its write's address depends on its own read):
  excluded by `Ref.amoSrcOk`.
* The trap path and rule 13 (plan item 6, `notes/progress/I6.md`).  `Ref.rule13` ranges over memory operations
  ([OWN.P6], the formal appendix's `[R];addr;[M];po;[W]`), and machine v2 agrees with it.  The prose of rule 13
  ("some instruction m … has an address dependency on a") also counts an instruction that resolves an address but
  performs no memory operation, a data access that faults or a failed SC, if the trapping instruction counts as an
  instruction of the hart's dynamic stream.  So, with rule 13 over memory operations, the spec and machine v2
  ALLOW a load-buffering cycle through a trap handler (`Prog.ref_trapLb_allowed`, `trapLb_allowed_mach`, over the
  Sail program's own streams, at every reservation policy; `Ref.rs_lbTrap_allowed` at the label level), and, with
  the trap's CSR writes also carrying no dependency (D-S0-4; I6.md Q3), an out-of-thin-air value through the trap
  CSR `mtval` (`Prog.ref_trapOota_allowed`, `trapOota_allowed_mach`; `Ref.rs_ootaTrap_allowed`).  The spec allows
  load buffering through a failed SC (label level, `Ref.rs_lbScFail_allowed`; herd agrees, U-verdicts.md:84-90).
  Rule 13 read literally (encoded as a control source of the trapping instruction, I6.md §3) forbids each witnessed
  execution: `Prog.trapLb_literal_forbidden`, `trapOota_literal_forbidden`, `Ref.rs_*Lit_forbidden`; every
  execution with the witnessed outcome has the witnessed one's events, values and dependencies (argued, not proved:
  I6.md §8).  The `_allowed` theorems over the Sail streams are TRIPWIRES, argued, not exercised (I6.md §4): they
  fail the day the faulting instruction orders, trapOota's also the day the trap's `mtval` write carries the
  access's sources and `mtval` is a tracked register that `csrr` reads.  They are spec weaknesses relative to the
  prose, not allowed verdicts (herd has no exceptions; the `ref_` prefix of two of them only marks the policy
  binder).  WEAKER than the prose, hence sound for forbidden verdicts: no proved forbidden verdict depends on it.
  xv6 is ASSESSED not to depend on it (I6.md §3; not proved): its kernel takes no exceptions, `copyin`/`copyout`
  walk page tables in software, user faults read process-private memory, and the kernel has no LR/SC.  The decision
  is provisional (owner review open); I6.md §3 lists the triggers that reopen it.

## Building and checking

* `lake build Weak` takes about 23 minutes from scratch on a 36-core machine (12–14 on the 96-core build VM), and
  much less incrementally.  `notes/development.md` has the build rules.
* CI runs the three checks below (`tools/ci/run_all.sh` steps `build-weak`, `audit-weak`, `cone-weak`, after the
  Xv6/MachCSL steps; .github/workflows/lean-ci.yml section 9), and since item 4 the informational step `reports-weak`.
* `tools/ci/audit.sh --weak [--build]`: the roots' axioms against the baseline, and no `sorryAx` anywhere in what the
  root module `Weak` imports.
* `tools/ci/cone_weak.sh [--build]` (or `make cone-weak`, `tools/ci/run_all.sh cone-weak`): the completeness theorem
  is Sail-free.
* `tools/ci/reports.sh --weak` (CI step `reports-weak`, informational; item 4): the dead-code report of the weak
  tier, the environment's union cone of `roots-weak.txt`, the litmus runner's entry points and the allowlist
  `tools/ci/dead_allow_weak.txt` (each row says why it is kept); it fails only on a stale allowlist row or a missing
  root.
* `tools/ci/lint.sh`: no `sorry`/`axiom`/`native_decide` and no other kernel bypass (`implemented_by`, `extern`,
  `csimp`, `decide +native`, …), the deletion grep of series U and items 1-5 (`tools/ci/delgrep_weak.py`),
  `roots-weak.txt` names exactly the audited theorems, only the tie `riscvStepP_opaque` reaches the reservation hook,
  and every `sail_`/`ref_` root is stated for every reservation policy.
* The oracle: `lake env lean --run Weak/Prom/SailOracle.lean <litmus-repo> <herd.logs> <shard> <shards> [rows |
  ledger] [nopr] [bytewise] [seed]` (U-G.md; the `ledger` mode and its validation switches: I5.md).

## History

* Stage series U (2026-12): this structure.  Plan, decisions and record: `notes/progress/U-plan.md`,
  `U-decisions.md`, `U-final.md`; the old verdicts and their successors: `U-ledger.md` (§13, the closure); the oracle:
  `U-G.md`.  The tree before U (the small litmus ISA, the Core logic, the label-level explorer, the first
  completeness proof) is jj change `uvsxwtovlovs` (U-base), where every old verdict still checks.
* Item 1 of the agreed plan (2026-12-04, `notes/HANDOFF.md` §4): no Sail error through adequacy.  The havoc half is
  `NoHavoc` over valid runs, proved by every row from its logic; `NoErrF` and seven of the eight program covers are
  deleted (`covS` stays).  Its last lane, F16 (follow-up 16), proves `ref_addrpo_valid` with no `InScope`
  hypothesis (the outcome-pinned scope, `CplScope.lean` §5).  Record, deviations and the provisional owner
  decisions: `notes/progress/I1.md`.
* Item 2 of the agreed plan (2026-12-04/05): one reservation story.  The SC's reservation hook is an ordinary
  parameter, the policy `Pr`, from the emission through the logic (`HW.Pr`, `wp Pr`) to every verdict
  (`SailForbidden Pr`, `RefForbidden Pr`, …); the emission is written once, without macros; the fixed-hook twins
  (35 pairs), the 42 `kfix%` copies and 15 bridges are deleted; the root `riscvStepP_opaque` ties the copy to the
  model.  Record, the scratch checks tying the new trusted text to the old, deviations and the provisional owner
  decisions: `notes/progress/I2.md`.
* Item 3 of the agreed plan (2026-12-08/09): one emission definition.  The six exclusive-access guards are functions of
  Emit §3, which the walker `wkX` evaluates; `walk_run` takes nothing from the instance (`ExOkL` deleted) and replays
  a memory-level SC failure; one instruction dispatch, `Cor.kstepU` over SailKStepI's per-form lemmas, FENCE.TSO
  included.  Record, the trusted text old and new, the checks tying them, deviations and the provisional owner
  decisions: `notes/progress/I3.md`.
* Item 4 of the agreed plan (2026-12-09/10): the remaining duplicates and the dead code.  One escape adequacy
  (`sail_adequacy_pi`, with `_g` its instance; SailLAdeqPi.lean deleted), one row toolkit (SailLHart §3), one
  run-level read in Machine.lean (`loadRunV`; `loadRun := loadRunV … 0` in MachInval), one cover construction
  (SailKCover's phased `CoverO`), the fixed-width leaves as instances of the generic ones; "hart done" (`doneL` vs
  `ranL`) and `readView`/`readViewV` are recorded deviations; 126 dead declarations deleted after a spot-check, the
  evidence the trusted headers cite kept; one class build; every root statement unchanged (a statement
  fingerprint).  Record, the trusted hunks, deviations, the residue and the provisional owner decisions:
  `notes/progress/I4.md`.
* Item 5 of the agreed plan (2026-12-09): the ledger closed with the litmus runner.  The 61 U-ledger entries without
  a successor or a run oracle row are oracle rows of the driver's `ledger` mode (U-base's programs, the model's
  instructions; `notes/progress/I5-verdicts.tsv`), 9 of them at spec level only; the oracle walks FENCE.TSO with the
  bare walker.  Record, deviations and the provisional owner decisions: `notes/progress/I5.md`.
* Item 6 of the agreed plan (2026-12-08/09): the trap path and rule 13.  [OWN.P6] is kept (a provisional default);
  its consequences are proved over two Sail programs (`Prog.Lit.trapLb`, `Prog.Lit.trapOota`), through closed runs
  walked by the kernel at every reservation policy (`CplClosed.lean`), and on fixed label streams (`RefTrap.lean`).
  Record, the probes, the deviations and the provisional owner decisions: `notes/progress/I6.md`.
* The stages before (S-0 … S-2, the reference, the machine fixes) are recorded in `notes/progress/`.
* `Weak/` used to also hold the Rocq-era weak line, ported to Lean: the event language, sRVWMO, AxSL, the promise-free
  and first promising machines, the robustness theorems, and Mini.  All of that is on the jj bookmark `weak-archive`.
