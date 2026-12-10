# Weak — RVWMO over the Sail RISC-V model

`Weak/` proves small RISC-V programs correct under the RISC-V weak memory model (RVWMO), with the Sail RISC-V model
(`model/Lean_RV64D`) as the ONLY instruction semantics.  It is the first step toward xv6 under weak memory: the closed
xv6 theorems (`Xv6/`, `MachCSL/`) are proved over a TSO machine, and nothing in them imports `Weak`.

Every module is under `Weak/<Layer>/`, in the namespace `Weak.<Layer>`, and is imported from the root `Weak.lean`,
except the executable litmus runner `Weak/Litmus/Runner.lean` (a driver, listed in `tools/ci/lint_allow.txt`).  The
current structure is stage series U (`notes/progress/U-final.md`: what was built, the trusted base, the scope, what is
open), with items 1-7 of the agreed plan on top (no Sail error through adequacy: `notes/progress/I1.md`; one
reservation story, every verdict at every reservation policy: `notes/progress/I2.md`; one emission definition:
`notes/progress/I3.md`; the remaining duplicates merged and the dead code deleted: `notes/progress/I4.md`; the ledger
closed with the litmus runner: `notes/progress/I5.md`; the trap path and rule 13: [OWN.P6] kept provisionally, its
consequences proved on two Sail programs: `notes/progress/I6.md`; and the renaming and restructuring into nine layers:
`notes/progress/I7.md`, whose `notes/progress/I7-names.tsv` maps every older name, as the records above use them, to
its name here).  On top of item 7 sits the owner's addition mpCheck, a message-passing litmus whose reader checks what
it read (`notes/progress/mpCheck.md`).

## The layers

Roughly bottom-up.  The order is not strict: `Emit/Step` imports `PromiseMach/Step`, `Emit/Props` imports
`PromiseMach/Run`, `Walk/Cycle` imports `Walk/Templates`, `Program/Program` imports `Instr/Kit` and `Logic/Adequacy`
(tools/check_layering.sh checks only the Xv6/MachCSL Spec/Proof/Link discipline).  Names below are relative to `Weak`.

| Layer | Files (`Weak/<Layer>/`) | What it is |
|---|---|---|
| Program | `Program`, `Encode`, `Asm`, `Litmus`, `LitmusTrap`, `LitmusCheck` | THE program `Program.Program` (the model's own `instruction`s, at physical RAM addresses), THE encoder `Program.enc` (the model's `encdec_forwards`), the mnemonics `Program.Asm.*`, and the catalogue `Program.Lit.<test>`; the trap-path programs `Lit.trapLb`, `Lit.trapOota` and the Zicsr mnemonics (`LitmusTrap`); the checked message-passing program `Lit.mpCheck` (mpFF whose reader runs `ILLEGAL 0` if it sees the flag set and data different from it), the address `Lit.mpCheckBad` of that instruction, and its fence-free positive control `Lit.mpCheckNoF`, which only the litmus runner uses (`LitmusCheck`) |
| Emit | `Model`, `Step`, `Props`, `Base`, `Inv` | the Sail model's hart cycle at a reservation policy `P`, `riscvStepP P` (`Model`: the `subst_cone%` copy of `MachCSL.riscvStep` with the SC's reservation hook replaced by `P`; at the model's own opaque `xv6_resv_matches` it IS `riscvStep`: `riscvStepP_opaque`); THE emission `Emit.step P` (`Step`): one hart step of the Sail free monad at policy `P` (the only emission) turned into promise-machine labels (`PLabel`) with syntactic dependency sources (`Dsrc`, from the trusted table `Emit.roles`/`PromiseMach.depsOfBits`), under six TRUSTED emission guards (A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL, each removing only behaviour Sail never produces; the header of `Step`), each one function of its §3 (`lrscGuard`, `amoRdGuard`, `amoWrGuard`, `amoWbGuard`; A-AMO-adj is `amoAdj` over `Emit.amoBusy`), which the walker evaluates (all but `amoWbGuard`: the boundary is not walked); `Emit.sailErr` (havoc, `Inv`) |
| Walk | `Templates`, `Walker`, `Stepper`, `Run`, `Solo`, `Cycle`, `Ctrl` | THE walker `Walk.walk` (symbolic execution of one hart cycle of the real model; it tests the channel through Emit's own guard functions), the walk templates and the tactic front end (`Stepper`), the walk ↔ step lemmas (`walk_inv_step`, `progRun_walk`, `walk_run`; `walk_run` takes nothing from the instance), and the model's cycle cut into walkable pieces with the boot pins (`Cycle`); RVWMO rule 11 along a solo run of the promise machine (`Ctrl`: a control label raises the capture view `wVcap` to its sources' view, and every later fulfil is above it; mpCheck's run level) |
| Instr | `Kit`, the class modules (`Load`, `Store`, `StoreDouble`, `Width`, `Alu`, `AluReg`, `Ori`, `Lui`, `Branch`, `Jal`, `Fence`, `FenceTso`, `Lr`, `Sc`, `Amo`, `Gpr`, `Side`, `All`), `Forms`, `Dispatch`, `Cover`, `CoverLine` | one class lemma per instruction class, at a free policy `P` (`Instr.<class>_class`, over the step predicate `InstrStep`: loads and stores of every width, ALU, branches, `jal` with `rd = x0`, `lui`, `addiw`, fences, FENCE.TSO, LR, SC with `rl = false`, AMO; no `auipc`, `jalr`, CSR, M-extension or compressed class), the per-form dispatch (`Forms`: `store_class`, `load_class`, `itype_class`, `shift_class`, `rtype_class`, `btype_class`, each form split by width or operation once) and THE instruction dispatch `Instr.kstepU` (`Dispatch`: one split on the instruction's constructor reaching every class lemma, FENCE.TSO included; it imports only class modules, below the logic), and the program cover (ONE cover construction, the phased `Instr.CoverO`/`cover_auxO`/`cover_labelsO`; `Cover`, `ProgCover`, `cover_labels` are its constant-phase case through `Cover.toO`: the scope cover `Complete.covS` uses it, the outcome-pinned `Complete.covO` the phased form) |
| PromiseMach | `Step`, `Base`, `Wf`, `Solo`, `PromisesFirst`, `Inval`, `Fetch`, `ProgRun`, `Run`, `TraceKit`, `ViewKit` | the promise machine, Promising-RISC-V (Pulte et al., PLDI'19; uncertified promises): one append-only message log, per-agent views and promise sets, one `memStep` arm per label, the AMO as a split `amoLd`/`amoSt` pair (`Step`); Ziccid fetch ordering ([OWN.P22], `Fetch`).  Runs: `PromiseMach.validRun pstep img d0 ps M run`, `progRun`, `TsBlind`, `PromiseMach.lastByte` |
| Spec | `Rvwmo`, `Streams`, `SailStreams`, `Trap` | `Spec.rvwmoRef`, RVWMO as an axiomatic model written from `rvwmo.adoc` (`Rvwmo`), over `Spec.execOf img Ls g`: the execution built from the harts' label streams (per-event program order) and a global memory order (`Streams`, Sail-free).  `Spec.RvwmoExec P` (the RVWMO executions of a Sail program's own streams at policy `P`) and `Spec.InScope` (`SailStreams`); `Trap`: rule 13's two readings on fixed label streams, Sail-free |
| Complete | `Views`, `Consistent`, `Assembly`, `Inv`, `SimR`, `SimW`, `Main`, `Sail`, `Corollaries`, `Exec`, `Scope`, `Closed` | every RVWMO-consistent execution of the streams is a run of the promise machine: generic over any timestamp-blind program step (`Main`), with Sail as one instance (`Sail`); the corollaries that move a machine verdict to the spec and the spec-level verdict shapes `RefForbidden` (`Corollaries`); the non-vacuity statements `ExecRan`/`MachRan` and the run builder (`Exec`); the scope check (`Scope`); closed runs, concrete executions whose every cycle the kernel walks, and item 6's trap-path theorems (`Closed`) |
| Logic | `Wp`, `Adequacy`, `Walk`, `Rules`, `Leaf`, `Excl`, `Tso`, `View`, `RowKit`, `Verdict`, `LeafN`, `Escape` | one base logic `Logic.wp Pr` over `PromiseMach.validRun (Emit.step Pr)` (the policy is a field of the hart world, `HW.Pr`; the logic may STOP a hart anywhere, `hstep.stop`; the wp's postcondition is the stop condition `notErr`: at no Sail error node unless the hart's invariant is already vacuous there, `doomed`), its adequacy (`sail_adequacy`; THE escape adequacy `sail_adequacy_pi`, with per-hart escapes and a byte protocol, whose `π := True` instance is `sail_adequacy_g`), the leaf rules (the fixed-width `wp_sw`/`wp_lw`/`wp_addi` are instances of the generic `wp_store`/`wp_load`/`wp_alu`; `wp_br` is the generic branch leaf), and the verdict shapes `SailForbidden Pr`/`NoHavoc Pr` with the outcome vocabulary (`obsL`, `memL`, `doneL`, `memVal`; `Verdict`); the invariant with labels `Logic.ΨN` (an invariant of the memory entries AND the non-silent labels, so it sees fetches, control labels and register writes) with its rules and leaves `wp_lwN`, `wp_swN` (over the store rule `wp_KstN`), `wp_fenceN`, `wp_btypeN`, `wp_jalN`, `wp_spinN`, `wp_spinPN` (`LeafN`), and the escape helpers `frozen_below` (the frozen text below a bound, one author), `not_doomedS`, `noHavocRun_ofS` (`Escape`), the last two added for mpCheck |
| Litmus | the phenomenon modules `MessagePassing`, `LoadBuffering`, `StoreBuffering`, `Coherence`, `MultiCopy`, `Amo`, `LrSc`, `MixedSize`, `Allowed`; their proofs `Proof/{MpFF, Lb, MpLoop, Fenced, Coherence, Dependency, Amo, LrSc, ValueCopy, MpCheck}`; the shared row toolkit `Toolkit` and `Harts` §3; the runner `Runner` (a driver, not imported) | the verdicts by phenomenon: 41 at the Sail level (`Litmus.<row>_forbidden`; the owner's addition `mpCheck_forbidden` included) plus addrpo's outcome half, each at every reservation policy, 39 at the spec level (`Litmus.<row>_rvwmo`) plus addrpo's outcome half (`addrpo_rvwmo_valid`; its scope from the outcome-pinned check, `Complete/Scope.lean` §5), the machine non-vacuity witnesses (`<row>_mach`) and three allowed witnesses (`Allowed`; item 6's trap-path theorems stay in `Complete/Closed` and are not allowed verdicts: Known differences).  Each row's proof, its outcome `O_<row>` and its program facts are in `Proof/`, named by content.  The toolkit: one `LowSt`, the write predicate `LowL`/`LowW`, ONE wrapper `Hart.adeq_row`, the width-generic `hartS`, the op-generic `hartLC`.  The runner is the allowed-verdict oracle: herd's litmus tests through `Walk.walk` → `Spec.execOf` → `refCoreB`; its `ledger` mode runs the U-ledger rows that have no theorem (U-base's programs and conditions, over every execution and over the completeness scope `Spec.InScope`; `notes/progress/I5-verdicts.tsv`).  Differential evidence, not theorems (`notes/progress/U-G.md`, `notes/progress/I5.md`) |

## The headline theorems

`tools/ci/roots-weak.txt` lists all 157 (series U had 144; item 1 changed the set: `rvwmo_complete_ends`,
`rvwmo_noHavoc_of_sail` and `NoHavoc.ever` added, three no-error roots removed, addrpo's `InScope` form replaced by
`addrpo_rvwmo_valid`; item 2 removed the fixed-hook instances of the completeness and transfer theorems and added the
model tie `riscvStepP_opaque`; items 3 and 4 changed no root; item 6 added the twelve trap-path roots, listed under
Known differences, not here: they are not verdicts; item 7 renamed them all and changed no statement; the owner's
addition mpCheck added `mpCheck_forbidden` and `mpCheck_mach`);
`tools/ci/audit.sh --weak` audits them against `tools/audit/baseline-weak.json`.  Names are under `Weak.<Layer>` and are
written here relative to `Weak` (`notes/progress/I7-names.tsv` maps the older names).  Since item 2 every verdict and
every adequacy theorem is stated for every reservation policy `Pr : BitVec 64 → Bool` (the SC's platform hook; Scope
below).

* `Complete.rvwmo_complete`: for any timestamp-blind program step, every RVWMO-consistent execution of the label streams
  the program half can produce (in scope) is a valid run of the promise machine with the same streams.  Its proof does
  not depend on the Sail model: `tools/ci/cone_weak.sh` checks that its whole cone has no `LeanRV64D`/`Sail` constant
  and no `bv_decide` certificate.  `Complete.rvwmo_complete_ends` is the same for GIVEN end states of the harts'
  program-half runs, which the run keeps; `rvwmo_complete` is derived from it, so the check covers both.
* `Complete.rvwmo_complete_sail`: THE Sail instance, at the Sail step `Emit.step P`, for every reservation policy `P`.
* `Complete.rvwmo_forbid_of_sail`, `Complete.refForbidden_of`: a machine-level verdict transfers to the RVWMO spec over
  the program's Sail streams, at the same policy (`refForbidden_of` takes `InScope` of every execution: the havoc half
  needs it); `Complete.rvwmo_noHavoc_of_sail` transfers the havoc half (no hart of a valid machine run ends at a Sail
  error node ⇒ no program-half run producing a hart's stream of an in-scope RVWMO execution does); `memF_eq` ties the
  two final memories.
* `Emit.riscvStepP_opaque : riscvStepP xv6_resv_matches = MachCSL.riscvStep` (`rfl`): THE TIE of the verdicts' cycle to
  the model (item 2).  The kernel never unfolds the opaque hook, so the `rfl` holds uniformly in it: `riscvStepP Pr` is
  the model's cycle with the hook replaced by `Pr`.  At `Pr := xv6_resv_matches` every verdict below is the one stated
  before item 2 (`notes/progress/I2.md` §9).
* `Logic.sail_adequacy`, `sail_adequacy_g`, `sail_adequacy_text`, `sail_adequacy_pi`: the logic is sound for every
  valid run of the promise machine over the Sail model, at every reservation policy (`{Pr}`, read off the run).
  `sail_adequacy` also exports every started hart's final STOP CONDITION (`notErr`).  `sail_adequacy_pi` is THE
  escape adequacy (per-hart escapes and a byte protocol `π`); `sail_adequacy_g` is its `π := True` instance and
  `sail_adequacy_text` an instance of `_g` (item 4: until then `_g` and `_pi` were two copies of one skeleton).  In
  their non-escape branch they export, given a text byte and an escape that no non-reading entry triggers, that no
  started hart ends at a Sail error node (`NoHavocRun`).
* `Litmus.<row>_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.<row> O_<row>` for 41 rows: at
  every reservation policy `Pr`, over every valid run of the promise machine over the Sail emission of the program the
  forbidden outcome does not occur, AND `Logic.NoHavoc Pr` (the havoc half): no started hart of a valid run ends at a
  Sail error node, so none is ever at one (error nodes are absorbing: `Logic.NoHavoc.ever`).  Both halves come from the
  row's one adequacy call, i.e. from its logic proof. `Litmus.<row>_rvwmo (Pr) : Complete.RefForbidden Pr …` for 39 of
  them: `RefForbiddenValid` (RVWMO itself forbids the outcome over the program's Sail streams) and `RefNoHavoc` (no
  program-half run producing a hart's stream of an RVWMO execution ends at a Sail error node).  `Litmus.<row>_mach (Pr)
  : Complete.MachRan Pr …`: a machine run in which every hart ran to its end exists, at every policy (the two LR/SC
  ones, `lbLrsc_mach`/`lrScSc_mach`, at one chosen policy each: Scope).
* `Litmus.mpCheck_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck` (the owner's addition,
  `notes/progress/mpCheck.md`): mpFF's writer, and a reader `lw x5,(y); fence r,rw; lw x7,(x)` that runs `ILLEGAL 0`
  when it read the flag set (`x5 ≠ 0`) and the data different from it (`x5 ≠ x7`).  At every reservation policy, over
  every valid run, NO HART (hart 0, the writer, or hart 1, the checking reader) fetches that instruction (at
  `Lit.mpCheckBad`) or enters a trap of any cause (`O_mpCheck`, about both harts since 2026-12-10, the owner's
  request; in particular hart 1's check never fails), and `NoHavoc`.  There is no `mpCheck_rvwmo`:
  the bad branch's trap path is outside the scope cover (`sideB (.ILLEGAL _) = false`, Complete/Scope).  The litmus
  runner's hand rows are the spec-side evidence: for mpCheck no consistent execution reaches the trap; for its
  fence-free control `mpCheckNoF` one does.  `mpCheck_mach` witnesses the path that passes the check.
* `Litmus.mp_rvwmo_allowed`, `lb_rvwmo_allowed`, `sb_rvwmo_allowed`: RVWMO allows MP, LB and SB without fences to show
  their relaxed outcome (spec-level witnesses over the programs' own streams); `Litmus.mp_allowed_mach`,
  `lb_allowed_mach`, `sb_allowed_mach`: so does the promise machine (a valid run showing it).  All six at every policy.

Each root's axioms are within `propext`, `Classical.choice` and `Quot.sound` (plus counted `bv_decide` certificates).
Its opaque constants: every Sail-touching root lists exactly the model's `xv6_resv_is_valid`, except the tie
`riscvStepP_opaque`, which also reaches the reservation hook `xv6_resv_matches` (both are Sail-model reservation
parameters that the xv6 baseline also lists: opaques, not axioms); `Complete.rvwmo_complete`, `_ends`,
`Complete.memF_eq`, `Litmus.tpl_mpFF_forbidden` and the six label-level `Spec.rs_*` of `Spec/Trap` (item 6) have none.
`tools/ci/lint.sh` checks that no other root reaches the hook and that every verdict root (`<row>_forbidden`,
`<row>_rvwmo`, selected by its row token) binds `(Pr : BitVec 64 → Bool)` and uses it.

Fallback names: addrpo ships as `addrpo_forbidden_valid` (the outcome half only: `NoHavoc Pr addrpo` is not proved, and
not known false; a valid run can dereference `y`'s initial value 0, a PMA fault whose trap path the KIT cannot follow:
no class lemma for a faulting access or a CSR write, and the M-mode trap breaks the pins; the walker itself walks a trap
cycle: item 6's closed runs, `Complete/Closed.lean`) and `addrpo_rvwmo_valid (Pr) : Complete.RefForbiddenValid Pr addrpo
O_addrpo` (the outcome half, with no `InScope` hypothesis: follow-up 16, item 1's lane F16; where `O_addrpo` holds, hart
1's pointer load answered `&z`, and the outcome-pinned scope check `scopeO` of `Complete/Scope.lean` §5 gives `InScope`
there); mixSca (mixed size) and mpCheck (its bad branch's trap path is outside the scope cover) have no `_rvwmo`;
mpPtr is a recorded loss (its per-hart wp is provable since item 1, but refuting its escape at the run level needs the
device and misaligned paths walked (the walker refuses device and split accesses, Walk/Walker.lean:108, :129, :140,
:157) and the trap path covered by the kit (the walker walks it: item 6)).
addrpo waits for the kit only, mpPtr for both (`notes/progress/I1.md`, `notes/progress/I6.md`).

## Scope

* The Sail-level verdicts `<row>_forbidden` are about M-mode programs (Bare translation, [OWN.P3]) over every valid run
  of the promise machine.  Their havoc half `NoHavoc` is about VALID runs: a run in which a hart reaches a Sail error
  with its own promise outstanding is not a valid run (that hart is stuck), so it is not covered (HAVOC-PROM, an open
  owner question; `notes/progress/I1.md` Q1).  Nothing else restricts them.
* A statement about valid runs says something only where non-trivial valid runs exist (the empty run is always
  valid).  The `<row>_mach` witnesses (mpLoop: `mpLoop_exec`, through completeness) show them for every row but
  mixSca, which has no witness: both halves of `sail_mixSca` rest on valid runs that are never witnessed.  The SC-free
  witnesses hold at every reservation policy (the kernel evaluates them with the policy a free variable).  The two
  LR/SC witnesses are at one chosen policy each, inside the verdicts' range: lbLrsc's at `fun _ => true` (its SC
  succeeds, as its outcome needs); lrScSc's at `fun _ => false`, which shows only that its valid runs exist: its
  outcome needs an exclusive store, which no SC makes when every reservation check fails.  So decisions Rev 3 delta
  2's "non-vacuity at `fun _ => true`" remains an exception for lrScSc (`notes/progress/I2.md` Q4).
* The spec-level verdicts `<row>_rvwmo` build fetch-image-only (no self-modifying code) into `Spec.RvwmoExec Pr`;
  `Spec.InScope` (no FENCE.I, no devices or Zicbom cache-block operations, single-size accesses NA-6, no AMO write
  whose address depends on its own read, `Spec.amoSrcOk`) is PROVED for every execution of every `<row>_rvwmo` program;
  for addrpo's `addrpo_rvwmo_valid`, for every execution in which its outcome holds (`Complete.inScopeO_of_scope`).
* The completeness theorems ASSUME `InScope`.  It admits `cbo.zero` (Zicboz), misaligned plain accesses that Sail
  splits, and AMOCAS streams that satisfy `amoSrcOk` (AMOCAS has no class walk; its write-back guard is trusted).
* Every verdict, the LR/SC rows' included, is stated for every reservation policy (item 2; the deviation from decisions
  Rev 3 delta 2 recorded until then is CLOSED for the verdicts).  "Every reservation policy" means every predicate `Pr :
  BitVec 64 → Bool` of the physical address (the model's hook type): one per run, shared by all harts, constant in time;
  the reservation STATE is the promise machine's (`LExFail`/`LExStore`).  A hook that depends on the hart, the time or
  the reservation state is outside the model, as it was before.  At `Pr := xv6_resv_matches` each verdict is the
  pre-item-2 one (`I2.md` §9).  Zalasr is not in the model; the label-level annotations are kept, so the completeness
  theorem covers Zalasr streams too.

## The trusted base

The Sail model and the lean-sail runtime; MachCSL's boot and platform; the model's cycle at a policy, `riscvStepP Pr`
(the `subst_cone%` copy of `MachCSL.riscvStep`, tied to it by the root `riscvStepP_opaque` and by lint's hook guard);
the emission `Emit.step` with its six guards (each a function of `Emit/Step` §3; A-AMO-adj's state `Emit.amoBusy`, which
the walker also evaluates, is Emit text and so trusted), its structural stuck arms and its dependency table
`Emit.roles`/`PromiseMach.depsOfBits`; the verdict statements (`SailForbidden` and `NoHavoc` with the outcome vocabulary
`obsL`/`memL`/`doneL`/`memVal`; `RefForbidden`, `RefForbiddenValid`, `RefNoHavoc` over `Spec.RvwmoExec`; each row's
`O_<row>`; mpCheck's `O_mpCheck`, which is about BOTH harts (some hart `h < 2` fetched the illegal instruction at
`Lit.mpCheckBad`, or wrote `mepc`, i.e. entered a trap; a trap counts from its `mepc` write, which follows the trap
entry's `mstatus` writes; widened from hart 1 to harts 0 and 1 on 2026-12-10 at the owner's request, OLD/NEW in
`notes/progress/mpCheck.md` §11), with its program `Lit.mpCheck` and the address `Lit.mpCheckBad`
(`Program/LitmusCheck`; not the runner-only control `Lit.mpCheckNoF`, which no theorem names); item 6's trap-path
programs and mnemonics (`Lit.trapLb`, `Lit.trapOota`, `Asm.csrw`, `Asm.csrr`, `Asm.csrMtvec`, `Asm.csrMtval`;
`Program/LitmusTrap`), the closed-run builder and literal view its witnesses name
(`cRun`, `cRunH`, `cpuOf`, `runsC`, `cycL`, `runsLit`, `cycLit`, `afSrcs`, `addrCause`, the answer vectors;
`Complete/Closed`) and `Spec/Trap`'s hand streams (`rsFault`, `rsSwD`, `rsLbTrap`, `rsOotaTrap`, `rsScFail`,
`rsLbScFail`); the non-vacuity statements `ExecRan`/`MachRan` with `ranL`); the encoder and the program image; the
stream builder (`Spec/Streams`); `Spec.rvwmoRef`; the promise machine; the reservation opaques; the `bv_decide` checker
(`tools/audit/Audit.lean`).  `NoHavoc` reads the run's final configuration (`run.cfg.pcAgs[h]`, the hart's `paSt`), so
machine vocabulary is part of a verdict statement.  The audit pins axioms and opaques, not statements: nothing
machine-checks these definitions.  Item 7's fingerprint shows the trusted definitions unchanged by the rename
(`notes/progress/I7.md` §4); that is a check of the rename, not of what they say.  `notes/progress/U-final.md` §3 gives
the evidence for each, why per-event program order is faithful, and how each guard is re-confirmed.

## Known differences from RVWMO

* The promise machine admits a torn aligned same-size word load that RVWMO forbids (shown at U-base by MachTornWit.lean,
  jj change `uvsxwtovlovs`).  On that point it is WEAKER, which is sound for proving programs correct.
* Ziccid fetch ordering is STRONGER than the Zifencei-only letter of the manual (`notes/progress/MachZiccid.md`).
* STRONGER on a failed AMOCAS with `rd = rs1` and a write-back (its write's address depends on its own read):
  excluded by `Spec.amoSrcOk`.
* The trap path and rule 13 (plan item 6, `notes/progress/I6.md`).  `Spec.rule13` ranges over memory operations
  ([OWN.P6], the formal appendix's `[R];addr;[M];po;[W]`), and the promise machine agrees with it.  The prose of rule 13
  ("some instruction m … has an address dependency on a") also counts an instruction that resolves an address but
  performs no memory operation, a data access that faults or a failed SC, if the trapping instruction counts as an
  instruction of the hart's dynamic stream.  So, with rule 13 over memory operations, the spec and the promise machine
  ALLOW a load-buffering cycle through a trap handler (`Litmus.trapLb_rvwmo_allowed`, `trapLb_allowed_mach`, over the
  Sail program's own streams, at every reservation policy; `Spec.rs_lbTrap_allowed` at the label level), and, with the
  trap's CSR writes also carrying no dependency (D-S0-4; I6.md Q3), an out-of-thin-air value through the trap CSR
  `mtval` (`Litmus.trapOota_rvwmo_allowed`, `trapOota_allowed_mach`; `Spec.rs_ootaTrap_allowed`).  The spec allows load
  buffering through a failed SC (label level, `Spec.rs_lbScFail_allowed`; herd agrees, U-verdicts.md:84-90). Rule 13
  read literally (encoded as a control source of the trapping instruction, I6.md §3) forbids each witnessed execution:
  `Litmus.trapLb_literal_forbidden`, `trapOota_literal_forbidden`, `Spec.rs_*Lit_forbidden`; every execution with the
  witnessed outcome has the witnessed one's events, values and dependencies (argued, not proved: I6.md §8).  The
  `_allowed` theorems over the Sail streams are TRIPWIRES, argued, not exercised (I6.md §4): they fail the day the
  faulting instruction orders, trapOota's also the day the trap's `mtval` write carries the access's sources and `mtval`
  is a tracked register that `csrr` reads.  They are spec weaknesses relative to the prose, not allowed verdicts (herd
  has no exceptions; the `_rvwmo` of two of them only marks the policy binder; they live in `Complete/Closed`, not in
  `Litmus/Allowed`).  WEAKER than the prose, hence sound for forbidden verdicts: no proved forbidden verdict depends on
  it. xv6 is ASSESSED not to depend on it (I6.md §3; not proved): its kernel takes no exceptions, `copyin`/`copyout`
  walk page tables in software, user faults read process-private memory, and the kernel has no LR/SC.  The decision is
  provisional (owner review open); I6.md §3 lists the triggers that reopen it.

## Building and checking

* `lake build Weak` takes about 23 minutes from scratch on a 36-core machine (12–14 on the 96-core build VM), and
  much less incrementally.  Item 8's cold build of everything (`lake build Xv6 MachCSL Weak`, 2,898 jobs, every
  package's outputs wiped first) took 728 s on the build VM; `Weak.Instr.Amo` (451 s) is the critical path.  `notes/development.md` has the build rules.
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
  `csimp`, `decide +native`, …), the deletion grep of series U and items 1-5 and 7 (`tools/ci/delgrep_weak.py`; item 7's
  entries are its old names and dropped namespaces), the `stage` lint (no version, stage or lane token in a name or
  path of the Weak tier; `tools/ci/stage_allow.txt`),
  `roots-weak.txt` names exactly the audited theorems, only the tie `riscvStepP_opaque` reaches the reservation hook,
  and every verdict root (`<row>_forbidden`, `<row>_rvwmo`) is stated for every reservation policy.
* The litmus runner: `lake env lean --run Weak/Litmus/Runner.lean <litmus-repo> <herd.logs> <shard> <shards> [rows |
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
* Item 7 of the agreed plan (2026-12-10): renaming and restructuring.  The nine layers `Weak/<Layer>`, `Weak.<Layer>`
  replace `Weak/Prom` and its 13 leftover namespaces; stage, lane and version tokens leave the names (`pstepV2P` →
  `Emit.step`, `wkX` → `Walk.walk`, `Machine` → `PromiseMach/Step`, `sail_<row>` → `<row>_forbidden`, `ref_<row>` →
  `<row>_rvwmo`, item 2's `P` suffix dropped) and the `stage` lint keeps them out; the row theorems are grouped by
  phenomenon (`Weak/Litmus/<Phenomenon>.lean`, proofs under `Weak/Litmus/Proof/`); the process history left the code
  comments for `notes/progress/I7-history-*.md`.  It was one generated name map and one scripted pass, checked to
  change names and nothing else (every constant's fingerprint modulo the map; the trusted text exactly).  The bullets
  above use each item's own names; `notes/progress/I7-names.tsv` maps them.  Record, the map, the gates, the trusted
  text B → head, deviations and the provisional owner decisions: `notes/progress/I7.md`.
* The owner's addition mpCheck (2026-12-10, on item 7's head): a message-passing litmus whose reader checks what it
  read, by running an illegal instruction if the flag is set and the data differs (`Lit.mpCheck`; mpFF untouched).
  `mpCheck_forbidden`: no hart fetches that instruction or enters a trap (hart 1 at first; hart 0 too since the
  owner's request of 2026-12-10: the store leaf `wp_swN`, hart 0 re-proved over `ΨN`, `mpCheck.md` §11), and
  `NoHavoc`.  New: the invariant
  with labels `ΨN` (`Logic/LeafN`), RVWMO rule 11 along a solo run (`Walk/Ctrl`), the escape helpers (`Logic/Escape`),
  the proof (`Litmus/Proof/MpCheck`), two roots (157), the litmus runner's two hand rows (mpCheck and its fence-free
  positive control).  Record, the proof route, the runner output, deviations and the provisional owner decisions:
  `notes/progress/mpCheck.md`.
* Item 8 of the agreed plan (2026-12-10, the last): housekeeping.  The old module names left in comments and CI data
  after item 7, three small duplicates merged (`uniTvs` into `tvsAt`, `src_of_val` into `src_msg`, `bit_cases'` into
  `bit_cases`), the plan's cold build, item 5's litmus-runner evidence rerun at the final head, and the final
  acceptance there.  The CI cost of this tier is decided provisionally (kept); moving `promising-csl` and the cleanup
  of the lane workspaces, VM trees and scratch files are the owner's.  Record: `notes/progress/I8.md`.
* The stages before (S-0 … S-2, the reference, the machine fixes) are recorded in `notes/progress/`.
* `Weak/` used to also hold the Rocq-era weak line, ported to Lean: the event language, sRVWMO, AxSL, the promise-free
  and first promising machines, the robustness theorems, and Mini.  All of that is on the jj bookmark `weak-archive`.
