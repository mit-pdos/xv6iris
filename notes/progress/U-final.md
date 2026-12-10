# U-final: Weak/Prom rebuilt on RISC-V through the Sail model only (stage series U)

Lane F, 2026-12-03; corrected by the FIX PASS after the four reviews of lane F's tree (soundness, one construct,
trusted base, hygiene), same day: §11 records every finding and what was done.  **Status: lane F's acceptance
checks pass, but the plan's Lane F gate is NOT met for 61 ledger entries (§9), so lane F is "pass pending owner
sign-off".** (Item 5: all 61 are now oracle rows; the gate waits for the owner's sign-off of U-ledger §13.6: §9.)
This closes stage series U: the plan of record rev 2 (`U-plan.md`, copied here) under the owner decisions and the
Rev 3 deltas (`U-decisions.md`, which override the plan), carried out by the lanes whose reports
are summarised below.  It is the record plan §1.8 item 4 and §4 item 7 ask for: the one-construct table, the trusted
base, the scope, the fallback-named rows and the losses, the ledger closure, the oracle's agreement, and what stays
open.

- **U-base** (the old tree, every old verdict kernel-checked): jj change `uvsxwtovlovs` (commit `47fc0756a058`).
  `U-ledger.md` lists its 359 verdict and supporting theorems; `U-verdicts.md` its herd comparison.
- **Integration head M4**: jj change `ntzomkrxmlts` (C4 with C3, every row lane, A6 through D0b/A2–A4, and the G
  oracle).  **Lane F** is its single child (jj change `sxrvrkknwrvx`), and the **fix pass** lane F's child (the commit
that carries this version of the file; §9, §11).
- The Rocq-era weak line and everything deleted before U is on the jj bookmark `weak-archive`.
- **Item 1** of the agreed plan (`notes/HANDOFF.md` §4; no Sail error through adequacy, 2026-12-04) changed the
  havoc half (`NoErrF` → `NoHavoc`, from the logic) and deleted seven of the eight program covers.  Where this file
  describes the TREE (§1–§4, §6, §8, §10) it is updated to the tree after item 1, each change marked "item 1"; the
  record of series U (§5, §7, §9, §11) is kept, with item 1's notes added.  Item 1's own record: `I1.md`.
- **Item 2** (one reservation story, 2026-12-04/05) made the SC's reservation hook an ordinary parameter, the policy
  `Pr`, from the emission to every verdict, and deleted the fixed-hook twins (follow-ups 4, 11, 18).  The same rule
  applies: the tree sections are updated, each change marked "item 2"; the record is kept, with item 2's notes added.
  Item 2's own record: `I2.md`.
- **Item 3** (one emission definition, 2026-12-08/09) wrote the six exclusive-access guards once, as functions of Emit
  §3 that the walker evaluates, so `walk_run` takes nothing from the instance, and made `Cor.kstepU` THE instruction
  dispatch (follow-ups 1, 5, 6, 12, 17).  The same rule applies, each change marked "item 3".  Item 3's own record:
  `I3.md`.
- **Item 5** (close the ledger with the litmus runner, 2026-12-09) ran the litmus runner on the 61 ledger entries
  that had neither a successor nor a run oracle row (follow-up 8): its new `ledger` mode runs U-base's programs as the
  model's instructions under U-base's conditions, so all 61 are oracle rows (9 at spec level only), and it removed
  the oracle's FENCE.TSO rewriting (follow-up 7).  The same rule applies: the tree sections are updated, each change
  marked "item 5"; the record is kept, with item 5's notes added.  Item 5's own record: `I5.md`.
- **Item 6** (the trap path and rule 13, 2026-12-08/09) kept [OWN.P6] as a provisional default and proved its
  consequences (§3.5; follow-up 3).  The same rule applies: the tree sections are updated, each change marked "item
  6"; the record is kept.  Item 6's own record: `I6.md`.
- **Item 4** (remaining duplicates and dead code, 2026-12-09/10; integrated on item 6's head) merged seven duplicates
  into one construct each (THE escape adequacy, the row toolkit, the run-level read, the cover construction, the
  fixed-width leaves, `obsL0_nsL`, `loadLike_sil`), recorded "hart done" and `readView`/`readViewV` as deviations,
  and deleted 126 dead declarations found by the environment's union-cone walk of the roots, after a spot-check
  (follow-ups 9, 13-17, 19, 20, 22).  The same rule applies, each change marked "item 4".  Item 4's own record:
  `I4.md`.
- **Item 7** (renaming and restructuring, 2026-12-10) moved every module of `Weak/Prom/` into nine layer directories and
  namespaces `Weak/<Layer>`, `Weak.<Layer>` (Program, Emit, Walk, Instr, PromiseMach, Spec, Complete, Logic, Litmus),
  dropped the stage and lane tokens from names (`pstepV2P` → `Emit.step`, `wkX` → `Walk.walk`, `sail_<row>` →
  `<row>_forbidden`, `ref_<row>` → `<row>_rvwmo`, item 2's `P` suffix dropped), grouped the row theorems by phenomenon
  (`Weak/Litmus/<Phenomenon>.lean`), added the `stage` lint, and moved the process history out of the code comments into
  `notes/progress/I7-history-*.md`.  Names changed and nothing else: every constant has the same fingerprint modulo the
  map (meta code compared by type), and the 812 trusted constants the same exact text.  The same rule applies: the tree
  sections are updated, each change marked "item 7"; the record (§5, §7, §9, §11, the "record" parts of §8's follow-ups
  and §10's recorded outputs) keeps its time's names, which `notes/progress/I7-names.tsv` maps.  Names that items 2 and
  3 deleted now name the surviving form (item 2's `P` dropped: `rvwmo_complete_sail`, `RvwmoExec`, `ExecRan`, …; 16
  delgrep tokens retired): `I7.md` "Reused names".  Item 7's own record: `I7.md`.
- **The owner's addition mpCheck** (2026-12-10, on item 7's head): a new message-passing row, mpFF whose reader checks
  what it read and runs an illegal instruction if the check fails (`Program.Lit.mpCheck`, mpFF untouched), with the
  verdict `Litmus.mpCheck_forbidden` (no hart fetches that instruction or enters a trap, and `NoHavoc`; hart 0
  covered since the owner's request of 2026-12-10, `mpCheck.md` §11), its
  witness `mpCheck_mach`, three reusable files (`Logic/LeafN`, `Walk/Ctrl`, `Logic/Escape`) and two hand rows of the
  litmus runner.  It edits no existing proof and no existing trusted text.  The tree sections are updated, each change
  marked "mpCheck".  Its own record: `mpCheck.md`.
- **Item 8** (housekeeping, 2026-12-10; the last item of the agreed plan, on mpCheck's head) removed the old module
  names item 7 left in comments and CI data, merged three small duplicates (`uniTvs`, `src_of_val`, `bit_cases'`), ran
  the plan's COLD build (follow-up 24), reran item 5's cited runs at the final head, and ran the final acceptance
  there (§9 "Item 8's head").  It left the CI cost (follow-up 25) and the irreversible housekeeping to the owner, who
  answered on 2026-12-10: keep the weak tier in CI, move `promising-csl` to the head, prune the lane workspaces,
  delete the scratch (HANDOFF §5 item 8).  Its own record: `I8.md`.

## 1. What was built: the headline theorems

(item 7) Names are under `Weak.<Layer>` and are written relative to `Weak` (`Complete.rvwmo_complete` is
`Weak.Complete.rvwmo_complete`); a name that an item deleted keeps its old spelling, relative to `Weak.Prom`
(`SailK.mpFF_noErrF`), and `notes/progress/I7-names.tsv` maps every pre-item-7 name.  `tools/ci/roots-weak.txt` lists
the 157 audited roots (lane F's 139, plus the fix pass's three machine-level allowed witnesses and the two FENCE.TSO
roots; item 1 added `Complete.rvwmo_complete_ends` (item 7), `rvwmo_noHavoc_of_sail` and `Logic.NoHavoc.ever` and
removed `SailK.mpFF_noErrF`, `SailL.lbLrsc_noErrFP` and `SailL.lrScSc_noErrFP`: the same count, a different set; its
lane F16 replaced `Prog.ref_addrpo_valid_inScope` by `Litmus.addrpo_rvwmo_valid`; item 2 removed the fixed-hook
instances `rvwmo_complete_sail` and `rvwmo_forbid_of_sail`, whose P forms are the roots (since item 7 they carry those
names again: `I7.md` "Reused names"), and added the model tie `riscvStepP_opaque`: 144 − 2 + 1).  Since item 2 every
verdict, every adequacy theorem and every SC-free witness is stated for every reservation policy `Pr : BitVec 64 → Bool`
(the SC's platform hook; §4 item 7), and 133 roots changed statement under the same name (`I2.md` §3).  Item 3 changed
no root and no root statement (`I3.md` §3).  Item 6 added twelve, 143 + 12: six label-level `Spec.rs_*` (Spec/Trap) and
six over closed runs (Complete/Closed), the last two rows of the table; they are not verdicts (§3.5).  Item 4 changed no
root and no root statement (`I4.md` §3; checked by a statement fingerprint, `I4.md` §9).  Item 7 renamed every
root and changed no root statement (`I7.md` §4, §5: fingerprints and exact text equal modulo the map).  (mpCheck)
The owner's addition mpCheck added two, `Litmus.mpCheck_forbidden` and `Litmus.mpCheck_mach`: 155 + 2 (`mpCheck.md`).

| Theorem | Says | Module |
|---|---|---|
| `Complete.rvwmo_complete` (item 7) | for ANY timestamp-blind program step `pstep` (`TsBlind`), every RVWMO-consistent execution (`rvwmoRef (execOf img Ls g)`) of label streams `Ls` the program half can produce (`progRun`), in scope (`StreamOk`, `singleSize`), is a valid run of machine v2 (`PromiseMach.validRun pstep img d0 ps (memOf X) run`) whose traces equal the streams up to answer timestamps.  **Sail-free**: `tools/ci/cone_weak.sh` checks that its full cone has no `LeanRV64D`/`Sail` constant and no `bv_decide` certificate | Complete/Main |
| `Complete.rvwmo_complete_ends` (item 7) (item 1) | `rvwmo_complete` for GIVEN end states `qs h` of the harts' program-half runs: the valid run leaves every hart `h` with `qs h = some q` exactly at `q`, with no promise left.  Sail-free; `rvwmo_complete` is derived from it (one skeleton, inside the cone `cone_weak.sh` walks) | Complete/Main |
| `rvwmo_complete_sail` (item 7) | its instance at THE Sail step `Emit.step P`, for every reservation policy `P`: every `Spec.RvwmoExec P` ∧ `Spec.InScope` execution of a Sail program from boundary states is a machine-v2 run (item 2 deleted the fixed-hook root then called `rvwmo_complete_sail`, the same body at the model's own predicate; item 7 gave the name to this P form: `I7.md` "Reused names") | Complete/Sail |
| `rvwmo_forbid_of_sail` (item 7) | a machine-level verdict (no valid run over `Emit.step P` satisfies `O`) transfers to the spec at the same policy: no in-scope RVWMO execution over the program's own Sail streams satisfies `O` (for erase-invariant `O`; item 2 deleted the fixed-hook root then called `rvwmo_forbid_of_sail`; item 7 gave the name to this P form: `I7.md` "Reused names") | Complete/Corollaries |
| `Complete.refForbidden_of` (item 7) | `SailForbidden Pr P O` + `EraseInv O` + `InScope` of EVERY execution (item 1: the havoc half needs it; before, only where `O` holds) ⇒ `RefForbidden Pr P O`, pointwise in the policy (item 2) | Complete/Corollaries |
| `rvwmo_noHavoc_of_sail` (item 1) | THE HAVOC TRANSFER: a total image, boundary starts, and no hart of any valid machine-v2 run ending at a Sail error node ⇒ in no in-scope RVWMO execution does ANY program-half run producing a hart's stream end at one (every end state, not some: `Emit.step P` (item 7) is not label-deterministic); at every policy `P` (item 2) | Complete/Corollaries |
| `memF_eq` | THE final-memory tie: `PromiseMach.lastByte img (memOf X) x = Spec.finalByte X x` (item 7) | Complete/Corollaries |
| `Logic.sail_adequacy` (item 7), `sail_adequacy_g`, `sail_adequacy_text`, `sail_adequacy_pi` | the one base logic `Logic.wp Pr` over `PromiseMach.validRun (Emit.step Pr)` is adequate, at every reservation policy (item 2: `{Pr}`, read off the run; the policy is the hart world's field `HW.Pr`); (item 1) `sail_adequacy` also exports export (vi), THE STOP EXPORT: every started hart's final agent state meets the stop condition `notErr` (no Sail error node unless the hart's invariant is already vacuous there, `doomed`); `_g` adds per-hart escapes and, in its non-escape branch, exports every hart's fetch guard (`fetchesOk`) and (item 1) the CONDITIONAL conjunct `hT → hEw → NoHavocRun ps run` (given a text byte and an escape that no non-reading entry triggers, no started hart ends at a Sail error node); `_text` is its `E := False` instance through `_textF` (not a root), whose fifth export is now `hT → NoHavocRun` (since item 1 `_text` has no client); `_pi` adds a byte protocol `π` (value domains) and the same conditional conjunct.  (item 4) `_pi` is THE escape adequacy (per-hart escapes + a byte protocol `π`); `_g` is its `π := True` instance, `_textF`/`_text` are `_g`'s `E := False` instances (until item 4 `_g` and `_pi` were each proved from `sail_adequacy`, a duplicated skeleton: §8 item 15) | Logic/Adequacy |
| `Litmus.<row>_forbidden` (41; mpCheck's included) + `addrpo_forbidden_valid` (item 7) | (item 2) `(Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.<row> O_<row>`, at every reservation policy: no valid machine-v2 run of the Sail program satisfies the forbidden outcome, AND (item 1) `Logic.NoHavoc Pr`, the havoc half: no started hart of any VALID run ends at a Sail error node (none is ever at one: `Logic.NoHavoc.ever`).  Both halves come from the row's one adequacy call (`SailForbidden.intro` and the `NoHavocRun` export), i.e. from its logic proof.  addrpo has only the outcome half, `addrpo_forbidden_valid` (no `NoHavoc`, §6) | the Litmus phenomenon modules (item 7, REGROUP; the proofs: Litmus/Proof/*) |
| `Litmus.<row>_rvwmo` (39) + `addrpo_rvwmo_valid` (item 7) | (item 2) `(Pr) : Complete.RefForbidden Pr Program.Lit.<row> O_<row>`, at every reservation policy, = (item 1) `RefForbiddenValid` (the same outcome is forbidden by `rvwmoRef` over the program's Sail streams) ∧ `RefNoHavoc` (no program-half run producing a hart's stream of an RVWMO execution ends at a Sail error node); every row but mixSca (mixed size).  addrpo's `addrpo_rvwmo_valid (Pr) : RefForbiddenValid Pr addrpo O_addrpo` is the outcome half only, with no hypothesis (item 1, lane F16: `InScope` where `O_addrpo` holds from the outcome-pinned scope `inScopeO_of_scope`, Complete/Scope §5; §6, §8 item 16) | the Litmus phenomenon modules (item 7) |
| `Litmus.<row>_mach` (40; mpCheck's included) + `mpLoop_exec` | non-vacuity: a kernel-checked in-scope RVWMO execution in which every hart ran to its end `j .` (`<row>_exec (Pr) : ExecRan Pr …`; `mpLoop_exec`: one pass of each loop body, `doneL 2`, not a run to the end: its harts loop forever), fed to `rvwmo_complete_sail`: a valid machine-v2 run in which every hart ran to its end (`<row>_mach (Pr) : MachRan Pr …`).  Item 2: the 37 SC-free ones and `mpLoop_exec` at EVERY policy (`kernel_rfl` at a free `Pr`).  The LR/SC witnesses `lbLrsc_mach`/`lrScSc_mach` are at ONE chosen policy each, inside the verdicts' range (`fun _ => true`: lbLrsc's SC succeeds; `fun _ => false`: lrScSc's SCs fail, where `O_lrScSc` cannot hold, so that witness shows only that lrScSc's valid runs exist: §4 item 7) | the Litmus phenomenon modules (item 7) |
| `Litmus.mpCheck_forbidden` (mpCheck) | the owner's addition: mpFF whose reader runs `ILLEGAL 0` when it read the flag set and the data different from it.  `(Pr) : Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck`, at every reservation policy: in no valid machine-v2 run does ANY HART (hart 0, the writer, or hart 1, the checking reader) fetch the illegal instruction (at `Lit.mpCheckBad`) or enter a trap (write `mepc`), and `NoHavoc`.  About both harts since 2026-12-10 (the owner's request: `O_mpCheck` widened from hart 1 to harts 0 and 1, hart 0 re-proved over `ΨN`; `mpCheck.md` §11).  No `_rvwmo` (§6).  `mpCheck_mach` witnesses the path that passes the check; the litmus runner's hand rows `mpCheck(true)` and the fence-free control `mpCheckNoF(true)` are the spec-side evidence (`mpCheck.md` §4) | Litmus/MessagePassing (proof: Litmus/Proof/MpCheck, over Logic/LeafN, Walk/Ctrl, Logic/Escape) |
| `Litmus.{mp,lb,sb}_rvwmo_allowed`, `Litmus.{mp,lb,sb}_allowed_mach`, `tpl_mpFF_forbidden` | the three allowed witnesses (MP, LB, SB without fences CAN show their relaxed outcome, in scope, over the programs' own streams), their machine-level runs (fix pass: through `mach_obsL`, i.e. `rvwmo_complete_sail` (item 7)), and the C0 sanity stream re-derived from the walk templates; all at every policy (item 2) | Litmus/Allowed (item 7) |
| `Logic.NoHavoc.ever` (item 7) (item 1) | "ever": given `NoHavoc Pr P`, in a valid run no state on a started hart's solo path to its final agent is a Sail error node (error nodes are absorbing: `Logic.sailErr_soloSteps`).  It replaces the roots `SailK.mpFF_noErrF` and `SailL.{lbLrsc,lrScSc}_noErrFP` (`NoErrF` from a program cover, the LR/SC covers at every reservation predicate), deleted with `NoErrF` | Logic/Verdict |
| `Instr.fence_tso_class` (item 7), `Logic.wp_fenceTso` | lane A6's FENCE.TSO class lemma (every reservation predicate) and its leaf rule; roots since the fix pass, so that the audit pins them.  No row uses the leaf rule yet; since item 3 the class lemma is an arm of THE dispatch `Instr.kstepU`, so every `ref_`/`_mach` cone reaches it | Instr/FenceTso, Logic/Tso |
| `riscvStepP_opaque` (item 2) | THE MODEL TIE: `riscvStepP xv6_resv_matches = MachCSL.riscvStep` by `rfl`.  The kernel never unfolds the opaque hook, so the `rfl` holds uniformly in it: `riscvStepP Pr` (the `subst_cone%` copy every verdict now names) is the model's cycle with the hook replaced by `Pr`.  At `Pr := xv6_resv_matches` every verdict above is its pre-item-2 text (`I2.md` §9).  The ONE root that reaches `xv6_resv_matches` (lint's hook guard) | Emit/Model (item 7) |
| `Spec.rs_lbTrap_allowed` (item 7)/`rs_lbTrapLit_forbidden`, `rs_ootaTrap_allowed`/`rs_ootaTrapLit_forbidden`, `rs_lbScFail_allowed`/`rs_lbScFailLit_forbidden` (item 6) | FIXED label streams, each pair rule 13's two readings: allowed with rule 13 over memory operations ([OWN.P6]), forbidden with the literal edge of the instruction m fed as a control source; load buffering through a trap handler, an out-of-thin-air value through `mtval` (also D-S0-4), K1-c's failed SC.  They do not track the emission; Sail-free (no opaque) | Spec/Trap |
| `Litmus.trapLb_rvwmo_allowed` (item 7), `trapLb_allowed_mach`, `trapLb_literal_forbidden`, and trapOota's three (item 6) | over the programs' own Sail streams (closed runs: every cycle walked by the kernel at the concrete register file), at every reservation policy: the `_allowed` ones are TRIPWIRES, not allowed verdicts (the `_rvwmo` of two of them, item 7, before it the `ref_` prefix, only marks the policy binder; §3.5); the literal twins: rule 13 read literally forbids the witnessed execution (argued premises: `I6.md` §8); `trapLb_check` ties `Spec.rsFault []` to the walk | Complete/Closed |

Every root's axioms are within `propext`, `Classical.choice`, `Quot.sound` (and counted `bv_decide` certificates),
and its opaque constants within the two Sail-model reservation parameters `xv6_resv_matches` / `xv6_resv_is_valid`
(OPAQUES, not axioms) — nothing else (`tools/audit/baseline-weak.json`, generated from the audit's own output; §9).
Since item 2: every Sail-touching root lists exactly `[xv6_resv_is_valid]`, except the tie `riscvStepP_opaque`,
which also reaches `xv6_resv_matches`; `Complete.rvwmo_complete` (item 7), `Complete.rvwmo_complete_ends`, `memF_eq`,
`tpl_mpFF_forbidden` and the six label-level `Spec.rs_*` of Spec/Trap (item 6) have none.  `tools/ci/lint.sh` checks
that no other root reaches the hook and that every verdict root (`<row>_forbidden`, `<row>_rvwmo`; item 7: `sail_<row>`/`ref_<row>` before) binds `(Pr : BitVec 64 → Bool)` and uses
it.  The rows are: lbdd, oota42, lbCtrls,
mpFF, mpLoop, mpCheck (the owner's addition, no `_rvwmo`); mpFFrr, sbFF, isa2F, wrcF, iriwF, w22F; coWW, coWR0, coWR,
coRW1, coRW2, coRR, coRR2 (the last four with herd's FULL conditions); lbDatas, mpFAddr, datarfi, addrpo (fallback, §6), mixSca (no `_rvwmo`); mpAmoRlAq, mpFAmo,
mpAmoCtrl, amoStorePart, mpAmoData, parInc; lbLrsc, lrScSc; and lane H's lbCtrlsBeq, wsub, armWeak, coh, seqT, lbfd59,
rng, lbAcq, lbRel, ramAq.

## 2. The one-construct table (plan §1, as built)

| Concept | THE construct, as built | Home | Deleted | Deviation from the plan |
|---|---|---|---|---|
| Program | `Program.Program` (item 7): per hart the model's own `instruction`s, GPRs, bytes; `j .` end idiom; `codeBase h = 0x80400000 + 0x10000·h` | Program/Program | `Weak.Mini` `MI`/`MProg`, `Ref.Instr`/`Test`, `XI` | — |
| Encoding | `Program.enc i := (runRead (mPin false) (encdec_forwards i)).map (·.1)` (item 7); one arm-form `enc_<C>U` lemma per class (one `bv_decide` each) | Program/Encode | `encF`, `asmInstr`/`asmProg`, every `*Enc` builder, `ldF3`/`stF3` | none: arm form at ratio 0.98 (U0.1), no Q11 fallback |
| Semantics | `Emit.step P` (item 7), at the reservation policy `P` (item 2: the ONLY emission; `boundaryStep`, `nodeStep`, `stepHart`, `Emit.step` written out once, without macros); `racc : List (BitVec 8)`; six emission guards (§3.2; item 3: each guard's condition on the channel is one function of Emit §3, `lrscGuard`/`amoRdGuard`/`amoWrGuard`/`amoWbGuard`, which the walker evaluates (A-AMO-adj: its state `Emit.amoBusy`; its label set `amoQuiet` is mirrored by the walker's arm choice, checked by `walk_run`); `EmitP.*_iff` restate each in the header's words); F5′ dropped | Emit/Step, Emit/Props, PromiseMach/Base | `litStep`/`litStepF`, `stepI`/`symRun`, `MachSail.sNext`, `reachH`, `translationOff`; item 2: the fixed-hook `bndStep`/`hnodeStep`/`hstep`/`pstepV2`, their four `rfl` ties, the three local macros | until item 2 the two families (at `P` and at `xv6_resv_matches`) were elaborated from ONE text (a local macro, E2): the root of THE TWIN FAMILY (one-construct review, follow-up 11): 35 fixed-predicate/P definition pairs (Emit's four levels, `KStepX`/`KStep` and the `K*` abbrevs, `RvwmoExec(P)`, `ExecRan(P)`, `MachRan(P)`, …), 42 `kfix%`-generated fixed-hook class lemmas (43 before item 1, which deleted `jSelf_class`; this file said 49, a miscount: `grep -c '^kfix% '` gave 43 at lane F) and 15 bridge lemmas, with the logic hard-wired to `pstepV2`.  RESOLVED by item 2: all deleted, the logic steps by `Emit.step w.Pr` (`I2.md` §4).  Until item 3 the exclusive-access guards were stated twice, inline in Emit and as the walker's own tests, and differed (A-EXAL missing from `Walk.walk`): RESOLVED by item 3 (§8 item 12) |
| Walker | `Walk.walk` (item 7) (threads the SC outcome `sc`), the only walker; `walk_inv_step` the one pure inversion; since item 3 its exclusive arms test the channel through Emit's own guard functions (A-EXAL included), so `walk_run` takes nothing from the instance and replays a memory-level SC failure | Walk/Walker, Walk/Run | `wk`, `wk_eq_wkX`, `wk_bridge`/`bridge_cont`/`bridge_sil`; item 2: the bridges `pstepV2_of_P`/`pstepV2P_of`; item 3: `ExOkL` and what only it used (`SailS0.exW`, `exOk`, `exOk_mono`, `ExOkL.mono`/`.tail`/`.head`; CplExec's `exOkB`/`exOkLB`/`exOkL_of`) | relational `Emit.step P` and functional `Walk.walk` are tied by proved lemmas (§8 item 5), since item 2 all at a free `P`; since item 3 they share the guards (labels and channel updates are still written in each, tied by `walk_inv_step`/`walk_run`) |
| Per-instruction facts | `Instr.InstrStepSc P` (item 7)/`InstrStep P`, the step predicate and class conclusion at the policy `P`; one `<class>_classP` per class at a free `P` (40 base classes + LR, SC, AMO with symbolic op, FENCE.TSO: 44; this row said "42 base classes", a miscount: `kstepI_sound` dispatched 40).  Item 3: THE dispatch `kstepU` reaches all 44 `*_classP`; the per-form width/operation splits are written once (SailKStepI's per-form `store_class`, `load_class`, `itype_class`, `shift_class`, `rtype_class`, `btype_class`); the ALU constructor split is kept in `alu_class` for row-cone minimality.  Item 2 deleted the fixed-hook forms (`KStepX`/`KStep`, the `K*` abbrevs, the 42 `<class>_class` that `kfix%` derived, `sc_class`, `amo_class`); item 1 deleted the end idiom's special case `jSelf_classP`/`jSelf_class`, which only the covers used: `jal_class` at offset 0 is the same fact | Instr/* (Kit, the class modules, Forms, Dispatch) | `aluVal`/`brCond`/`*_ref`, the four fence lemmas, S-0b's four-walk `lw_class`; item 2: the fixed-hook forms and `kfix%` | branches: one lemma per operation with the model's condition (6, not 12 taken/not-taken); one `fence_class` with `hnp` (excludes `pause`).  Coverage limits: `jal` only with `rd = x0`, SC only with `rl = false`; no `auipc`, `jalr`, CSR, M-extension or compressed class (§8) |
| Program-level stream facts | `Instr.Cover` (item 7)/`ProgCover`, `cover_labels` (item 1 deleted `cover_runs`, `noErrF(P)_of_cover`, `walkC_of_K*`, and `cover_aux`'s `¬ sailErr` conjunct; item 4: `cover_labels` is the constant-phase instance of `Instr.cover_labelsO` through `Cover.toO`, and `cover_aux` is deleted); (item 3) THE instruction dispatch `Instr.kstepU` over SailKStepI's per-form lemmas (`KStepI`/`kstepI_sound` deleted); `progRun_walk` (with the fetch guard, `¬ sailErr`; unchanged by item 4, `I4.md` Q13); `walk_run` (the converse; since item 3 it replays every instance: no `ExOkL`, SC failures included) | Instr/Cover, Instr/Forms, Instr/Dispatch, Walk/Run | item 3: `KStepI`, `kstepI_sound`, `KSide`; SailLLeaf's `load_class`/`store_class`/`br_class` and value copies `itypeV`/`shiftV`/`rtypeV`/`btypeC`; item 4: `SailK.cover_aux` | no generic `wp_of_progRun`: `wp_walk`/`progRun_walk` are a sanctioned pair, both thin over `walk_inv_step` (A1b item 4).  TWO MORE DISPATCHERS (one-construct review): C4's uniform `kstepU` (Weak/Instr/Dispatch.lean, with `tmI`/`pcI`/`wrI`/`ixI`/`fCI`/`KSideU`) repeats `KStepI`'s case split and ADDS the AMO, LR and SC arms with a per-instruction end channel `ixI`; SailLLeaf's `load_class`/`store_class`/`alu_class`/`br_class` split again (since item 2 at the policy, `load_class P` …).  `kstepU` should become THE dispatch (§8).  RESOLVED by item 3: `kstepU` is THE dispatch, below the logic (Instr/Dispatch imports only class modules), with a FENCE.TSO arm; SailLLeaf's leaves call the per-form lemmas; `alu_class` keeps its 5-arm constructor split (§8 items 1, 17) |
| Program covers | ONE `Instr.Cover` (item 7) instance since item 1: C4's scope cover `covS` (Complete/Scope), which discharges `InScope` (`inScope_of_scope`; item 2 deleted the fixed-hook `inScope_of_scope` of that time, item 7 reused the name), with `WalkC`/`Cover`/`cover_labels`/`ProgCover` (Instr/Cover) and the pin vocabulary (Instr/CoverLine §1–§2); plus, since item 1's lane F16, the phased `CoverO`/`covO` for addrpo's outcome-pinned scope (`inScopeO_of_scope`, Complete/Scope §5).  Item 4: ONE cover induction, the phased `Instr.CoverO`/`cover_auxO`/`cover_labelsO`, moved into Instr/Cover (FQNs kept); `covS`'s `Cover` is its constant-phase case (`Cover.toO`), so `cover_aux` is deleted; the scope pipelines `covS`/`covO` stay two (`I4.md` §10.2).  Before item 1 there were EIGHT, seven of them for the havoc half `NoErrF` | Complete/Scope, Instr/Cover, Instr/CoverLine | item 1: `covL`/`progCover_line`/`noErrF(P)_lines` (Instr/CoverLine), `cover_mp*` (SailKCoverMp, the file), `covLine`/`cover_line` + per-row invariants (Litmus/Proof/Dependency), `lineOkA`/`progCover_lineA`/`noErrF_linesA` (Litmus/Proof/Amo, and the copy in Litmus/Proof/ValueCopy), `covX` (Litmus/Proof/LrSc), `covCo` (Litmus/Proof/Coherence); item 4: `SailK.cover_aux`, `Cor.obsL0_nsL`, `Cor.filterMap_nsL0` | follow-up 13 RESOLVED by deletion: the havoc half no longer needs a cover.  `covS` stays: an adequacy-style `InScope` discharge would need new prefix-completeness machinery and a scope conjunct in all 40 rows' `Q` (`I1.md`) |
| Row toolkit | `Logic/RowKit` (item 7) (q-shapes, `writer_cases`, read-back) and, since the fix pass, `Litmus/Toolkit` (the coherence floor through the posts, the ALU/register view lemmas, `code_k`/`enc_k`: each was stated two or three times by the row lanes); (item 4) Litmus/Harts §3: one `LowSt`, the write predicate `LowL`/`LowW`, `lowW_of`, `lowW_off`, `noCmo_lowW` and ONE `adeq_row` over `LowW`; the width-generic `hartS` (`Coherence.hart_S` its instance); the op-generic `hartLC` | Logic/RowKit, Litmus/Toolkit, Litmus/Harts | the copies in Litmus/Proof/{Coherence,Dependency,Amo,ValueCopy}; item 4: `RowA.adeqA`/`LowW`/`lowW_nil`/`lowW_of_lowSt`, `RowH.adeqW`/`LowL`/`LowW`/`lowL_st`/`lowW_of`/`hartLCo`/`brNextI`, `Hart.bneNextI`, RowD's `SailL.LowSt`/`lowSt_nil`/`qLD_low`/`qWW_low`/`qRR_low` | until item 4 still copied (§8 item 14): the adequacy wrappers `Hart.adeq_row`/`RowA.adeqA`/`RowH.adeqW`, `LowSt` (twice) / `LowW`, `Hart.hartS`/`Coherence.hart_S`, `Hart.hartLC`/`RowH.hartLCo`; RESOLVED by item 4 (`I4.md` §2.1); `WrV` kept (RowCo's value domain, not a copy) |
| Havoc | `Emit.sailErr` (item 7) (error nodes are absorbing: `Logic.sailErr_stable`, `_soloSteps`, Logic/Wp); `Logic.NoHavoc Pr P` (item 1; item 2: at the policy `Pr`): no started hart of a VALID run ends at an error node, from each row's logic (the stop condition `notErr`) | Emit/Inv, Logic/Wp, Logic/Verdict | item 1: `Prog.NoErrF`, `noHavoc`, `noHavoc_of`, `progRun_of_solo`, `SailK.NoErrFP` | `NoErr` → `NoErrF` (§5 item 2) → `NoHavoc` (item 1; HAVOC-PROM open: `I1.md` Q1) |
| Memory model | machine v2 `memStep`/`pmStep`/`validSteps` (item 7) without `LRmw`/`memStep.rmw`; AMO = `amoLd` … `amoSt`; (item 4) ONE run-level read `loadRunV` in Weak/PromiseMach/Step.lean; `loadRun := loadRunV … 0` is MachInval's (with `loadRun_eq`, its old body) | PromiseMach/Step (+ PromiseMach/Wf, PromiseMach/Solo, PromiseMach/PromisesFirst, PromiseMach/Inval, PromiseMach/Fetch) | `PLabel.LRmw`, `memStep.rmw` (spike U0.5's `rmw_split` first); item 4: Machine's `loadRun` (moved), `Ziccid.loadRun_ifv` | (item 4) `readViewV := max (readView …) vi` stays a definition and its extension, not merged (a deviation, `I4.md` §6.1) |
| Runs, observations | `PromiseMach.PFRun` (item 7), `PromiseMach.validRun` (a sanctioned wrapper, P15), `obsLoad`, `exU`, `anyFab`, `PromiseMach.lastByte`, `leVal` | PromiseMach/Run, PromiseMach/ProgRun | `Mach.finalMem`, `MachSolo.sep`/`validRun_solo`, `bytesVal`/`byteList`, `toBytes`/`bv8`, `PFRun.done` (lane F: unused) | — |
| Stream vocabulary | `progRun`, `PLabel.erase`, `TsBlind`, `PLabel.cmpOk` | PromiseMach/ProgRun (item 7) (imports `PromiseMach/Step` only) | — | — |
| Spec | `Spec.rvwmoRef` (item 7) (unchanged) over `Spec.execOf img Ls g` (the builder `bStep`/`bClose`; per-event program order; the AMO pushed at `LAmoLd` and upgraded in place); `shapeOk := shapeE ∧ amoSrcOk`, `StreamOk`; `Spec.RvwmoExec P` (item 2: the only spec of runs; the fixed-hook `RvwmoExec` of that time deleted; item 7 reused the name: `I7.md` "Reused names"), `Spec.InScope` | Spec/Rvwmo, Spec/Streams (Sail-free), Spec/SailStreams | RefProg/RefCheck/RefTests/RefLitmus*/RefX, `Cmp.refFinalMem`/`refRow`/`refObsLoad`/`machRow` | `InScope` has a third conjunct `amoSrcOk` (§4 item 5); `step_shape` concludes `shapeE` |
| Completeness | `Complete.rvwmo_complete` (item 7) (generic), `rvwmo_complete_sail` (item 2 deleted the fixed-hook theorem of that name; item 7 reused it for the P form: `I7.md` "Reused names"); the kernel Complete/{Views,Consistent,Assembly}, the invariant Complete/Inv (frozen at C2b slice 1), the per-label simulations Complete/{SimR,SimW}, the dispatcher `Complete.simLab`, the solo run `Complete.soloRun` | Complete/* | `CmpMain.rvwmo_complete`, every `sim_<instr>`, `streamStep`, `validRun_lift`, all 26 Cmp* | no separate `mem_complete`; `step_tsBlind`/`_fab`/`_shape` live in Emit/Props and Spec/SailStreams |
| Verdict shape | `Logic.SailForbidden Pr P O` (item 7), `Complete.RefForbidden Pr P O` (item 2: the reservation policy `Pr` the first parameter; every row binds it), ONE `O_<row>` per row; `EraseInv`.  Since item 1 `SailForbidden Pr P O` = outcome half ∧ `NoHavoc Pr P` (used by every row), and `RefForbidden Pr P O` = `RefForbiddenValid Pr P O` (now USED: the outcome half, through `refForbiddenValid_of`) ∧ `RefNoHavoc Pr P` (`refNoHavoc_of`) | Logic/Verdict, Complete/Corollaries, row files | `lit_*`, `refFromLit_*`, `refLit_*`, the duplicate `sail_mpFF` proofs; fix pass: `RefForbiddenP`/`refForbiddenP_of`/`refForbidden_of_P` (unused) | — |
| Logic | Logic: `wp Pr` (item 7) (item 2: the policy is the hart world's field `HW.Pr`; every rule over `{w : HW}` kept its text), (item 1) the logic-only stop step `hstep.stop` with the stop condition `notErr`/`doomed`/`stopPost`, `wpH_liftN` (THE lifting lemma: the stop condition of the current state, then every step) with `wpH_lift` its instance at a non-error state, `wp_doom`, `hart_adequate_gen` (`hart_adequate`, `hart_stop`), `sail_adequacy`, `sail_adequacy_g` (+ `_text`, `_textF`), `sail_adequacy_pi`, `wp_walk`, `wp_KX` (`wp_K` its instance), leaves `wp_load`/`store`/`alu`/`br`/`jal`/`fence` (D0a), `wp_lr`/`wp_sc`/`wp_amo` + `wp_Klr`/`wp_Ksc`/`wp_bndSC`/`wp_Kamo` (D0b), `wp_fenceTso` (A6) | Logic/* | Core `wpPF`/`PF.adequacy`/`kitAdeq`, track (a) OwnA*, HartLift; item 4: SailLAdeqPi.lean (its contents moved into Logic/Adequacy) | (item 4) `sail_adequacy_pi` is THE escape adequacy and `_g` its `π := True` instance; the fixed-width leaves `wp_sw`/`wp_lw`/`wp_addi` are one-line instances of `wp_store`/`wp_load`/`wp_alu`; `wp_br` is the generic branch leaf (`wp_btype` its instance).  Until item 4 `_g` and `_pi` were both proved from `sail_adequacy` (a duplicated skeleton; the restatement `_g_of_pi` and `_textPi`, both unused, were deleted in the fix pass); the logic was at the FIXED hook until item 2 (§8 item 4, resolved) |
| Memory entries | `Logic.memEvS` (item 7); `isMemL` includes `LExFail` | Logic/Rules | `memEv`/`keepE`/`quietL`, `memEv_of_memEvS` | — |
| Quiet posts | `Logic.qpost` (item 7)/`qWs` | Logic/Rules | `PF.regWP`/`instrR`/`ctrlP`/`qPost`/`qPosts`, `HL.quietLab` | — |
| "Hart done" | `Logic.doneL n L := n ≤ (memL L).length` (item 7) | Logic/Verdict | `PFRun.done`, `atEnd`/`wp_spinE` | TWO notions: for non-vacuity "ran to its end" is `ranL` (fetched `j .` at `endPC`): a static memory count is wrong for branchy programs (C4).  `doneL` is OUTCOME VOCABULARY, and the eight `O_<row>` that use it (coWW, coWR0, coRW1, coRW2, coRR, wsub, parInc, w22F; this row said "seven", a miscount) are over straight-line harts, where the memory count is exact (`mach_of_exec` no longer transfers it: fix pass); it is also the witness of the root `mpLoop_exec`, whose harts loop forever.  Not merged by item 4: a deviation (`I4.md` §6.1, Q4) |
| Final memory | `PromiseMach.lastByte img M` (item 7), `Spec.finalByte X`, `memF_eq`, `memVal` | PromiseMach/Run, Spec/Rvwmo, Complete/Corollaries, Logic/Verdict | `Mach.finalMem`, `Cmp.refFinalMem` | `memF_eq` takes `rvwmoRef X` (a store's data length) |
| Allowed verdicts | the oracle `Litmus/Runner` (item 7) (`Walk.walk` → `execOf` → `lins` → `refCoreB`) + 3 kernel witnesses (item 6's trap-path theorems are tripwires, not allowed verdicts) | Weak/Litmus/Runner.lean (driver, not imported) | MachCerts, `exists_sound` rows, MachExplore/Sound/Complete/Sail | FENCE.TSO by the walker's barrier arm; `splitTso` deleted (item 5; until then FENCE.TSO was walked over `splitTso`, unproved).  Item 5: the `ledger` mode runs the U-ledger rows that had no oracle row (U-base's programs, `I5-verdicts.tsv`) |
| Non-vacuity, scope | `Complete.exec_ran` (item 7)/`mach_ran` (`walk_run` + `refCoreB`, checked by the kernel: `kernel_rfl` at a free policy since item 2, `decide +kernel` at the LR/SC rows' chosen ones; item 2 deleted the fixed-hook `exec_ran`/`mach_ran` of that time; item 7 reused the names); `Complete.inScope_of_scope` (one generic scope cover `covS` + the kernel check `scopeB`) | Instr/Dispatch, Complete/Scope, Complete/Exec, the Litmus phenomenon modules, Complete/Closed | — | one generic scope cover instead of the rows' `ProgCover`s (C4).  TWO run builders since item 6: `aRun`/`exec_of` (abstract hart, the kit) and `cRun`/`exec_ofC` (closed file, the walker only: `Weak/Complete/Closed.lean`); their second halves are shared through `Complete.exec_of_hex`, which `exec_of` still repeats (`I6.md` Q15; follow-up 30, not done by item 4) |

## 3. The trusted base (plan §1.8 item 4)

What a reader must trust for the headline statements to mean what they say, with the evidence for each.  The proofs
are checked by Lean's kernel; the axioms are audited (`tools/ci/audit.sh --weak`, §9).

(item 7) The rename moved every trusted definition into its layer and changed its spelling (paths below; every one
old → new in `notes/progress/I7-trusted.tsv`).  Item 7's fingerprint shows the trusted definitions unchanged by the
rename: the exact text of the 812 trusted constants (the statement cone of the row roots, the tie and `rvwmoRef`) is
identical modulo the name map, and the 38 trusted modules' code is equal modulo the map by Lean's own name resolution
on both sides (`I7.md` §4; the quotes, B → head, in `notes/progress/I7-trusted-quotes.md`).  That is a check of the
RENAME, not of what the definitions SAY: nothing machine-checks the statements, as before.

### 3.1 The base items

| Item | Where | Evidence |
|---|---|---|
| The Sail RISC-V model (generated) and the lean-sail runtime | `model/Lean_RV64D`, `vendor/lean-sail` | the model's known bugs and owner rulings, `notes/riscv-model-bugs.md`; the oracle agrees with herd on 3760/3763 Sail-scope tests (§7) |
| MachCSL boot and platform | `MachCSL.bootLand`, `bootPMA`; `Program.file` (item 7) | the M-mode pins are a THEOREM for all eight CPUs (`Program.file_agree`, one kernel evaluation of the boot program per CPU) |
| THE emission `Emit.step P` (item 7) at the reservation policy `P` (the hart dispatch over the Sail free monad, the boundary `boundaryStep`), with its six exclusive-access guards and its structural stuck arms (§3.2) | Weak/Emit/Step.lean | each label arm cites the model; the guards are re-confirmed by the class walks as §3.2 says; the stuck arms are argued from the model in the Emit header ("Other stuck arms").  Item 2 wrote the dispatch out once, without macros; a scratch `rfl` check showed the new definitions equal to the old macro-elaborated ones, and the old fixed-hook `pstepV2` equal to `Emit.step xv6_resv_matches` (`I2.md` §9).  Item 3 wrote each guard once, as a function of Emit §3 (the trusted text is the patch file `Emit-E.patch`, quoted with its sha256 in `I3.md` §8), checked by the committed `EmitP.*_iff` lemmas (the old conjuncts verbatim), the `cmp` of Weak/Emit/Step.lean against item 2's file plus exactly that patch, and the scratch check G1 (`OldEmit.pstepV2P = Emit.step`, the old block pasted verbatim; `I3.md` §9) |
| (item 2) The model's cycle at a policy, `riscvStepP Pr := MachCSL.riscvStep._rp Pr`, which every verdict names through `Emit.step Pr` (item 7) | Weak/Emit/Model.lean | the construction (`subst_cone%`: every definition on a path from `riscvStep` to the hook is copied with the hook ↦ `P` and each cone constant `c` ↦ `c._rp P`; the copies are kernel-checked), `riscvStepP_opaque` (a root; `rfl` at the opaque, uniform in the hook because the kernel never unfolds it), and the hook guard of `tools/ci/lint.sh` (no other root reaches the hook) |
| THE dependency table: `roles` (item 7) (Weak/Emit/Step.lean:180) over `depsOfBits` (Weak/PromiseMach/Base.lean:320) and `depsCtrl`/`depsAddr`/`depsVsrc`/`depsRd` (Weak/PromiseMach/Base.lean:106–165) | Emit/Step, PromiseMach/Base | the one place where syntactic dependencies are decided, from the announced instruction BITS (decisions Q6: kept as THE trusted table, a second, bit-level decoder; re-keying it on `instruction` is deferred).  F5′ is dropped (`depsRd (ORload rd _) = [.DLdRes]`; the address sources are on the label); `sret`/`mret` give no control source (rvwmo.adoc:242–246).  Each class lemma evaluates the table on the model's own encoded word (`s_roles`, `l_roles`, …), so a row's labels carry exactly the table's sources for the instruction the model executes; that the table names the registers the model's `execute_*` actually reads is NOT proved (it is read off the ISA's encodings); the oracle's agreement with herd covers the corpus; (item 5) the evidence row `ROW/lbMisaObs` exercises its D-4 path (a `csrr` of `misa`, outside THE CSR table, writes `a0` with no source): ALLOWED, as the table says (`I5.md` §4) |
| Programs: `Program.enc` (item 7), `Program.img`/`Program.text`/`Program.start`/`Program.file` | Program/Encode, Program/Program, Program/Litmus | `Program.enc` IS the model's encoder (`encdec_forwards`); kernel agreement with the old assembler (U0.1); the 18 catalogue programs with a herd file encode exactly as the file (oracle `rows` mode) |
| The stream builder `bStep`/`bClose`/`evsOf`/`execOf` (which events and dependencies the spec sees) | Spec/Streams (item 7) (Sail-free) | the label table in its header (plan §1.4) with decisions 4, 5; per-event program order (§3.3); the oracle runs THIS builder on the corpus.  (item 4) Three dead theorems deleted (`execOf_gmo`, `execOf_io`, `shape_scFirst`; pure deletions quoted in `I4.md` §8.3, checked by `delcheck_i4.py` and the statement fingerprints); the theorems the header cites as the check of its claims are kept (k5) |
| THE spec `Spec.rvwmoRef` (item 7) | Weak/Spec/Rvwmo.lean:436 | written from rvwmo.adoc; agreed with herd (master + the appendix model + `-variant LrScDiffOk`) on 7863 tests and differs on 3 (M2 ×2, M3 ×1), in each case following the prose (`notes/riscv-model-bugs.md:59-60`); the new pipeline agrees with every one of the 3763 U-base verdicts (§7) |
| Machine v2 | Weak/PromiseMach/Step.lean (item 7) | the memory model the verdicts are about; its arms are marked FAITHFUL/WEAKER/STRONGER/INERT; known differences in §3.5.  (item 4) `loadRun` moved out to PromiseMach/Inval (`loadRunV … 0`): three hunks (the definition and two docstrings) quoted OLD/NEW in `I4.md` §8.1; every surviving definition is byte-identical; the FAITHFUL sentence's check `loadRunV_vRaise` is kept (k5) |
| The reservation opaques `xv6_resv_matches`, `xv6_resv_is_valid` | model/Xv6Extras.lean:90–91 | parameters (Rocq `Parameter`s), pinned per root by the audit.  Since item 2 no verdict mentions `xv6_resv_matches`: every verdict is stated for every policy, and only the tie `riscvStepP_opaque` reaches the hook; `xv6_resv_is_valid` (read only by the wait states) stays the model's opaque, listed by every Sail-touching root (§4 item 7) |
| The `bv_decide` checker | tools/audit/Audit.lean, `isBvCertName` / `bvCertShapeOk` | each certificate is an axiom `Std.Tactic.BVDecide.Reflect.verifyBVExpr e cert = true`, i.e. trust in Lean's compiled LRAT checker (`Lean.ofReduceBool`); the audit COUNTS them per root and checks each one's shape, so a DIFFERENTLY-SHAPED axiom with that name fails the audit; a hand-written axiom of the right name and shape would pass the audit, and is caught by lint's `axiom` token check instead (any `axiom` declaration in the trees fails lint) |
| The verdict statements | Weak/Logic/Verdict.lean (item 7) (`SailForbidden`, `NoHavoc`, `obsL`, `memL`, `doneL`, `memVal`), Weak/Complete/Corollaries.lean (`RefForbidden`, `RefForbiddenValid`, `RefNoHavoc`), Weak/Spec/SailStreams.lean (`Spec.RvwmoExec`), Weak/Complete/Exec.lean (`ranL`, `ExecRan`, `MachRan`), the `O_<row>` of each row file (item 1: `NoHavoc` replaced `NoErrF`; `RefForbiddenValid` and `RefNoHavoc` joined; item 2: each verdict takes the reservation policy `Pr` first, and `RvwmoExecP`/`ExecRanP`/`MachRanP` (since item 7 named `RvwmoExec`/`ExecRan`/`MachRan`) replaced the fixed-hook `RvwmoExec`/`ExecRan`/`MachRan`, text unchanged; old and new verbatim in `I2.md` §8); (item 6) Weak/Program/LitmusTrap.lean (`Lit.trapLb`, `Lit.trapOota`, the Zicsr mnemonics), Weak/Complete/Closed.lean (`runsC`, `runsLit` and what they name: `cRun`, `cRunH`, `cpuOf`, `cycL`, `cycLit`, `afSrcs`, `addrCause`, the answer vectors), Weak/Spec/Trap.lean (the hand streams); verbatim in `I6.md` §8 | what a headline theorem SAYS: a mistake here changes the claim, not the proof.  Since item 1 `NoHavoc` reads the run's FINAL configuration (`PFRun.cfg`, `PCfg.pcAgs`, `PAgent.paSt`, Weak/PromiseMach/Step.lean): machine vocabulary in a verdict statement for the first time.  The audit pins axioms and opaques, not statements: nothing machine-checks these definitions (a statement fingerprint is an open option, `I1.md` Q7).  Item 2's scratch checks (`I2.md` §9) showed each new definition at `Pr := xv6_resv_matches` equal to the old one by `Iff.rfl`, and lint's binder check sees that every `sail_`/`ref_` root binds the policy and uses it.  The `O_<row>` are cross-checked only by READING them against herd's final conditions and the U-base outcomes (the soundness review compared every one with U-base RefTests.lean/RefLitmus2 and found them faithful); nothing machine-checks them (the oracle's catalogue check compares programs and herd verdicts, not `O_<row>`).  Item 6's: read against item 6's wording by an adversarial review (`I6.md` §8); the `nsL` conjuncts tie `runsC` to the program's real runs, and `trapLb_check`/`trapOota_check` check `Spec.rsFault []` against the walked trap cycle at every build; two premises are argued, not proved (`I6.md` §8.4).  Item 4: SRow's dead `SailForbidden.valid`, RefSail's `atBoundary_hartInit` and CplExec's `loadLike_sil` (a duplicate) plus `filterMap_nsL`/`obsL_nsL` (moved, FQNs kept) are deleted, pure deletions quoted in `I4.md` §8; no definition and no `O_<row>` line changed.  Item 4's scratch statement fingerprints (StmtFP, and StmtFPu, which also follows `partial def` bodies: `I4.md` §9) show every root statement, `O_<row>`, spec, machine, program and oracle term unchanged across the item; committing one is `I4.md` Q22 |
| Lean's kernel and `propext`, `Classical.choice`, `Quot.sound` | — | standard |

### 3.2 The emission guards (TRUSTED: each removes only behaviour the Sail model never produces)

Each is a guard on a step of Emit's dispatch, documented with model citations in the Weak/Emit/Step.lean (item 7) header (section
"Emission assumptions").  Since item 3 each is ONE function of Emit §3 (`lrscGuard` for A-EXAL and A-SC, `amoRdGuard`,
`amoWrGuard`, `amoWbGuard`; A-AMO-adj is `amoAdj` over `Emit.amoBusy`), and the walker evaluates the same `Bool`
functions (`lrscGuard`, `amoRdGuard`, `amoWrGuard`, and A-AMO-adj's state `Emit.amoBusy`), not `amoWbGuard` (it does
not step the boundary).  What is written once is each guard's condition on the channel;
A-AMO-adj's label side (`amoQuiet`) is mirrored by which walker arms test `amoBusy`, checked by `walk_run`.

| Guard | Says | Why Sail never violates it | Re-confirmed by |
|---|---|---|---|
| **A-AMO** | the AMO write half follows THIS instruction's AMO read of the same `n` bytes at the same address, once | `execute_AMO` reads once, then writes once at the same `addr`/`width`; misaligned AMOs trap | the walker's AMO write arm tests Emit's `amoWrGuard` (item 3); lane A3's eight head walks (every op but AMOCAS, both widths, all aq/rl) pass it |
| **A-AMO-rd** | an AMO read finds the slot fresh (`amoRd = none`, `amoWr = false`) | one `mem_read` per `execute_AMO`, before its write | the walker's AMO read arm tests `amoRdGuard` (item 3); A3's walks |
| **A-AMO-wb** | the failed-AMOCAS write-back writes ≥ 1 byte | its bytes are the one read's, `0 < width` | NOT walked: Q10 removes AMOCAS from the EVIDENCE (no class walk, no row), but NOT from `InScope`: `rvwmo_complete_sail` covers AMOCAS streams that satisfy `amoSrcOk`, and for them this guard is trusted and unconfirmed (§4 item 5).  Item 3: `amoWbGuard`, called by `boundaryStep` only |
| **A-AMO-adj** | while an AMO read is pending, only `LSilent`/`LRegW`/`LCtrl`/`LAmoSt`/`LInstr` | between `execute_AMO`'s read and write there are only register reads and pure computation | the walker tests Emit's `Emit.amoBusy` (item 7) (the state, written once: item 3) on every arm that can emit a label `amoQuiet` does not let through; that arm choice mirrors the label set and is checked by `walk_run` (`amoAdj_of_free`/`amoAdj_of_quiet`); A3's walks |
| **A-SC** | at most one exclusive write per SC instruction (`amoWr` set by either answer) | `execute_STORECON` calls `vmem_write` once, never split, no write on a reservation mismatch | the walker's SC arm tests `lrscGuard` (its `amoWr` conjunct; item 3); A4's 4 matching-SC walks pass it (the 2 no-match walks have no memory event) |
| **A-EXAL** (two clauses) | an LR/SC access is aligned to its width; an LR finds its instruction's exclusive-write flag clear | `vmem_read_addr`/`vmem_write_addr` trap on a misaligned reserved access before any access; an LR instruction issues no write | (item 3) the walker's LR and SC arms test `lrscGuard`; A2's 8 LR and A4's 4 matching-SC walks pass it — the `amoWr` clause from the fresh channel, the alignment clause from the class premise `KAddr` (tautologically: the misaligned case, a trap before any access, is not walked until the trap path, item 6a); `walk_run` takes nothing from the instance.  Until item 3 it was PARTLY: the walker did not check A-EXAL (lane C4), and `walk_run` took both clauses from the instance (`ExOkL`) |

**Other stuck arms (structural, also trusted).**  Besides the six guards the dispatch has no step for: a zero-byte
RAM write (`ramWrite`'s `n ≠ 0`, already at U-base) or a zero-byte read chunk (the plain-load arm's `tvs ≠ []`); a
`.memWrite` request with no value; lean-sail's legacy `.readRam`/`.writeRam` events; a page-walk read (out of scope:
Bare translation).  Each removes only behaviour the model never produces: the model's `write_ram`/`read_ram` state
`0 < width` and build every write request with `value := some data`, and go through `sail_mem_write`/`sail_mem_read`,
never the legacy events (lean-sail: "never emitted by models that go through `sail_mem_read`").  Citations: the Emit
header's "Other stuck arms" paragraph (fix pass; tcb review).  `.error` nodes are not stuck arms: they are havoc
(`Emit.sailErr`), which the verdicts exclude through `NoHavoc` (item 1; before, `NoErrF`).

A-AMO is plan §1.2's; A-AMO-wb, A-AMO-adj, A-SC are decisions Rev 3 delta 6; A-AMO-rd was added by lane E2 (without
it the spec's shape is false of the dispatch) and A-EXAL by lane C3 (without it machine v2 is STRONGER than
`rvwmoRef` on a misaligned LR/SC pair or an LR after an SC's write in one window).  Integrator sign-off: both are
accepted here as TCB items.  What the six give over Emit's own state is Emit/Props (item 7) §3 (`step_foot`,
`step_lrFresh`), and from it `step_shape` (Spec/SailStreams); Emit/Props §0 restates each guard of Emit §3 in the
header's words (`lrscGuard_iff`, `amoRdGuard_iff`, `amoWrGuard_iff`, `amoWbGuard_iff`, `amoAdj_iff`; item 3).

### 3.3 Per-event program order (decision 4) and why it is faithful

The spec's program order is the LABEL ORDER: the builder's `ii` advances per pushed event, not per `LInstr`.  The
manual's program order is per instruction.  Per-event po refines per-instruction po (an instruction's labels lie
between two `LInstr`), so the only NEW pairs `a <po b` are two events of ONE instruction.  On Sail streams of
in-scope instructions those are (the Weak/Spec/Streams.lean header, "Fidelity note", is the record of the argument):
- (i) one event: an aligned load or store, an LR, an SC (`sc`, or `scFail` from `LExFail`, exactly one per SC
  window: `bStep_oneSc`), or an AMO, which is ONE event (the read pushed at `LAmoLd`, upgraded in place at `LAmoSt`,
  decision 5);
- (ii) FENCE.TSO's two FENCES (`LFence r r`, then the parked `LFence rw w`): not memory operations;
- (iii) the PIECES of a misaligned PLAIN load or store that Sail splits (on bootPMA RAM
  `plat_misaligned_access.load_store = none`, `split_misaligned`; Emit's `Emit.splittable` (item 7)), and likewise `cbo.zero`'s
  store chunks: byte-disjoint, unannotated (no Zalasr), with the same register sources (`depsAddr`/`depsVsrc` name
  registers, never `DLdRes`) and no `LRegW` between them, so no piece depends on another.  A misaligned AMO/LR/SC
  traps.  `InScope` does NOT exclude (iii): `cmpOk`, `singleSize` and `amoSrcOk` all admit byte-disjoint pieces.
`Spec/Rvwmo` uses po in three places, and none tells two events of one instruction apart:
- the guard `a <po b` of ppo (rules 1–13): fences are not memory operations; for two pieces, rules 1–2 need a common
  byte, 3 an AMO or SC, 4 a FENCE between them, 5–7 an annotation, 8 an LR and an SC, 9–11 a dependency of one piece
  on the other, 12–13 a memory operation between them depending on the first: none holds;
- "between" (`a <po m <po b`: rules 2, 4, 8, the atomicity axiom's pairing, 12, 13) with a new `m` sharing an
  instruction with `a` or `b`: rule 2's `m` is a store between loads, 4's a fence between memory operations, 8's an
  LR/SC instruction (one event), 12's a store depending on `a` before a load `b`, so `m` shares neither's
  instruction; rule 13's `m` may be an earlier piece of the store `b`, but then `b` has `m`'s address sources, so `b`
  already depends on `a` (rule 9);
- the load value axiom's "stores that precede i in program order": a store and a load of one instruction are one AMO
  event.
So per-event po gives the same `rvwmoRef` verdicts as the manual's per-instruction po on in-scope programs.  For an
arbitrary stream it is the order machine v2 enforces label by label: it makes the generic completeness theorem true
as stated (it quantifies over all streams) and makes C2's "past ⇒ po-earlier" free.  (Lane F's version of this
section argued from "accesses are aligned and never split", which is false for the streams `rvwmo_complete_sail`
(since item 2 `rvwmo_complete_sail` (item 7)) quantifies over: the walker's refusal of splittable accesses binds the kit and the
rows, not the completeness theorem.  Corrected in the fix pass; U-decisions.md decision 4 carries the same note.)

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
  programs correct.  Restating the witness as a `Emit.step` (item 7) run is future work.
- **Ziccid fetch ordering (STRONGER)** than the Zifencei-only letter of the manual (`notes/progress/MachZiccid.md`):
  hence no FENCE.I in scope.
- **A failed AMOCAS with `rd = rs1` and a write-back (STRONGER, excluded by `amoSrcOk`).**  The failed compare writes
  `rd` before the boundary's optional write-back, whose label then names `rs1`, so the write's address depends on the
  AMO's own read; on such a stream machine v2 is STRONGER than `rvwmoRef` (Weak/Spec/SailStreams.lean (item 7)).  `InScope`'s `amoSrcOk`
  excludes exactly these streams (§4 item 5).
- **The trap path: machine v2 AGREES with `rvwmoRef`; both are WEAKER than the LITERAL prose of rule 13 (item 6: PROVED
  on two Sail programs).**  `vcap` grows only at performed accesses and at `LCtrl` (Weak/PromiseMach/Step.lean (item 7) `loadRunV`, §5,
  `memStep.ctrl`); a faulting access emits no label, and a load's `LCtrl` from its `nextPC` write carries no source.  So
  a load-buffering cycle through a trap handler (a faulting instruction with an address dependency on load `a`, then a
  store in the handler) is allowed by machine v2.  THE spec allows it too: `Spec.rule13` ranges over MEMORY OPERATIONS
  only (the formal appendix's `[R];addr;[M];po;[W]`, chosen by the owner over the literal "instruction m" reading,
  [OWN.P6]), and `execOf` gives a faulting access no event.  So this is not a machine-v2 fidelity gap against
  `rvwmoRef`.  The prose of rule 13 ("some instruction m … has an address dependency on a") also counts an instruction
  that resolves an address but performs no memory operation, a data access that faults or a failed SC, if the trapping
  instruction counts as an instruction of the hart's dynamic stream.  Item 6 proved the difference: with rule 13 over
  memory operations the spec and machine v2 ALLOW load buffering through a trap handler (`Litmus.trapLb_rvwmo_allowed`,
  `trapLb_allowed_mach`, over the Sail program's own streams, at every reservation policy; `Spec.rs_lbTrap_allowed` at
  the label level), and, with the trap's CSR writes also carrying no dependency (D-S0-4; `I6.md` Q3), an out-of-thin-air
  value through the trap CSR `mtval` (`Litmus.trapOota_rvwmo_allowed`, `trapOota_allowed_mach`; `Spec.rs_ootaTrap_allowed`).
  The spec allows load buffering through a failed SC (label level, `Spec.rs_lbScFail_allowed`; herd agrees,
  U-verdicts.md:84-90).  Rule 13 read literally (encoded as a control source of the trapping instruction, `I6.md` §3)
  forbids each witnessed execution: `Litmus.trapLb_literal_forbidden`, `trapOota_literal_forbidden`,
  `Spec.rs_*Lit_forbidden`; every execution with the witnessed outcome has the witnessed one's events, values and
  dependencies (argued, not proved: `I6.md` §8).  The `_allowed` theorems over the Sail streams are TRIPWIRES, argued,
  not exercised (`I6.md` §4): they fail the day the faulting instruction orders, trapOota's also the day the trap's
  `mtval` write carries the access's sources and `mtval` is a tracked register that `csrr` reads.  They are spec
  weaknesses relative to the prose, not allowed verdicts (herd has no exceptions).  xv6 is ASSESSED not to depend on the
  literal reading (`I6.md` §3; not proved): its kernel takes no exceptions, `copyin`/`copyout` walk page tables in
  software, user faults read process-private memory, and the kernel has no LR/SC.  No proved forbidden verdict depends
  on it: addrpo's hart 1 can trap on a junk pointer, but `O_addrpo` excludes that path.  Decided provisionally (safe
  default; owner review open; reopen on T1-T7, `I6.md` §3).  (Lane F's text said "RVWMO forbids by rule 13" and "no row
  traps"; corrected in the fix pass after the soundness review.  Until item 6 this bullet said "may be allowed", lane
  D2-P's reading, not proved.)

## 4. Scope disclosures

Which restriction binds which statement (fix pass; the soundness review found the docstrings mixing them): the
Sail-level verdicts `<row>_forbidden` (item 7; `sail_<row>` before) are about M-mode programs from the boot pins, over EVERY valid machine-v2 run, and
(item 1) their havoc half `NoHavoc` is about VALID runs only: a run in which a hart reaches a Sail error with its own
promise outstanding is not valid (that hart is stuck) and is not covered (HAVOC-PROM, MachFix.md; an open owner
question, `I1.md` Q1).  Nothing else below restricts them (mixSca is mixed-size).  The
spec-level verdicts `<row>_rvwmo` (item 7; `ref_<row>` before) build fetch-image-only into `Spec.RvwmoExec Pr` (item 7), and `Spec.InScope` (items 1, 3, 4, 5)
is PROVED for every RVWMO execution of every `<row>_rvwmo` program (`inScope_of_scope`); for addrpo's outcome half, for
every execution in which `O_addrpo` holds (item 1, lane F16: `inScopeO_of_scope`).  The completeness theorem
`rvwmo_complete_sail` ASSUMES `InScope`.  Each docstring now says which.  Since item 2 every one of these statements is at
every reservation policy `Pr` (item 7 below).

1. **No FENCE.I** (`LFenceI` is not `cmpOk`): machine v2's fetch ordering is stronger than RVWMO+Zifencei.
2. **Fetch-image-only**: every fetch returns the image's bytes (`PromiseMach.fetchOk` (item 7) in `RvwmoExec`, `fetchesOk` exported by
   `sail_adequacy_g`): no self-modifying code.  (Item 1: it is no longer a guard of the Sail-level havoc half;
   `NoErrF`'s fetch guard went with it.)
3. **Single size (NA-6)**: `Complete.singleSize` (item 7) — every pair of overlapping accesses has the same base and size.  mixSca
   is mixed-size, so it has `mixSca_forbidden` but no `mixSca_rvwmo` (Q5).
4. **No devices, no Zicbom CMOs** (`LDev`, `LCmo` are not `cmpOk`); M-mode with Bare translation ([OWN.P3]).
   `cbo.zero` (Zicboz) IS in scope: its writes are plain `LStore` chunks (Emit's `Emit.splittable` (item 7)), which are `cmpOk`.
5. **NEW (lane C3): no AMO write whose address depends on its own read** (`Spec.amoSrcOk` (item 7), the third conjunct of
   `Spec.InScope`).  Real Sail streams can violate it: AMOCAS (Zacas is in the model) with a failed compare and
   `rd = rs1` writes `rd` before the boundary's optional write-back, whose label then names `rs1`; on that stream
   machine v2 is stronger than `rvwmoRef`.  Q10 removes AMOCAS from the EVIDENCE (no class walk, no row), NOT from
   the completeness theorem: `InScope` admits AMOCAS streams that satisfy `amoSrcOk` (a success, or a failure that
   does not write `rd = rs1` ahead of a write-back), and `rvwmo_complete_sail` covers them.  For those streams it
   trusts the unwalked guard A-AMO-wb, and the builder models a failed CAS with no write-back as a plain load, WEAKER
   than Zacas (Weak/Spec/Streams.lean header).  No label-level premise can say "no AMOCAS" (its labels are ordinary
   `LAmoLd`/`LAmoSt`); a Sail-level premise is §8's follow-up.  Every `<row>_rvwmo` row discharges `amoSrcOk`
   through `inScope_of_scope` (addrpo's `addrpo_rvwmo_valid` through `inScopeO_of_scope`, where its outcome holds).
6. **Zalasr is not in the model** (unreserved aq/rl loads/stores trap, [OWN.P9]).  The label-level aq/rl fields,
   `bStep`'s mapping and the Zalasr simulations (`simStoreRl`, the aq load) are kept (Q1): the generic theorem covers
   Zalasr streams; on Sail streams they never occur.  Ref's `aqPc`/`rlPc` are deliberate spec generality (P20).
7. **The reservation policy (Q3).  CLOSED for the verdicts by item 2; OPEN for lrScSc's non-vacuity.**  Since item
   2 the SC's reservation hook is an ordinary parameter, the policy `Pr`, from the emission (`Emit.step P` (item 7)) through the
   kit (`<class>_classP`) and the logic (`HW.Pr`, `Logic.wp Pr`) to every verdict: `<row>_forbidden (Pr)`, `<row>_rvwmo (Pr)` (item 7), the
   LR/SC rows' included, as decisions Rev 3 delta 2 asks.  "Every reservation policy" means every predicate
   `Pr : BitVec 64 → Bool` of the physical address (the hook's type): one per run, shared by all harts, constant in
   time; the reservation STATE is machine v2's (`LExFail`/`LExStore`); a hook depending on the hart, the time or the
   reservation state is outside the model, as before.  At `Pr := xv6_resv_matches` each verdict is its pre-item-2 text
   (`I2.md` §9), so the new headlines imply the old ones.  The SC-free non-vacuity witnesses hold at every policy
   (item 6's trap-path theorems too: the kernel walks each closed cycle with the policy a free variable, `I6.md` §4).
   The LR/SC witnesses stay at ONE chosen policy each, inside the verdicts' range: lbLrsc's at `fun _ => true` (its
   SC succeeds, as `O_lbLrsc` needs); lrScSc's at `fun _ => false`, where `O_lrScSc` cannot hold (it needs an
   exclusive store, which no SC makes when every check fails), so that witness shows only that lrScSc's valid runs
   exist: **delta 2's "non-vacuity at `fun _ => true`" remains an exception for lrScSc** (a witness there needs a
   per-SC outcome in the run builder, Complete/Exec's `instsI`; `I2.md` Q4; since item 3 that is a change above the frozen
   set: `walk_run` replays a walked `LExFail`, `I3.md` Q7).  The record: until item 2 the base logic,
   `SailForbidden`, `RefForbidden` and every row were at the FIXED hook `pstepV2 = Emit.step xv6_resv_matches`; the
   LR/SC rows' covers were `∀ P` until item 1 deleted them with `NoErrF` (`I1.md` Q6); lane F left five in-code
   docstrings claiming `∀ P`, the trusted Emit header among them, which the fix pass corrected.
8. **Rule 13 over memory operations, trap CSR writes with no dependency** (item 6, `I6.md` §3): a property that holds
   only through literal rule 13 (an ordering through a faulting access or a failed SC) or through a dependency via a
   trap CSR (`mtval`/`stval`, D-S0-4) is not provable here.  WEAKER than the prose, sound for forbidden verdicts; the
   triggers that reopen it (T1-T7): `I6.md` §3.

## 5. Decisions taken during the waves

1. **Per-event program order** (decision 4; C0′): §3.3.
2. **`NoErr` → `NoErrF`** (decisions Rev 3 delta 3): the plan's unguarded `NoErr` is unprovable — a fetch may be
   answered with arbitrary bytes, so a program-half run can reach any instruction.  THE definition is the
   fetch-guarded `Prog.NoErrF P := ∀ h s L q, P.start[h]? = some s → progRun (anyFab pstepV2) () s L q →
   (∀ l ∈ L, fetchOk P.txt l) → ¬ sailErr q`, where `fetchOk P.txt` constrains only the fetched bytes INSIDE the text
   (a fetch outside it is unconstrained); `progRun_walk` carries the same guard.  It is a statement about PROGRAM-HALF
   runs.  The step to valid machine runs needs every hart of a valid run to be text-faithful: `sail_adequacy_textF`
   exports that, and `sail_adequacy_g` exports it only in its NON-escape branch (addrpo uses the escape branch).  Delta
   3's deliverable, "every row gets `noHavoc` generically", was NOT delivered: `Prog.NoHavoc`/`noHavoc_of` exist
   (SRow.lean) but no row states `<row>_noHavoc`, although every `SailForbidden` row but addrpo goes through
   `sail_adequacy_textF`/`_text` and many already obtain the fetch export and discard it (§8 follow-up 10).  (Lane
   F's text claimed "a valid run's harts are exactly the guarded ones"; corrected in the fix pass.)
   **Superseded by item 1** (2026-12-04, `I1.md`): the havoc half is `Prog.NoHavoc` (no started hart of a VALID run
   ends at a Sail error node), proved by every row from its logic through the stop condition; `NoErrF`, `NoErrFP`,
   `noHavoc`, `noHavoc_of`, `progRun_of_solo` and the covers are deleted.  `NoErrF` and `NoHavoc` are about
   different runs (program-half runs with text-faithful fetches vs valid machine runs); neither implies the other.
3. **The reservation predicate** (delta 2; E2, A1b, D0b): `pstepV2P P`, with `pstepV2` its instance by `rfl`
   (`pstepV2P_opaque`); the kit is `∀ P` (`<class>_classP`, the fixed-hook `<class>_class` derived, no second walk,
   cost ratio 1.00); the base logic and most rows at the fixed hook; the LR/SC covers `∀ P` (§4 item 7; deleted by
   item 1).  **Superseded by item 2** (`I2.md`): `pstepV2P P` is the only emission, every fixed-hook form is deleted,
   and the logic and every verdict take the policy (§4 item 7).
4. **Emission guards in the TCB**: A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL (two clauses): §3.2.
5. **Scope**: no FENCE.I, fetch-image-only, single size (NA-6), no devices/Zicbom CMOs, and NEW `amoSrcOk` (lane
   C3): §4 (which also says which statement each binds).
5a. **Plan Q13: fallback (b) taken WITHOUT running (a).**  The adopted decision was "(a) lane A1c first (walker arms
   for device reads, split accesses and the trap path), (b) only if it is killed".  Lane A1c was never run; addrpo
   ships under the fallback names (§6).  A deviation from the adopted decision, pending owner sign-off.
6. **InScope of every row is discharged by ONE generic scope cover** (C4): `inScope_of_scope` (since item 2
   `inScopeP_of_scope`, at every policy) from a kernel check
   `scopeB` of the program against a pin table, instead of the row lanes' covers (which do not expose templates).
7. **"Ran to its end" is `ranL`** for non-vacuity (C4), and mpLoop (whose harts loop forever) is witnessed for one
   pass of each loop (`doneL 2`).

## 6. Fallback-named rows and losses

| Row / item | What ships | Why |
|---|---|---|
| addrpo | `addrpo_forbidden_valid` (item 7) (the outcome half of `SailForbidden`), `addrpo_rvwmo_valid` (`RefForbiddenValid`, no hypothesis; item 1, lane F16), `addrpo_exec`/`_mach` | (item 1) `NoHavoc Pr addrpo` is NOT PROVED (at any policy), and not known false.  addrpo has no `mem` (Weak/Program/Litmus.lean), so `y` holds the image's 0 until hart 0's store, and a valid run may read it; the dereference of 0 is a PMA fault (bootPMA starts at `0x1000`) that traps to `mtvec = 0`, where fetches fault again.  The KIT cannot follow that trap path (no class lemma for a faulting access or a CSR write; the M-mode trap breaks the pins); the walker walks it (item 6's closed runs, `Weak/Complete/Closed.lean`) (plan Q13 (a), lane A1c, not run: §5 item 5a; §8 item 2).  A trap is not an error node, and no error node is known to be reachable.  (Before item 1 the reason was given for `NoErrF addrpo`: an ARBITRARY pointer.)  The former `InScope` hypothesis of the spec-level outcome half was a TOOL limit, not a theorem limit, and item 1's lane F16 removed it: where `O_addrpo` holds, hart 1's pointer load returned `locZ`, so every access is at a fixed aligned location; the outcome-pinned scope check `scopeO` (Complete/Scope §5, `inScopeO_of_scope`, decided by the kernel) proves `InScope` there, and `refForbiddenValid_of` gives `addrpo_rvwmo_valid (Pr) : RefForbiddenValid Pr addrpo O_addrpo` (U-base's `ref_addrpo` was unconditional; the havoc half `RefNoHavoc Pr addrpo` waits for `NoHavoc Pr addrpo`, §8 item 2) |
| mpPtr | nothing: **LOSS** (lane D2-P killed; `lit_mpPtr` stays checked at U-base) | the walker refuses hart 0's junk-pointer branch where it reads a device or splits an access (Weak/Walk/Walker.lean:108 (item 7), :129, :140, :157); where it traps, the walker walks it (item 6) but the kit cannot; the generic byte-protocol adequacy `sail_adequacy_pi` was delivered.  D2-P also found that plan §1.7's `O_mpPtr` (a fetch outside the code) does not express the row's claim (the pointer domain).  Item 1: the pointer domain `{&x, &z}` is not the obstacle and the per-hart wp is now PROVABLE (a junk pointer is doomed into an escape, the `doomed` waiver, as addrpo's hart 1 does); the obstacle is refuting that ESCAPE at the run level: an escaped hart's post-escape writes are unconstrained in the logic, and through promises one of them can feed the very read that caused the escape (Weak/Logic/Adequacy.lean's header, the WHY-NO paragraph; SailLAdeqPi.lean's until item 4).  Ruling it out needs walker arms for the device and misaligned paths and the kit for the trap path (§8 item 2) |
| mixSca | `mixSca_forbidden` (item 7) only, no `_rvwmo`, no machine witness | mixed size (Q5, NA-6).  Since item 1 BOTH halves of `mixSca_forbidden` (the outcome half and `NoHavoc`) rest on valid runs that are never witnessed: a disclosure, provisionally accepted (`I1.md` Q6).  (item 5) The evidence row `ROW/mixSca` (U-base's program, the `ledger` mode): Never, with no in-scope execution; the loss is unchanged (U-ledger §13.6 S2's note) |
| plan Q7's 8 extra forbidden rows (addrpoR, mix26a/b/c/dNot/h/i, disjLists) | oracle rows only: addrpoR is decided (`HAND/LB+fence.r.rw+addr-po`: Never = herd = U-base); (item 5) the other 7 are oracle rows of the `ledger` mode (`I5-verdicts.tsv`, `ROW/<test>`: Never = U-base, two-way), their `mach_*_exec` MACHINE level for mix26a, mix26h, disjLists and spec level (NA-6) for mix26b/c/dNot/i | Q7 decision under the owner's "do the whole plan"; until item 5 the 7 were not run (mixed size, or no herd file) and were losses pending follow-up 8 (§8) |
| allowed verdicts (Q12) | 3 kernel witnesses + 25 oracle rows (item 5: 5 lane G's, 20 item 5's); their `mach_` levels (evidence, no kernel-checked witness): 15 item-5 and 5 lane-G MACHINE level, 5 spec level (`mix26d`–`g`, `lrsdsc_b`); the 29 litStep machine certificates are lost | Q12 |
| MachTornWit (Q9), `ref_ioAq` (Q10), `iriwCtrlFi` (Q2) | losses; evidence at U-base; (item 5) `ref_torn`/`_exec` also carry the evidence row `ROW/tornT` (Never, byte-wise answer domain), the loss unchanged | owner decisions |
| mpCheck (the owner's addition) | `mpCheck_forbidden` (both halves), `mpCheck_exec`/`_mach`; no `_rvwmo` | the bad branch's trap path is outside every scope cover: `scopeB` runs `lineS` on every code index and `sideB (.ILLEGAL _) = false` (Complete/Scope), so `InScope` of every execution, which `refForbidden_of` needs, is not available; `refForbiddenValid_of` needs `InScope` where `O_mpCheck` holds, i.e. on the trap path, which the cover `covS` (built from `kstepU`, no trap class) does not reach.  The spec-side evidence is the litmus runner's hand row (`mpCheck.md` §4).  A spec-level row needs a trap-path cover (`mpCheck.md` §8) |
| plan §1.7 count | 40 `SailForbidden` rows + `addrpo_forbidden_valid` (item 7) (the plan's 31 + mpLoop + lane H's 10, minus mpPtr), 39 `RefForbidden` rows + `addrpo_rvwmo_valid` (every Sail-level row but mixSca); (mpCheck) the owner's addition makes 41 `SailForbidden` rows, the `RefForbidden` rows unchanged (every Sail-level row but mixSca and mpCheck) | — |

## 7. The ledger closure and the oracle

**Closure** (`U-ledger.md` §13, generated and checked by a script that every one of the 359 ledger theorems is
mapped, and that every successor named exists in the tree): 234 map to a successor THEOREM (since the fix pass the
four machine-level allowed certificates `mach_{lb,mp,sbT}`/`lit_lb_allowed` map to the machine-level
`Prog.{lb,mp,sb}_allowed_mach`; lane F had counted them with only the spec-level `ref_*_allowed`), 13 to a lane G
ORACLE ROW, 10 are RECORDED LOSSES by owner decision or lane kill, 41 are dropped by design or not needed, and **61
have NEITHER: their planned oracle row was not run** (G ran only the Sail-scope corpus): 7 of Q7's forbidden rows ×
3 and 20 allowed tests × 2.  They are NOT owner-approved losses yet: the Lane F gate is not met for them (§9,
follow-up 8).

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

**Item 5.**  The closure now has 74 ORACLE ROWS: lane G's 13 and item 5's 61 (the `ledger` mode of the driver,
`I5-verdicts.tsv`: U-base's programs and conditions; two-way evidence, Sail oracle = U-base proof, no independent herd
verdict), 9 of item 5's at spec level only (`mach_` entries with no in-scope execution: NA-6); 0 entries are "not
run" (`U-ledger.md` §13: 234 / 74 / 10 / 41).  Each row was run four ways (the cut, `nopr`, `bytewise`, `seed`), with
no verdict difference; lane G's six `mach_` rows were re-derived by the same in-scope rule (`GFILE`, MACHINE level).
The owner's sign-off list is `U-ledger.md` §13.6 (S1a-S7, PROVISIONAL).  The full corpus was rerun (r3) at item 5's
driver (the bare walker for FENCE.TSO): every verdict, flag and info string equals r2's on all 4068 (`U-G.md`
"Item 5", `I5.md` §3).

## 8. Open follow-ups

Items 1–9 are lane F's, corrected by the fix pass; items 10–25 are the four reviews' findings that the fix pass did
NOT fix (deep proof work or design changes), each with the reviewer's evidence and proposed fix (finding ids in
brackets; §11 maps every finding); items 26–27 are item 5's (`I5.md`), items 28–32 item 6's (`I6.md` §10).  Item 4
resolved or updated items 9, 13–17, 19–22, 25 and 31 (`I4.md` §12); item 30 is still open.

1. **The per-instruction dispatch** (lane A3 open 1, D0b open 7) — **RESOLVED by item 3** (`I3.md` §2.2): THE
   dispatch `Instr.kstepU` (item 7) (Weak/Instr/Dispatch.lean:143) is below the logic and the rows (Instr/Dispatch imports only Instr/Forms,
   Instr/Amo and Instr/FenceTso), ONE split on the instruction's constructor reaching all 44 class lemmas, the AMO, LR
   and SC ones (`amo_class`/`lr_class`/`sc_class`) with the per-instruction end channel `ixI` (`.AMO … => ixA w
   (x rs1) n.toNat la`, Weak/Instr/Dispatch.lean:84) and, new, FENCE.TSO (`fence_tso_class`); the width/operation splits are
   SailKStepI's per-form lemmas, written once.  The record: lane F resolved it at the Cpl layer only (C4's `kstepU`,
   above the rows; `KStepI`/`kstepI_sound` a second dispatch); item 1 deleted the row covers that reached the
   exclusive class lemmas through `walkC_of_KStepP`.
2. **Walker arms for device reads and split accesses; the KIT for the trap path** (plan Q13 (a), lane A1c, never run:
   §5 item 5a; title changed by item 6).
   After item 1 they are what the POINTER ROWS need: `NoHavoc Pr addrpo` needs the trap path of the dereference of `y`'s
   initial 0 (then `sail_addrpo`, `ref_addrpo`); mpPtr needs the escape refuted at the run level, i.e. the trap path
   covered and the device and misaligned paths walked (then `sail_adequacy_pi`'s byte protocol gives the pointer
   domain, with `_pi`'s conditional `NoHavocRun` as the hook).  This is the "pointer rows" follow-up
   (`notes/HANDOFF.md` §4 item 6a), sequenced after plan item 6 (the trap path); it also decides whether addrpo should become plan Q14's `{ addrpo with
   mem := ini locY locW 4 }` variant.  They would also let the oracle decide addrpo, and are a precondition of item 5.
   (item 5 closed the ledger without them; the oracle still cannot decide addrpo, `stop-reachable(trap)`, and the
   pointer rows' FALLBACK names are U-ledger §13.6 S7.)
   Since item 3 a new exclusive-access walker arm tests the channel through Emit's guard functions (Emit §3).
   Item 6: `Walk.walk` (item 7) walks a trap cycle (closed runs, Complete/Closed, kernel-checked at every policy).  For the trap path 6a
   needs the KIT: K1 a faulting-access class, K2 a second pin set (MPP = M) or pins free of MPP, K3 CSR classes, K4
   the fetch-fault loop at `mtvec = 0` as one walk at its fixpoint moved by `walk_transfer`, K5 an `aStep` trap arm
   (`I6.md` §10); for mpPtr's device and misaligned junk pointers it still needs WALKER arms.  Closed runs give
   concrete witnesses without the kit for any execution the walker walks whose cycles end at a clean boundary (no
   non-trapping SC, no pending AMOCAS write-back, no Zicbom; no device or split access).
3. **The trap path and rule 13** (§3.5; lane D2-P's reading, not proved): machine v2 and `rvwmoRef` AGREE (both allow a
   load-buffering cycle through a trap handler: THE spec's rule 13 is the memory-operation reading, [OWN.P6], and a
   faulting access has no event); only the LITERAL prose reading ("instruction m") forbids it.  The question for the
   owner is which reading xv6 needs; adopting the literal one means revisiting [OWN.P6] and giving a faulting
   instruction an event (and then a machine change: completeness lanes must not change a `memStep` arm).  Not a
   machine-v2 fidelity bug.  No proved verdict depends on it.  [soundness-4]
   **Decided provisionally by item 6** (safe default; owner review open; reopen on T1-T7, `I6.md` §3): [OWN.P6] kept
   for traps and failed SCs; the consequences are proved (§3.5: the trap-path tripwires over two Sail programs, their
   literal twins, and the label-level pairs); xv6 is assessed not to need the literal reading.  If it is ever
   adopted, route L-ev (the wording: an event in the spec, a machine arm) is the reference design and L-ctl (the
   trap's `nextPC` label carries the faulting access's address sources) its cheaper equivalent with the same edges
   (`I6.md` §9; not measured).
4. **RESOLVED by item 2** (`I2.md`): the logic's step is `Emit.step w.Pr` (item 7) (the policy is the hart world's field),
   every adequacy theorem takes `{Pr}`, and every verdict, the LR/SC rows' included, is stated for every reservation
   policy, with the policy as each verdict's first parameter rather than a `SailForbiddenP` layer (`I2.md` Q1).  Left:
   lrScSc's non-vacuity (§4 item 7).  The record: **D0b's rules are at the fixed hook; LR/SC verdicts are not
   `∀ P`** (deviation from decisions Rev 3 delta 2, §4 item 7): the logic (`hstep`, `wp_walk`, `sail_adequacy*`,
   `SailForbidden`) is over `pstepV2`, so the LR/SC forbidden halves (and, since item 1, their `NoHavoc` halves) are
   stated at the model's opaque predicate (parametric in substance); item 1 deleted the `∀ P` covers, so no LR/SC
   statement is `∀ P` until plan item 2.  Generalising needs `hstep`/`wpH_lift`/`wp_walk`/adequacy over `pstepV2P P`
   and a `SailForbiddenP` layer (D0b open 1); see item 11.
5. **The owner's open question: should `Emit.step` (item 7) be DEFINED from the walker `Walk.walk`?**  Today the relational
   `Emit.step P` (Emit's dispatch, what machine runs and the spec use) and the functional `Walk.walk` (what the kit walks) are
   two definitions tied by proved lemmas: `walk_inv_step` (one emission step with a faithful fetch is one walk step),
   `progRun_walk` (a program-half run from a walkable node is a template prefix or instance, never at an error node)
   and `walk_run` (a template instance is a program-half run).  The owner considers "two similar definitions +
   equivalence proofs" a code smell.  **Constraint (fix pass; tcb-10, oneconstruct-3): it cannot be done soundly
   today.**  `Walk.walk` is PARTIAL: it returns `none` on device accesses (`if devAddr req.pa then none`, Weak/Walk/Walker.lean
   :106, :138), on split requests (`if splittable ix.bits n then none`, :127, :155), on zero-byte reads and writes
   (:130, :141; the citations refreshed at item 7's head), and on `choose`/`getCycleCount`; `Emit.step` allows
   device reads (`LDev`), [OWN.P1] decompositions and `cbo.zero`.  An emission defined from `Walk.walk` would have no step there: FEWER behaviours than Sail, so every
   "forbidden" verdict would be easier than it claims (unsound for such programs).  Order: (1) share the exclusive-arm
   guard functions between Emit and `Walk.walk` (item 12); (2) make `Walk.walk` total on those arms (item 2, plus a decomposition
   arm); (3) only then derive `Emit.step` from `Walk.walk`.  **Step (1) DONE by item 3** (`I3.md`): Emit and `Walk.walk` share
   the guard functions of Emit §3.  Steps (2)-(3) are not pursued: the owner keeps Emit as THE definition (HANDOFF §4
   item 3); step (2) is item 6a's walker arms.
6. **RESOLVED by item 3 for its first sentence** (`I3.md`): `Walk.walk` (item 7)'s LR and SC arms test Emit's `lrscGuard`, so
   `walk_run` takes nothing from the instance and replays a memory-level SC failure (`LExFail` with `.Err ()`).  The
   record: **A-EXAL is not mirrored in `Walk.walk`** (§3.2; C4 open 3): `walk_run` takes it from the instance (`ExOkL`), and
   a memory-level SC failure cannot be replayed by `walk_run` (its label has no address).  STILL OPEN: **AMOCAS** has
   no class walk (A-AMO-wb unconfirmed, yet AMOCAS streams satisfying `amoSrcOk` are in the completeness theorem's
   scope: §4 item 5).  **SC with `rl = true`** is not covered (A4, D0b).
7. **PARTLY RESOLVED by item 5** (`I5.md`): `splitTso` is deleted and FENCE.TSO is walked by the bare walker (an A/B
   of the 86 FENCE.TSO tests on one tree, old vs new driver: 0 verdict and 0 info differences; then the full corpus,
   r3, equal to r2 on all 4068); r3 re-measured the 8 non-converging tests: the same 8.  STILL OPEN: the fresh herd log
   (no herd7 is installed; `I5.md` Q9).  The record:
   **The oracle**: FENCE.TSO tests are walked over `splitTso`, which is unproved; lane A6 has since added the parked
   arms to `wkX` (the oracle was built on A1b), so a rerun of the 86 TSO tests on the bare walker would remove the
   need for it.  A fresh herd log (herd7 with the appendix model and `-variant LrScDiffOk`) would resolve the 3 H2
   differences and give the 305 tests without a herd verdict an external comparison.  (8 HAND AMO/C-Will tests
   stopped at the round bound without converging: U-G.md; complete by the store-chain argument.)
8. **RESOLVED by item 5** (`I5.md`): all 61 are oracle rows of the driver's `ledger` mode (U-base's RefTests programs
   verbatim under a small DSL over `Prog.Asm`, run under U-base's conditions; `I5-verdicts.tsv`), 9 of them at spec
   level only; the owner's sign-off is U-ledger §13.6 (PROVISIONAL).  Neither extension named below was needed: the
   runner walks the model (lbMisa's `csrr` is the model's CSR instruction, no class lemma), and NA-6 binds only the
   completeness theorem (the spec and the answer domain are byte-wise), so the mixed-size tests run as they are.
   The record:
   **The 61 ledger entries with neither a successor nor a run oracle row** (U-ledger.md §13): 7 of Q7's forbidden
   rows (mix26a/b/c/dNot/h/i, disjLists) × 3, and 20 allowed tests × 2 — 15 hand tests without a herd file
   (`datacoirfi`, `frirfi`, `isa2`, `wrc`, `iriw`, `lbAmoPo`, `lbAmoAd`, `lrsc`, `lrldsc`, `lrsdsc_a`–`d`,
   `lrAmoSc`, `updStuck`), `mix26d`–`g` and `lbMisa` (lane F wrote "17"; corrected).  Each needs an `SProg`
   (mixed-size ones: the oracle beyond NA-6; lbMisa: a `csrr` class) and a `SailOracle` run, or an explicit OWNER
   SIGN-OFF as a loss.  Until then the plan's Lane F gate is not met (§9).  Their evidence today is the U-base
   proofs.  [tcb-3, tcb-5]
9. **Smaller items**: `wp_walk`/`progRun_walk` stay a sanctioned pair (A1b item 4); mpLoop has no `_mach`; the
   examples' cones carried the full certificate set of the base classes (their covers dispatched through the second
   dispatcher `kstepI_sound`, deleted by item 3); since item 1 the `sail_<row>` cones have no cover and carry only the
   certificates of the classes their harts use, 31–214 per row, while every `ref_<row>`, every `<row>_mach` and
   `mpLoop_exec` carries all 503, through `inScope_of_scope` (item 7)/`kstepU` and SailKStepI's per-form lemmas (item 3: the
   same counts; FENCE.TSO's cone, now in them, adds no certificate).  **Item 4** (`I4.md` Q18, §11.3): the `sail_<row>`
   cones carry 37–359 (32 rows grew: the fixed-width leaves are instances of the generic `wp_store`/`wp_load`/`wp_alu`,
   and the width-generic `hartS` goes through `wp_store`; none shrank); every `ref_<row>` and `<row>_mach` still 503
   (item 6's four trap `allowed` roots 0); the pair stays sanctioned, and mpLoop's `_mach`, MachTornWit and the kit's
   coverage are OUT of item 4.  MachTornWit's witness could be restated over
   `Emit.step`; the kit's coverage limits (`jal` only with `rd = x0`, SC only with `rl = false`, no `auipc`/`jalr`/CSR/M/compressed class:
   A1b open 5, D0a open 5) [tcb-14].
10. **RESOLVED by item 1** (`I1.md`): every row proves `NoHavoc` as the second conjunct of `SailForbidden`, from the
    same adequacy call (`NoHavocRun`, through the logic's stop condition), not through `noHavoc_of` (deleted).  The
    record: **No row proves `NoHavoc`** [soundness-2]: decision Rev 3 delta 3's "every row gets `noHavoc` generically"
    was not delivered (§5 item 2).  Evidence: `noHavoc`/`NoHavoc` occur only in SRow.lean and one SailLAdeq comment;
    `sail_adequacy_g` exports `fetchesOk` only in its non-escape disjunct (SailLAdeq.lean:310–311).  Fix: every
    `SailForbidden` row but addrpo goes through `sail_adequacy_textF` (E := False) or `sail_adequacy_text`; add
    `<row>_noHavoc : Prog.NoHavoc P` through `noHavoc_of sail_<row>.2` plus the fetch export (many rows already obtain
    it as `_`), or make `NoHavoc` a third conjunct of `SailForbidden`.  A few hours.
11. **RESOLVED by item 2** (`I2.md` §4): the 35 twin pairs, the 42 `kfix%` copies, the 15 bridges and 4 commands
    (Emit's three local macros, `kfix%`) are deleted.  Stage (1)'s abbrevs were not taken (the fixed forms are deleted
    outright: no code user was left, `I2.md` Q3); stage (2) as proposed (the policy in the hart world).  The record:
    **The reservation-predicate twin family** [oneconstruct-2]: about 32 fixed-predicate/P definition pairs, 42
    `kfix%` twins (item 1 deleted the `NoErrF`/`NoErrFP` pair and `jSelf_class`; "49" was a miscount, §2), about 12
    bridge lemmas (Emit.lean `bndStep`/`bndStepP` … `pstepV2`/`pstepV2P` with four `rfl` ties; SailKKit
    `KStepX`/`KStep`/`KStepXP`/`KStepP`, `KStepP.fix`, `KStepX.toP`, `kfix%`; the `K*`/`K*P` abbrev pairs;
    `RvwmoExecP`/`RvwmoExec`; `rvwmo_completeP`/`rvwmo_complete_sail` proved separately with the same body;
    `rvwmo_forbid_of_sail(P)`, `inScope(P)_of_scope`, `ExecRan(P)`, `MachRan(P)`, `exec_of(P)`, `exec_ran(P)`,
    `mach_ran(P)`).  Root cause: SailLLogic.lean:48–51 hard-wires the logic's step to `pstepV2`.  Fix, staged: (1) make
    every fixed-predicate form an `abbrev X := XP xv6_resv_matches` (the `_opaque`/`.fix`/`.toP` lemmas become `rfl`
    or disappear; `kfix%` becomes `<class>_classP xv6_resv_matches`; re-point the ~25 unfold sites; 1–2 days); (2)
    item 4: the predicate in the hart world, so the logic's step is `pstepV2P w.P` (2–4 days).
12. **RESOLVED by item 3** (`I3.md`): the guards are functions of Emit §3 (`lrscGuard`, `amoRdGuard`, `amoWrGuard`,
    `amoWbGuard`, and A-AMO-adj's state `Emit.amoBusy` (item 7), moved into Emit with its FQN; `amoAdj` over it,
    Weak/Emit/Step.lean:545), called by `ramRead`/`ramWrite`/`boundaryStep` (`amoAdj` by `stepHart`) and evaluated by `Walk.walk` (the `Bool`
    ones `lrscGuard`, `amoRdGuard`, `amoWrGuard`, `Emit.amoBusy`; not `amoWbGuard`: the walker does not step the
    boundary); `walk_run` takes no `ExOkL`.  What is written once is each guard's condition on the
    channel; A-AMO-adj's label side (`amoQuiet`) stays mirrored by which walker arms test `amoBusy`, checked by
    `walk_run`; labels and channel updates are still written in Emit and in `Walk.walk`.  Not the arm functions sketched
    below (a deviation, `I3.md` Q1: closures in the trusted text; label drift is already caught by
    `walk_inv_step`/`walk_run`); A-SC has no function of its own (`lrscGuard`'s `amoWr` conjunct, `I3.md` Q2).  ONE
    class build, as estimated below.  The record (citations as at item 2's head, corrected: they had drifted):
    **Emission vs walker: the exclusive-access guards are stated twice, and differ** [oneconstruct-3]: A-EXAL is
    enforced only in Emit (LR arm Emit.lean `(paZ pa).toNat % n = 0 ∧ h.ix.amoWr = false`, SC arm likewise), not in
    `wkX` (SailS0WalkX.lean:113 LR arm, :138 SC arm); A-AMO-adj is Emit's `amoAdj` (Emit.lean:514) and,
    separately, `wkX`'s `amoBusy` (SailS0WalkX.lean:82); `walk_run` therefore takes `ExOkL`.  Fix: shared functions `exRdArm`/`exWrArm` holding A-AMO,
    A-AMO-rd, A-SC and both A-EXAL clauses, used by `ramRead`/`ramWrite` and by `wkX`; `amoAdj` from one `amoBusy`.
    Touches the trusted Emit text (owner sign-off), EmitProps, `walk_inv_step`/`walk_run`, re-runs the LR/SC/AMO
    class walks.  2–3 days.
13. **RESOLVED by item 1, by deletion** (`I1.md`): the havoc half no longer needs a cover, so the seven covers are
    deleted rather than consolidated into `noErrFP_of_scope`; `covS` stays as the one `Instr.Cover` (item 7) instance, for
    `InScope`.  Item 1's lane F16 (item 16) then added a second, phased construction, `CoverO`/`covO` (Complete/Scope §5),
    for addrpo's outcome-pinned scope: its `cover_auxO`/`cover_labelsO` duplicate `cover_aux`/`cover_labels` with a
    phase threaded.  **RESOLVED by item 4** (one cover induction, `I4.md` §2.1): `CoverO` moved into Instr/Cover and
    `cover_labels` is the constant-phase instance of `cover_labelsO` (`Cover.toO`); `cover_aux` is deleted.
    The record: **Eight program-cover constructions** [oneconstruct-1]: `covL`/`progCover_line`/`noErrF(P)_lines`
    (SailKCoverL), `cover_mp*` (SailKCoverMp), `covLine`/`cover_line` + per-row invariants (SailLRowD), `lineOkA`/
    `progCover_lineA`/`noErrF_linesA` (SailLRowA, copied into SailLRowH), `covX` (SailLRowX), `covCo` (SailLRowCo),
    and `covS` (CplScope).  The review proved a ~25-line `noErrFP_of_scope` (`scopeB` + `covS_cover` +
    `noErrFP_of_cover`) on the build VM (/tmp/xv6iris-unify/final/review-unify/CovSProbe.lean, exit 0, no sorryAx) and
    got `NoErrFP` for lbLrsc, lrScSc and `NoErrF` for mpFF, mpAmoData, mpLoop, lbfd59 in one line each.  Fix: move
    CplScope §2–3 into a SailK-level module below the rows, prove `noErrFP_of_scope` there, replace every
    `<row>_noErrF(P)` (roots included) with the one-liner, delete the seven other covers (keep `pinV`/`kaddrB`/
    `pcAt`/`atIdx`); mixSca needs a variant without the `consistentB` conjunct; addrpo stays out.  ~1 day, removes
    ~1,100 lines.
14. **RESOLVED by item 4** (`I4.md` §2.1): Litmus/Harts (item 7) §3 is the one toolkit (one `LowSt`, `LowL`/`LowW` with `lowW_of`,
    ONE `adeq_row` over `LowW`, the width-generic `hartS` with `Coherence.hart_S` its instance, and, also merged, the
    op-generic `hartLC` that RowH's `hartLCo` copied; `WrV` kept: RowCo's value domain).  The record:
    **The rest of the copied row toolkit** [oneconstruct-5, partly fixed]: the fix pass hoisted the verbatim copies
    into SailLRowTk.lean (coherence floor, view lemmas, `code_k`/`enc_k`).  Left: the adequacy wrappers `Hart.adeq_row`
    (SailLHart.lean), `RowA.adeqA`, `RowH.adeqW` share a ~25-line proof differing only in the write predicate; `LowSt`
    is defined twice (SailLHart, SailLRowD: different formulations) and RowCo adds `WrV`; RowH's `LowW` differs from
    RowA's; RowCo's `hart_S` is a width-generalised `Hart.hartS`.  (RowH's AMO line cover, a reformulated copy of
    RowA's, was deleted with it by item 1.)  Fix: one `LowW` with `lowW_of : LowSt → LowW`, one `adeq_row` over it, one
    width-generic store hart.  3–5 hours.
15. **RESOLVED by item 4** (`I4.md` §2.1, Q1): `_pi` moved into Logic/Adequacy (item 7) as THE escape adequacy, `_g` its `π := True`
    instance; `_text` kept as an instance and a root.  The record:
    **The adequacy family** [oneconstruct-7, partly fixed]: `sail_adequacy_g` and `sail_adequacy_pi` each re-run
    `sail_adequacy`, `by_cases hE`, `unguard_of`, `escape_append`.  The fix pass deleted the unused `_g_of_pi` and
    `_textPi`.  Left: move `_pi` into SailLAdeq as THE escape adequacy and define `_g` as its `π := True` instance;
    switch SailLMp/SailLLoop to `_textF` and retire `_text` (or keep it as a one-line instance); update roots and
    baseline.  1–2 hours.  PARTLY DONE by item 1: SailLMp/SailLLoop use `_textF`, so `_text` (a root) has no client;
    the direction is unchanged (`_g` and `_pi` still separate skeletons, each with the new conditional `NoHavocRun`
    conjunct); plan item 4 does the rest.
16. **addrpo's spec-level verdict without the `InScope` hypothesis** [soundness-7]: RESOLVED by item 1's lane F16.
    `refForbiddenValid_of` needs `InScope` only where `O_addrpo` holds, and there every access is at a fixed aligned
    location.  Complete/Scope (item 7) §5 adds the outcome-pinned scope: a cover in two phases (`CoverO`, `cover_labelsO`, in
    Instr/Cover since item 4: before and after the hart's first load-like label, closed only along walks whose first
    answer is the outcome's) and the check `scopeO` (`scopeB` at the pin table `pinAt`, with hart `h1`'s lines by
    `lineO`: no load-like instruction and no jump past the load before it, a zero-extending `LOAD` into `r`, then the
    pin `(r, v)` and no jump back); `inScopeO_of_scope` (since item 2 `inScopeO_of_scope`, at every policy) gives
    `InScope` of every RVWMO execution in which hart `h1`'s first load-like answer is `v`.  `addrpo_rvwmo_valid (Pr) :
    RefForbiddenValid Pr addrpo O_addrpo` (CplRows, a root, replacing `ref_addrpo_valid_inScope`) uses it at hart 1,
    index 2, `x11`, `locZ`.  U-base's `ref_addrpo` was unconditional; the havoc half waits for `NoHavoc Pr addrpo` (§8
    item 2: the kit's trap path).
17. **RESOLVED** (the dispatchers by item 3, the leaves by item 4).  Item 4 (`I4.md` §2.1, Q8): `wp_sw`, `wp_lw`,
    `wp_addi` are one-line instances of `wp_store` (width 4), `wp_load` (width 4, signed) and `wp_alu` (`AluC.itype
    .ADDI`), statements unchanged; the row cones grew (§8 item 9).  `wp_br` is the generic branch leaf, generic in the
    condition, and `wp_btype` its instance (a clarification of item 4's list).  The record: **PARTLY RESOLVED by item
    3** (`I3.md`).  The dispatchers: ONE constructor split, in `Cor.kstepU`, and the
    per-form width/operation splits once, in SailKStepI's `store_classP` … `btype_classP`, which SailLLeaf's leaves
    call (`KStepI`/`kstepI_sound`, `load_class`, `store_class`, `br_class` and the value copies deleted); the ALU
    constructor split is kept also in `alu_class` (5 arms through the per-form lemmas), for row-cone minimality.
    **OPEN and UNOWNED: the fixed-width leaves `wp_sw`/`wp_lw`/`wp_addi`** (their proofs are one line already; their
    statements are what 95 row sites `iapply`; as instances they would grow row cones).  Item 4's agreed text lists
    follow-ups 14, 15, 19, 20, 22, 9 only (HANDOFF §4 item 4), so no item owns them: proposed for item 4, an open owner
    question (HANDOFF §5; `I3.md` Q9).  `wp_br` is the generic branch leaf over any `KBrP`, not a fixed-width one.
    The record: **One dispatch, generic leaf rules** [oneconstruct-8]: `KStepI`/`kstepI_sound` (SailKStepI), `kstepU`
    (CplStep) and SailLLeaf's `load_class`/`store_class`/`alu_class`/`br_class` split the same cases three times (all
    at the policy since item 2); `wp_sw`, `wp_lw`, `wp_addi`, `wp_br` restate the generic
    `wp_store`/`wp_load`/`wp_alu`/`wp_btype` at fixed widths (the fix pass deleted the unused `wp_sd`/`wp_ld`).  Fix:
    make `kstepU` THE dispatch below the rows (half a day) and the fixed-width leaves one-line instances (an hour).
18. **RESOLVED by item 2**: `pstepV2_bnd`, `pstepV2_park`, `pstepV2_scBnd`, `pstepV2_of_P`/`pstepV2P_of` are deleted;
    the Emit/Inv (item 7) inversions and `walk_inv_step` are stated at `P`.  The record: **Fixed-predicate copies of small lemmas**
    [oneconstruct-9, partly fixed]: the fix pass deleted SailLRules'
    copy of `okL_split`.  Left: `pstepV2_bnd` (PInv.lean:178) / `pstepV2P_bndClean` (SailS0WalkRun.lean),
    `pstepV2_park` / `pstepV2P_park`, `pstepV2_scBnd` / `pstepV2P_scBnd` (SailKSc), `pstepV2_of_P` /
    `pstepV2P_of` (SailS0WalkRun.lean:40–60, only because `walk_inv_step` is at `pstepV2` and `progRun_walk` at
    `P`).  Fix: state the PInv inversions and `walk_inv_step` at `P` (with item 11).  1–2 hours.
19. **Kept, a DEVIATION by item 4** (`I4.md` §6.1, Q4): `doneL` is progress (eight `O_<row>`, "seven" below was a
    miscount, and the witness of `mpLoop_exec`, whose harts loop forever), `ranL` completion (non-vacuity); either
    merge weakens trusted text, so both stay, each in its role; Option R (outcomes through `ranL`) is owner question
    Q4.  The record:
    **Two notions of "hart done"** [oneconstruct-10]: `doneL` (a memory-label count; seven `O_<row>`) and `ranL`
    (fetched the end idiom; non-vacuity).  The fix pass took the doc option (`doneL` is outcome vocabulary on
    straight-line harts only, §2) and dropped `mach_of_exec`'s unused `doneL` conjunct.  The other option: state
    "done" in the outcomes through `ranL` (erase-invariant, `fetchAt_erase`) and delete `doneL` (about a day).
20. **RESOLVED for `loadRun` by item 4; `readView`/`readViewV` kept** (a deviation, `I4.md` §6.1, Q5, Q6): Weak/PromiseMach/Step.lean (item 7)
    keeps ONE run-level read, `loadRunV`; `loadRun := loadRunV … 0` is MachInval's, with `loadRun_eq` its old body;
    `readViewV := max (readView …) vi` is one function and its extension, both in `memStep`'s cone.  The record (lines
    as at series U):
    **`loadRun`/`loadRunV`, `readView`/`readViewV`** [oneconstruct-11]: two definitions tied by `loadRunV_zero`
    (Machine.lean:374/:401, :364/:395); `memStep` uses only `loadRunV`, `loadRun` survives as ViewKit vocabulary.
    Fix: define `loadRun` as `loadRunV … 0` (or restate ViewKit over it).  Half a day; low priority; older than U.
21. **Instr/Amo (item 7) is the build's critical path** [hygiene-3]: 454 s of a 522 s incremental build (642 s, 797 s in
    lane A3's builds); next Instr/Width 231 s, Instr/Ori 176 s, Instr/Sc 161 s, Instr/Lr 140 s, every other Weak module
    < 10 s.  Fix: split its W and D walks into two modules (no proof change; A3's proposal).  Item 2's one
    class-lemma build (every class lemma of the frozen set) took 484 s; the split was not taken (`I2.md` Q9).  Item 3's
    one class build took 169 s (the probe, Instr/Lr + Instr/Sc) + 455 s (the rest; Instr/Amo 454 s); the split was not
    taken either (`I3.md` Q12).  Item 4's one class build (lane FZ: 8 of the 38 frozen modules edited) took 482 s.
22. **RESOLVED by item 4** (`I4.md` §2.2, §10): `tools/ci/reports.sh --weak` (CI step `reports-weak`, informational)
    walks the environment's union cone of roots-weak.txt, the litmus runner's entry points and
    `tools/ci/dead_allow_weak.txt` (69 rows, each with its reason; Spec/SailStreams (item 7) §4 and the other k5 rows kept as the evidence
    the trusted headers cite); W0 found 205 unreached, 126 were deleted after a spot-check, and the 79 left are
    residue by rule (77 `named-live`, ProgRun's 2 frozen rfl-simp lemmas; `I4.md` §10.2).  (item 7) The names the
    record keeps on purpose are, at head, `Walk.walk_transfer` (`wkX_transfer`), `PromiseMach.validRun_factorL_trace`,
    the `Spec.rs_*` streams of Spec/Streams and the Program/Asm mnemonics.  The record:
    **Dead code** [hygiene-4, oneconstruct-6, partly fixed]: a union full-cone walk of the roots leaves 1520 Weak
    declarations unreached, 362 not auto-generated (/tmp/xv6iris-unify/final/hyg_dead_real.txt).  The fix pass deleted
    the clear leftovers (below, §11).  KEPT ON PURPOSE: the `rs_*` sanity streams (RefStream), `wkX_transfer` (the
    walker's documented transfer lemma), `validRun_factorL_trace` (the plan's trace clause),
    `RefForbiddenValid`/`refForbiddenValid_of` (used since item 1), the SAsm mnemonics; since item 2 the model tie
    `riscvStepP_opaque` is a ROOT.  Item 2 deleted `pstepV2_shape` (`pstepV2P_shape` stays) and
    `cyHead`/`riscvStep_split`/`cyHeadP_opaque` (`I2.md` Q5), and left `rvwmoExecP_erase` (with RefSail §4's
    `inScope_erase`, `mem_erase_eq`, `stream_erase_eq`, `getElem?_erase_eq`) and `SailForbidden.valid` dead for item
    4.  Item 1 made `LineCov.atIdx_of` dead (CplScope still opens it) and left
    `sail_adequacy_text` a root with no client (item 4).  Left: the rest of the list (ViewKit 60, SEnc 47, RefStream
    32, MachInval 32, ProgRun 25, MachZiccidCyc 14 by module), and extending tools/ci/reports.sh's dead-code report to
    roots-weak.txt.  Item 3 deleted 20 declarations (`I3.md` §4); its six new `EmitP.*_iff` are used by EmitProps'
    repairs, so the union-cone walk keeps them (no kept-on-purpose entry needed).
23. **AMOCAS in the completeness scope** [soundness-6 alternative, tcb-7]: §4 item 5 now says AMOCAS streams that
    satisfy `amoSrcOk` are covered (trusting A-AMO-wb).  To exclude AMOCAS formally needs a Sail-level premise on
    `rvwmo_complete_sail` (item 7) ("no AMOCAS in the program"), since its labels are ordinary `LAmoLd`/`LAmoSt`.
24. **RESOLVED by item 8** (`I8.md` §3): after a wipe of every package's build outputs, `lake build Xv6 MachCSL Weak`
    built 2,898 jobs from nothing, green, in 728 s on the 96-core VM (`Instr.Amo` 451 s, the critical path).  The
    record: **The plan's cold-build acceptance** [tcb-15]: plan §4 item 1 asks for a cold build; lane F's and the fix pass's
    builds are incremental (§9).
25. **DECIDED by the owner 2026-12-10** (`I8.md` §6 Q1; no preference, so item 8's default stands): keep the weak
    tier's four CI steps as they are (reversible as below).  The record: **CI cost of the weak tier**
    [hygiene-1]: the fix pass added the Weak build, its audit and the cone check to CI
    (§9).  If the owner declines the ~12–14 extra minutes per run, revert those three steps and say in Weak/README.md
    that the checks are manual only, with the commit they last passed on.  Item 4 added a fourth, `reports-weak` (the
    weak dead-code report, informational): 4 s with the driver cold, 1 s warm, plus the envfacts executable's cold
    build (9 s), which the Xv6 `reports` step already pays (96-core build VM; `I4.md` §11.5).
26. **Kernel-checked witnesses for the machine-level oracle rows** (item 5, `I5.md` Q19): the 18 + 6 `mach_` oracle
    rows at MACHINE level (item 5's 18, lane G's six) rest on the oracle having FOUND an in-scope consistent execution
    (`rvwmo_complete_sail` (item 7) would give the machine-v2 run; no witness is checked).  Printing the first such execution's
    answers and gmo (the walk key threaded through the driver's `HP`/`DSt`; CplExec's per-instruction answer format
    differs, CplRows.lean; SC-failure witnesses need a per-SC builder) would let a later item state each as an
    `exec_ran … (by kernel_rfl)` THEOREM.
27. **A seeded corpus run** (item 5, `I5.md` §5): the ledger rows were validated with the answer domain seeded by the
    condition's constants (`seed`: no verdict changed, disjLists included), but lane G's 2791 corpus Nevers still
    rest on the store-chain argument for the domain fixpoint (`U-G.md` "Enumerate").  `ledger seed`'s switch exists in
    the driver; extending it to the corpus mode costs one corpus rerun (r3 took 1014 s unseeded).
28. **`cbo.zero`'s stores carry no address sources** (item 6, `I6.md` Q13): MISC-MEM decodes to `ORnone`
    (Weak/PromiseMach/Base.lean:255 (item 7)), so the emitted `cbo.zero` store chunks have no address sources and rules 9/13 through a `cbo.zero`
    address are missing.  WEAKER than the text, sound, undisclosed until item 6, unrelated to traps.  Fix: give the
    Zicbom/Zicboz encodings `rs1` as their address source in the trusted table (frozen set; one class build).
29. **The trap CSR dependency** (item 6, `I6.md` Q3): whether a trap's `xtval`/`xepc` write is an implicit
    destination of the faulting instruction, so that trapOota's chain (the faulting address through `mtval`/`stval`
    to a store) would be a syntactic data dependency even under [OWN.P6].  The recorded quotes do not settle it (the
    manual is not vendored); today's emission says no (D-S0-4).  The narrow fix (`I6.md` Q3 (b)) needs both the
    `xtval` write carrying the access's sources and, in M-mode, `mtval` tracked and `0x343` in the CSR table.
30. **`exec_of` (item 7) as an instance of `Complete.exec_of_hex`** (item 6, `I6.md` Q15): `exec_of_hex` (Complete/Closed) is the second
    half of `exec_of` (Complete/Exec) for any run builder; `exec_of` still repeats it.  Proposed for item 4: `exec_of`
    becomes `exec_of_hex hP (runH Pr Pg aa) g …` (about 40 lines fewer); the two run builders `aRun`/`cRun` stay.  **NOT
    done by item 4** (its plan was written before item 6 landed; `I4.md` §6.1): still open, above the frozen set.
31. **PARTLY RESOLVED by item 7** (its history move, `I7.md` §4.4 and §6): the first three are done (HIST-1: Ref.lean's
    header and `Kind`'s trusted docstring now say that a failed SC is not rule 13's `m`, quoted OLD/NEW in
    `I7-trusted-quotes.md`; HIST-5: SailLAdeq's WHY-NO paragraph; HIST-6: SailLRowD's header and `sail_addrpo_valid`'s
    docstring say the KIT cannot follow the trap path), and the cross-file line citations were re-anchored; the rest of
    `I6.md` §10's REVIEW list (wording, not citations) is still open: Complete/Closed's "Scope: M-mode programs from the
    boot pins" and `cRun`'s "SC outcome `true`" read as before (checked), RefTrap's `m` for the failed SC, premise
    (b)'s and trapOota's tripwire wording (not re-checked).  The record: **Stale Lean comments for item 7's comment
    pass** (item 6, `I6.md` Q11, Q16, §10): SailLRowD.lean:25, :1397-1398
    ("the walker cannot follow": the kit cannot); SailLAdeq.lean:41-47 (moved from SailLAdeqPi.lean:30-33 by item 4;
    presents the literal reading as "RVWMO rule 13 for a faulting access", and "without walking the trap path" means the
    kit); Ref.lean:22-24, :84-86 (`scFail` "may carry rule 13's address dependency"); and item 6's own docstrings (stale
    citations, the failed SC's `m`, the scope line, premise (b)'s wording, trapOota's tripwire wording: `I6.md` §10).
32. **The oracle's answer-domain argument** (Weak/Litmus/Runner.lean:32-38 (item 7)) holds only for programs with no store reachable
    after a trap (item 6, `I6.md` §10, Q18): the corpus writes no CSR, so every trap path is the fetch-fault loop at
    `mtvec = 0`; the trap stop (Weak/Litmus/Runner.lean:748) does not enforce it (a trap reachable only through an
    out-of-domain value is never walked).  A guard (`csrWrites`, refusing a program that writes a CSR) is proposed to
    item 5, which owns the driver (`I6.md` Q18).

## 9. Acceptance (plan §4 "Final acceptance")

Lane F ran these on its tree (integration head M4 + lane F); the FIX PASS re-ran them on its own tree (lane F + the
fix pass), on the build VM, 2026-12-03.  The results below are the fix pass's; lane F's differ only where noted.

| # | Check | Result |
|---|---|---|
| 1 | `lake build Xv6 MachCSL Weak` | **green, INCREMENTAL; a cold build was not run** (plan §4 item 1 asks for one: follow-up 24): `Build completed successfully (2883 jobs)`, VB EXIT 0.  The fix pass's edits to Emit.lean/Machine.lean/SailExec.lean rebuilt nearly all of Weak (518 s up to a failure in SailLExcl, then 178 s after the fix).  Lane F's build: 2883 jobs, 522 s, also incremental.  Slowest modules (lane F's build, hygiene review): SailKAmo 454 s (642 s and 797 s in lane A3's builds), SailKWid 231 s, SailKOri 176 s, SailKSc 161 s, SailKLr 140 s; every other Weak module < 10 s (follow-up 21) |
| 2 | `tools/ci/lint.sh` | **green**: layering; sorry/axiom/native/**trust**/options/drift over 3013 files; the deletion grep (0 hits); toolchain; roots (15 Xv6/MachCSL, **144 Weak**, each list equal to its baseline's).  The Python tool tests (`make test-tools`' 97 tests) pass |
| 3a | `tools/ci/audit.sh --weak` | **PASS**: the 144 roots, each EXACTLY its baseline's axioms within `propext`/`Classical.choice`/`Quot.sound`, its opaques, and counted `bv_decide` certificates.  It now imports the root module `Weak` (lane F's run imported the 16 root-declaring modules, which missed SailKFenceTso, SailLTso and SailLAll): tree-wide 20170 declarations of MachCSL/Xv6/Weak as imported, 0 depend on `sorryAx`, 548 certificates declared, no axiom outside the baseline kinds |
| 3b | `tools/ci/audit.sh` | **PASS**: the 15 Xv6/MachCSL roots unchanged; 89085 declarations, 0 `sorryAx`, 488 certificates |
| 4 | no `sorry`/`admit`/`native_decide` token | lint's token check (comments excluded) and the audit's tree-wide `sorryAx` check: none.  Since the fix pass lint also rejects `implemented_by`, `extern`, `csimp`, `skipKernelTC`, `ofReduceBool`/`reduceBool`, `decide +native` and `native := true`: none |
| 5 | axioms within the allowed set; `Ref.rvwmo_complete`'s cone has no Sail constant | the baseline is GENERATED from the audit's own `audit.json` (lane F: a run against a placeholder listing the 139 roots with empty axioms; the fix pass: the same for its 5 new roots, the other 139 entries unchanged), after checking each root's set: 138 roots have both reservation opaques; 3 only `xv6_resv_is_valid` (the P-forms `rvwmo_completeP`/`rvwmo_forbid_of_sailP` and `fence_tso_classP`: they never reach the fixed predicate); `tpl_mpFF_forbidden` only `xv6_resv_matches`; `Ref.rvwmo_complete` and `memF_eq` NONE.  Certificates: 0 for 14 roots, up to 503 (`wsub_mach`, and the three `*_allowed_mach`).  **`tools/ci/cone_weak.sh`: PASS** — statement cone 914 declarations; FULL cone (proofs included) 6517 constants, **0** `LeanRV64D`/`Sail` constants, **0** `bv_decide` certificates, not truncated (3 s).  Control (the same check must fail elsewhere): `rvwmo_complete_sail` FAILS with 3027 forbidden constants (lane F also checked `SailK.sw_classP`: 3039 and 8 certificates) |
| 6 | the deletion grep | 0 code hits (§10; now `tools/ci/delgrep_weak.py`, run by lint; the one hit at M4, `PFRun.done`, was deleted by lane F) |
| 7 | this file | — |
| **gate** | **plan §2 Lane F gate: "every old verdict maps to a new theorem, or an oracle row plus an owner sign-off, or an explicit owner-approved loss"** | **NOT MET for 61 ledger entries** (§7, follow-up 8): their planned oracle rows were not run and no owner has signed them off as losses.  Also pending owner sign-off: plan Q13's fallback taken without running A1c (§5 item 5a), the LR/SC deviation from Rev 3 delta 2 (§4 item 7), and the CI cost of the weak tier (follow-up 25).  Lane F's status is therefore **pass pending owner sign-off**.  **Item 5** (`I5.md`): every one of the 61 is an oracle row (9 at spec level), none an S6 loss; the gate is met once U-ledger §13.6 is signed (all PROVISIONAL, punted 2026-12-09).  Still pending owner sign-off: plan Q13's fallback (§5 item 5a; U-ledger §13.6 S7) and the CI cost of the weak tier (follow-up 25); the LR/SC deviation from Rev 3 delta 2 was resolved by item 2 (§8 item 4) |

**Item 1's head** (its DOCS change `xlwkrlkxtqkk`, 2026-12-04, build VM; `I1.md` §9), all incremental:
- `lake build Xv6 MachCSL Weak`: green, 2882 jobs (SailKCoverMp.lean is deleted).
- `tools/ci/lint.sh`: green.  `delgrep: 102 files, 187 tokens, 0 code hit(s)`; 144 Weak roots.
- `audit.sh --weak`: PASS.  The 144 roots; 19893 declarations, 0 `sorryAx`, 548 certificates declared.
  - Opaques: 137 roots have both reservation opaques; 3 only `xv6_resv_is_valid`; `tpl_mpFF_forbidden` only
    `xv6_resv_matches`; `Ref.rvwmo_complete`, `memF_eq` and `Ref.rvwmo_complete_ends` none.
  - Certificates: 0 for 17 roots, up to 503 (every `ref_<row>`, every `<row>_mach`, the allowed witnesses); the
    `sail_<row>` carry 31–214.
- `audit.sh`: PASS.  89085 declarations, 0 `sorryAx`, 488 certificates.
- `cone_weak.sh`: PASS.  `FORBID Weak.Prom.Ref.rvwmo_complete consts=6518 forbidden=0 bv_decide=0 OK` (one more
  constant than before: `rvwmo_complete_ends`, from which it is derived).
- `jj log -r 'merges() & zxvowpsnxmxw::@'`: empty.

**Item 2's head** (its K change `trmluukrnvxz`, then its DOCS change, 2026-12-04/05, build VM; `I2.md` §12),
incremental; item 2's ONE class-lemma build (K-dev, before the rebase) took 484 s:
- `lake build Xv6 MachCSL Weak`: green, 2882 jobs.
- `tools/ci/lint.sh`: green.  `delgrep: 102 files, 240 tokens, 0 code hit(s)`; 143 Weak roots; the two item-2 checks:
  `roots: ok (only Weak.Prom.riscvStepP_opaque reaches LeanRV64D.Functions.xv6_resv_matches)` and `roots: 84 sail_/ref_
  roots checked for the reservation-policy binder`.
- `audit.sh --weak`: PASS.  The 143 roots; 19877 declarations, 0 `sorryAx`, 548 certificates declared.
  - Opaques: only `riscvStepP_opaque` has both reservation opaques; 138 roots have only `xv6_resv_is_valid`;
    `Ref.rvwmo_complete`, `Ref.rvwmo_complete_ends`, `memF_eq` and `tpl_mpFF_forbidden` none.
  - Certificates: 0 for 16 roots, 503 for every `ref_<row>`, every `<row>_mach` and the allowed witnesses; the
    `sail_<row>` carry 31–214.
- `audit.sh`: PASS.
- `cone_weak.sh`: PASS.  `FORBID Weak.Prom.Ref.rvwmo_complete consts=6518 forbidden=0 bv_decide=0 OK` (unchanged).
- `jj log -r 'merges() & nlxnnqmyrplq::@'`: empty.

**Item 3's head** (its G change `wssxqoskzpvt`, then its DOCS change, 2026-12-09, build VM; `I3.md` §12),
incremental; item 3's ONE class-lemma build (G-dev, before the rebase onto D) took 169 s for the probe (SailKLr,
SailKSc) and 455 s for the rest (SailKAmo 454 s, the pole); after the rebase no class lemma was rebuilt:
- `lake build Xv6 MachCSL Weak`: green, 2882 jobs.
- `tools/ci/lint.sh`: green.  `delgrep: 102 files, 256 tokens, 0 code hit(s)` (250 after D alone); 143 Weak roots;
  item 2's two checks unchanged: `roots: ok (only Weak.Prom.riscvStepP_opaque reaches
  LeanRV64D.Functions.xv6_resv_matches)` and `roots: 84 sail_/ref_ roots checked for the reservation-policy binder`.
- `audit.sh --weak`: PASS against the UNCHANGED baseline (not regenerated).  The 143 roots; 19816 declarations, 0
  `sorryAx`, 548 certificates declared (the 20 new side conditions of the LR/SC walks took none).
  - Opaques: as at item 2.
  - Certificates: as at item 2: 0 for 16 roots, 503 for every `ref_` root, every `_mach` root and `mpLoop_exec`
    (FENCE.TSO's cone, now in them through `kstepU`, adds none); the `sail_<row>` carry 31–214.
- `audit.sh`: PASS.  89085 declarations, 0 `sorryAx`, 488 certificates.
- `cone_weak.sh`: PASS.  `FORBID Weak.Prom.Ref.rvwmo_complete consts=6518 forbidden=0 bv_decide=0 OK` (unchanged).
- SailOracle: `lake env lean Weak/Prom/SailOracle.lean` exit 0; its optional rerun on the 4,068-test corpus over the
  new walker changed no verdict (`I3.md` §10).
- `jj log -r 'merges() & qrlptoromytt::@'`: empty.

**Item 5's head** (its ROWS change `xnmmyvyzrvzk`, then its DOCS change, 2026-12-09, build VM; `I5.md` §6).  Item 5
changes only the driver (not imported by `Weak`), `tools/ci/delgrep_weak.py` and docs, so no Weak module was
rebuilt; the lines below were measured at the change named, and the final acceptance (lane1, at the DOCS change)
repeats them:
- `lake build Xv6 MachCSL Weak`: green, 2882 jobs (at ROWS; `VB EXIT 0`, a no-op on a tree seeded from item 3's).
- `tools/ci/lint.sh`: green (at TSO and at ROWS).  `delgrep: 102 files, 257 tokens, 0 code hit(s)` (BASE's 256 plus
  `splitTso`); 143 Weak roots; item 2's two checks unchanged: `roots: ok (only Weak.Prom.riscvStepP_opaque reaches
  LeanRV64D.Functions.xv6_resv_matches)` and `roots: 84 sail_/ref_ roots checked for the reservation-policy binder`.
  Every other lint line equals the one captured at BASE (item 3's head).
- `audit.sh --weak`: PASS against the UNCHANGED baseline (at TSO): the 143 roots; 19816 declarations, 0 `sorryAx`,
  548 certificates declared.  `audit.sh`: PASS (at BASE; 89085 declarations, 0 `sorryAx`, 488 certificates).
- `cone_weak.sh`: PASS (at BASE).  `FORBID Weak.Prom.Ref.rvwmo_complete consts=6518 forbidden=0 bv_decide=0 OK`
  (unchanged; item 5 changes nothing in its cone).
- SailOracle: `lake env lean Weak/Prom/SailOracle.lean` exit 0, no output (at TSO and at ROWS); no `.lean` names
  `splitTso` (`grep -rnw --include='*.lean' splitTso Weak Weak.lean`: no line); its import closure is 193 files (36
  Weak, 88 model, 60 MachCSL, 9 vendor: `RefSail`, `EmitProps`, `CplBase` added for the decided scope).
- The ledger closure: `closure5: 359 entries (358 distinct), named 358; DROP 41, LOSS 10, ORACLE 74, THEOREM 234; G
  rows 4068, I5 rows 36; …` and `closure5: OK` (`closure5.py --final`, scratch, at the DOCS change; `I5.md`,
  appendix).
- The evidence: every item-5 run was made from the ROWS tree (E3-E8) or TSO's and its parent's (E1/E2), and no file
  of the driver's import closure changes above them (`drv_closure.py`); `I5.md` §3.
- `jj log -r 'merges() & vymywzlsnsvs::@'`: empty.

**Item 6's head** (its KERNEL change `otunlyrsnynp`, then its DOCS change `ytwzoxnqqrnx`, 2026-12-09, build VM;
`I6.md` §11), incremental; no frozen module changed, so no class lemma was rebuilt (CplClosed builds in 14 s, its
two kernel checks 6.57 s and 7.32 s).  Measured first on item 3's head; item 6's chain was then rebased onto item
5's DOCS change, each rebased Lean change rebuilt (`lake build Weak`, green), and the final acceptance (lane10, at
the DOCS change) repeated every line:
- `lake build Xv6 MachCSL Weak`: green, 2885 jobs (the final acceptance; `lake build Weak` at KERNEL: 473 jobs).
- `tools/ci/lint.sh`: green.  `delgrep: 105 files, 257 tokens, 0 code hit(s)` (item 5's 257 tokens; 256 before the
  rebase); `roots: ok (155 Weak top theorems, the audited ones)`; item 2's two checks: `roots: ok (only
  Weak.Prom.riscvStepP_opaque reaches LeanRV64D.Functions.xv6_resv_matches)` (unchanged) and `roots: 86 sail_/ref_
  roots checked for the reservation-policy binder` (84 + `ref_trapLb_allowed`, `ref_trapOota_allowed`).
- `audit.sh --weak`: PASS; the baseline gained the twelve entries (regenerated by its own procedure, the other 143
  untouched; no conflict with item 5, which leaves it unchanged).  19932 declarations, 0 `sorryAx`, 548
  certificates declared (unchanged: the new roots carry none).
  - Opaques: the six CplClosed roots exactly `[xv6_resv_is_valid]`; the six RefTrap roots none.
- `audit.sh`: PASS (89085 declarations, 0 `sorryAx`, 488 certificates; unchanged).
- `cone_weak.sh`: PASS.  `FORBID Weak.Prom.Ref.rvwmo_complete consts=6518 forbidden=0 bv_decide=0 OK` (unchanged).
- SailOracle: `lake env lean Weak/Prom/SailOracle.lean` exit 0; item 6 changes no file of the driver's import closure
  (`drv_closure.py` over `pwqksytmzzzk` → DOCS: exit 0), so item 5's run evidence stands.
- Both comment rules (items 2 and 3, scratch): 0 hits over 91 files.
- `jj log -r 'merges() & vymywzlsnsvs::@'`: empty.

**Item 4's head** (its IMPORTS change `mkyszmunnunw`, then its DOCS change, 2026-12-10, build VM; `I4.md` §13),
incremental; item 4's ONE class-lemma build (lane FZ, 8 frozen modules edited) took 482 s, and no frozen byte changed
after it (a sha256 record of the 38), so no later lane rebuilt a class lemma:
- `lake build Xv6 MachCSL Weak`: green, 2884 jobs (SailLAdeqPi.lean is deleted); `lake build Weak`: 472 jobs.
- `tools/ci/lint.sh`: green.  `delgrep: 104 files, 270 tokens, 0 code hit(s)` (item 6's 105 / 257, plus item 4's 13
  tokens, minus SailLAdeqPi.lean); `roots: ok (155 Weak top theorems, the audited ones)`; item 2's two checks
  unchanged: `roots: ok (only Weak.Prom.riscvStepP_opaque reaches LeanRV64D.Functions.xv6_resv_matches)` and `roots:
  86 sail_/ref_ roots checked for the reservation-policy binder`.
- `audit.sh --weak`: PASS against the UNCHANGED baseline (not regenerated).  The 155 roots; 19696 declarations, 0
  `sorryAx`, 548 certificates declared.
  - Opaques: as at item 6.
  - Certificates: every `ref_` and `_mach` root 503 but item 6's four trap `allowed` roots (0), as at item 6; the
    `sail_<row>` carry 37–359 (32 grew: §8 item 9).
- `audit.sh`: PASS (89085 declarations, 0 `sorryAx`, 488 certificates; unchanged).
- `cone_weak.sh`: PASS.  `FORBID Weak.Prom.Ref.rvwmo_complete consts=6519 forbidden=0 bv_decide=0 OK` (one more
  constant than before: CplSimR/CplInv go through `loadRun_eq`, `Nat.max_zero` and `loadRunV`).
- `tools/ci/reports.sh --weak` (new): rc 0; 79 declarations outside the cone (77 `named-live`, 2 frozen rfl-simp), no
  `delete` row, no stale allowlist row.
- The statement fingerprints (scratch, `I4.md` §9): StmtFP 8956 rows and StmtFPu 9218 rows, both equal to item 6's
  head's: no root statement, `O_<row>`, spec, machine, program or oracle term changed.
- SailOracle: `lake env lean Weak/Prom/SailOracle.lean` exit 0; item 4 edits files of the driver's import closure
  above item 5, so item 5's run evidence stands with the typecheck and the smoke run `ledger only=lbMisa` (rc 0, 9 s,
  27 `same=true`, `ROW/lbMisa ALLOWED`, as at item 5).
- The comment rule (scratch `cmtgrep_i4dead.py`): `90 files, 348 patterns, 0 comment hit(s)`.
- `jj log -r 'merges() & ytwzoxnqqrnx::@'`: empty.

**Item 8's head, THE final head** (FIX `xyqxxtuzmkuw` on mpCheck's DOCS `tmqzzwppxlos`, then item 8's DOCS
`myqvmwsxytys`, 2026-12-10, build VM; `I8.md` §3-§5), after a COLD build (row 1's cold build, follow-up 24):
- `lake build Xv6 MachCSL Weak` from nothing (every package's build outputs wiped): green, `Build completed
  successfully (2898 jobs)`, `VB EXIT 0 ELAPSED 728s`.
- `tools/ci/lint.sh`: green.  `lint: ok (3026 files; sorry, axiom, native, trust, options, drift, stage)`, `delgrep:
  116 files, 466 tokens, 0 code hit(s)`, `roots: ok (157 Weak top theorems, the audited ones)`, `roots: ok (only
  Weak.Emit.riscvStepP_opaque reaches LeanRV64D.Functions.xv6_resv_matches)`, `roots: 87 verdict roots checked for the
  reservation-policy binder`.
- `audit.sh --weak`: PASS against the unchanged baseline (mpCheck's 157 roots); 20007 declarations, 0 `sorryAx`, 548
  certificates.  `audit.sh`: PASS (89085 declarations, 0 `sorryAx`, 488 certificates).
- `cone_weak.sh`: PASS, `FORBID Weak.Complete.rvwmo_complete consts=6519 forbidden=0 bv_decide=0 OK`.
- `tools/ci/reports.sh --weak`: rc 0, 79 unreached across 12 files (cone 10814 constants), `dead.tsv` byte-identical
  to mpCheck's head's.
- The litmus runner: `lake env lean Weak/Litmus/Runner.lean` silent; item 5's cited runs E1-E8 (r3 included) rerun
  at this tree: every verdict and info string as item 5 recorded (E1/E2 86 FENCE.TSO tests = tsoA = tsoB; E3-E6b line for line modulo `ms=`, `I5-verdicts.tsv` reproduced; E7 item 5's 20 rows plus mpCheck's two as recorded; E8 r3 `4068 equal, 0 differ`, `info vs …/r2: 4068 equal, 0 differ`, WALL 899 s).
- `jj log -r 'merges() & uvsxwtovlovs::@'`: empty.

CI (since the fix pass; hygiene review): `.github/workflows/lean-ci.yml` section 9 runs `tools/ci/run_all.sh
build-weak`, `audit-weak` and `cone-weak` after the Xv6/MachCSL steps, so the Weak build, the 144-root audit and the
cone check are checked on every push; before, only the source lint reached Weak in CI.

The cone check is `tools/ci/cone_weak.sh` (new): `tools/cone/Cone.lean` (rewritten from the S-2 statement-cone tool:
`--full` follows proofs and `opaque` values, `--forbid P,Q` fails on any constant whose name or module has a listed
prefix and on any `bv_decide` certificate, `--count` replaces the old `Weak.Mini` counter, `--quiet`) run on the
theorem in full mode with `--forbid LeanRV64D,Sail`.  It is the `cone-weak` step of `tools/ci/run_all.sh` (in the
default sequence since the fix pass, after `build-weak` and `audit-weak`) and `make cone-weak`.  Since the fix pass a
walk that runs out of fuel prints `TRUNCATED` and fails.  Output:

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
module name and the deleted verdict families.  It is token-level over CODE only: Lean comments, docstrings and string
literals are blanked first, `.md` files are not read.  Files: every `.lean` under `Weak/` (the oracle driver
included), `Weak.lean`, `tools/ci/*.sh`, `tools/cone/Cone.lean`, `tools/audit/Audit.lean`.  Script: lane F ran it
from scratch with the lookbehind `(?<![\w.])`, which misses dotted names (`def SailK.aluVal`, `Prog.lit_mpFF`); the
fix pass committed it as **`tools/ci/delgrep_weak.py`** with `(?<![\w])` (dotted occurrences are hits) and runs it
from `tools/ci/lint.sh`, so the gate is reproducible and re-checked on every lint.  Its output on the fix pass's
tree: `delgrep: 103 files, 119 tokens, 0 code hit(s)`; since item 1: `delgrep: 102 files, 187 tokens, 0 code hit(s)`
(below).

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

**Item 1** (2026-12-04, `I1.md`) added 68 tokens (its plan §4.2, from its deletion list): the havoc half `NoErrF`,
the seven program covers that proved it and what only they used (the whole-word `noHavoc` does not hit `NoHavoc`,
`NoHavoc.ever` or `noHavocRun_of`; the generic `k3`, `k5`, `addr_of` are left out).  SailKCoverMp.lean is deleted.
Output at item 1's CLEANUP lane and at its head:

```
delgrep: 102 files, 187 tokens, 0 code hit(s)
```

Item 1's tokens: `NoErrF`, `NoErrFP`, `noErrF_of_P`, `noErrFP_of_cover`, `noErrF_of_cover`, `cover_runs`, `noHavoc`, `noHavoc_of`, `progRun_of_solo`, `noErrF_lines`, `noErrFP_lines`, `progCover_line`, `covL`, `lineOk`, `linesOk`, `linesOk_get`, `addrB`, `pinV_none`, `pins_end`, `pins_wrX`, `SailKCoverMp`, `covMp0`, `covMp1`, `cover_mp0`, `cover_mp1`, `covLine`, `cover_line`, `LineStep`, `cover_lbDatas`, `lineOkA`, `linesOkA`, `linesOkA_get`, `progCover_lineA`, `noErrF_linesA`, `walkC_ofA`, `walkC_of_KA`, `walk_line`, `amoOk`, `notCas`, `covX`, `covX_next`, `covX_cover`, `walkC_of_KX`, `lrScSc_cover`, `lbLrsc_cover0`, `lbLrsc_cover1`, `pinsW`, `covCo`, `cover_co`, `noErrFP_co`, `CoI`, `walkC_of_K`, `walkC_of_KStepP`, `jSelf_classP`, `jSelf_class`, `jTgt_zero`, `invLbD`, `invMpA0`, `invMpA1`, `invDR0`, `invDR1`, `invSca`, `coI1`, `coI2`, `amoB`, `amoAddr_of`, `notCas_ne`, `\w+_noErrFP?` (every `<name>_noErrF` and `<name>_noErrFP`).

**Item 2** (2026-12-04/05, `I2.md`) added 51 tokens and 2 phrases, its deletion list: SPEC's 16 (`RvwmoExec`,
`rvwmoExecP_opaque`, `rvwmoExec_erase`, `pstepV2_shape`, `anyFab_pstepV2P_opaque`, `pstepV2_tsBlind`, `pstepV2_fab`,
`rvwmo_complete_sail`, `rvwmo_forbid_of_sail`, `inScope_of_scope`, `inScopeO_of_scope`, `exec_of`, `exec_ran`,
`mach_ran`, `ExecRan`, `MachRan`, and the phrase `abbrev xr`) and K's 35 (`bndStep`, `hnodeStep`, `bnd_text%`,
`hnode_text%`, `hstep_text%`, `bndStepP_opaque`, `hnodeStepP_opaque`, `hstepP_opaque`, `pstepV2P_opaque`, `pstepV2`,
`pstepV2_bnd`, `pstepV2_park`, `pstepV2_of_P`, `pstepV2P_of`, `pstepV2_scBnd`, `KStepX`, `KStep`, `KStepXP_opaque`,
`KStepP_opaque`, `KStepP.fix`, `kfix%`, `KLoad`, `KStore`, `KAluI`, `KAluR`, `KBr`, `KAmo`, `KAmoP.fix`, `sc_class`,
`amo_class`, `cyHead`, `riscvStep_split`, `cyHeadP_opaque`, `match_reservation` not followed by `._rp`, every fixed-hook
`<c>_class` of the 42 classes, and the phrase `def hstep`).  Whole-word matching keeps the survivors (`bndStepP`,
`KStepP`, `<c>_classP`, `RvwmoExecP`, `exec_ofP`, …) apart.  `match_reservation` is not a deleted construct but the
model's fixed-hook wrapper: no Weak code may name it except as its copy `match_reservation._rp`; the bare hook
`xv6_resv_matches` cannot be a token (SailExec names it in code, by design), and lint's hook guard covers it.  Output
at SPEC and at item 2's head:

```
delgrep: 102 files, 204 tokens, 0 code hit(s)
delgrep: 102 files, 240 tokens, 0 code hit(s)
```

Item 2 also holds its own deletions to "no COMMENT names them" (history in `I2.md`), checked by a scratch script
outside the repo (`I2.md` Q10); item 1's and series U's tokens may still appear in comments as provenance.

**Item 3** (2026-12-08/09, `I3.md`) added 16 tokens, its deletion list: lane D's 10 (`KStepI`, `kstepI_sound`,
`KSide`, `load_class`, `store_class`, `br_class`, `itypeV`, `shiftV`, `rtypeV`, `btypeC`: the second dispatcher, its
side condition, SailLLeaf's dispatchers and value copies) and lane G's 6 (`ExOkL`, `exOk`, `exOk_mono`, `exOkB`,
`exOkLB`, `exOkL_of`: `walk_run`'s instance hypothesis and what only it used).  Not `exW`: `Weak.Prom.EmitP.exW` is a
different function and lives.  Whole-word matching keeps `KSideU`, `load_classP`, `store_classP`, `btype_classP` and
the `<c>_class` family line apart.  Output after D and at item 3's head:

```
delgrep: 102 files, 250 tokens, 0 code hit(s)
delgrep: 102 files, 256 tokens, 0 code hit(s)
```

Item 3 holds its deletions to the same comment rule as item 2 (no Weak comment names them, nor says that the walker
does not check A-EXAL), checked by the scratch script `cmtgrep_i3.py`, outside the repo as in `I2.md` Q10:
`cmtgrep_i3: 88 files, 19 patterns, 0 comment hit(s)` at the head (38 hits at item 2's head, all rewritten).

**Item 5** (2026-12-09, `I5.md`) added 1 token, its deletion: `splitTso`, the oracle's FENCE.TSO rewriting of the
cycle (the walker's barrier arm emits the parked half).  The control: the new script on BASE's driver gives 4 code
hits.  Output at item 5's head:

```
delgrep: 102 files, 257 tokens, 0 code hit(s)
```

Item 5 holds its deletion to the comment rule too: no `.lean` names it, comment or code (`grep -rnw
--include='*.lean' splitTso Weak Weak.lean`: no line); its history is in `I5.md` and `U-G.md`.

**Item 6** (2026-12-08/09, `I6.md`) deleted nothing and added no token; its three new modules are scanned:
`delgrep: 105 files, 257 tokens, 0 code hit(s)` at its head (102 files at item 5's).  Both comment rules hold over
its tree: `cmtgrep_i2: 91 files, 52 patterns, 0 comment hit(s)`, `cmtgrep_i3: 91 files, 19 patterns, 0 comment
hit(s)`.

**Item 4** (2026-12-09/10, `I4.md`) added 13 tokens, its removed DUPLICATES (not its dead-code names: those are guarded
by the weak dead-code report, `I4.md` Q15): M-ADEQ's `SailLAdeqPi` (the second adequacy file); M-COVER's `cover_aux`,
`obsL0_nsL`, `filterMap_nsL0` (the cover copy and the index-0 copy of `obsL_nsL`); M-ROW's `adeqA`, `adeqW`,
`lowW_of_lowSt`, `qLD_low`, `qWW_low`, `qRR_low`, `hartLCo`, `bneNextI` (the row wrappers and the branch-op copy); FZ's
`loadRun_ifv` (the `vi = 0` copy of `loadRunV_ifv`).  Whole-word matching keeps `cover_auxO`, `obsL_nsL`,
`loadRunV_ifv`, `LowW` and `brNextI` (moved to `Hart`) apart.  SailLAdeqPi.lean is deleted.  Output at item 4's head:

```
delgrep: 104 files, 270 tokens, 0 code hit(s)
```

Item 4 holds every deletion, dead code included, to the comment rule (no Weak comment, docstring or string names a
declaration or file it deleted), checked by the scratch script `cmtgrep_i4dead.py` (`I4.md` §2.4): `90 files, 348
patterns, 0 comment hit(s)` over the union at the head.

Comments may still name deleted modules as PROVENANCE ("ported from … at U-base", "the deleted CoreLitA `qAR`");
lane F reworded the ones that cited a deleted module as if it existed (Ref, RefStream, SEnc, SProg, SLitmus,
SailLLogic, SailCyc, SailLRowKit, CplInv's C2b-era open-problem section, Run, Emit's guard paragraph, lakefile.toml,
tools/audit/Audit.lean).

**Item 7** (2026-12-10, `I7.md`) renamed instead of deleting.  `tools/ci/delgrep_weak.py` retires the 16 tokens that
item 7's new names reuse (`RvwmoExec`, `rvwmoExec_erase`, `rvwmo_complete_sail`, `rvwmo_forbid_of_sail`,
`inScope_of_scope`, `inScopeO_of_scope`, `exec_of`, `exec_ran`, `mach_ran`, `ExecRan`, `MachRan`, `load_class`,
`store_class`, `sc_class`, `amo_class` and the `<class>_class` pattern: `I7.md` "Reused names") and adds the 206 old
names that no new name reuses (`wkX`, `pstepV2P`, `sail_mpFF`, `KStepP`, …, from `notes/progress/I7-names.tsv`) and 6
patterns for the dropped namespaces (`Weak\.Prom\b`; a dropped top namespace followed by a dot, `Cmp.` … `SailS0b.`;
`\bSailS0b?\b`; `\bRow(?:A|Co|D|F|H|X)\b`; `\bXWalk\b`; `\bWeakInterpProj\b`).
Output at item 7's head (270 − 16 + 206 + 6 = 466 tokens; the computed retirements equal the map's RETIRE rows,
`delgrep_clash: ok (16 tokens to retire = the map's RETIRE rows; 361 hit(s), all new names)` at R):

```
delgrep: 111 files, 466 tokens, 0 code hit(s)
```

Item 7's `stage` lint (`tools/lean_lint.py --only stage`, part of `lint.sh` since LINT): no version, stage or lane
token (`V2`, `S0`, `S0b`, `U0`, lane ids, `Row<lane>`) in a declared name, constructor, field, syntax head or path of
`Weak/` and `Weak.lean`, with the allow list `tools/ci/stage_allow.txt` (10 rows, each with its reason: `depsOfC0`,
`pmaB0`, `memA0`, `ropF3`, … are not stages).  At B, before the rename, it found 55 (`lint: 55 finding(s) in 3014
files (stage)`); at item 7's head:

```
lint: ok (3021 files; sorry, axiom, native, trust, options, drift, stage)
```

The process history moved out of the comments (stages, lanes, plan sections, change ids, before-and-after narration;
archived verbatim in `notes/progress/I7-history-*.md`).  Item 7's lane gate `histgrep` (not a permanent lint, `I7.md`
Q20) finds 130 hit lines over `Weak/**`, `Weak.lean` and roots-weak.txt at R and at REGROUP, the same lines, each an
allow-listed content token (the machine-rule tags M0-M21, the hart names H0-H2, the spec's fetch events F1/F2, the
decision D-S0-4, "open for owner review" disclosures, the runner's own corpus names).  Old MODULE base names are left
in a few comments (`I7.md` §8).

## 11. The fix pass (after the four reviews of lane F's tree)

Four reviews read lane F's tree (soundness, one construct, trusted base, hygiene; journals in
`/tmp/xv6iris-unify/final/JOURNAL-{RevSound,review-unify,review-tcb,review-hygiene}.md`, scratch).  None found a
blocker; the soundness review found the headline statements sound.  The fix pass fixed every major finding marked
fixable and every minor one it could, and recorded the rest in §8.  Per finding:

| Finding | What was done |
|---|---|
| soundness-1 (major) | FIXED: the five in-code "`∀ P`" claims (Emit.lean header, CplSail, RefSail, SailKCover, CplRows ×2) say the verdicts are at the model's own predicate and only the covers are `∀ P`; roots-weak.txt and CplRows "free" → "chosen"; deviation from Rev 3 delta 2 recorded (§4 item 7, §8 item 4).  Item 2 made every verdict `∀ Pr` (§4 item 7) |
| soundness-2 (major) | FIXED (docs): README, §1, §5 item 2, SRow's `NoErrF`/`SailForbidden` docstrings and every `sail_<row>` docstring now say what `NoErrF` covers (program-half runs, fetches faithful INSIDE the text); per-row `NoHavoc` is follow-up 10 |
| soundness-3 (minor) | FIXED: §3.3 rewritten with the RefStream argument (cases (i)–(iii), `cbo.zero`); U-decisions.md decision 4 note |
| soundness-4 (minor) | FIXED: §3.5, follow-up 3 and README restated (machine v2 and `rvwmoRef` agree; only the literal prose forbids) |
| soundness-5 (minor) | FIXED: 40 `SailForbidden` + `sail_addrpo_valid`, 39 `RefForbidden` + `ref_addrpo_valid_inScope` (now `ref_addrpo_valid`, item 1 F16; §1, §6, README); LR/SC `_mach` are `MachRanP` at chosen predicates |
| soundness-6 (minor) | FIXED (docs): §3.2, §4 item 5, CplSail/RefSail headers say AMOCAS streams satisfying `amoSrcOk` ARE in the completeness scope, trusting A-AMO-wb; a formal exclusion is follow-up 23 |
| soundness-7 (minor) | RECORDED: follow-up 16; the reason is now stated as a tool limit (§6, CplRows header).  RESOLVED by item 1's lane F16 (§8 item 16): `ref_addrpo_valid` has no `InScope` hypothesis |
| soundness-8 (minor) | FIXED: every `sail_`/`ref_` docstring and file header separates assumed from proved scope (script-assisted, `/tmp/xv6iris-unify/final/scripts/scopefix.py`); README Scope; §4 preamble; roots-weak.txt header |
| oneconstruct-1 (major) | RECORDED: follow-up 13; §2 has a "Program covers" row.  Item 1 resolved follow-up 13 by deletion; its lane F16 added the phased `CoverO`/`covO` (CplScope §5), whose duplication of `cover_aux`/`cover_labels` is recorded in follow-up 13 for plan item 4 (`I1.md` §6.3); merged by item 4 |
| oneconstruct-2 (major) | RECORDED: follow-up 11; §2's Semantics row gives the count.  RESOLVED by item 2 |
| oneconstruct-3 (major) | RECORDED: follow-up 12, and the constraint in follow-up 5.  RESOLVED by item 3 (follow-up 12; follow-up 5's step (1)) |
| oneconstruct-4 (major) | FIXED: §2 rows for `kstepU` and the eight covers, the verdict-shape row, §8 item 1 (resolved by `kstepU`), the twin count (follow-up 11); stale comments in SEnc.lean, SailKSt.lean, SailS0WalkX.lean |
| oneconstruct-5 (major) | PARTLY FIXED: new SailLRowTk.lean holds the verbatim copies (coherence floor ×6, `alu_regv` ×3, `regv_fr`, `srcsView_reg1/2`, `code_k`, `enc_k`), deleted from SailLRowCo/D/A/H.  The rest differs in formulation (needs new proofs, not moves): follow-up 14, RESOLVED by item 4 |
| oneconstruct-6 (minor) | FIXED: deleted `RefForbiddenP`, `refForbiddenP_of`, `refForbidden_of_P`, `walkC_of_KStep`, `sail_adequacy_g_of_pi`, `sail_adequacy_textPi`, `wp_sd`, `wp_ld`, `sail_mpFF_run`, `sail_lbdd_run`, `sail_mpLoop_run`; dropped `mach_of_exec`'s `doneL` conjunct.  Kept on purpose: `RefForbiddenValid`(+`_of`) for follow-up 16, `cyHead`/`riscvStep_split`/`cyHeadP_opaque` (follow-up 22; item 2 deleted these three, `I2.md` Q5) |
| oneconstruct-7 (minor) | PARTLY FIXED: `_g_of_pi`, `_textPi` deleted; the restructuring is follow-up 15, RESOLVED by item 4 |
| oneconstruct-8 (minor) | PARTLY FIXED: unused `wp_sd`/`wp_ld` deleted; follow-up 17.  Item 3 resolved its dispatcher half (THE dispatch `kstepU`, the per-form lemmas); the fixed-width leaves stay open (follow-up 17); item 4 made them instances of the generic leaves |
| oneconstruct-9 (minor) | PARTLY FIXED: SailLRules' copy of `okL_split` deleted (SailS0WalkRun's is opened); follow-up 18, RESOLVED by item 2 |
| oneconstruct-10 (minor) | FIXED (doc option): §2 "Hart done" row; the other option is follow-up 19 (item 4 kept the doc option: a deviation, `I4.md` Q4) |
| oneconstruct-11 (minor) | RECORDED: follow-up 20; RESOLVED for `loadRun` by item 4, `readView`/`readViewV` kept |
| tcb-1 (major) | FIXED: = soundness-3 |
| tcb-2 (major) | FIXED: = soundness-1 (the Emit.lean header) |
| tcb-3 (major) | FIXED: status "pass pending owner sign-off" (header), §9 gate row NOT MET, §5 item 5a (Q13 fallback taken without A1c) |
| tcb-4 (minor) | FIXED: = soundness-5 |
| tcb-5 (minor) | FIXED: 17 → 20 (§8 item 8, U-ledger.md §13), the 15 hand tests listed |
| tcb-6 (minor) | FIXED: U-G.md (4060 converged; the 8 that reached the bound named) |
| tcb-7 (minor) | FIXED: `cbo.zero` in scope, only Zicbom excluded; AMOCAS in scope under `amoSrcOk`; the AMOCAS `rd = rs1` STRONGER case in §3.5 and README |
| tcb-8 (minor) | FIXED: "Other stuck arms" in the Emit.lean header (with model citations) and §3.2 |
| tcb-9 (minor) | FIXED: the Emit.lean header's references are provenance or point to the current homes (Base.lean, PInv `sailErr`, SRow `NoErrF`) |
| tcb-10 (minor) | FIXED: follow-up 5 states the soundness constraint |
| tcb-11 (minor) | FIXED: U-ledger.md's planned table retitled; NEW theorems `Prog.{mp,lb,sb}_allowed_mach` (+ `mach_obsL`), roots, and the four ledger entries remapped to them |
| tcb-12 (minor) | FIXED: §3.1 "verdict statements" row; README trusted base |
| tcb-13 (minor) | FIXED: the weak audit imports `Weak` (whole tree); the certificate sentence in §3.1 |
| tcb-14 (minor) | FIXED: README layering, axioms sentence, class coverage, allowed witnesses; kit limits in §2 and follow-up 9 |
| tcb-15 (minor) | FIXED: §3.5 parenthesis, `v2Roles` at Emit.lean:180, `rvwmoRef`'s 3 disagreements, §9 item 1 "incremental; cold build not run" (follow-up 24) |
| hygiene-1 (major) | FIXED: CI steps `build-weak`, `audit-weak`, `cone-weak` (run_all.sh SEQUENCE; lean-ci.yml section 9); README; the cost is follow-up 25 |
| hygiene-2 (minor) | FIXED: `XV6_AUDIT_MODULES=Weak`; `SailK.fence_tso_classP`, `SailL.wp_fenceTso` are roots |
| hygiene-3 (minor) | RECORDED: follow-up 21; per-module times in §9 |
| hygiene-4 (minor) | PARTLY FIXED: the deletions of oneconstruct-6 plus `pmBehavior`, `oota42_exec`, `sc_nomatch_fix`/`sc_match_fix`, `bootF`; kept-on-purpose list and the rest in follow-up 22, RESOLVED by item 4 (126 deleted, `I4.md`) |
| hygiene-5 (minor) | FIXED: 9 `set_option profiler true in`, 81 `#print axioms` removed; both `maxHeartbeats 0` removed (measured: `subst_cone%` elaborates within 20000 heartbeats, so Lean's default 200000 suffices); SailLAll.lean deleted |
| hygiene-6 (minor) | FIXED: lean_lint.py's new `trust` lint (`implemented_by`, `extern`, `csimp`, `skipKernelTC`, `ofReduceBool`/`reduceBool`, `+native`, `native := true`) with a unit test; the lint tests' fixtures gained `Weak.lean` (7 tests had failed since `Weak` became a root) |
| hygiene-7 (minor) | FIXED: `tools/ci/delgrep_weak.py` (dotted names matched), run by `tools/ci/lint.sh`; §10 |
| hygiene-8 (minor) | FIXED: Cone.lean prints `TRUNCATED` and fails when its fuel runs out |
| hygiene-9 (minor) | FIXED: lint_allow.txt, audit.sh, cone_weak.sh, lean_lint.py comments |
