# HANDOFF: the weak-memory tier rebuilt on RISC-V/Sail (series U), and the agreed next plan

Written 2026-12-04 to clear context; updated after items 1, 2 and 3 of the plan (§4; item 3 finished 2026-12-09). Start here, then read `Weak/README.md`, `notes/progress/U-final.md`, `notes/progress/I1.md`, `notes/progress/I2.md` and `notes/progress/I3.md`.

## 1. State in one paragraph

`Weak/` now proves RVWMO results about RISC-V programs **through the Sail model only**. In outline:

- **Programs** are lists of the Sail model's own `instruction` values.
- **Their behaviour** is the Sail model's, as memory-event label streams (`Emit.lean`, `pstepV2P Pr`, at a reservation policy `Pr`: the SC's platform hook).
- **Those streams run on the promise machine** (`Machine.lean`), which is the proof vehicle.
- **The spec** is the axiomatic RVWMO model `rvwmoRef`, over executions built from the same streams.
- **One theorem**, `Ref.rvwmo_complete` (Sail-free), says every RVWMO-consistent execution is a run of the machine.
- **One program logic (SailL)** proves 41 litmus "forbidden" verdicts on Sail binaries. Through completeness they become 40 RVWMO verdicts (`ref_<row>`). Since item 2 every verdict is stated for every reservation policy.
- **Non-vacuity:** witnesses exist for 38 programs, plus 3 allowed witnesses.
- **The litmus runner** (`SailOracle.lean`, a driver and not a proof) checks the spec against herd on 4,068 official tests.

The small litmus ISA, `litStep`, the Core logic, track (a), `Cmp*`, Mini, `LitProg` and the extra assemblers are deleted (bookmark `weak-archive`).

Series U's final change is **`qytwklzupvts`** (commit 01512c0a047a). On it the following were verified:

- `lake build Xv6 MachCSL Weak` green (2,883 jobs);
- `tools/ci/lint.sh` green (144 Weak roots);
- `audit.sh` and `audit.sh --weak` green (0 `sorryAx`, 548 counted `bv_decide` certificates);
- `tools/ci/cone_weak.sh` green (`Ref.rvwmo_complete` has no Sail constant).

**Item 1** of the plan (§4: no Sail error through adequacy) is integrated on top of it, as one linear chain from `zxvowpsnxmxw` to its DOCS change `xlwkrlkxtqkk` and the F16 change on top (`notes/progress/I1.md` §5). Its head passes the same checks. There are still 144 Weak roots, but the set changed: `Ref.rvwmo_complete_ends`, `rvwmo_noHavoc_of_sail` and `Prog.NoHavoc.ever` were added; `SailK.mpFF_noErrF`, `SailL.lbLrsc_noErrFP` and `SailL.lrScSc_noErrFP` were removed; F16 replaced `Prog.ref_addrpo_valid_inScope` by `Prog.ref_addrpo_valid`.

**Item 2** of the plan (§4: one reservation story) is integrated on top of item 1, as one linear chain of four changes from `nlxnnqmyrplq`: SWITCH `qsvrvwklpulv`, SPEC `ylkmqtumyttk`, K `trmluukrnvxz`, DOCS `qrlptoromytt` (`notes/progress/I2.md` §5). The SC's reservation hook is an ordinary parameter, the policy `Pr : BitVec 64 → Bool`, from the emission (`pstepV2P Pr`) through the logic (`HW.Pr`, `wp Pr`) to every verdict (`sail_<row> (Pr)`, `ref_<row> (Pr)`); the fixed-hook twins are deleted. Its head passes the same checks. There are 143 Weak roots: `rvwmo_complete_sail` and `rvwmo_forbid_of_sail` were removed and the model tie `riscvStepP_opaque` added; only the tie reaches the hook `xv6_resv_matches`, which lint checks.

**Item 3** of the plan (§4: one emission definition) is integrated on top of item 2, as one linear chain of three changes from `qrlptoromytt`: D `vpxyrollqwuq`, G `wssxqoskzpvt`, DOCS `vymywzlsnsvs` (`notes/progress/I3.md` §5). Emit's six exclusive-access guards are functions of Emit §3 (`lrscGuard`, `amoRdGuard`, `amoWrGuard`, `amoWbGuard`, and A-AMO-adj's state `SailS0.amoBusy`), which the walker `wkX` evaluates, so `walk_run` takes nothing from the instance (`ExOkL` deleted); `Cor.kstepU` is THE instruction dispatch, below the logic, with a FENCE.TSO arm, over SailKStepI's per-form lemmas (`KStepI`/`kstepI_sound` deleted). The emission's meaning is unchanged (`I3.md` §9: the committed `EmitP.*_iff` lemmas, a byte `cmp` against item 2's Emit.lean plus the trusted patch, and a scratch equality of the old and new `pstepV2P`). Its head passes the same checks, with the same 143 roots, no root statement changed and the audit baseline not regenerated; `delgrep: 102 files, 256 tokens, 0 code hit(s)`.

## 2. Where everything is

**jj changes** (never use git; never fetch or push):

| Change | What |
|---|---|
| `vpxyrollqwuq`, `wssxqoskzpvt`, `vymywzlsnsvs` | item 3's chain: D, G, DOCS (`vymywzlsnsvs`, the head); `notes/progress/I3.md` §5 |
| `pysxnysrzoxp` → `xnmmyvyzrvzk`; `lxmvrnzqnuyz`; `orwsqltmpmmu` | NOT INTEGRATED (as of 2026-12-09): items 5's and 6's stage-1 work, each on `qrlptoromytt` and marked "to be rebased" (onto the integrated head, now `vymywzlsnsvs`): item 5 TSO and ROWS on it (lanes 7 and 1), item 6 PROG (lane 8) and LABEL (lane 9) |
| `qsvrvwklpulv`, `ylkmqtumyttk`, `trmluukrnvxz`, `qrlptoromytt` | item 2's chain: SWITCH, SPEC, K, DOCS (`qrlptoromytt`, item 3's base); `notes/progress/I2.md` §5 |
| `mzuwyopqzzxq` … `xlwkrlkxtqkk`, then `nlxnnqmyrplq` | item 1's chain: CORE, SPEC, R1–R4, SWITCH, DEL1–DEL4, CLEANUP, DOCS, and F16 (`nlxnnqmyrplq`) on top (item 2's base); `notes/progress/I1.md` §5 |
| `zxvowpsnxmxw` / `ltpvvtrt` | this handoff's linear-history rule / this handoff + `tools/gcp/` (item 1's base) |
| `qytwklzupvts` | series U's FINAL change: fix pass after the reviews (docs, CI, shared row toolkit) |
| `sxrvrkknwrvx` | lane F: roots/baseline (144), CI cone check, docs, ledger closure |
| `ntzomkrxmlts` | integration M4: all rows, completeness corollaries, litmus runner |
| `lpmqylozunmx` / `pkowtyvszymk` / `mykvtyyrnypu` | integrations M3 / M2 / M1 |
| `uvsxwtovlovs` (47fc0756) | **U-base**: the tree before the rebuild, rebased onto `lean@origin` 5cb9df99; old proofs readable with `jj file show -r uvsxwtovlovs <path>` |

Series U was linearized on 2026-12-04: the history from U-base to the final change is one parent chain with no merge commits (the old merge commits are in the jj op log; change ids are unchanged; commit ids above U-base changed).

**Bookmarks:**

- `promising-csl` is still at U-base. Moving it to the final head is a decision for the plan (§4 item 8).
- `weak-archive` holds the pre-cut tree.
- `ws/{weak-w1..w4,spinlock,skills}` hold the uncommitted work of old workspaces.

**Workspaces:** `default` (`/home/bsdinis/dev/xv6iris`), `sail`, and `lane1`–`lane12` (`/home/bsdinis/dev/xv6iris-<name>`). All are clean, with empty working copies. lane3 is at item 2's head `qrlptoromytt` (item 3's base), not at item 3's head. Item 2 ran in lane1 (SWITCH, SPEC), lane4 (K) and lane5 (DOCS). Item 3 ran in lane5 (D), lane4 (G) and lane6 (DOCS); lane4's and lane6's VM trees are warm for item 3's head (lane5's built D on item 2's frozen set, so its class lemmas are item 2's). Items 5's and 6's stage-1 changes (the table above) are the working-copy parents of lane7 (item 5 TSO), lane1 (item 5 ROWS), lane8 (item 6 PROG) and lane9 (item 6 LABEL). Do new work in a fresh or lane workspace, never in `default`.

**jj invocation:**

```
export XDG_CONFIG_HOME=/home/bsdinis/dev/weak-memory/.xdgconfig
jj --config='revset-aliases."trunk()"="root()"' ...
```

`main@origin` is absent locally, hence the `trunk()` override.

**Builds:** never build locally for big targets.

- **The VM.** GCP project `gcp-jplu8a`, instance `rocq-builder-bsdinis` (us-central1-b, 96 cores, Spot, keep-awake ON, so it costs money while up), user `rocq` @ 104.197.79.153.
- **Remote trees.** `/mnt/rocq/trees/_home_bsdinis_dev_xv6iris-<ws>`; their caches are warm.
- **Helpers**, committed in **`tools/gcp/`**:
  - `vb.sh <ws> <lake targets>` (sync + build; prints errors and `VB EXIT n`);
  - `vlean.sh <ws> <file>`;
  - `vrun.sh <ws> '<cmd>'`;
  - `run-on-gcp` and `config.sh`, patched to exclude `.lake/`, `.jj/` and `.git/`.
- **New workspaces** need their VM tree seeded by `cp -a` of `.lake`, `model/Lean_RV64D/.lake` and `vendor/lean-sail/.lake` from a warm tree.

**Docs:**

| File | What |
|---|---|
| `Weak/README.md` | the layers and headline theorems |
| `notes/progress/U-final.md` | one-construct table, TCB, scope, losses, **follow-ups 1–25** |
| `notes/progress/U-plan.md` + `U-decisions.md` | the plan of record and decisions (Rev 3 deltas override) |
| `notes/progress/U-ledger.md` | the 359 old theorems; §13 maps each to its successor |
| `notes/progress/I1.md` | item 1: what it built, its chain, the deviations, the provisional owner decisions Q1–Q7 |
| `notes/progress/I2.md` | item 2: what it built, its chain, the trusted text old and new, the scratch checks tying them, the deviations, the provisional owner decisions Q1–Q10 |
| `notes/progress/I3.md` | item 3: what it built, its chain, the trusted text old and new (`Emit-E.patch`), the checks tying them (cmp, G1), the deviations, the provisional owner decisions Q1–Q12 |
| `notes/progress/U-G.md` (+ `U-G-verdicts.tsv`) | the litmus runner's results |
| other `notes/progress/*.md` | per-stage records |

## 3. Working rules (also in Claude memory)

- **Orchestrate, don't implement.** The main session plans, briefs, reviews, integrates and verifies. Sub-agents (Workflow) implement, each in its own jj workspace with its own VM tree.
- **Pacing.** Use the usage allowance fully but never get cut off mid-work.
  - Every lane keeps `/tmp/xv6iris-unify/<lane>/JOURNAL.md` (DONE / IN PROGRESS / NEXT / KEY FACTS).
  - Every lane checkpoints with `jj describe -m "WIP …"`.
  - On a usage warning: launch nothing new, stop workflows cleanly, write a status note.
- **Housekeeping.**
  - Scratch only in `/tmp/…`, never in `~`.
  - Never push or fetch.
  - Commit only when asked or as part of the agreed integration flow.
- **Acceptance for every lane:**
  - `vb.sh … Weak` green, `lint.sh` green, `audit.sh --weak` green;
  - no `sorry`/`axiom`/`native_decide`;
  - moved declarations keep their fully qualified names unless renaming is the task.
- **Integration flow.** History stays linear: no merge commits.
  - Lanes that touch the same files run in sequence, each on the previous lane's final change.
  - Parallel lanes are integrated by rebasing each onto the current head in turn (`jj rebase -s <lane root> -d <head>`), resolving conflicts in the rebased change (`Weak.lean`: the union of imports of existing modules).
  - Then build `Xv6 MachCSL Weak` + lint + both audits + `cone_weak.sh` at the tip, and check that `jj log -r 'merges() & <base>::@'` is empty.

## 4. THE AGREED PLAN (owner-approved 2026-12-04), in order

Items 1–4 touch the same files, so run them in sequence. Items 5 and 6 can run alongside. Item 6a (the pointer rows, from item 1) follows item 6. Item 7 runs last (owner: "do whatever"; last avoids renaming files that 1–4 delete). Item 8 is final.

**1. No-Sail-error through adequacy** (owner's idea; follow-ups 10, 13, 2, 16 and the mpPtr loss). **DONE 2026-12-04:** `notes/progress/I1.md` (what was built, the chain, every deviation).

- **Delivered.**
  - The wp's postcondition is the stop condition `notErr`: the wp is false at a Sail error node unless the hart's invariant is already vacuous there (`doomed`).
  - `sail_adequacy` exports `notErr`; `_g`, `_pi` and `_textF` and the row wrappers export `NoHavocRun`.
  - `SailForbidden := outcome ∧ NoHavoc`, over VALID runs, is proved by every row from its existing logic proof.
  - `RefForbidden := RefForbiddenValid ∧ RefNoHavoc`.
  - `NoErrF`, `NoErrFP` and seven of the eight covers are deleted. `covS` stays: an adequacy-style `InScope` discharge would need new prefix-completeness machinery and a scope conjunct in every row (I1.md §1). F16 then added a phased cover `CoverO`/`covO` (CplScope §5) for addrpo; its duplication of `cover_aux`/`cover_labels` is left for item 4 (I1.md §6.3).
- **Deviations** (I1.md §6.1).
  - Stuckness stays `MaybeStuck`: `NotStuck` is unprovable for a wp stated for every final log.
  - The `doomed` waiver.
  - The expected gains below (addrpo, mpPtr) were NOT delivered: see item 6a.
- **Lane F16** (follow-up 16) LANDED, as the last change of the chain: `ref_addrpo_valid : RefForbiddenValid addrpo O_addrpo` with no `InScope` hypothesis (the outcome-pinned scope, `CplScope.lean` §5: `inScopeO_of_scope`, since item 2 `inScopeOP_of_scope` at every policy), replacing the root `ref_addrpo_valid_inScope`. addrpo's havoc half still waits for item 6a.
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

- Make the weakest precondition false at a Sail error node: error nodes have no `hstep` successor, so this is the usual "not stuck" requirement.
- `sail_adequacy` exports `NoHavoc`: no hart of a valid run is ever at an error node.
- Redefine `SailForbidden := forbidden-outcome ∧ NoHavoc`, proved by each row's existing logic proof.
- Delete `NoErrF`, `NoErrFP` and the **eight cover constructions** (SailKCover / SailKCoverL / SailKCoverMp / row covers / `covS` …).
  - **Keep at most one** if C4's spec-side scope discharge (`InScope` for every `RvwmoExec`, `CplScope.covS`) still needs it. First check whether that discharge can also come from an adequacy-style argument.
- **Expected gains:**
  - addrpo gets its full verdict: in valid runs the pointer is a value actually written, so no junk-pointer branch arises.
  - mpPtr becomes provable with `sail_adequacy_pi` (byte protocol), which already exists in `SailLAdeqPi.lean`.

**2. One reservation story** (follow-ups 4, 11, 18). **DONE 2026-12-05:** `notes/progress/I2.md` (what was built, the chain, the trusted text and the scratch checks, every deviation).

- **Delivered.**
  - The SC's reservation check is an ordinary parameter, the policy `Pr : BitVec 64 → Bool`, of the emission (`bndStepP`/`hnodeStepP`/`hstepP`/`pstepV2P`, written out once, without macros), the kit (`<class>_classP`), the logic (the hart world's field `HW.Pr`; `wp Pr`; every adequacy theorem at `{Pr}`) and every verdict (`SailForbidden Pr`, `NoHavoc Pr`, `RefForbiddenValid Pr`, `RefNoHavoc Pr`, `RefForbidden Pr`).
  - Every row, the LR/SC rows included, is stated for every policy: `sail_<row> (Pr : BitVec 64 → Bool)`, `ref_<row> (Pr)`. At `Pr := xv6_resv_matches` each verdict is the old one (scratch checks, I2.md §9), so the new headlines imply the old ones.
  - Deleted: 35 twin pairs, the 42 `kfix%` copies, 15 bridges and 4 commands (96 items; none added). Weak Lean: −290 lines net.
  - The SC-free non-vacuity witnesses hold at every policy.
  - The root `riscvStepP_opaque` ties the verdicts' `riscvStepP` (the `subst_cone%` copy) to the model. Lint checks that no other root reaches the hook and that every `sail_`/`ref_` root binds the policy and uses it.
- **Deviations** (I2.md §6.1).
  - No fixed-hook form survives as an `abbrev` (Q3).
  - The LR/SC witnesses stay at one chosen policy each; lrScSc's (at `fun _ => false`) shows only that its valid runs exist, not its outcome half (Q4).
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record. The SC's reservation check is a platform hook; in our model it is the opaque `xv6_resv_matches`.

- Make the hook an ordinary **parameter** of the emission and of everything above it, including the logic.
- Each fixed-hook form becomes an `abbrev` of the parametrised form at `xv6_resv_matches` (or disappears).
- Remove the ~33 twin pairs, the `kfix%`-generated copies and the `_opaque`/`.fix`/`.toP` bridges.
- The LR/SC rows (and all rows) are stated **for every reservation policy P**.

**3. One emission definition: keep `Emit`** (owner: keep Emit because it comes from the documentation; follow-ups 5, 6, 12, 17). **DONE 2026-12-09:** `notes/progress/I3.md` (what was built, the chain, the trusted text and the checks tying it to the old, every deviation).

- **Delivered.**
  - Emit's six exclusive-access guards are written once, as functions of a new Emit §3 (TRUSTED; the text is the patch `Emit-E.patch`, quoted in I3.md §8): `lrscGuard` (A-EXAL, both clauses; at an SC also A-SC), `amoRdGuard` (A-AMO-rd), `amoWrGuard` (A-AMO), `amoWbGuard` (A-AMO-wb), and A-AMO-adj's state `SailS0.amoBusy` (moved from the walker, FQN kept; `amoAdj` is over it). `ramRead`/`ramWrite`/`bndStepP` call them; the walker `wkX` evaluates the same functions (all but `amoWbGuard`: it never steps the boundary), so A-EXAL is now checked by the walker.
  - The meaning is unchanged: the committed `EmitP.*_iff` lemmas, a byte `cmp` (Emit.lean = item 2's + exactly the patch) and the scratch check G1 (`OldEmit.pstepV2P = pstepV2P`), outputs quoted with change ids (I3.md §9).
  - `walk_run` takes no `ExOkL` hypothesis and replays a memory-level SC failure; `ExOkL` and what only it used are deleted (10 declarations).
  - ONE instruction dispatch: `Cor.kstepU` (CplStep.lean, statement unchanged), below the logic, one constructor split reaching all 44 class lemmas, with the new FENCE.TSO arm (reachable by the scope check and the run builder); the width/operation splits are SailKStepI's per-form lemmas, which SailLLeaf's leaves also call. `KStepI`, `kstepI_sound`, `KSide` and SailLLeaf's `load_class`/`store_class`/`br_class`/`itypeV`/`shiftV`/`rtypeV`/`btypeC` are deleted (10 declarations).
  - ONE class build (7 of the 38 frozen modules edited, every frozen byte final before it); 143 roots, no root statement changed, the audit baseline not regenerated, 548 `bv_decide` certificates (as before); the oracle rerun over the new walker changed no verdict.
- **Deviations** (I3.md §6.1).
  - The GUARDS are factored, not "arms and guards": labels and channel updates stay written in Emit and in `wkX`, tied by `walk_inv_step`/`walk_run` (no closures in the trusted text; Q1).
  - A-SC has no function of its own: it is `lrscGuard`'s `amoWr` conjunct (the LR and SC conditions were identical; Q2).
  - A-AMO-adj is shared in its state only (`amoBusy`); its label side (`amoQuiet`) stays mirrored by which walker arms test `amoBusy`, checked by `walk_run`.
  - Follow-up 17's fixed-width leaves (`wp_sw`/`wp_lw`/`wp_addi`) are not done and no agreed item owns them (Q9; owner question in §5).
  - `SailL.alu_class` keeps its 5-arm constructor split, for row-cone minimality.
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

- Factor Emit's exclusive-access arms and guards into shared functions: A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL (both clauses).
- Emit's `ramRead`/`ramWrite` and the walker `wkX` **both call** those functions, so the guards are written once and cannot drift. Today A-EXAL is missing from `wkX` and A-AMO-adj is written twice.
- `walk_run` then needs no `ExOkL` hypothesis.
- Emit stays THE definition; the walker remains the computable proof device tied to it by `walk_inv_step`/`progRun_walk`/`walk_run`.
- Also unify the two instruction dispatchers (`KStepI`/`kstepI_sound` vs `kstepU`), adding the AMO/LR/SC/FENCE.TSO arms.

**4. Remaining duplicates** (follow-ups 14, 15, 19, 20, 22, 9):

- one adequacy theorem (escape + byte protocol), with `_text`/`_textF`/`_g` as instances;
- one row toolkit (the rest of the copied helpers in RowH/RowA/RowD/SailLHart);
- one notion of "hart done" (`doneL` vs `ranL`);
- one load-post function (`loadRun`/`loadRunV`, `readView`/`readViewV`);
- dead code (1,520 unreachable Weak declarations by a union cone walk; spot-check before deleting).

**5. Close the ledger with the litmus runner** (owner: "oracle == litmus"; follow-up 8).

- Run `SailOracle` on the 7 extra forbidden tests of Q7 (mix26a/b/c/dNot/h/i, disjLists) and the 17 allowed tests listed in U-ledger §13, plus their dependents.
- Record each result as its successor in the ledger.
- Present whatever still has no successor to the owner for sign-off.
- Also prove or replace `splitTso` (follow-up 7).

**6. The trap path and rule 13** (follow-up 3).

- Our spec reads rule 13 as the formal appendix does (`[R];addr;[M];po;[W]`, memory operations only, owner ruling [OWN.P6]). The promise machine **agrees** with the spec.
- Both allow a load-buffering cycle through a trap handler that only the manual's *literal* prose ("an instruction m") forbids. This is **not** a machine bug.
- The task is to decide which reading xv6 needs:
  - Build the concrete example: hart 0 does `r1 = load x; load [r1]` (faults when r1 = 1; the handler stores y = 1); hart 1 does `load y; fence; store x = 1`.
  - Check the literal-reading consequence.
  - If the literal reading is needed, revisit [OWN.P6]: give a faulting instruction an event in the spec, and a matching ordering in the machine.

**6a. Pointer rows** (item 1's follow-up; provisional decision Q4, §5). These are addrpo's full verdict and mpPtr, which item 1 did not deliver.

- First, the walker arms for the trap path, device reads and split/misaligned accesses (plan Q13 (a), lane A1c; U-final §8 item 2). Sequence them with item 6, which studies the trap path.
- **addrpo.** `NoHavoc addrpo` needs the trap path of the dereference of `y`'s initial 0. That gives `sail_addrpo` and `ref_addrpo`.
  - Decide here whether addrpo becomes plan Q14's `Y := locW` variant (`{ addrpo with mem := ini locY locW 4 }`). The variant removes the pointer-0 branch; addrpo then has mpPtr's obstacle.
- **mpPtr.** Its wp is provable since item 1. Its escape must be refuted at the run level, using the arms above. Then `sail_adequacy_pi`'s byte protocol gives the pointer domain, with `_pi`'s conditional `NoHavocRun` as the hook.

**7. Renaming and restructuring** (owner: no versions or stages in names; the machine is called **`PromiseMach`**).

- One directory and namespace per layer:
  - `Weak/Program` (`SEnc`→`Encode`, `SProg`→`Program`, `SAsm`→`Asm`, `SLitmus`→`Litmus`);
  - `Weak/Emit` (`pstepV2P`→`Emit.step`, which already takes the reservation policy since item 2, `v2Roles`→`roles`);
  - `Weak/Walk` (`wkX`→`walk`, `SailS0WalkX`→`Walker`, `SailS0bWalk`→`Stepper`, `SailCyc`/`SailKCut`→`Cycle`);
  - `Weak/Instr` (`SailK<Class>`→`Instr.Load/Store/Alu/Branch/Jal/Lui/Fence/FenceTso/Lr/Sc/Amo`, `KStepP`→`InstrStep`);
  - `Weak/PromiseMach` (`Machine`→`PromiseMach.Step`, `.Inval`, `.Wf`, `.PromisesFirst`, `.Solo`, `.Fetch`);
  - `Weak/Spec` (`Ref`→`Rvwmo`, `RefStream`→`Streams`, `RefSail`→`SailStreams`);
  - `Weak/Complete` (`Cpl*`);
  - `Weak/Logic` (`SailL*`);
  - `Weak/Litmus` (rows grouped by phenomenon, not by lane; `sail_<row>`→`<row>_forbidden`, `ref_<row>`→`<row>_rvwmo`; the runner `SailOracle`→a `Litmus` runner driver).
- Drop the leftover namespaces `Cmp`, `HL`, `PF`, `Mach`, `Cor`, `EmitP`, `SailS0`, `SailS0b` and `Weak.Prom`.
- **Process:** produce the full old→new name map and **show it to the owner** before applying. Then one scripted pass: rename, regenerate roots/baseline/docs from the map, build + lint + audits + cone check.
- Add a lint rejecting version or stage tokens in identifiers and file names (`V2`, `S0`, `S0b`, `U0`, lane letters).
- Move process history (stages, lanes, plan sections) out of code comments into `notes/progress/`; keep design rationale and model citations.

**8. Housekeeping:**

- a cold build (follow-up 24);
- decide the CI cost of the weak tier (follow-up 25);
- move `promising-csl` to the final head (ask the owner);
- forget the lane workspaces and delete their VM trees after the last item is integrated (lane3/sail/default stay);
- consider turning off keep-awake on the VM;
- delete `/tmp/xv6iris-*`.

## 5. Open questions for the owner

**Item 1's questions, punted 2026-12-04.** Item 1 went ahead on the PROVISIONAL defaults below, each open for owner review. `notes/progress/I1.md` §7 gives the context for each: the facts, the options, and what a different ruling would cost.

- **Q1, HAVOC-PROM.** `NoHavoc` is about VALID runs (the plan's wording).
  - A run in which a hart reaches a Sail error with its own promise outstanding is not valid, so it is not covered. That is recorded as open.
  - `NoErrF` and the covers are deleted (recoverable from jj history).
  - Ruling HAVOC-PROM in would make `NoErrF` a third conjunct again and drop item 1's deletion changes.
- **Q2.** Stuckness stays `MaybeStuck`, and the wp at an error node is false unless the hart's invariant is already vacuous (`doomed`). `sail_adequacy` exports `notErr`, not `NoHavoc` (informational).
- **Q3.** Option A: `RefForbidden := RefForbiddenValid ∧ RefNoHavoc`. `refForbidden_of` needs `InScope` of every execution.
- **Q4.** `sail_addrpo_valid` stays and mpPtr stays a loss. The pointer rows (§4 item 6a) come after the A1c walker arms, sequenced with item 6; the `Y := locW` variant is decided there.
- **Q5.** Lane F16 runs as the last lane of item 1 and is dropped if it fails. (It ran and landed: `ref_addrpo_valid`, I1.md Q5.)
- **Q6.** Accept and disclose two things until item 2: the ∀P LR/SC regression (no LR/SC statement is `∀ P`), and mixSca's unwitnessed valid runs. **Item 2 closed the regression** (every verdict is `∀ Pr`); mixSca's unwitnessed valid runs stay disclosed, and so does lrScSc's outcome-free witness (item 2's Q4).
- **Q7.** SWITCH's change description and I1.md §7 quote the five verdict definitions verbatim for sign-off. An audit statement fingerprint is a follow-up. (Item 2 changed the five definitions again: I2.md §8, its Q2.)

**Item 2's questions, punted 2026-12-04.** Item 2 went ahead on the PROVISIONAL defaults below, each open for owner review. `notes/progress/I2.md` §7 gives the context for each, and what a different ruling would cost.

- **Q1.** The policy is the FIRST parameter of each verdict definition and every row binds it (`sail_<row> (Pr) : SailForbidden Pr …`), not a `∀ Pr` hidden inside the definitions.
- **Q2.** Sign-off on the trusted text is pending: the five verdict definitions at `Pr`; `RvwmoExecP`/`ExecRanP`/`MachRanP` in place of the fixed forms; the macro-free emission; `riscvStepP Pr` (the `subst_cone%` copy) as a trusted-base item (I2.md §8). The trusted Emit header was stale between SWITCH and K (I2.md §10).
- **Q3.** The fixed-hook forms are deleted, with no `abbrev`.
- **Q4.** SC-free witnesses at every policy; the LR/SC witnesses at one chosen policy each (lrScSc's shows only that its valid runs exist). LR/SC non-vacuity at every policy, lrScSc at `fun _ => true` and a mixSca witness are follow-ups.
- **Q5.** `cyHead`, `riscvStep_split`, `cyHeadP_opaque` and `pstepV2_shape` are deleted; `riscvStepP_opaque` is kept, as a ROOT.
- **Q6.** `xv6_resv_is_valid` stays the model's opaque, pinned per root.
- **Q7.** Names are kept (the P-suffixed survivors; PInv's `pstepV2_*` inversions); the binder is `Pr` (`P` below the logic), its type `BitVec 64 → Bool` written out. Item 7 renames.
- **Q8.** Both lint checks are added (the hook guard, the policy binder).
- **Q9.** No SailKAmo split.
- **Q10.** The comment rule covers item 2's tokens only; its script stays outside the repo.

**Item 3's questions, punted 2026-12-08.** Item 3 went ahead on the plan's SAFE DEFAULTS below, each provisional, open for owner review. `notes/progress/I3.md` §7 gives the context for each, and what a different ruling would cost (a ruling that changes Emit's text costs a new patch, a fresh `cmp` and G1, and one class build).

- **Q1.** Shared GUARD functions, one per exclusive sub-arm, not "arm" functions that also build the label and the next channel (a deviation from "arms and guards").
- **Q2.** One `lrscGuard` for LR and SC (A-EXAL both clauses; A-SC is its `amoWr` conjunct), not separate A-SC/A-EXAL functions.
- **Q3.** `amoBusy` keeps its FQN `Weak.Prom.SailS0.amoBusy`, declared in Emit as `def SailS0.amoBusy`; item 7 renames.
- **Q4.** A-AMO-wb is factored too, as `abbrev amoWbGuard old := old ≠ []`, though no walker arm calls it.
- **Q5.** The meaning check is the scratch G1 plus the byte `cmp` (outputs quoted with change ids) plus the committed `EmitP.*_iff` lemmas; G1 is not committed.
- **Q6.** Sign-off on the trusted Emit text (`Emit-E.patch`, E1-E7 and E9; E8 dropped) is pending, with I1 Q7 and I2 Q2; the patch is quoted verbatim with its sha256 (I3.md §8).
- **Q7.** No per-SC outcome in the run builder (`instsI`) yet: recorded as I2 Q4's follow-up, now an above-the-frozen-set change.
- **Q8.** FENCE.TSO is reachable by the scope check and the run builder, not only a dispatch arm.
- **Q9.** The fixed-width leaves `wp_sw`/`wp_lw`/`wp_addi` are unchanged (U-final §8 item 17 PARTLY RESOLVED).
- **Q10.** THE dispatch `Cor.kstepU` stays in CplStep.lean, moved below the logic; the per-form split is in SailKStepI.lean.
- **Q11.** No lint rule that `wkX` tests the channel only through Emit's guards: a structural grep in lane G's acceptance, and `walk_inv_step`/`walk_run` pin it semantically.
- **Q12.** No riders on the one class build (no SailKAmo split, none of item 4's frozen-set deletions).

**Open owner question (from item 3): follow-up 17's fixed-width leaves (`wp_sw`/`wp_lw`/`wp_addi`): no agreed item owns them; proposed: add them to item 4** (one-line instances of `wp_store`/`wp_load`/`wp_alu`, or deleted with their 95 row sites (`iapply`) re-pointed; as instances they would grow row cones). Item 3 cites follow-up 17 but did only its dispatcher half; item 4's agreed list (follow-ups 14, 15, 19, 20, 22, 9) does not include it.

**Not blocking item 4:**

- Item 6's decision (rule 13 reading).
- Sign-off on whatever the litmus runner cannot close in item 5.
- Item 7's name map, before it is applied.
- Moving `promising-csl`.

## 6. How to resume

1. Read this file, `Weak/README.md`, `notes/progress/U-final.md` §2–§8, `notes/progress/I1.md`, `notes/progress/I2.md` and `notes/progress/I3.md`.
2. Create a workspace for the next item (item 4) from the CURRENT HEAD of the linear chain. Do not use `ltpvvtrt`, `nlxnnqmyrplq` or `qrlptoromytt`: those are items 1's, 2's and 3's bases.
   - The head is the head of the LINEAR CHAIN: item 3's DOCS change `vymywzlsnsvs` (on G `wssxqoskzpvt`), or the last integrated change on top of it if a later item has landed. `jj log -r '::vymywzlsnsvs & zxvowpsnxmxw::'` shows the chain up to it.
   - `jj log -r 'zxvowpsnxmxw::'` has other heads too: items 5's and 6's stage-1 changes on `qrlptoromytt` (§2), not integrated. They are not the head.
   - `jj workspace add --name i4 -r <head> ../xv6iris-i4`.
   - Seed its VM tree from a warm tree that built the head (lane4 or lane6: `_home_bsdinis_dev_xv6iris-lane4`).
3. Write the item-4 brief: plan item 4 above, the relevant U-final follow-ups (14, 15, 19, 20, 22, 9; and 17's fixed-width leaves if the owner adds them, §5), item 3's notes (I3.md §11: the `import Weak.Prom.SailKStepI` lines the plan found unneeded, `amoPend` next to `amoBusy`, the covers' merge over THE dispatch, `rdOf`; the frozen-set deletions to batch before ONE class build, Q12), and the acceptance rules in §3 (lint runs item 2's hook guard and policy-binder check). If item 4 edits a frozen module (the 38 the class lemmas import, I3.md §10), follow items 2's and 3's method: every frozen edit before ONE class build, a gate, the probe first, a sha256 record. Run it as a Workflow lane: design → implement → adversarial review. Integrate, verify, then go on to the next item.
