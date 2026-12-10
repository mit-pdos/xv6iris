# HANDOFF: the weak-memory tier rebuilt on RISC-V/Sail (series U), and the agreed next plan

Written 2026-12-04 to clear context; updated after items 1-7 of the plan (§4; items 3, 5 and 6 finished 2026-12-09, items 4 and 7 on 2026-12-10) and the owner's addition mpCheck (§4 "Owner's additions", 2026-12-10), then item 8, the last item (2026-12-10; the plan is done, its owner decisions are open: §5), and the owner's follow-up on mpCheck, hart 0 covered (2026-12-10). Start here, then read `Weak/README.md`, `notes/progress/U-final.md`, `notes/progress/I1.md`, `notes/progress/I2.md`, `notes/progress/I3.md`, `notes/progress/I4.md`, `notes/progress/I5.md`, `notes/progress/I6.md`, `notes/progress/I7.md`, `notes/progress/mpCheck.md` and `notes/progress/I8.md`.

## 1. State in one paragraph

`Weak/` now proves RVWMO results about RISC-V programs **through the Sail model only**. In outline:

- **Programs** are lists of the Sail model's own `instruction` values.
- **Their behaviour** is the Sail model's, as memory-event label streams (`Weak/Emit/Step.lean`, `Emit.step Pr`, at a reservation policy `Pr`: the SC's platform hook).
- **Those streams run on the promise machine** (`Weak/PromiseMach/Step.lean`), which is the proof vehicle.
- **The spec** is the axiomatic RVWMO model `Spec.rvwmoRef`, over executions built from the same streams.
- **One theorem**, `Complete.rvwmo_complete` (Sail-free), says every RVWMO-consistent execution is a run of the machine.
- **One program logic** (`Weak/Logic`) proves 42 litmus "forbidden" verdicts on Sail binaries (`<row>_forbidden`, grouped by phenomenon in `Weak/Litmus`; the owner's addition `mpCheck_forbidden` included). Through completeness 40 of them become RVWMO verdicts (`<row>_rvwmo`; not mixSca's, not mpCheck's). Since item 2 every verdict is stated for every reservation policy.
- **Non-vacuity:** witnesses exist for 39 programs (mpCheck's included), plus 3 allowed witnesses.
- **The litmus runner** (`Weak/Litmus/Runner.lean`, a driver and not a proof) checks the spec against herd on 4,068 official tests, and decides the 61 ledger rows that have no theorem (item 5, `notes/progress/I5-verdicts.tsv`).

- **Names** (item 7): nine layers, `Weak/<Layer>` and `Weak.<Layer>` (Program, Emit, Walk, Instr, PromiseMach, Spec, Complete, Logic, Litmus); no stage, lane or version token in a name or path (the `stage` lint). The records below and in `notes/progress/` use their own time's names; `notes/progress/I7-names.tsv` maps them.

The small litmus ISA, `litStep`, the Core logic, track (a), `Cmp*`, Mini, `LitProg` and the extra assemblers are deleted (bookmark `weak-archive`).

Series U's final change is **`qytwklzupvts`** (commit 01512c0a047a). On it the following were verified:

- `lake build Xv6 MachCSL Weak` green (2,883 jobs);
- `tools/ci/lint.sh` green (144 Weak roots);
- `audit.sh` and `audit.sh --weak` green (0 `sorryAx`, 548 counted `bv_decide` certificates);
- `tools/ci/cone_weak.sh` green (`Ref.rvwmo_complete` has no Sail constant).

**Item 1** of the plan (§4: no Sail error through adequacy) is integrated on top of it, as one linear chain from `zxvowpsnxmxw` to its DOCS change `xlwkrlkxtqkk` and the F16 change on top (`notes/progress/I1.md` §5). Its head passes the same checks. There are still 144 Weak roots, but the set changed: `Ref.rvwmo_complete_ends`, `rvwmo_noHavoc_of_sail` and `Prog.NoHavoc.ever` were added; `SailK.mpFF_noErrF`, `SailL.lbLrsc_noErrFP` and `SailL.lrScSc_noErrFP` were removed; F16 replaced `Prog.ref_addrpo_valid_inScope` by `Prog.ref_addrpo_valid`.

**Item 2** of the plan (§4: one reservation story) is integrated on top of item 1, as one linear chain of four changes from `nlxnnqmyrplq`: SWITCH `qsvrvwklpulv`, SPEC `ylkmqtumyttk`, K `trmluukrnvxz`, DOCS `qrlptoromytt` (`notes/progress/I2.md` §5). The SC's reservation hook is an ordinary parameter, the policy `Pr : BitVec 64 → Bool`, from the emission (`pstepV2P Pr`) through the logic (`HW.Pr`, `wp Pr`) to every verdict (`sail_<row> (Pr)`, `ref_<row> (Pr)`); the fixed-hook twins are deleted. Its head passes the same checks. There are 143 Weak roots: `rvwmo_complete_sail` and `rvwmo_forbid_of_sail` were removed and the model tie `riscvStepP_opaque` added; only the tie reaches the hook `xv6_resv_matches`, which lint checks.

**Item 3** of the plan (§4: one emission definition) is integrated on top of item 2, as one linear chain of three changes from `qrlptoromytt`: D `vpxyrollqwuq`, G `wssxqoskzpvt`, DOCS `vymywzlsnsvs` (`notes/progress/I3.md` §5). Emit's six exclusive-access guards are functions of Emit §3 (`lrscGuard`, `amoRdGuard`, `amoWrGuard`, `amoWbGuard`, and A-AMO-adj's state `SailS0.amoBusy`), which the walker `wkX` evaluates, so `walk_run` takes nothing from the instance (`ExOkL` deleted); `Cor.kstepU` is THE instruction dispatch, below the logic, with a FENCE.TSO arm, over SailKStepI's per-form lemmas (`KStepI`/`kstepI_sound` deleted). The emission's meaning is unchanged (`I3.md` §9: the committed `EmitP.*_iff` lemmas, a byte `cmp` against item 2's Emit.lean plus the trusted patch, and a scratch equality of the old and new `pstepV2P`). Its head passes the same checks, with the same 143 roots, no root statement changed and the audit baseline not regenerated; `delgrep: 102 files, 256 tokens, 0 code hit(s)`.

**Item 5** of the plan (§4: close the ledger with the litmus runner) is integrated on top of item 3, as one linear chain of three changes from `vymywzlsnsvs`: TSO `pysxnysrzoxp`, ROWS `xnmmyvyzrvzk`, DOCS `pwqksytmzzzk` (`notes/progress/I5.md` §2). It changes the litmus runner only (a driver, not imported by `Weak`) and the docs: the oracle walks FENCE.TSO with the bare walker (`splitTso` deleted, follow-up 7), and its new `ledger` mode runs U-base's programs, as the model's instructions, under U-base's conditions, so the 61 U-ledger entries that had neither a successor nor a run oracle row are oracle rows (9 at spec level only), each validated by a no-cut, a byte-wise and a seeded rerun; the full corpus rerun r3 equals r2 on all 4,068 tests. The owner's sign-off list is U-ledger §13.6 (§5 below). Its head passes the same checks, with the same 143 roots and the audit baseline unchanged; `delgrep: 102 files, 257 tokens, 0 code hit(s)`.

**Item 6** of the plan (§4: the trap path and rule 13) is integrated on top of item 5, as one linear chain of four changes from `pwqksytmzzzk`: LABEL `orwsqltmpmmu`, PROG `lxmvrnzqnuyz`, KERNEL `otunlyrsnynp`, DOCS `ytwzoxnqqrnx` (`notes/progress/I6.md` §5; written on item 3's head beside item 5's chain, then rebased onto item 5's DOCS). [OWN.P6] is kept (a PROVISIONAL default; xv6 is assessed, not proved, not to need the literal reading). Its consequences are proved over two Sail programs (`Prog.Lit.trapLb`, `Prog.Lit.trapOota`; closed runs walked by the kernel at every reservation policy, `CplClosed.lean`) and on fixed label streams (`RefTrap.lean`): the `_allowed` theorems are TRIPWIRES, not allowed verdicts, and the literal twins are forbidden. No existing trusted text changed, and no file of the litmus runner's import closure (`drv_closure.py`: item 5's run evidence stands). There are 155 Weak roots (143 + 12); lint's binder check covers 86; `delgrep: 105 files, 257 tokens, 0 code hit(s)`.

**Item 4** of the plan (§4: the remaining duplicates and dead code) is integrated on top of item 6, as one linear chain of twelve changes from `ytwzoxnqqrnx`: CI `kwzztrxxruoy`, M-ADEQ `suonunwxrwzs`, M-LEAF `lprmwkpullks`, M-COVER `nruqnmznxrso`, M-ROW `nmmqlukuroys`, DEAD-REF `kmtstvmqukrm`, DEAD-CPL `zstwllnvpllm`, DEAD-SAIL `mwmsywtzzwns`, FZ `onpwxzzmotrq`, DEAD-W1 `xmyuuonorpon`, IMPORTS `mkyszmunnunw`, DOCS `yxzvxplktzyu` (`notes/progress/I4.md` §5; designed on item 3's head, cut and integrated on item 6's). Seven duplicates are each ONE construct: THE escape adequacy `sail_adequacy_pi` (`_g` its instance; SailLAdeqPi.lean deleted), the row toolkit SailLHart §3, ONE run-level read `loadRunV` in the trusted Machine.lean (`loadRun` moved to MachInval), ONE cover construction (SailKCover's phased `CoverO`), the fixed-width leaves as instances, `obsL0_nsL` and `Cor.loadLike_sil` gone. "Hart done" (`doneL`/`ranL`) and `readView`/`readViewV` are recorded deviations. The new weak dead-code report (`tools/ci/reports.sh --weak`, CI step `reports-weak`) found 205 unreached declarations; 126 were deleted after a spot-check, the evidence the trusted headers cite was kept. One class build; no root statement changed (a scratch statement fingerprint, I4.md §9); the audit baseline not regenerated; 155 roots; `delgrep: 104 files, 270 tokens, 0 code hit(s)`; `cone_weak.sh` `consts=6519`.

**Item 7** of the plan (§4: renaming and restructuring) is integrated on top of item 4, as one linear chain of eleven changes from `yxzvxplktzyu`: HIST-1 `lsknsuylwpon`, HIST-2 `ukltnzxxovpm`, HIST-3 `mrktysxyvnmp`, HIST-4 `yzzprlloxuoz`, HIST-5 `zzquzyvxyxuo`, HIST-6 `zwkzsxvqznks`, R `xkoxlomoqnzk`, LINT `rutzmlwxvmvn`, REGROUP `mpstqwoqtklk`, CSRR `pzltnnkmmyrm`, DOCS `okttrsunslrr` (`notes/progress/I7.md` §2). Every module of `Weak/Prom/` moved into nine layer directories and namespaces (`Weak/<Layer>`, `Weak.<Layer>`: 90 files → 97 paths); 3149 declarations renamed from ONE generated map (the owner saw it and punted; `notes/progress/I7-names.tsv`): `pstepV2P` → `Emit.step`, `wkX` → `Walk.walk`, `Machine` → `PromiseMach/Step`, `sail_<row>` → `<row>_forbidden`, `ref_<row>` → `<row>_rvwmo`, item 2's `P` dropped (16 of those names were used before by constructs items 2-3 deleted: `I7.md` "Reused names"); the row theorems grouped by phenomenon (`Weak/Litmus/<Phenomenon>.lean`, FQNs kept; item 6's trap leaves stay in `Complete/Closed`); the `stage` lint; the process history moved out of the comments into `notes/progress/I7-history-*.md`; `csrr` encoded once. Names changed and nothing else: every recorded use resolves to the map of its target, every constant's fingerprint is equal modulo the map, the 812 trusted constants' exact text too, the audit and the cone equal modulo the map (`I7.md` §4-§5). 155 roots (renamed, no statement changed); the baseline mapped in place; `delgrep: 111 files, 466 tokens, 0 code hit(s)`; `cone_weak.sh` `consts=6519`.

**The owner's addition mpCheck** (§4 "Owner's additions") is integrated on top of item 7, as one linear chain of five changes from `okttrsunslrr`: LEAFN `nppknmrvqyqw`, CTRL `kxvytrvpzltz`, PROG `okxsnxsskszk`, ROW `nkqnxquwlszx`, DOCS `tmqzzwppxlos` (`notes/progress/mpCheck.md` §2). `Program.Lit.mpCheck` is mpFF whose reader checks what it read and runs an illegal instruction if the flag is set and the data differs; `Litmus.mpCheck_forbidden (Pr)`: HART 1 never fetches that instruction and enters no trap, and `NoHavoc` (no `_rvwmo`: the trap path is outside the scope cover); since the follow-up below, NO HART (0 or 1) does. New reusable layers: the invariant with labels `ΨN` (`Logic/LeafN`), RVWMO rule 11 along a solo run (`Walk/Ctrl`), the escape helpers `frozen_below`/`noHavocRun_ofS` (`Logic/Escape`). No existing proof or trusted text edited, no class build. 157 roots (+`mpCheck_forbidden`, `mpCheck_mach`); lint's binder check covers 87; `delgrep: 116 files, 466 tokens, 0 code hit(s)`. The litmus runner's two new hand rows: `mpCheck(true) row=Always … stops=1` (the trap stop is reached by no consistent execution) and the fence-free positive control `mpCheckNoF(true) row=stop-reachable(trap)` (the check fires).

**Item 8** of the plan (§4: housekeeping), the LAST item, is integrated on top of mpCheck, as one linear chain of two changes from `tmqzzwppxlos`: FIX `xyqxxtuzmkuw`, DOCS `myqvmwsxytys` (`notes/progress/I8.md` §1; THE final head). FIX (cut on item 7's head, rebased onto mpCheck's DOCS without conflict) removed the old module names item 7's R review left in comments and CI data, and merged three duplicates (`uniTvs` into `PromiseMach.tvsAt`, the alias `src_of_val` into `src_msg`, `bit_cases'` into `Instr.bit_cases`); no root statement and no code of a trusted declaration changed. **A cold build** (follow-up 24): every build output of lane4's VM tree wiped (all packages), then `vb.sh lane4 Xv6 MachCSL Weak`: `Build completed successfully (2898 jobs)`, `VB EXIT 0 ELAPSED 728s` (96 cores; `Instr.Amo` 451 s, the critical path). **Item 5's cited runs E1-E8, r3 included, rerun at the head**: every verdict matches item 5's recorded outputs (E1/E2 `only=fence.tso` = tsoA = tsoB = the TSV, 86 tests; E3-E6b the smoke run and the four ledger runs line for line modulo `ms=`, the committed `I5-verdicts.tsv` reproduced byte for byte; E7 `rows` item 5's 20 lines, plus mpCheck's two rows as recorded; E8 r3 = r2 = item 5's r3 on all 4,068 tests, info strings included; `I8.md` §4). **The final acceptance** at the head: `lint.sh` all lints passed (3026 files; `delgrep: 116 files, 466 tokens, 0 code hit(s)`; 157 Weak roots; 87 binder roots), `audit.sh --weak` PASS (20007 declarations, 0 `sorryAx`, 548 certificates; baseline unchanged), `audit.sh` PASS (89085, 488), `cone_weak.sh` `consts=6519` PASS, `reports.sh --weak` 79 unreached (`dead.tsv` = mpCheck's), the runner typechecks, its `rows` mode gives mpCheck's two rows as recorded. **The owner's answers** to item 8's questions (2026-12-10, §5 "Item 8's questions"), all executed and recorded in the change on top, `ztoykktwlnok`: the CI cost (follow-up 25) — no preference, so the weak tier stays in CI as is; `promising-csl` moved to `ztoykktwlnok`; the lane workspaces lane1, lane2, lane4–lane18 forgotten and deleted with their VM trees (lane3's VM tree re-seeded from lane4's cold build first); keep-awake stays set; the `/tmp/xv6iris-*` scratch and `/mnt/rocq/i5` deleted (the VM's provisioning script, kept from `/tmp/xv6iris-gcp`, is committed as `tools/gcp/provision-gcp.sh`, Q5).

**mpCheck, hart 0 covered** (the owner's request, 2026-12-10: "cover hart 0 as well" / "show that hart 0 never traps") is on top of `ztoykktwlnok`, as one linear chain of two changes: IMPL `psrulzymzoyn`, DOCS `wvlnuzrquxtx` (THE head; `notes/progress/mpCheck.md` §11). `mpCheck_forbidden`'s statement text is unchanged; its trusted outcome `O_mpCheck` is widened from `∃ l ∈ T 1, …` to `∃ h, h < 2 ∧ ∃ l ∈ T h, …` (OLD/NEW quoted in IMPL's description and `mpCheck.md` §11), so NO HART (hart 0, the writer, or hart 1, the checking reader) fetches the illegal instruction at `Lit.mpCheckBad` or writes `mepc` (enters a trap); every hart-1 claim is kept. The proof: a store leaf `wp_swN` (over the new store rule `wp_KstN`, `Logic/LeafN`), hart 0 re-proved over `ΨN` at `Q0C` (mpFF's `R0` plus the no-bad-fetch/no-`mepc` label half), fed to the same RAW adequacy call; `Hart.hartWW` and `mp_h0` untouched. Same 157 roots, baseline and dead-allow unchanged, no frozen module touched; `lint.sh` all lints passed, `vb.sh … Weak` green (484 jobs), `audit.sh --weak` PASS (20018 declarations, 0 `sorryAx`), `cone_weak.sh` PASS, the runner typechecks. This answers mpCheck's Q2 (with (c)) and supersedes Q6 (§5).

## 2. Where everything is

**jj changes** (never use git; never fetch or push):

| Change | What |
|---|---|
| `psrulzymzoyn`, `wvlnuzrquxtx` | mpCheck, hart 0 covered (the owner's follow-up): IMPL, DOCS (`wvlnuzrquxtx`, THE head); `notes/progress/mpCheck.md` §11 |
| `ztoykktwlnok` | the owner's answers to item 8's questions, executed (the hart-0 chain's base) |
| `xyqxxtuzmkuw`, `myqvmwsxytys` | item 8's chain: FIX, DOCS (`myqvmwsxytys`, the final head of the plan); `notes/progress/I8.md` §1 |
| `nppknmrvqyqw`, `kxvytrvpzltz`, `okxsnxsskszk`, `nkqnxquwlszx`, `tmqzzwppxlos` | the owner's addition mpCheck: LEAFN, CTRL, PROG, ROW, DOCS (`tmqzzwppxlos`, item 8's base); `notes/progress/mpCheck.md` §2 |
| `lsknsuylwpon`, `ukltnzxxovpm`, `mrktysxyvnmp`, `yzzprlloxuoz`, `zzquzyvxyxuo`, `zwkzsxvqznks`, `xkoxlomoqnzk`, `rutzmlwxvmvn`, `mpstqwoqtklk`, `pzltnnkmmyrm`, `okttrsunslrr` | item 7's chain: HIST-1 … HIST-6, R, LINT, REGROUP, CSRR, DOCS (`okttrsunslrr`, mpCheck's base); `notes/progress/I7.md` §2 |
| `kwzztrxxruoy`, `suonunwxrwzs`, `lprmwkpullks`, `nruqnmznxrso`, `nmmqlukuroys`, `kmtstvmqukrm`, `zstwllnvpllm`, `mwmsywtzzwns`, `onpwxzzmotrq`, `xmyuuonorpon`, `mkyszmunnunw`, `yxzvxplktzyu` | item 4's chain: CI, M-ADEQ, M-LEAF, M-COVER, M-ROW, DEAD-REF, DEAD-CPL, DEAD-SAIL, FZ, DEAD-W1, IMPORTS, DOCS (`yxzvxplktzyu`, item 7's base B); `notes/progress/I4.md` §5 |
| `orwsqltmpmmu`, `lxmvrnzqnuyz`, `otunlyrsnynp`, `ytwzoxnqqrnx` | item 6's chain: LABEL, PROG, KERNEL, DOCS (`ytwzoxnqqrnx`, item 4's base); `notes/progress/I6.md` §5 |
| `pysxnysrzoxp`, `xnmmyvyzrvzk`, `pwqksytmzzzk` | item 5's chain: TSO, ROWS, DOCS (`pwqksytmzzzk`, item 6's base); `notes/progress/I5.md` §2 |
| `vpxyrollqwuq`, `wssxqoskzpvt`, `vymywzlsnsvs` | item 3's chain: D, G, DOCS (`vymywzlsnsvs`, item 5's base); `notes/progress/I3.md` §5 |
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

- `promising-csl` is at the head `wvlnuzrquxtx` (mpCheck hart 0's DOCS; moved 2026-12-10 from U-base to `ztoykktwlnok` by the owner's decision, §5 item 8 Q2, then to the hart-0 DOCS). Its `@origin` is at another commit (`afef3349`), so pushing it rewrites the remote branch (a force push; the owner syncs the remote).
- `weak-archive` holds the pre-cut tree.
- `ws/{weak-w1..w4,spinlock,skills}` hold the uncommitted work of old workspaces.

**Workspaces:** `default` (`/home/bsdinis/dev/xv6iris`), `sail` and `lane3` (`/home/bsdinis/dev/xv6iris-<name>`), each with an empty working copy. The lane workspaces lane1, lane2 and lane4–lane18, where items 1–8 and mpCheck ran (each item's I-note says which lane ran what), were forgotten and deleted on 2026-12-10 with their VM trees (the owner's decision, §5 item 8 Q3). lane3's VM tree was re-seeded from lane4's, which item 8 COLD-built at the final head: seed new trees from lane3's (`cp -a --reflink=auto` of `.lake`, `model/Lean_RV64D/.lake` and `vendor/lean-sail/.lake`). The VM's other trees (`pcsl*`, `weak-*`, `sl-*`, `_shared_*`, …) belong to older work and were left alone; keep `pcsl3`'s, whose `.lake/litmus/repo` holds the litmus corpus and herd's logs. A tree that built the old layout keeps those outputs (the sync spares `.lake/`); they are harmless to the new layout, but wipe `.lake/build/lib/lean/Weak*`, `.lake/build/ir/Weak` before building an OLD tree there (stale `.ilean`s). Do new work in a fresh or lane workspace, never in `default`.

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
  - `run-on-gcp` and `config.sh`, patched to exclude `.lake/`, `.jj/` and `.git/`;
  - `provision-gcp.sh`: builds the VM from nothing (firewall, the persistent data disk, the Spot instance, the idle-shutdown timer, the opam environment) and is safe to re-run, so it is also the repair tool (a deleted instance gets the surviving data disk back) and the ONE place the VM's SSH keys are set (`ensure_ssh_keys`). Day-to-day builds do not need it.
- **New workspaces** need their VM tree seeded by `cp -a` of `.lake`, `model/Lean_RV64D/.lake` and `vendor/lean-sail/.lake` from a warm tree.

**Docs:**

| File | What |
|---|---|
| `Weak/README.md` | the nine layers and the headline theorems |
| `notes/progress/U-final.md` | one-construct table, TCB, scope, losses, **follow-ups 1–32** (26–27: item 5's; 28–32: item 6's; item 4 resolved or updated 9, 13–17, 19–22, 25, 31; item 7 partly resolved 31; item 8 resolved 24 and decided 25 provisionally); its tree sections use item 7's names, its record sections their time's |
| `notes/progress/U-plan.md` + `U-decisions.md` | the plan of record and decisions (Rev 3 deltas override) |
| `notes/progress/U-ledger.md` | the 359 old theorems; §13 maps each to its successor (pre-item-7 names); §13.7 gives each successor's name at item 7's head |
| `notes/progress/I1.md` | item 1: what it built, its chain, the deviations, the provisional owner decisions Q1–Q7 |
| `notes/progress/I2.md` | item 2: what it built, its chain, the trusted text old and new, the scratch checks tying them, the deviations, the provisional owner decisions Q1–Q10 |
| `notes/progress/I3.md` | item 3: what it built, its chain, the trusted text old and new (`Emit-E.patch`), the checks tying them (cmp, G1), the deviations, the provisional owner decisions Q1–Q12 |
| `notes/progress/I4.md` | item 4: what it built (the seven merges, the dead-code walk), its chain, the trusted hunks verbatim, the spot-check log, the statement fingerprint and its gap, the deviations, the residue and the duplicate scan, the provisional owner decisions Q1–Q22 |
| `notes/progress/I5.md` | item 5: what it built, its chain, the runs (commands, PROVENANCE, outputs), the ledger rows, the deviations and findings, the provisional owner decisions Q1–Q19 |
| `notes/progress/I5-verdicts.tsv` | item 5's oracle rows: the 30 ledger rows (27 tests + 3 evidence rows) and lane G's six `mach_` files, four runs each |
| `notes/progress/I6.md` | item 6: the trap path and rule 13 — what it built, the probes and the oracle run, its chain, the deviations, the new trusted text and its two argued premises, the provisional owner decisions Q1–Q19 |
| `notes/progress/I7.md` | item 7: the nine layers, the chain, the name map (how it was made and checked, what changed since the owner saw it), the trusted text B → head and what the checks show, the reused names, the acceptance lines, the deviations, the provisional owner decisions Q1–Q35, the follow-ups, the history rules |
| `notes/progress/I7-names.tsv` | item 7's map: every pre-item-7 file, module, namespace and declaration → its name at the head, with the rule |
| `notes/progress/I7-trusted.tsv`, `I7-trusted-quotes.md` | the 812 trusted constants, old → new, with status (`same`/`doc`); the sign-off quotes B → head |
| `notes/progress/I7-history-*.md` | the process history moved out of the code comments, verbatim at B, by group (machine, emit, instr, complete, logic, litmus) |
| `notes/progress/I8.md` | item 8: the chain (FIX on mpCheck), what FIX changed, the cold build, item 5's evidence rerun at the final head (E1-E8), the final acceptance lines, the CI-cost decision and the housekeeping left to the owner with its exact commands |
| `notes/progress/mpCheck.md` | the owner's addition mpCheck: what was built, the chain, the proof route (rule 11, `ΨN`, the doom, the run-level refutation), the runner's positive control and its output, what the statement does not say (the trap window; hart 1 only until §11), §11 the hart-0 follow-up (OLD/NEW `O_mpCheck`), the acceptance lines, the deviations, the design's critique dispositions, the provisional owner decisions Q1–Q11, the follow-ups |
| `notes/progress/U-G.md` (+ `U-G-verdicts.tsv`) | the litmus runner's results (r2; r3 at item 5, identical) |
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

Items 1-6 below are written in the names of their time (before item 7); `notes/progress/I7-names.tsv` maps each to its name at the head.

**1. No-Sail-error through adequacy** (owner's idea; follow-ups 10, 13, 2, 16 and the mpPtr loss). **DONE 2026-12-04:** `notes/progress/I1.md` (what was built, the chain, every deviation).

- **Delivered.**
  - The wp's postcondition is the stop condition `notErr`: the wp is false at a Sail error node unless the hart's invariant is already vacuous there (`doomed`).
  - `sail_adequacy` exports `notErr`; `_g`, `_pi` and `_textF` and the row wrappers export `NoHavocRun`.
  - `SailForbidden := outcome ∧ NoHavoc`, over VALID runs, is proved by every row from its existing logic proof.
  - `RefForbidden := RefForbiddenValid ∧ RefNoHavoc`.
  - `NoErrF`, `NoErrFP` and seven of the eight covers are deleted. `covS` stays: an adequacy-style `InScope` discharge would need new prefix-completeness machinery and a scope conjunct in every row (I1.md §1). F16 then added a phased cover `CoverO`/`covO` (CplScope §5) for addrpo; its duplication of `cover_aux`/`cover_labels` was merged by item 4 (I4.md).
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
  - mpPtr becomes provable with `sail_adequacy_pi` (byte protocol), which already exists in `SailLAdeqPi.lean` (in SailLAdeq.lean since item 4).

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
  - Follow-up 17's fixed-width leaves (`wp_sw`/`wp_lw`/`wp_addi`) were not done here and no agreed item owned them (Q9); item 4 did them ((f): one-line instances of the generic leaves; I4.md Q8).
  - `SailL.alu_class` keeps its 5-arm constructor split, for row-cone minimality.
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

- Factor Emit's exclusive-access arms and guards into shared functions: A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC, A-EXAL (both clauses).
- Emit's `ramRead`/`ramWrite` and the walker `wkX` **both call** those functions, so the guards are written once and cannot drift. Today A-EXAL is missing from `wkX` and A-AMO-adj is written twice.
- `walk_run` then needs no `ExOkL` hypothesis.
- Emit stays THE definition; the walker remains the computable proof device tied to it by `walk_inv_step`/`progRun_walk`/`walk_run`.
- Also unify the two instruction dispatchers (`KStepI`/`kstepI_sound` vs `kstepU`), adding the AMO/LR/SC/FENCE.TSO arms.

**4. Remaining duplicates** (follow-ups 14, 15, 19, 20, 22, 9). **DONE 2026-12-10:** `notes/progress/I4.md` (what was built, the chain, the trusted hunks verbatim, the dead-code walk and its spot-check, the statement fingerprint, every deviation, the residue).

- **Delivered.**
  - One adequacy theorem: `sail_adequacy_pi` (per-hart escapes + byte protocol) is THE escape adequacy, in SailLAdeq; `_g` is its `π := True` instance, `_textF`/`_text` instances of `_g` (`_text` kept as a root, Q1); SailLAdeqPi.lean is deleted.
  - One row toolkit, SailLHart §3: one `LowSt`, the write predicate `LowL`/`LowW` with `lowW_of`, the halves `lowW_off`/`noCmo_lowW`, ONE `Hart.adeq_row` over `LowW`; the width-generic `hartS` (`Co.hart_S` its instance) and the op-generic `hartLC` (RowH's `hartLCo` was its copy, Q20). Deleted: `RowA.adeqA`, `RowH.adeqW`, RowD's `LowSt`/`lowSt_nil`/`qLD_low`/`qWW_low`/`qRR_low`, RowA's and RowH's `LowW`/`LowL` copies, `hartLCo`, `RowH.brNextI`, `Hart.bneNextI`.
  - One load-post function: the TRUSTED Machine.lean keeps ONE run-level read, `loadRunV` (body byte-identical, `memStep` untouched; three hunks quoted OLD/NEW in I4.md §8.1, for sign-off, Q5); `loadRun := loadRunV … 0` and `loadRun_eq` (its old body) are MachInval's; `Ziccid.loadRun_ifv` (the `vi = 0` copy of `loadRunV_ifv`) is deleted.
  - Also merged (folded in from items 1-3): ONE cover construction (the phased `Cor.CoverO`/`cover_auxO`/`cover_labelsO` moved into SailKCover, FQNs kept; `cover_labels` its constant-phase instance through `Cover.toO`; `cover_aux` deleted); `obsL0_nsL` (= `obsL_nsL · 0`) and `Cor.loadLike_sil` (= `SailS0.loadLike_sil`) deleted; the fixed-width leaves `wp_sw`/`wp_lw`/`wp_addi` as one-line instances of `wp_store`/`wp_load`/`wp_alu` (item 3's open question in §5, on its proposed default).
  - Dead code: the weak dead-code report `tools/ci/reports.sh --weak` (EnvFacts opened to `Weak`, following `implemented_by` and `partial def` bodies; CI step `reports-weak`, informational) over roots-weak.txt, the litmus runner's `main` and `tools/ci/dead_allow_weak.txt` (69 rows, each with its reason, among them the 28 k5 rows: the evidence the trusted headers cite). W0 found 205 unreached; after a spot-check (I4.md §2.2) 126 were deleted (563 lines; 5 theorems in trusted files and the 20 frozen rows inside the class build, all quoted or listed); W1 showed the merges orphaned nothing; at the head 79 are left by rule (77 `named-live`, Q12; 2 frozen rfl `@[simp]`, Q11). 14 unneeded import lines removed (IMPORTS).
  - ONE class build (8 of the 38 frozen modules edited, 482 s; sha256 record). 155 roots and no root statement changed (scratch statement fingerprints StmtFP/StmtFPu equal to item 6's head's; I4.md §9); the audit baseline not regenerated; 548 `bv_decide` certificates; 32 `sail_<row>` per-root counts grew (37-359; Q18); `cone_weak.sh` `consts=6519`; Weak Lean +632/−1478 (net −846).
- **Deviations** (I4.md §6.1).
  - "One notion of hart done": NOT merged. `doneL` is progress (the outcome vocabulary of 8 trusted `O_<row>` and the witness of the root `mpLoop_exec`, whose harts loop forever), `ranL` completion (non-vacuity); stating either through the other weakens trusted text (the outcomes through `ranL` make all 8 verdicts weaker). Both stay, each in its role (Q4; the recorded text is I4.md §6.1 item 1).
  - `readView`/`readViewV`: NOT merged. `readViewV := max (readView …) vi` is one function and its extension, both in `memStep`'s trusted cone (Q6).
  - `wp_br` is the generic branch leaf (generic in the condition) and `wp_btype` its instance: a clarification of the owner's list (Q8).
  - "1,520 unreachable declarations" was lane F's count with generated names and the audited roots only; item 4's walk found 205 (I4.md §6.1 item 4).
  - Follow-up 9: only its certificate sentence is done (the counts rewritten); the rest is OUT (Q18).
  - Follow-up 30 (`exec_ofP` over `Cor.exec_of_hex`), given to item 4 after item 6 landed: NOT done (the plan predates item 6); still open.
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

- one adequacy theorem (escape + byte protocol), with `_text`/`_textF`/`_g` as instances;
- one row toolkit (the rest of the copied helpers in RowH/RowA/RowD/SailLHart);
- one notion of "hart done" (`doneL` vs `ranL`);
- one load-post function (`loadRun`/`loadRunV`, `readView`/`readViewV`);
- dead code (1,520 unreachable Weak declarations by a union cone walk; spot-check before deleting).

**5. Close the ledger with the litmus runner** (owner: "oracle == litmus"; follow-up 8). **DONE 2026-12-09:** `notes/progress/I5.md` (what was built, the chain, the runs, every deviation).

- **Delivered.**
  - The driver's new `ledger` mode (§8 of `SailOracle.lean`) runs U-base's RefTests programs VERBATIM, under a 40-line DSL onto `Prog.Asm` (the model's instructions), under U-base's conditions: the 27 tests of the 61 entries, 3 evidence rows (mixSca, tornT, and `lbMisaObs`, not U-base) and lane G's six `mach_` files (`GFILE`). Four mechanical checks of the transcription (byte-identity with U-base, 10 DSL self-checks, 17 DSL assembly checks, `same=true` on the 7 mixed-size rows with a repository file).
  - Each row is run over every execution (the `ref_` successor's verdict) and over THE completeness scope only (`decide (Ref.InScope …)`: the definition decided), which gives the `mach_` successor's level; validated by three full reruns (`nopr`, `bytewise`, `seed`): no difference. All 61 entries are oracle rows (`notes/progress/I5-verdicts.tsv`): 52 + lane G's 13 accepted as successors, 9 `mach_` entries at spec level only (NA-6); U-ledger §13: THEOREM 234, ORACLE 74, RECORDED LOSS 10, dropped 41, not run 0. §13.6 is the owner's sign-off list.
  - `splitTso` is deleted: the walker's barrier arm emits FENCE.TSO's parked half itself (A/B of the 86 FENCE.TSO tests on one tree: 0 differences); delgrep token 257. The full corpus rerun r3 at the final driver equals r2 on all 4,068 tests, verdicts, flags and info strings (also item 3's deferred rerun).
- **Deviations** (I5.md §5).
  - lbMisa's `misaV` is the model's boot `misa` `0x8000000000141105` (U-base chose `0x101105`), checked against the start file at run time (Q3).
  - FINDING: U-base's lbMisa condition reads `a0` after the `csrr` overwrote it, so its ALLOWED verdict does not test the dependency kill its docstring describes; the evidence row `lbMisaObs` does (ALLOWED, as THE dependency table says; Q4).
  - The machine level of a `mach_` oracle row is evidence (an in-scope consistent execution was FOUND; `rvwmo_completeP` would give the machine-v2 run), not a kernel-checked witness (Q19, U-final §8 item 26); allowed LR/SC rows are allowed at the platform `Pr := fun _ => true` (Q8).
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

- Run `SailOracle` on the 7 extra forbidden tests of Q7 (mix26a/b/c/dNot/h/i, disjLists) and the 17 (20: U-final §8 item 8) allowed tests listed in U-ledger §13, plus their dependents.
- Record each result as its successor in the ledger.
- Present whatever still has no successor to the owner for sign-off.
- Also prove or replace `splitTso` (follow-up 7).

**6. The trap path and rule 13** (follow-up 3). **PROVISIONALLY DECIDED 2026-12-09** (safe default, owner review open): `notes/progress/I6.md` (what was built, the probes and the oracle run, the chain, the trusted text and its two argued premises, every deviation).

- **Delivered.**
  - The decision: keep [OWN.P6] (rule 13 over memory operations) for traps and failed SCs. It is weaker than the literal prose, so every proved forbidden verdict also holds under the prose. xv6 is ASSESSED (argued, not proved) not to need the literal reading: its kernel takes no exceptions, `copyin`/`copyout` translate in software, user faults read process-private memory, the kernel has no LR/SC. Triggers T1–T7 reopen it (I6.md §3).
  - The concrete example as a real Sail program, `Prog.Lit.trapLb` (SLitmusTrap.lean), and a new finding, `Prog.Lit.trapOota`: an out-of-thin-air value through `mtval`, allowed because of [OWN.P6] AND the trap's CSR writes carrying no dependency (D-S0-4).
  - Six roots over the programs' own Sail streams (`CplClosed.lean`, closed runs: each cycle walked by THE walker at the concrete register file and replayed by `walk_run`; no class lemma, no pin), at every reservation policy: `Prog.ref_trapLb_allowed`/`trapLb_allowed_mach` and trapOota's (TRIPWIRES, not allowed verdicts), and `trapLb_literal_forbidden`/`trapOota_literal_forbidden` (the literal-reading consequence on the witnessed execution).
  - Six Sail-free label-level roots (`RefTrap.lean`): each pair "allowed / forbidden literally" for LB through a trap, OOTA through `mtval`, and LB through a failed SC (K1-c); the trap entry `rsFault []` is tied to the walked trap cycle at every build.
  - No existing trusted text changed (Ref, RefStream, Machine, Emit, the walker, the frozen set, SProg, SAsm, SLitmus byte-identical). 155 Weak roots.
- **Deviations** (I6.md §6).
  - The example's handler is installed by `csrw mtvec` and is the fall-through instruction, so its store also runs on the non-faulting path (Q14).
  - The literal reading is not adopted, so no spec event and no machine change; route L-ev (the wording) and its cheaper equivalent L-ctl are recorded, not measured (MEASURE was skipped, Q9).
  - The tripwire property and two premises of the literal twins are ARGUED, not proved or exercised (I6.md §4.7, §8.4).
  - The probes passed at a free policy, so the six Sail-tied roots are at every policy (the plan's upgrade ALLPR, not its default `fun _ => true`).
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

- Our spec reads rule 13 as the formal appendix does (`[R];addr;[M];po;[W]`, memory operations only, owner ruling [OWN.P6]). The promise machine **agrees** with the spec.
- Both allow a load-buffering cycle through a trap handler that only the manual's *literal* prose ("an instruction m") forbids. This is **not** a machine bug.
- The task is to decide which reading xv6 needs:
  - Build the concrete example: hart 0 does `r1 = load x; load [r1]` (faults when r1 = 1; the handler stores y = 1); hart 1 does `load y; fence; store x = 1`.
  - Check the literal-reading consequence.
  - If the literal reading is needed, revisit [OWN.P6]: give a faulting instruction an event in the spec, and a matching ordering in the machine.

**6a. Pointer rows** (item 1's follow-up; provisional decision Q4, §5). These are addrpo's full verdict and mpPtr, which item 1 did not deliver.

- First, the walker arms for device reads and split/misaligned accesses, and the KIT for the trap path (the walker already walks it: item 6's closed runs, I6.md §10; U-final §8 item 2). The kit's trap path is K1–K5 of I6.md §10 (a faulting-access class, pins for MPP = M, CSR classes, the fetch-fault loop at `mtvec = 0`, an `aStep` trap arm). Concrete trap-path witnesses need no kit: closed runs (`Cor.exec_ofC`) cover any execution the walker walks whose cycles end at a clean boundary (no non-trapping SC, no pending AMOCAS write-back, no Zicbom).
- **addrpo.** `NoHavoc addrpo` needs the trap path of the dereference of `y`'s initial 0. That gives `sail_addrpo` and `ref_addrpo`.
  - Decide here whether addrpo becomes plan Q14's `Y := locW` variant (`{ addrpo with mem := ini locY locW 4 }`). The variant removes the pointer-0 branch; addrpo then has mpPtr's obstacle.
- **mpPtr.** Its wp is provable since item 1. Its escape must be refuted at the run level, using the arms above. Then `sail_adequacy_pi`'s byte protocol gives the pointer domain, with `_pi`'s conditional `NoHavocRun` as the hook.

**7. Renaming and restructuring** (owner: no versions or stages in names; the machine is called **`PromiseMach`**).

**DONE 2026-12-10:** `notes/progress/I7.md` (what was built, the chain, the name map and its checks, the trusted text B → head and what the checks show, the reused names, every deviation).  Item 6a was not scheduled, so item 7 ran on item 4's head (Q26).

- **Delivered.**
  - Nine layer directories and namespaces, `Weak/<Layer>`, `Weak.<Layer>`: Program, Emit, Walk, Instr, PromiseMach, Spec, Complete, Logic, Litmus (90 files → 97 paths; SailCyc and SailKCut merged into `Walk/Cycle`; the runner is `Weak/Litmus/Runner.lean`).  `Weak.Prom` and its 13 leftover top namespaces are gone.
  - ONE generated map (`notes/progress/I7-names.tsv`; 3149 declarations: 2921 change only their namespace, 209 their last component, 18 an inner one), shown to the owner on item 3's head and made again at B, the difference recorded (`I7.md` §3.2).  The names the plan gives (`Emit.step`, `roles`, `walk`, `Walker`, `Stepper`, `Cycle`, `InstrStep`, `PromiseMach.Step`, `Rvwmo`, `Streams`, `SailStreams`, `<row>_forbidden`, `<row>_rvwmo`), item 2's `P` dropped, the version tokens dropped.
  - ONE scripted pass (R) from the compiler's own record of every use, with the roots, the baseline, lint, delgrep, the cone check, item 4's report and every tool reference mapped from the map.  Checked to change names and nothing else: every recorded use resolves to the map of its target; the audit, the cone and item 4's dead-code report equal modulo the map; every constant's fingerprint equal modulo the map; the 812 trusted constants' exact text equal; every row root still names its own row (`I7.md` §5).
  - The rows by phenomenon (REGROUP, FQNs kept): nine modules `Weak/Litmus/<Phenomenon>.lean`, the proofs under `Weak/Litmus/Proof/` named by content.
  - The `stage` lint (in `lint.sh`; `tools/ci/stage_allow.txt`), and delgrep for the old names.
  - The process history moved out of the code comments into six archives `notes/progress/I7-history-*.md`, comment-only and gated (the code lines B's; protected text only loses provenance or is quoted).
  - `csrr` encoded once (the runner's `Ledger.csrr` is `Asm.csrr` at `misa`; I6.md's "item 7 merges").
- **Deviations** (`I7.md` §6).
  - Item 6's six trap leaves stay in `Complete/Closed` (no `Litmus/Trap.lean`): moved, REGROUP's identity gate fails (Lean reuses a matcher only inside its module; Q28).
  - The proofs stay in nine content-named modules, the headline theorems are grouped (Q3); roots and baseline are mapped in place, not regenerated.
  - The stage lint does not catch items 1-7's own process ids (Q17); some names keep a token the owner did not list (`riscvStepP`, `sail_adequacy*`, `kstepU`, the trusted verdict vocabulary: Q5, Q6, Q22).
  - Item 4's merge requests named for item 7 were kept as names (a merge changes statements; follow-ups, `I7.md` §8).
- **The owner's questions** were punted: provisional defaults in §5.

The agreed text, kept for the record:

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

**Owner's additions** (requests outside the agreed plan; each is its own chain on the head of the day, run as a Workflow: design → lanes → adversarial review → DOCS).

- **mpCheck** (owner, verbatim: "Can we write a new version of this litmus [mpFF], that checks in the reader that the data and the flag are the same, by invoking an illegal instruction if they aren't, and proving in the top level theorem that no illegal instructions are hit?" … "this new version should be in addition"). **DONE 2026-12-10:** `notes/progress/mpCheck.md` (what was built, the chain, the proof route, the runner evidence, every deviation).
  - **Delivered.** `Program.Lit.mpCheck` (`Weak/Program/LitmusCheck.lean`): mpFF's writer ‖ `lw x5,(y); fence r,rw; lw x7,(x); beq x5,x0,done; bne x5,x7,bad; j done; bad: ILLEGAL 0; done:` (`done` the end idiom `j .`), with the address `Lit.mpCheckBad` and the fence-free positive control `Lit.mpCheckNoF` (runner-only). The new trusted outcome `O_mpCheck` (hart 1 fetched its illegal instruction or wrote `mepc`, i.e. entered a trap; since the hart-0 follow-up below: some hart, 0 or 1) and the verdict `Litmus.mpCheck_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck` (both halves, at every policy); the witnesses `mpCheck_exec`/`mpCheck_mach` (the pass path). The proof: hart 1 over the invariant with labels `ΨN` (`Logic/LeafN`), DOOMED into an escape at the taken `bne`; the escape refuted at the run level by RVWMO rule 11 at the machine (`Walk/Ctrl`: the `bne`'s control label reads `x7`, so every later fulfil of hart 1 is above both reads) and a one-author frozen text (`Logic/Escape`'s `frozen_below`); `NoHavoc` by `noHavocRun_ofS`. Two roots (157). The litmus runner's hand rows: mpCheck `Always` with an unreachable trap stop; mpCheckNoF `stop-reachable(trap)`.
  - **Deviations** (`mpCheck.md` §3.6, §7). Three changes to the sketch the owner was told, each forced: `j done` over `bad` (D1: else the witness is false); rule 11, not an own-message lemma (D2: own-message is insufficient, a counter-run); raw adequacy + `ΨN`, not `sail_adequacy_g` (D3). Hart 0 was the existing generic `Hart.hartWW` (no new hart proof) and the verdict about HART 1 only (Q2's default; every hart is Q2 (c)), until the follow-up below. No `mpCheck_rvwmo` (the trap path is outside every scope cover).
  - **Hart 0 covered** (owner, verbatim: "cover hart 0 as well" / "show that hart 0 never traps"). **DONE 2026-12-10:** `mpCheck.md` §11, changes IMPL `psrulzymzoyn`, DOCS `wvlnuzrquxtx`. `O_mpCheck` widened to both harts (OLD/NEW quoted there); the root statement unchanged; hart 0 re-proved over `ΨN` (`mpc_h0` at `Q0C`) with the new store leaf `wp_swN`.
  - **The owner's questions** were punted: provisional defaults in §5.

**8. Housekeeping.** **DONE 2026-12-10:** `notes/progress/I8.md` (the chain, FIX, the cold build, the evidence rerun, the acceptance lines, the decisions). The irreversible steps were left to the owner, who answered on 2026-12-10; they were executed then (§5 item 8 Q1–Q5, change `ztoykktwlnok`).

- **Delivered.**
  - FIX `xyqxxtuzmkuw`: the old module names left in comments and CI data after item 7 (the 28 lines of item 7's R review, then two sweeps over `Weak/`, the CI data and the tool docs), and three duplicates merged (`uniTvs` → `PromiseMach.tvsAt`, `src_of_val` → `src_msg`, `bit_cases'` → `Instr.bit_cases`; `RLbfd`/`RRng` kept, `I4.md` §10.3's ruling). No root statement or trusted code changed; the trusted comments it touched are quoted OLD/NEW in its description. Cut on item 7's head, rebased onto mpCheck's DOCS (no conflict).
  - The cold build (follow-up 24, RESOLVED): `Build completed successfully (2898 jobs)`, `VB EXIT 0 ELAPSED 728s` after a wipe of every package's build outputs in lane4's VM tree.
  - Item 5's cited runs E1-E8 (r3 included) rerun at the final head with item 5's scripts (paths mapped by `I7-names.tsv`): every verdict as recorded (`I8.md` §4).
  - The final acceptance at the head (`I8.md` §5): lint, both audits, the cone check, `reports.sh --weak`, the runner's typecheck and its `rows` mode (mpCheck's two rows included): all green.
  - The CI cost (follow-up 25): keep the weak tier in CI as is (DECIDED by the owner 2026-12-10: no preference).
- **The owner's housekeeping decisions, executed 2026-12-10** (§5 "Item 8's questions"; change `ztoykktwlnok`): `promising-csl` moved to the head; the lane workspaces and their VM trees pruned; keep-awake kept; `/tmp/xv6iris-*` and `/mnt/rocq/i5` deleted (after `provision-gcp.sh` was committed to `tools/gcp/`).

The agreed text, kept for the record:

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
- **Q4.** `sail_addrpo_valid` stays and mpPtr stays a loss. The pointer rows (§4 item 6a) come after the A1c walker arms (device, split) and the kit's trap path; the `Y := locW` variant is decided there.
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
- **Q3.** `amoBusy` keeps its FQN `Weak.Prom.SailS0.amoBusy`, declared in Emit as `def SailS0.amoBusy`; item 7 renames. (Item 7: `Weak.Emit.amoBusy`.)
- **Q4.** A-AMO-wb is factored too, as `abbrev amoWbGuard old := old ≠ []`, though no walker arm calls it.
- **Q5.** The meaning check is the scratch G1 plus the byte `cmp` (outputs quoted with change ids) plus the committed `EmitP.*_iff` lemmas; G1 is not committed.
- **Q6.** Sign-off on the trusted Emit text (`Emit-E.patch`, E1-E7 and E9; E8 dropped) is pending, with I1 Q7 and I2 Q2; the patch is quoted verbatim with its sha256 (I3.md §8).
- **Q7.** No per-SC outcome in the run builder (`instsI`) yet: recorded as I2 Q4's follow-up, now an above-the-frozen-set change.
- **Q8.** FENCE.TSO is reachable by the scope check and the run builder, not only a dispatch arm.
- **Q9.** The fixed-width leaves `wp_sw`/`wp_lw`/`wp_addi` are unchanged (U-final §8 item 17 PARTLY RESOLVED). (Item 4 then made them instances: I4.md Q8.)
- **Q10.** THE dispatch `Cor.kstepU` stays in CplStep.lean, moved below the logic; the per-form split is in SailKStepI.lean.
- **Q11.** No lint rule that `wkX` tests the channel only through Emit's guards: a structural grep in lane G's acceptance, and `walk_inv_step`/`walk_run` pin it semantically.
- **Q12.** No riders on the one class build (no SailKAmo split, none of item 4's frozen-set deletions).

**Item 5's questions, punted 2026-12-09.** Item 5 went ahead on the plan's SAFE DEFAULTS below, each PROVISIONAL, open for owner review. `notes/progress/I5.md` §7 gives the context for each, and what a different ruling would cost.

- **Q1.** `splitTso` is REPLACED (deleted), not proved: the walker's barrier arm already emits the parked half; evidence the A/B and r3.
- **Q2.** The 27 + 3 programs live in the driver (its §8, U-base's text verbatim under a DSL), not in SLitmus (whose contract is "the programs a theorem uses").
- **Q3.** lbMisa's `misaV` is the model's boot `misa`, guarded at run time (U-base's `0x101105` would make the row Never by construction).
- **Q4.** The evidence row `lbMisaObs` (not U-base) is added; no ledger entry depends on it.
- **Q5.** The `mach_` level is computed per row by the in-scope run (`Ref.InScope` decided), for the 61 and lane G's six: 9 spec level, the six G rows MACHINE level; the SC rows' machine level rests on item 3's `walk_run` (no `ExOkL`).
- **Q6.** The oracle rows are accepted, PROVISIONALLY, as the successors the owner asked for ("Record each result as its successor"): S1a three-way (lane G), S1b two-way (item 5).
- **Q7.** mixSca's and torn's evidence rows annotate their losses (the losses stand; tornT byte-wise); the asymmetry with the 4 spec-level `mach_*_exec` oracle rows is stated in §13.6 S2.
- **Q8.** One platform, `Pr := fun _ => true`; allowed LR/SC rows are recorded "allowed at that platform".
- **Q9.** No fresh herd log (no herd7 anywhere; U-final §8 item 7 keeps it open).
- **Q10.** A verdict ≠ U-base would stay a LOSS (S6) with the finding; none occurred.
- **Q11.** The full corpus rerun r3 was run (identical to r2).
- **Q12.** The closure checker `closure5.py` and the generators stay scratch, quoted in I5.md.
- **Q13.** `splitTso` is a delgrep token (257).
- **Q14.** The corpus was present on the VM: the full plan ran, nothing was fetched.
- **Q15.** The stale successor `Prog.oota42_exec` is corrected to `Prog.lbdd_exec`.
- **Q16.** HANDOFF §4 item 5's "17" is kept, annotated "(20: U-final §8 item 8)".
- **Q17.** All three validation runs on every row and GFILE; a disagreeing row would go to S6 (none did); a size limit is a note.
- **Q18.** The comment rule: no `.lean` names `splitTso`; its history is in I5.md and U-G.md.
- **Q19.** No witness printing: the machine-level rows stay evidence (U-final §8 item 26).

**Sign-off on U-ledger §13.6 (item 5): PROVISIONAL, punted 2026-12-09.** Every line is the plan's default, open for owner review (`notes/progress/I5.md` §7):

| Item | What | # | Provisional default |
|---|---|---:|---|
| S1a | lane G's oracle rows but S2's (three-way: Sail oracle = herd = U-base) | 13 | accepted as successors |
| S1b | item 5's oracle rows but S2's (two-way: Sail oracle = U-base proof, no independent herd verdict) | 52 | accepted as successors |
| S2 | spec-level `mach_` entries (`mach_mix26d`–`g`, `mach_lrsdsc_b`, `mach_mix26{b,c,dNot,i}_exec`) | 9 | accepted as oracle rows at spec level, no machine-level claim; the asymmetry with mixSca's losses noted |
| S3 | `lit_mpPtr` (lane kill D2-P) | 1 | a loss, re-opened by item 6a |
| S4 | the other recorded losses (Q2 ×2, Q5 ×3, Q9 ×3, Q10 ×1) | 9 | confirmed (owner decisions of the plan of record) |
| S5 | dropped by design / not needed | 41 | confirmed |
| S6 | item 5's rows run without a successor | 0 | — |
| S7 | successors that state less than the old theorem: addrpo's FALLBACK names (`lit_addrpo`, `ref_addrpo`, `refFromLit_addrpo`, `refLit_addrpo`) | 4 | accepted until item 6a; plan Q13's fallback without A1c |

Also for the owner (I5.md §7): Q3's deviation, Q4's addition and lbMisa's FINDING; Q5's 9 spec-level entries and the six G levels; Q8's platform; mix26i and lrsdsc_d follow the manual on an SC to another address (H2; herd's default differs); no waiver was needed.

**Item 6's questions, punted 2026-12-09.** Item 6 went ahead on the plan's SAFE DEFAULTS below, each provisional, open for owner review. `notes/progress/I6.md` §7 gives the context for each, and what a different ruling would cost (adopting the literal reading costs a frozen-set edit, PInv and Emit, and one class build; the four `_allowed` tripwires then flip).

- **Q1.** Keep [OWN.P6] on the trap path (rule 13 over memory operations); xv6 is assessed not to need the literal reading; reopen on T1–T7.
- **Q2.** Keep [OWN.P6] for failed SCs (the literal reading would flip 2 corpus tests against herd).
- **Q3.** trapOota's out-of-thin-air value through `mtval` is recorded (WEAKER, sound), with `ref_trapOota_allowed` as its tripwire; the narrow fix (the trap's `xtval` write carrying the access's sources, plus `mtval` tracked in M-mode) is not taken.
- **Q4.** The six Sail-tied roots at every policy: the probes passed at a free policy, so the plan's upgrade (ALLPR, two roots named `ref_`, binder count 86) replaced its default `fun _ => true`.
- **Q5.** All twelve new theorems are roots (155).
- **Q6.** trapOota is included, Sail-tied and at the label level.
- **Q7.** The literal twins over the programs' own streams are kept (`LIT=keep`).
- **Q8.** The oracle's `traps` switch is not committed (a scratch run, quoted in I6.md §4).
- **Q9.** MEASURE (route L-ctl built on a throwaway lane) was SKIPPED: no L-ctl or L-ev numbers; the tripwires are argued, not exercised.
- **Q10.** If the literal reading is ever adopted: L-ev (the wording) is the reference design, L-ctl its cheaper equivalent with the same edges.
- **Q11.** Ref.lean's docstrings unchanged (item 7's Ref → Rvwmo pass).
- **Q12.** README's "it matters for xv6, whose kernel takes traps" replaced by the assessment.
- **Q13.** `cbo.zero`'s missing address sources: a U-final follow-up only (28).
- **Q14.** `trapLb` with `csrw mtvec` and a fall-through handler; the handler-only `trapLbH` recorded, not added.
- **Q15.** CplExec untouched; item 4 makes `exec_ofP` an instance of `Cor.exec_of_hex` (follow-up 30). (Item 4 did not: still open, I4.md §6.1.)
- **Q16.** Stale comments: the `.md` docs fixed now, the Lean comments in item 7's comment pass (follow-up 31).
- **Q17.** The programs live in the new leaf `SLitmusTrap.lean`.
- **Q18.** A CSR-write guard for the oracle driver is proposed to item 5, not edited by item 6 (follow-up 32).
- **Q19.** No "every hart reached its end" (`ranL`) conjunct in the trap-path witnesses.

**Item 4's questions, punted 2026-12-09.** Item 4 went ahead on the plan's SAFE DEFAULTS below, each PROVISIONAL, open for owner review. `notes/progress/I4.md` §7 gives the context for each, and what a different ruling would cost (a frozen edit costs one more class build, about 8 minutes; a trusted edit a quoted hunk and the fingerprint diff).

- **Q1.** `sail_adequacy_text` kept, as an instance and a root.
- **Q2.** The unified write predicate is RowH's `LowL`/`LowW`, under `SailL.Hart`; RowA's and RowH's copies deleted.
- **Q3.** `Co.hart_S` stays as a thin instance of `Hart.hartS` (its 3 call sites unchanged).
- **Q4.** "Hart done": no merge, a recorded deviation (Option R, the outcomes through `ranL`, would weaken 8 trusted verdicts).
- **Q5.** `loadRun` lives in MachInval as `loadRunV … 0` (d-F); sign-off on the three Machine.lean hunks (I4.md §8.1) is pending, with I1 Q7, I2 Q2, I3 Q6.
- **Q6.** `readView`/`readViewV` not merged (a deviation).
- **Q7.** The moved cover family keeps its `Cor.*` FQNs in SailKCover; item 7 renames.
- **Q8.** The fixed-width leaves are instances of the generic leaves (row cones grow); `wp_br` is the generic branch leaf (a clarification). This closes item 3's open question on them.
- **Q9.** Results kept on purpose are allowlist rows (`tools/ci/dead_allow_weak.txt`), not audited roots.
- **Q10.** Evidence the trusted headers cite (k5) is KEPT: 28 rows, RefSail §4 among them.
- **Q11.** Rfl `@[simp]` lemmas in frozen files are kept (ProgRun's 2).
- **Q12.** The 77 `named-live` rows are kept.
- **Q13.** `progRun_walk`'s unused `¬ sailErr` conjunct is kept.
- **Q14.** Frozen orphans W1 finds are listed residue (none was a `delete` row), no second class build.
- **Q15.** No dead-code names in delgrep (its 13 new tokens are removed duplicates).
- **Q16.** `reports-weak` is informational (4 s cold, 1 s warm).
- **Q17.** Instances are never deleted; the import sweep edits only non-frozen, non-trusted files (the rest is residue).
- **Q18.** Follow-up 9: the sanctioned pair stays; mpLoop `_mach`, MachTornWit and the kit coverage OUT; the certificate sentence rewritten.
- **Q19.** An unreached definition in a trusted file would be KEPT as a question; W0 found none.
- **Q20.** `RowH.hartLCo` merged into the op-generic `Hart.hartLC`.
- **Q21.** The 15 groups of the Weak duplicate scan are listed (I4.md §10.3); none merged beyond the plan.
- **Q22.** The statement fingerprint is not committed as a CI check (a lane tool; the H6 baselines are recorded).

Also for the owner (I4.md §9): the statement fingerprint the plan relied on missed the litmus runner's `partial def` bodies; its `_unsafe_rec` variant was added to the later lanes' acceptance (option (b)), and both are equal to item 6's head's at item 4's head.

**Item 7's questions, punted 2026-12-10.** The owner was shown the name map (made on item 3's head) and did not object; item 7 went ahead on the plan's SAFE DEFAULTS below, each PROVISIONAL, open for owner review. `notes/progress/I7.md` §7 gives the context for each, and what a different ruling would cost (a different name costs a map row and a re-run of the scripted pass with its gates; a trusted-text rename costs a re-sign).

- **Q1.** The program type is `Weak.Program.Program` (its methods stay out of `open Weak.Program`).
- **Q2.** Item 2's `P` suffix is dropped (69 names); the 16 delgrep tokens the P-less names reuse are retired; `I7.md` "Reused names" says what each meant before.
- **Q3.** Two tiers: the headline row theorems in nine phenomenon modules, the proofs (with `O_<row>`) in nine content-named modules under `Weak/Litmus/Proof/`.
- **Q4.** Borderline rows: w22F→Coherence, datarfi→MessagePassing, addrpo→LoadBuffering, lbAcq/lbRel→Amo, the allowed witnesses in `Allowed`.
- **Q5.** `sail` kept in `sail_adequacy*`, `rvwmo_noHavoc_of_sail`, `rvwmo_forbid_of_sail`, `rvwmo_complete_sail` (the model's name, not a stage).
- **Q6.** `riscvStepP` and SailKCut's P-copies keep `P` (the P-less names are MachCSL's).
- **Q7.** The emission's levels: `boundaryStep`, `nodeStep`, `stepHart`, `step` (spelled `Emit.step` in trusted text).
- **Q8.** The kit: `KStepXP→InstrStepSc`, `K<Class>P→<Class>Step`.
- **Q9.** SailCyc and SailKCut merged into one `Walk/Cycle.lean` with a content-only header.
- **Q10.** The names the plan does not give, and `Weak/Litmus/Proof/`, as tabled (`I7.md` §1).
- **Q11.** Base's and BaseSail's `Weak.*` names move into `Weak.PromiseMach`/`Weak.Emit`.
- **Q12.** SLitmusTrap is `Weak/Program/LitmusTrap.lean`.
- **Q13.** delgrep kept: the computed 16 retired, 206 old names and 6 dropped-namespace patterns added.
- **Q14.** No named policy type in item 7 (its own change, with its own fingerprint run).
- **Q15.** The trusted-text sign-off is the map plus the fingerprint, `coh` and I5′ outputs, `notes/progress/I7-trusted-quotes.md` (B → head) and the history move's trusted diff; META-by-type is the only exemption (the AUX class is empty in Lean v4.32).
- **Q16.** The rename tools are not committed (`I7.md`, `I7-names.tsv`, `I7-trusted.tsv`, `I7-trusted-quotes.md` are).
- **Q17.** The stage lint covers `Weak/` and `Weak.lean` (names, constructors, fields, syntax heads, paths) with `stage_allow.txt`; items 1-7's own process ids are not caught.
- **Q18.** Old names in comments: the distinctive ones, module base names and paths renamed by the tool; docs: a mechanical first pass over U-final's tree sections, then by hand; records keep their time's names (appends and pointers only).
- **Q19.** The history scope: `Weak/**`, `Weak.lean`, the lakefile's Weak comment, the Weak CI data comments; tool sources out.
- **Q20.** No permanent comment lint (histgrep was a lane gate).
- **Q21.** The sub-namespaces that separate collisions are kept; lane RowCo's `Co` is `Coherence`.
- **Q22.** Files placed by content off the plan's lists (CplStep→Instr, …); the trusted verdict vocabulary (`RefForbidden`, `PFRun`, `MachRan`, …) keeps its signed names.
- **Q23.** Inside trusted declarations a non-unique short name is spelled from its layer (`Emit.step`).
- **Q24.** Item 6's trap rows: the plan's default was `Weak/Litmus/Trap.lean`; they stay in `Complete/Closed` (Q28), never in `Allowed`.
- **Q25.** The U-ledger gets appends only (a paragraph, a sentence after §13's intro, the generated §13.7).
- **Q26.** B is item 4's head: item 6a is not scheduled.
- **Q27.** `model/Xv6Extras.lean:56`'s comment is not edited (a model rebuild); deferred to the next `regen_sail_model.sh`.
- **Q28.** The six trap leaves stay in `Complete/Closed` (FQNs `Weak.Litmus.trap*`): moved, the REGROUP identity gate fails 18 times.
- **Q29.** `I7_TRUSTED_EXTRA=Weak.Prom.Cor.ExecRanP`: `ExecRan` is in the trusted set (812) though no root's statement names it.
- **Q30.** `coh`'s `EXEC_EXISTS = ["mpLoop"]`: mpLoop's `_exec` root is the `∃ … RvwmoExec … ∧ doneL 2` form by design.
- **Q31.** REGROUP's identity gate canonicalises per-module counters and generated private equations (the REGROUP mode).
- **Q32.** `csrr`: one encoding (`Ledger.csrr rd _v := Asm.csrr rd 0x301#12`); the runner's name stays as its small-ISA adapter.
- **Q33.** What the fingerprint does not see (32-bit hashes; `partial` bodies by type; the runner outside the library) is accepted, the trusted constants being compared by exact text and the runner by its typecheck and rows run.
- **Q34.** Inner docstrings of trusted inductives (`memStep`'s, `PLabel`'s, `Ix`'s) changed by the history move are listed and quoted, not gated.
- **Q35.** Item 4's merge requests named for item 7 are kept as names (follow-ups).

**mpCheck's questions, punted 2026-12-10.** The owner's addition mpCheck went ahead on its plan's SAFE DEFAULTS below, each PROVISIONAL, open for owner review. `notes/progress/mpCheck.md` §9 gives the context for each, and what a different ruling would cost.

- **Q1.** Layout: `j done` over `bad`, `done` = the appended `j .` (the literal sketch makes the non-vacuity witness false).
- **Q2.** "No illegal instruction is hit" = HART 1 never fetches its `ILLEGAL 0` word AND enters no trap of any cause (`O_mpCheck`; the trusted text says "hart 1"). Others: fetch-only (narrower); hart 1 fetches only its legal words (stronger, same cost); every hart (about +150 lines). **ANSWERED 2026-12-10** by the owner's request ("cover hart 0 as well"): every hart, done (`mpCheck.md` §11); the stronger legal-words outcome stays open.
- **Q3.** No spec-level `mpCheck_rvwmo` (the trap path is outside every scope cover); the runner's hand row is the spec-side evidence.
- **Q4.** The proof route differs from the one described to the owner (rule 11 + raw adequacy + `ΨN`, no own-message lemma); the statement does not change.
- **Q5.** `ΨN` as new parallel leaves (`Logic/LeafN`), not a generalisation of the ΨR rules (no rebuild).
- **Q6.** Hart 0: the existing generic `Hart.hartWW` (the plan said a new `writerFF_h0`); `mp_h0` untouched. Superseded 2026-12-10 (`mpCheck.md` §11): hart 0 re-proved over `ΨN` (`mpc_h0` at `Q0C`); `Hart.hartWW` and `mp_h0` untouched.
- **Q7.** The generic helpers as reusable files `Walk/Ctrl` and `Logic/Escape` (mpPtr and addrpo's `NoHavoc` will want them).
- **Q8.** The program in a leaf module `Program/LitmusCheck` (no rebuild above `Program/Litmus`).
- **Q9.** Both runner hand rows, `mpCheck(true)` and the positive control `mpCheckNoF(true)`, run and recorded.
- **Q10.** No fallback `mpCheck_forbidden_valid` (`NoHavoc` is proved).
- **Q11.** The name `mpCheck`; the record `notes/progress/mpCheck.md`.

**Item 8's questions, punted 2026-12-10 and ANSWERED by the owner the same day.** Item 8 went ahead on the plan's safe defaults and left the irreversible housekeeping to the owner; the owner then decided each question as marked below, and every decision was executed in or before the change `ztoykktwlnok` (`notes/progress/I8.md` §6 gives the context). The commands are bash, run in the default workspace (`cd /home/bsdinis/dev/xv6iris`) with `J` set as in Q2.

- **Q1. CI cost of the weak tier (follow-up 25): keep it in CI as is. DECIDED 2026-12-10** (the owner: no preference, so the default stands). `build-weak`, `audit-weak`, `cone-weak` and `reports-weak` stay in `.github/workflows/lean-ci.yml` section 9 (~12–14 min per push on top of the Xv6/MachCSL steps; the cold `Xv6 MachCSL Weak` build of item 8 took 728 s on 96 cores, `Weak.Instr.Amo` (451 s) its critical path; a rebuild of the Weak outputs alone took 534-546 s at item 7). Reversible: drop the four steps and say in `Weak/README.md` that the checks are manual, with the commit they last passed on (I8.md's head).
- **Q2. `promising-csl`: MOVED 2026-12-10** (the owner's decision), locally, from U-base `uvsxwtovlovs` to the head `ztoykktwlnok`. Its remote `promising-csl@origin` is at another commit (`afef3349`), so pushing it is a force push; pushing is the owner's. The command run:
  ```
  export XDG_CONFIG_HOME=/home/bsdinis/dev/weak-memory/.xdgconfig; J='jj --config=revset-aliases."trunk()"="root()"'
  cd /home/bsdinis/dev/xv6iris && $J bookmark set promising-csl -r ztoykktwlnok
  ```
- **Q3. The lane workspaces and their VM trees: PRUNED 2026-12-10** (the owner: "prune empty workspaces"; each had an empty working copy on the head). lane3, `sail` and `default` stay. lane3's VM tree was first re-seeded from lane4's, cold-built at the head (`cp -a --reflink=auto` of the three `.lake` directories); seed new trees from lane3's. The VM's scratch trees `_tmp_xv6iris-unify_i7_*` went too (78 GB freed on `/mnt/rocq`). The commands run:
  ```
  cd /home/bsdinis/dev/xv6iris && $J workspace forget lane1 lane2 lane4 lane5 lane6 lane7 lane8 lane9 lane10 lane11 lane12 lane13 lane14 lane15 lane16 lane17 lane18
  rm -rf /home/bsdinis/dev/xv6iris-lane{1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18}
  $J log -r 'heads(zxvowpsnxmxw::) ~ ::myqvmwsxytys'          # leftover lane heads, if any: abandon the empty ones
  ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b tools/gcp/run-on-gcp -q --no-sync bash -c \
    'cd /mnt/rocq/trees && rm -rf _home_bsdinis_dev_xv6iris-lane{1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} _tmp_xv6iris-unify_i7_*'
  ```
  Keep `/mnt/rocq/trees/_home_bsdinis_dev_xv6iris-pcsl3`: the litmus runner reads the corpus and herd's logs from its `.lake/litmus/repo`.
- **Q4. keep-awake: KEPT 2026-12-10** (the owner: "that's fine"). `/mnt/rocq/.keep-awake` is SET, so the VM never stops itself and costs money while up: stop it by hand when idle. To turn it off (the VM then stops after 30 idle minutes, `IDLE_LIMIT`), or to stop it now:
  ```
  ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b tools/gcp/run-on-gcp -q --no-sync bash -c 'rm -f /mnt/rocq/.keep-awake'
  ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b tools/gcp/run-on-gcp --stop
  ```
- **Q5. `/tmp/xv6iris-*` and `/mnt/rocq/i5`: DELETED 2026-12-10** (the owner: "sure, delete"): the designs, tools, lane journals and run outputs of items 1–8 and mpCheck, item 7's name-map review files and the usage watcher; the `/tmp` paths the records cite are gone, and the committed records (`I1.md`–`I8.md`, `mpCheck.md`, `I7-names.tsv`, `I5-verdicts.tsv`) are what remains. `/tmp/xv6iris-gcp` held the only copy of the VM's provisioning script: at the owner's word it was committed as `tools/gcp/provision-gcp.sh`, and the directory was deleted after. The commands run:
  ```
  rm -rf /tmp/xv6iris-build /tmp/xv6iris-cut /tmp/xv6iris-gcp /tmp/xv6iris-linearize /tmp/xv6iris-unify /tmp/xv6iris-ws.*
  ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b tools/gcp/run-on-gcp -q --no-sync bash -c 'rm -rf /mnt/rocq/i5'
  ```

**Not blocking the next items:**

- Item 6's PROVISIONAL decision (keep [OWN.P6]; `I6.md` Q1–Q19), open for owner review.
- Sign-off on U-ledger §13.6 (S1a-S7, item 5).
- Item 7's PROVISIONAL decisions (`I7.md` Q1–Q35), and the trusted-text sign-off of item 7 (`notes/progress/I7-trusted-quotes.md`, with I1 Q7, I2 Q2, I3 Q6, I4 Q5).
- mpCheck's PROVISIONAL decisions (`mpCheck.md` Q1–Q11), and the sign-off of the trusted text it added (`O_mpCheck`, `mpCheck_forbidden`'s statement, `Lit.mpCheck`, `Lit.mpCheckBad`: `mpCheck.md` §1; NEW text, no existing trusted text changed), and of the hart-0 follow-up's widened `O_mpCheck` (OLD/NEW: `mpCheck.md` §11).
- Item 8's owner decisions (Q1-Q5 above): ANSWERED and executed 2026-12-10; `provision-gcp.sh` committed to `tools/gcp/`.

## 6. How to resume

1. Read this file, `Weak/README.md`, `notes/progress/U-final.md` §2–§8, `notes/progress/I1.md`, `notes/progress/I2.md`, `notes/progress/I3.md`, `notes/progress/I4.md`, `notes/progress/I5.md`, `notes/progress/I6.md`, `notes/progress/I7.md` (whose `I7-names.tsv` maps the older records' names to the head's), `notes/progress/mpCheck.md` and `notes/progress/I8.md`.
2. The head of the LINEAR CHAIN is mpCheck hart 0's DOCS change `wvlnuzrquxtx`, on its IMPL `psrulzymzoyn`, on `ztoykktwlnok` (item 8's owner answers, executed), on item 8's DOCS change `myqvmwsxytys`, THE final head of the plan (on item 8's FIX `xyqxxtuzmkuw`, mpCheck's DOCS `tmqzzwppxlos`, its ROW `nkqnxquwlszx`, PROG `okxsnxsskszk`, CTRL `kxvytrvpzltz`, LEAFN `nppknmrvqyqw`, item 7's DOCS `okttrsunslrr`, CSRR `pzltnnkmmyrm`, REGROUP `mpstqwoqtklk`, LINT `rutzmlwxvmvn`, R `xkoxlomoqnzk`, HIST-6 `zwkzsxvqznks`, HIST-5 `zzquzyvxyxuo`, HIST-4 `yzzprlloxuoz`, HIST-3 `mrktysxyvnmp`, HIST-2 `ukltnzxxovpm`, HIST-1 `lsknsuylwpon`, item 4's DOCS `yxzvxplktzyu`, IMPORTS `mkyszmunnunw`, DEAD-W1 `xmyuuonorpon`, FZ `onpwxzzmotrq`, DEAD-SAIL `mwmsywtzzwns`, DEAD-CPL `zstwllnvpllm`, DEAD-REF `kmtstvmqukrm`, M-ROW `nmmqlukuroys`, M-COVER `nruqnmznxrso`, M-LEAF `lprmwkpullks`, M-ADEQ `suonunwxrwzs`, CI `kwzztrxxruoy`, item 6's DOCS `ytwzoxnqqrnx`, KERNEL `otunlyrsnynp`, PROG `lxmvrnzqnuyz`, LABEL `orwsqltmpmmu`, item 5's DOCS `pwqksytmzzzk`, ROWS `xnmmyvyzrvzk`, TSO `pysxnysrzoxp`, item 3's DOCS `vymywzlsnsvs`), or the last integrated change on top of it if a later item has landed. `jj log -r '::tmqzzwppxlos & zxvowpsnxmxw::'` shows the chain up to it. Do not use `ltpvvtrt`, `nlxnnqmyrplq`, `qrlptoromytt`, `vymywzlsnsvs`, `pwqksytmzzzk`, `ytwzoxnqqrnx`, `yxzvxplktzyu` or `okttrsunslrr` as a base: those are items 1's, 2's, 3's, 5's, 6's, 4's and 7's bases and mpCheck's.
   - `jj log -r 'zxvowpsnxmxw::'` may show other heads (lane scratch). They are not the head.
   - **Item 8 is integrated** (`I8.md` §1): FIX was cut on item 7's head next to mpCheck's lanes and rebased onto mpCheck's DOCS (no conflict; the deleted names are used nowhere, mpCheck's new files carry no old name, the dead-allowlist line citations are in files mpCheck did not touch); DOCS on FIX. The final acceptance ran at that tree after a COLD build (`I8.md` §3, §5), and item 5's cited runs were rerun there (`I8.md` §4).
   - **mpCheck is integrated** (`mpCheck.md` §2): LEAFN and CTRL were cut on item 7's LINT change and rebased onto item 7's head (no conflict; `Weak.lean` the union of imports), PROG on CTRL, ROW on PROG, DOCS on ROW. It edits no existing proof or trusted text; the litmus runner gained an import (`Program/LitmusCheck`) and two hand rows, and its `rows` mode was run at DOCS (`mpCheck.md` §4).
   - **Item 7 is integrated** (`I7.md` §2): the history lanes were cut on B in parallel and rebased into one chain; R was made with `jj new` on their tip (never rebased: it is a function of the tree), LINT rebased onto R, REGROUP, CSRR and DOCS on top. Every Weak module moved: an old path or name in a record is mapped by `notes/progress/I7-names.tsv`; the tree before item 7 is `jj file show -r yxzvxplktzyu Weak/Prom/<Old>.lean`. The tools item 7 used (`/tmp/xv6iris-unify/i7/tools`) are not committed (I7 Q16).
   - **Item 4 is integrated** (`I4.md` §5): its lanes were cut on item 3's head and on lane CI rebased onto item 6's DOCS, then ONE integration wave rebased the chain onto item 6's head (no conflict; items 5 and 6 were never rebased onto item 4) and rebuilt every lane in its own VM tree. Item 4 edits files in the litmus runner's import closure (SailLAdeq, Machine, MachInval, SailOracle's own imports) ABOVE item 5, so item 5's run evidence stands with the driver typecheck (every lane) and the smoke run `ledger only=lbMisa` (DOCS: rc 0, 9 s, `ROW/lbMisa ALLOWED`, as at item 5). Its delgrep TOK lines sit beside item 5's `splitTso` line (both kept). Item 6's twelve roots are in item 4's dead-code walk (roots-weak.txt at item 6's head), so their cones were kept; CplClosed uses `Cor.obsL_nsL`, which item 4 moved with its FQN (the build is green), and item 4 renamed nothing.
   - New workspaces: `jj workspace add --name <name> -r <head> ../xv6iris-<name>`; seed its VM tree from a warm tree that built the head (lane3 for mpCheck hart 0's head; lane4 for item 8's head, cold-built there; lane18 or lane17 for mpCheck's head; lane8 or lane13 for item 7's head; lane18 or lane5 for item 4's head; lane10 for item 6's head; lane1 or lane7 for item 5's).
3. The agreed plan is DONE (items 1-8). New work (6a when scheduled, an owner's addition, a follow-up) goes on the head with the acceptance rules in §3 (lint runs item 2's hook guard and policy-binder check and item 7's `stage` lint; CI's `reports-weak` step, informational, lists the dead code: at item 4's head nothing but its residue, I4.md §10.2). U-final follow-up 30 (`Complete.exec_of` over `Complete.exec_of_hex`; `exec_ofP` over `Cor.exec_of_hex` before item 7), once given to item 4, is still open (item 7 only renamed): take it with 6a or as its own change. If an item edits a frozen module (the 38 the class lemmas import, I3.md §10), follow items 2's and 3's method: every frozen edit before ONE class build, a gate, the probe first, a sha256 record. Run it as a Workflow lane: design → implement → adversarial review. Integrate, verify, then go on to the next item.
4. Next: the owner's decisions of §5 (item 8's Q1-Q5 are answered and executed). Item 6a (the pointer rows: §4 item 6a, U-final §8 item 2, `I6.md` §10's kit arms K1–K5 and what closed runs reach) is not scheduled; when it is, it follows item 7's naming rules (`I7.md` §8 item 12: new rows by the row rule, in their phenomenon module; new walker arms by layer) and the stage lint. Item 7's follow-ups are `I7.md` §8.
