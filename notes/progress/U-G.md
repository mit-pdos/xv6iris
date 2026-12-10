# U-G: the allowed-verdict oracle over the Sail pipeline (lane G)

Lane 11, 2026-12-03. Plan of record rev 2, series U: §1.8 item 2 and §2 "Lane G"; decisions Q8, Q12, Q14.
The driver is `Weak/Prom/SailOracle.lean`. It defines `main`, is not imported by `Weak.lean`, and has a row in
`tools/ci/lint_allow.txt`. **Its verdicts are differential evidence, not theorems.** The per-test verdicts are in
`notes/progress/U-G-verdicts.tsv`.
(Item 7, `notes/progress/I7.md`: since item 7 the driver is `Weak/Litmus/Runner.lean`, namespace
`Weak.Litmus.Runner`; the commands and names below are those before it.)

**Item 5** (2026-12-09, `notes/progress/I5.md`; section "Item 5" below): the oracle walks FENCE.TSO with the bare
walker (`splitTso` deleted), its new `ledger` mode runs the U-ledger rows that had no oracle row
(`notes/progress/I5-verdicts.tsv`), and the full corpus was rerun at that driver (r3): every verdict, flag and info
string equals r2's.

## Result

On the Sail-scope corpus (the **4068** tests of `S0P3.md:16`), the new pipeline decides **all 4068**:
- **0 intractable**;
- **0 disagreements with the U-base reference**;
- **3 disagreements with herd**: the known H2 tests, where U-base disagrees with herd in the same way.

| Pass criterion (plan §2 lane G) | Threshold | Measured |
|---|---|---|
| driver size | ≤ 2000 lines | **1093** lines (`SailOracle.lean`); **1563** since item 5 (the `ledger` mode) |
| intractable tests | ≤ 10% | **0 / 4068 (0%)** |
| agrees with the U-base verdicts | every difference explained | **3763 / 3763 equal**, 0 differences (305 tests have no U-base verdict, see below) |
| agrees with herd | every difference explained | **3760 equal, 3 different** (H2, explained below), 305 without a herd result |

## The pipeline (one construct per step)

1. **Parse.** `parseLitmus` reads a herd `.litmus` file. The parser is rewritten from U-base `LitmusParse`.
   - The program is built by THE label resolver `Prog.Asm.assemble` (`SAsm.lean`) as THE program `Prog.SProg`.
   - Locations `x y z a b c d` sit at `locX`…`locD`; any other name sits at `0x80010000 + 0x1000·k`.
   - Initial registers and bytes are as declared.
2. **Walk.** Each hart runs ONE INSTRUCTION AT A TIME through THE walker `SailS0.wkX`.
   - The walker steps the model's cycle `riscvStepP Pr false`, with reservation platform `Pr := fun _ => true`.
   - It starts from `SProg.start`, fetches against `SProg.img`, and reads from a load-answer stream.
   - Emitted labels:
     - `LInstr`;
     - the walk's templates, instantiated with the answer bytes at timestamp 0;
     - after an SC, the boundary's `LExFail` (Emit `bndStepP`).
   - A walk failure, a trap, an `amocas`, a CMO or a PC outside the text STOPS the path. No path stopped on the corpus.
3. **Enumerate.** Every load-like read (`LLoad`/`LExLoad`/`LAmoLd`) branches over the ANSWER DOMAIN.
   - The domain is the initial bytes plus every store value seen, byte-wise when stores overlap partially.
   - Every SC write branches over the SC outcome `sc ∈ {true, false}`.
   - The domain is a fixpoint over rounds, bounded by `N + 1`, where `N` is the number of store-like instructions. It converged (the domain stopped growing) on 4060 tests: rounds were 2 on 4040, 3 on 14, 4 on 4 and 1 on 2. The other 8, all HAND AMO / C-Will tests (C-Will01-Bad, C-Will02, C-Will02+HEAD, C-Will03, LB+amoadds, LB+amoadd-data-amoadds, LB+amoadd-data-amoadd.rl+amoadd.aq-data-amoadd, LB+data-amoadd-datas), stopped at the `N + 1` round bound without converging (`conv=false` in the raw outputs: 1 at 3 rounds, 3 at 4, 4 at 5); the bound is complete by the store-chain argument of the SailOracle.lean header, item 3 (a value a consistent execution reads is written by a chain of at most `N` stores). (Lane F's text said "converged on every test"; corrected in the fix pass.) Re-measured by item 5's r3: `conv=false` on exactly the same 8.
   - Walks are cached on the hart's choices so far (`walkC`), across answers and across rounds.
4. **Check.** For every combination of per-hart complete paths:
   - **Build.** `Ref.execOf img Ls g` is computed through `execE`, with `execOf_evs : execE F (Ls.map Ref.evsOf) g = Ref.execOf F Ls g := rfl`.
   - **Candidates.** The gmo candidates `g` are enumerated depth-first, exactly in `Ref.lins` order over the static `Ref.staticOrd`.
   - **Cut.** A prefix is cut when a load's bytes cannot satisfy the load-value axiom whatever the rest of gmo (`valOk`).
   - **Decide.** Every surviving complete candidate is decided by THE reference's check, `Ref.refCoreB`. Its correctness is `refCoreB_sound`/`_complete`: `refCoreB X = true ↔ rvwmoRef X`.
   - **Verdict.** It is herd's form on the condition body: `Never`, `Sometimes` or `Always`.
   - **Intractable cases.** These are never given a verdict: a hart with no complete path, no consistent execution, a stop reachable by a consistent execution, or a budget overrun.
5. **Compare.** The driver prints `RES <file> <test> <verdict> herd=<herd> eq|DIFF|noherd …` per test. The aggregation
   against the U-base verdicts is a scratch script (below).

## Inputs and how it was run

- **Corpus.** litmus-tests-riscv `08728edc`, the VM copy `/mnt/rocq/trees/_home_bsdinis_dev_xv6iris-pcsl3/.lake/litmus/repo`. It has 7907 files under `tests/non-mixed-size`, as in U-verdicts.md §1.
- **herd.** The stored 2018 `model-results/herd.logs` (6874 `Observation` lines, sha256 `e3452bfa…bbabe`, the same file as U-verdicts.md). The fresh herd-plus-appendix log behind S0P3's 4063/4068 is still unreachable (U-verdicts.md OPEN), and no `herd7` binary exists on this host or on the VM, so it could not be regenerated.
- **U-base.** The per-test reference verdicts of the U-base re-run (`/tmp/xv6iris-unify/lane6/ores1/out-rcpc-*.txt`, RCpc).
  - These are verdicts of the same reference `rvwmoRef` over the OLD pipeline: the small ISA, `litStep` streams and `forbidB`/`existsB`.
  - Every Sail-scope test is Zalasr-free, so RCpc and RCsc coincide on them.
- **Command** (VM, from the workspace mirror; 60 round-robin shards, each one process):

  ```sh
  R=/mnt/rocq/trees/_home_bsdinis_dev_xv6iris-pcsl3/.lake/litmus/repo
  for k in $(seq 0 59); do
    lake env lean --run Weak/Prom/SailOracle.lean $R $R/model-results/herd.logs $k 60 > out-$k.txt &
  done; wait
  ```

  `rows` instead of the shard arguments runs the catalogue rows (below); `ledger` runs the U-ledger rows (item 5,
  `notes/progress/I5.md`, and the section "Item 5" below).
- **Cost.**
  - Time: **1030 s wall**, 51238 CPU-s over 4068 tests, on the shared 96-core VM (AMD EPYC 9B45) under other lanes' load.
  - Per test: median 7.5 s, p90 24.6 s, max 262 s (`ATOMICS/CO/2+2W+fence.rw.rwsxx+posxx`).
  - Where it goes: the walks dominate (each `wkX` cycle ≈ 0.3 s under `lean --run`).
  - The walk cache made the run 3× faster than the first run r1 (e.g. `HAND/LR-SC-diff-loc2` went from 25.5 s to 8.0 s).
- **Scratch** (not committed). The run scripts and the aggregation `agg2.py` are under `/tmp/xv6iris-unify/lane11/scripts/`; the raw outputs are under `/tmp/xv6iris-unify/lane11/runs/{r1,r2,nopr}`.

## Scope selection: 7907 → 4068, reproducing S0P3

| Reason | Files | Same as |
|---|---|---|
| parse: `filter` clause | 8 | U-verdicts §1 (19 in all) |
| parse: `&z` pointer initial value | 6 | 〃 |
| parse: no init block | 2 | 〃 |
| parse: backward branch (`HAND/Andy27`) | 1 | 〃 |
| parse: `jalr` (`SF_THESIS/HAND/MP+fence.rw.rw+ctrlind`, `…addr`) | 2 | 〃 |
| cap: more than 8 memory instructions | 19 | U-verdicts §1 "over budget" 19; S0P3 19 |
| Zalasr `l*.aq` / `s*.rl` (no Sail instruction, `Mem.lean:222–255`) | 3801 | S0P3 3801 |
| assembler / well-formedness (`asm`, `wf`) | 0 | |
| **in Sail scope** | **4068** | **S0P3 4068** |

## Verdicts

| Directory | in scope | Never | Sometimes | Always | = herd | ≠ herd | no herd |
|---|---|---|---|---|---|---|---|
| AMO_X0_2_THREAD | 111 | 52 | 59 | 0 | 111 | 0 | 0 |
| ATOMICS/BASIC_2_THREAD | 6 | 0 | 6 | 0 | 6 | 0 | 0 |
| ATOMICS/CO | 487 | 487 | 0 | 0 | 487 | 0 | 0 |
| ATOMICS/RELAX | 18 | 0 | 18 | 0 | 18 | 0 | 0 |
| BASIC_2_THREAD | 36 | 14 | 22 | 0 | 36 | 0 | 0 |
| CO | 56 | 55 | 0 | 1 | 56 | 0 | 0 |
| FENCE.TSO | 81 | 72 | 9 | 0 | 81 | 0 | 0 |
| HAND | 113 | 62 | 46 | 5 | 104 | **3** | 6 |
| RELAX | 1053 | 400 | 653 | 0 | 1042 | 0 | 11 |
| RelAcq_2_THREAD | 6 | 0 | 6 | 0 | 6 | 0 | 0 |
| SAFE | 1532 | 1410 | 122 | 0 | 1532 | 0 | 0 |
| SF_THESIS | 566 | 239 | 326 | 1 | 281 | 0 | 285 |
| SINGLE_INST | 3 | 0 | 0 | 3 | 0 | 0 | 3 |
| **total** | **4068** | **2791** | **1267** | **10** | **3760** | **3** | **305** |

The tests are 2-hart (1802), 3-hart (2163), 4-hart (67) and 1-hart (36). Of them, 1026 contain a FENCE.I and 86
contain a FENCE.TSO (81 in `FENCE.TSO/` plus 5 in `HAND`/`SINGLE_INST`). The largest per-hart path count is 108.

herd against ours, as a cross-table: Never/Never 2780, Sometimes/Sometimes 973, Always/Always 7; Never/Sometimes 2
and Always/Sometimes 1 (the H2 tests); no herd verdict for 305 tests (ours: 291 Sometimes, 11 Never, 3 Always).

### Every disagreement

**Against herd: 3 tests, all H2** (`notes/riscv-model-bugs.md` H2; U-verdicts §1 "RCpc, 3").

| Test | herd | ours = U-base | Why |
|---|---|---|---|
| `HAND/SC-FAIL` | Always | Sometimes | `lr.w x7,0(x2)` reserves `x` and `sc.w x8,x6,0(x3)` stores to `y`. By default herd forces an SC to a different address than its LR to fail (`herd/RISCVSem.ml:195-203`, without `-variant LrScDiffOk`). The manual permits it to succeed (`rvwmo.adoc:340-342`, `zalrsc.adoc:91-93,99-101`). The Sail model at platform `Pr` lets it succeed when `Pr y`, which the all-true platform includes. So `y=0 ∧ 0:x8=1` is only Sometimes. |
| `HAND/LR-SC-diff-loc1` | Never | Sometimes | The same cause: both harts `lr` `x` and `sc` to `y`/`z`, and the forbidden outcome needs both SCs to succeed. |
| `HAND/LR-SC-diff-loc2` | Never | Sometimes | The same cause, as above. |

These are the expected disagreements against the stored log (U-verdicts.md "What lane G must reproduce" 2). With
herd's opt-in `-variant LrScDiffOk` (the fresh log of S0P2/S0P3), herd agrees on all three.

**Against U-base: none.** Every one of the 3763 tests that has a U-base verdict gets the same verdict. That covers all
3760 herd agreements and the 3 H2 tests, where the U-base reference also says Sometimes.

**Against S0P3** (the fresh herd log, which is unreachable; recorded figures only):
- S0P3's 2 "herd has more" tests, `HAND/LR-SC-diff-loc3` and `HAND/PPOLDSTLD02`, are **Never** here, the same as U-base, S0P3's Sail level and the reference. The stored 2018 log also says Never; the fresh appendix model is the one that differs (riscv-model-bugs.md M2/M3).
- S0P3's 3 `na` (herd time-outs in `ATOMICS/CO/2+2W+…sxx…`) have stored-log verdicts, and all agree.

**Tests with no external verdict: 305.**
- Where they are: 285 in `SF_THESIS` (no `Observation` line in the 2018 log), 11 in `RELAX`, 6 in `HAND` and 3 `SINGLE_INST`.
- Why U-base has none: the U-base driver prints no reference verdict for a test without a herd result (`NOHERD`), so these are compared with nothing external.
- Internal evidence only: the first run r1 (no walk cache) and run r2 give identical verdicts on every test both decided, which is all but the FENCE.TSO tests discussed below.
- The 3 `SINGLE_INST` tests (`lr.w.aq.rl`, `amoswap.w.aq.rl`, `fence.tso`) are Always: a single instruction, so the condition is fixed.

## Validation of the driver itself

- **The cut (`valOk`) removes only inconsistent candidates.** The same tests were re-run with `nopr` (no cut): 10% of the corpus, 400 tests (shards 0–19 of 200).
  - Verdicts: **0 differ**.
  - The number of consistent complete candidates found is **identical** (10685 both ways).
  - Work: DFS nodes fell from 9.05 M without the cut to 0.60 M with it. The run took 8901 CPU-s, max 692 s.
- **The walk cache changes no verdict.**
  - Run r1 used the predecessor's driver: no cache and no FENCE.TSO split. It was stopped at 3565 tests.
  - Run r2 was lane G's driver; r3 (item 5, below) is the committed one, and agrees with r2 on every test.
  - They agree on all 3550 tests that r1 completed in scope, except the 86 FENCE.TSO tests, which r1 could not walk (below).
- **The catalogue rows** (`rows` mode, 106 s). The 18 `SLitmus` programs that name a repository file are structurally equal to the file: `same=true` means the same encoded words, registers and bytes. Each verdict equals herd's on both the file and the row:
  - LB, MP, SB: Sometimes;
  - LB+datas, LB+ctrls, MP+fence.w.w+fence.r.rw, MP+fence.w.w+addr, SB+fence.rw.rws, 2+2W+fence.w.ws, CoWW, CoWR0, CoWR, CoRW1, CoRW2, CoRR, ISA2+fence.rw.rws, WRC+fence.rw.rws, IRIW+fence.r.rws: Never.

  The two Q14 hand rows have no herd file:
  - `addrpo` under its forbidden outcome `0:a0=1 ∧ 1:a1=z` is **intractable**, `stop-reachable(trap)`: a consistent execution reads the initial `y = 0` as a pointer, and the load through it traps. This is the D2-P blocker; the oracle cannot give addrpo a verdict either.
  - `mpPtr` under `true` is **Always**: consistent executions exist and no stop is reachable.

## Item 5: the bare walker, the ledger rows, r3

Item 5 of the agreed plan (2026-12-09; record, deviations and owner questions: `notes/progress/I5.md`).  Two changes
of the driver, TSO (`pysxnysrzoxp`) and ROWS (`xnmmyvyzrvzk`), each run on the build VM from a tree built for the
driver's imports (`vb.sh`, then a `lake build --no-build` guard before every run), one run at a time under a lock,
every run detached, with `PROVENANCE` (the commit, the driver copy's and the walker's/spec's sha256) and `LOAD`
recorded.

- **FENCE.TSO by the bare walker** (follow-up 7; deviation 1 below RESOLVED).  `splitTso` is deleted: since lane A6
  the walker's barrier arm emits FENCE.TSO's parked half itself (`xwrap (labTm (barLabel b) ++ parkTm (ebarPark b))`,
  SailS0WalkX.lean), with exactly `splitTso`'s two labels (`ebarNow tso = ebarNow r_r`, `ebarPark tso = ebarNow
  rw_w`, BaseSail.lean; nested wraps are one, `xwrap_xwrap`), and `walk_run` covers that arm.  Evidence: an A/B on
  one tree (lane7's), A = the parent's driver, B = TSO's, `only=fence.tso`, 30 shards each, `WALL 79s` / `80s`:
  `A vs B: 86 common, 0 verdict differences, 0 info-only differences, 0 in one run only`; B against this file's TSV
  and r2's raw output: `86 equal, 0 differ, 0 missing, 0 extra, 0 flag changes`, `info vs …/r2: 86 equal, 0 differ`.
- **The `ledger` mode** (`lake env lean --run Weak/Prom/SailOracle.lean <repo> <herd.logs> <shard> <shards> ledger
  [nopr] [bytewise] [seed] [only=<row>]`): §8 of the driver holds U-base's RefTests programs VERBATIM under a small
  DSL over `Prog.Asm` (27 tests of the 61 open U-ledger entries, 3 evidence rows), each run under U-base's condition
  over every execution and over THE completeness scope only (`decide (Ref.InScope …)`), plus lane G's six `mach_`
  files (`GFILE`).  Four full runs, 30 shards each: the cut run (`WALL 88s`), `nopr` (88 s), `bytewise` (87 s),
  `seed` (125 s); the smoke run (`only=lbMisa`, 9 s) and `rows` (105 s, lane G's 20 ROW lines unchanged).  All 36
  rows agree with U-base, and the three validation runs agree with the cut run on every row: `led2tsv5: 30 rows, 6
  lane-G files; OK`, no waiver (`I5.md` §4).  Lane G's six files give lane G's verdicts, each with an in-scope
  execution [with the outcome], so their `mach_` rows are MACHINE level by the I5 rule (U-ledger §13.4).
- **r3, the full corpus at the final driver** (60 shards, `I5_QUIET=1`: no `lake build` on the VM at the start,
  quiet-wait 0 s, 1-min load 2.62, 297 GB free; `WALL 1014s`; another item's class build started on the VM at 19:08
  UTC, three minutes into r3, which can only lengthen the wall):
  ```
  files read 7907; scope exclusions {'zalasr': 3801, 'parse': 19, 'cap': 19} (sum 3839); exits {'0': 60}
  4068 in the TSV, 4068 in the run: 4068 equal, 0 differ, 0 missing, 0 extra, 0 flag changes
  verdicts (run): {'Sometimes': 1267, 'Never': 2791, 'Always': 10}
  vs herd (run): {'eq': 3760, 'noherd': 305, 'DIFF': 3}
  info vs /tmp/xv6iris-unify/lane11/runs/r2: 4068 equal, 0 differ
  A vs B: 4068 common, 0 verdict differences, 0 info-only differences, 0 in one run only
  ```
  So items 1-3 and both item-5 changes changed no verdict, no flag and no info string (paths, rounds, `conv`, domain,
  nodes, `cons`, stops) of the 4068; `conv=false` on exactly the 8 tests of "Enumerate" above.  r3 is also item 3's
  deferred oracle rerun.  `U-G-verdicts.tsv` keeps r2's rows, with a header line saying r3 reproduced them.
- **The seeded run and the corpus.**  The answer domain's fixpoint is complete by an ARGUMENT (the store-chain
  argument, "Enumerate" above), not a check.  The `seed` switch adds the condition's constants to every read's
  domain, so a forbidden outcome's values are offered even where no store writes them; for the ledger's forbidden
  rows every value the outcome needs is a condition constant (mix26dNot, whose condition is negated, already has the
  full byte-wise domain), and no seeded verdict differs (disjLists: `paths=[1, 1]` unseeded, `[3, 3]` seeded, Never
  both ways: `refCoreB` rejects the out-of-thin-air candidate).  The corpus was NOT seeded: lane G's 2791 Nevers still
  rest on the store-chain argument (a follow-up, `I5.md` §5).
- **Raw outputs** (scratch): `/tmp/xv6iris-unify/i5/runs/<tag>` on the host and `/mnt/rocq/i5/runs/<tag>` on the VM,
  tags `tsoA tsoB smoke led led-nopr led-bytewise led-seed rows r3` (and the uncited stage-1 rehearsal `pre-*`); both
  archived, every run directory, as `/tmp/xv6iris-unify/i5/runs.tgz` (sha256 `10c344f7…`) and `/mnt/rocq/i5/runs.tgz`
  (sha256 `8a793cc4…`), kept until HANDOFF §4 item 8.

## Deviations

1. **FENCE.TSO is walked over `splitTso`, not over the bare cycle.**  **RESOLVED by item 5** (section "Item 5"
   above): the oracle's FENCE.TSO rewriting `splitTso` is deleted and every test is walked by the bare walker, whose
   barrier arm (lane A6) emits the parked half itself; the 86 FENCE.TSO tests keep their verdicts and info strings.
   The record of lane G's deviation:
   - Why: `wkX` has no arm for Emit's parked FENCE.TSO half (`ebarPark tso`; plan class A6, optional) and fails there. With the bare cycle, every FENCE.TSO test had no complete path; the predecessor's driver even mis-reported 81 of them as `NoExec` differences.
   - What the driver does: for a program containing FENCE.TSO, it walks `splitTso (riscvStepP Pr false)`, the cycle with `.barrier tso` replaced by `.barrier r_r; .barrier rw_w`.
   - Why that is faithful: it yields exactly Emit's labels, `barLabel tso` (`LFence r r`, since `ebarNow tso = ebarNow r_r`) and then the parked `LFence rw w` (`ebarPark tso = ebarNow rw_w`). Emit's `hstep_text%` emits the parked half at the very next step.
   - Not proved: there is no proof of this equivalence. `walk_run` covers bare `wkX` streams only.
   - Scale: 86 tests, flagged `tso` in the output, all decided, all equal to herd and U-base.
2. **"Compiled" means executable model code, not a native binary.** The model's code comes from `compile_cone%`/`subst_cone%` (no `implemented_by`). The driver runs it under `lake env lean --run` (the Lean interpreter), like every earlier oracle. No plan fallback was needed: `wkX` runs as is, and there is no `sNext`.
3. **herd's stored 2018 log**, not the fresh `-variant LrScDiffOk` + appendix log, which is unavailable (above). The effect is the 3 H2 differences.
4. **One reservation platform, `Pr = fun _ => true`.**
   - Why it suffices: at `Pr a = false` an SC only fails without a write, which gives the same events as `sc = false`. So every platform's executions are among the all-true platform's.
   - Corroboration: S0P3 found "the union over platforms = the all-true platform's set" on every test.
5. **Stop reachability is a heuristic.** A stopped prefix is checked against complete paths of the other harts. It never fired on the corpus: 0 stops in r2 (and in r3); `stops=0` on every ledger row (item 5).

## Open

- The fresh herd log, which needs herd7 `9f90176b` with the appendix model and `-variant LrScDiffOk`: no herd7 is installed anywhere reachable. With it, the 3 H2 rows should become agreements, and the 305 tests without a verdict would get one.
- Plan Q7's 8 oracle rows (addrpoR, mix26a/b/c/dNot/h/i, disjLists): **closed by item 5**: the 7 besides addrpoR
  are rows of the driver's `ledger` mode (U-base's programs, `notes/progress/I5-verdicts.tsv`), with the 20 allowed
  hand/mixed-size tests of U-ledger §13.
- The driver is uncertified as a whole: the parser, the answer domain, the cut and the stop heuristic. The cut is validated empirically (`nopr`, above); `refCoreB` and `execOf` are THE reference's.  For the ledger rows item 5 reran the cut, the whole-store shortcut and the answer domain (`nopr`, `bytewise`, `seed`: no verdict changed); the corpus's Nevers still rest on the store-chain argument (a seeded corpus run is a follow-up, `I5.md` §5).
