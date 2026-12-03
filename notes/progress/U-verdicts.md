# U-verdicts: the old herd comparison at U-base (U0.8)

Lane6, 2026-12-03. This is plan of record rev 2, §1.8 item 1 and §3 U0.8. The companion file is
`notes/progress/U-ledger.md`. U-base is jj change **`uvsxwtovlovs`**, commit **`47fc0756a058`**, bookmark
`promising-csl`; `lake build Weak` on it gives `VB EXIT 0`.

The plan's condition for re-running was "re-run the old `LitmusOracle` driver if the herd corpus is reachable". It
was reachable from the build VM, so this file has two parts:
1. **A re-run at U-base** of the reference against the herd logs stored in the corpus.
2. **The baseline numbers recorded from the notes**, for the comparisons that cannot be re-run at U-base.

## 1. Re-run at U-base: `LitmusOracle` (reference `rvwmoRef` against herd's stored logs)

### Inputs

- **Corpus.** litmus-tests-riscv `08728edcd99c7e1819d2d4c6789df6d5299ccb69`.
  - **Where.** The copy on the build VM is
    `/mnt/rocq/trees/_home_bsdinis_dev_xv6iris-pcsl3/.lake/litmus/repo`, unpacked from `lt.tgz` on 2026-10-29.
    Identical copies sit in the pcsl2, pcsl5 and pcsl6 trees: `herd.logs` md5 is `a74dd4fd…` in all four.
  - **Not in a usable form elsewhere.** It is not on this host: `~/dev/weak-orch` is absent, and a search of `/`
    and `~` found nothing. It is not a git checkout either, so the commit comes from the S0P1 record
    (`notes/progress/S0P1.md:82`); I did not re-derive it.
  - **Size.** 7907 files under `tests/non-mixed-size`.
- **herd's results.** The repository's stored `model-results/herd.logs`: 6874 `Observation` lines, regenerated
  2018-12-22.
  - Its sha256 is `e3452bfa55884328c75f53debd82a1ef2e44754f60a6135f9aba28c8ed4bbabe`, which matches the copy S0P1
    recorded ("e3452bfa… = Table S's copy", S0P1.md:82).
  - It is herd's stale 2018 log (finding L1, `notes/riscv-model-bugs.md:55`). It is **not** the fresh
    herd-plus-appendix log used for the 7863 figure; see §2.
- **Driver.** `Weak/Prom/LitmusOracle.lean` at U-base, unchanged. It is not imported; it is the `lint_allow` driver.
  The command is `lake env lean --run Weak/Prom/LitmusOracle.lean <repo> 8 {rcsc|rcpc}`, with a budget (cap) of
  8 memory instructions.

### How it was run

The run was sharded. This is a deviation from a single run; the semantics are unchanged.
- **Shards.** The script is `/tmp/xv6iris-unify/lane6/oracle.sh` (scratch, not committed). It makes:
  - 40 round-robin shards of the 7907 files;
  - one shard H of the 25 non-mixed hand-row files.
- **Why shard H.** The driver's structural check reads all 31 hand-row files, so every shard must contain the 25
  non-mixed ones as well.
- **Totals.** Every SUMMARY count is additive over files, so total = Σ(40 shards) − 39 × H. The aggregation is
  `/tmp/xv6iris-unify/lane6/agg.py` (scratch).
- **Processes.** 82 in all (2 conventions × 41 shards). All exited 0, and each printed
  "hand rows structurally equal to the repository file: 31/31".
- **Time.** **220 s wall** on the 96-core VM, for both conventions. S0P1's single-threaded run took ≈ 75 min per
  convention (S0P1.md:95).

### Results

| Convention for `l*.aq`/`s*.rl` | files | agree | Never / Sometimes / Always | disagree | parse out of scope | no herd result | over budget | checker scope |
|---|---|---|---|---|---|---|---|---|
| **RCpc** (herd's convention) | 7907 | **7548** | 4275 / 3266 / 7 | **3** | 19 | 318 | 19 | 0 |
| **RCsc** (Zalasr, the manual) | 7907 | **6938** | 4275 / 2656 / 7 | **613** | 19 | 318 | 19 | 0 |

The 19 parse-out-of-scope files break down as:

| Reason | Files |
|---|---|
| `filter` clauses | 8 (6 + 2) |
| `&z` pointer initial values | 6 |
| no init block | 2 |
| backward branch | 1 |
| unsupported instruction (including `jalr`) | 2 |

**The disagreements:**
- **RCpc, 3.** These are H2 (K1-b): `HAND/SC-FAIL` (herd Always, reference Sometimes), and `HAND/LR-SC-diff-loc1`
  and `HAND/LR-SC-diff-loc2` (herd Never, reference Sometimes). By default herd forces an SC to a different address
  than its LR to fail; the manual permits it to succeed (`notes/riscv-model-bugs.md:20`).
- **RCsc, 613.** These are the same 3 H2 tests plus 610 H1 (K1-a) tests: herd reads Zalasr `l*.aq`/`s*.rl` as RCpc,
  while the manual makes them RCsc (riscv-model-bugs.md:19). They are exactly the 610 files that S0P1 classified as
  K1-a (the per-file comparison below shows identical DISAGREE lines). Every one of their names carries an aq/rl
  marker.

### Comparison with the baselines

| Baseline | Reported | U-base re-run |
|---|---|---|
| `notes/riscv-model-bugs.md:60`: "Against the stored 2018 logs read as RCpc: 7548 agree, 3 disagree (H2)" | 7548 / 3 | **7548 / 3: reproduced exactly** |
| S0P1 (2026-10-29), RCpc: agree 7546, disagree 5 (K1-b 3, K1-c 2), S0P1.md:92 | 7546 / 5 | 7548 / 3 |
| S0P1 (2026-10-29), RCsc: agree 6936, disagree 615 (K1-a 610, K1-b 3, K1-c 2), S0P1.md:90-91 | 6936 / 615 | 6938 / 613 |

**Per-file comparison.** The S0P1 run's full outputs are still on the VM
(`…/xv6iris-pcsl3/.lake/litmus/out-{rcpc,rcsc}.txt`, 2026-10-29). Their per-file verdict lines (7907 per
convention) were compared with this run's. **Exactly 2 lines differ in each convention, and they are the same 2
tests:** `HAND/LB+addr+addrpx-poxp+VAR` and `…+VAR2`.
- **Before:** DISAGREE, reference Never against herd Sometimes. This was K1-c, rule 13 through a failed SC
  (S0P1.md:44-50).
- **Now:** AGREE Sometimes. The reference follows owner ruling [OWN.P6], which reads rule 13's "instruction m" as a
  memory operation, the same as the formal model (riscv-model-bugs.md:33-34).
- **Everything else** is identical. That covers all agreements, the other 613 / 3 disagreements, the 19 parse
  reasons, the 318 files with no herd result and the 19 over-budget files.

## 2. Baseline numbers recorded from the notes (not re-run at U-base)

| Comparison | Numbers | Source | Why not re-run here |
|---|---|---|---|
| Reference and machine v2 against **fresh** herd (herd master `9f90176b` + the manual's appendix model with the M1 typo fixed + `-variant LrScDiffOk`) | **7863 agree, 3 disagree** (M2 ×2: `LR-SC-diff-loc3`, `-loc4`; M3 ×1: `PPOLDSTLD02`; the prose is followed in each). Machine = reference on all 7869 compared; 3 herd timeouts (`na`) | `notes/riscv-model-bugs.md:59-60`; `notes/progress/S0P2.md:82-85` | The fresh logs (`herdcheck/herd-appendix-lrscdiffok.logs`, under `~/dev/weak-orch/promising/herdcheck/`) are on neither this host nor the VM (searched all VM trees to depth 6). The machine-level driver `MachOracle.lean` is not in the U-base tree |
| **Sail level against label level against reference** (S0P3, milestone 3; cap 8, fresh herd logs) | **4068 tests run through Sail: Sail = label = reference on all 4068.** Sail against herd: 4063 eq, 2 where herd has more (appendix bugs `LR-SC-diff-loc3`, `PPOLDSTLD02`), 3 `na`. 3801 tests out of Sail scope (Zalasr: 2705 `s*.rl`, 1096 `l*.aq`); 19 parse out of scope; 19 over the cap | `notes/progress/S0P3.md:14-28` | The Sail-level driver `MachSailOracle.lean` (S0P3.md:96-100) is not in the U-base tree; the fresh logs are missing as above. The Sail driver and `sNext` were uncertified anyway (S0P3.md:89-90) |

## What lane G must reproduce (plan §1.8 item 2)

Lane G runs the new pipeline: Sail streams from `wkX`, then `execOf`, then `lins`, then `refCoreB`. It runs on the
Sail-scope corpus and must agree with two things.

**1. The U-base verdicts.** The verdict lists G can diff against are kept in scratch, not committed:
- per-file verdicts: `/tmp/xv6iris-unify/lane6/ores1/out-{rcsc,rcpc}-*.txt`, aggregated as above;
- the 2026-10-29 outputs: `/tmp/xv6iris-unify/lane6/old1/`.

These compare the reference with the stored logs, so for G's Sail-scope tests the reference's verdict is the U-base
verdict. In the absence of the fresh logs:
- G's Sail-scope numbers should be compared with the 4068 / 4063 figures of §2;
- the per-test reference verdicts of this re-run serve as the U-base side.

**2. herd.** Here G should use fresh herd logs if it regenerates them. Otherwise it uses the stored 2018 logs read
as RCpc, where the 3 H2 tests are the expected disagreements.

**OPEN.** The two inputs of §2, the fresh herd log and the Sail-level driver, are not reachable at U-base. If the
integrator can recover `herd-appendix-lrscdiffok.logs`, G should use it, since it gives the 7863 / 4068 figures. If
it cannot, G must regenerate it with herd7 `9f90176b`, the appendix model and `-variant LrScDiffOk`
(riscv-model-bugs.md:10-11).
