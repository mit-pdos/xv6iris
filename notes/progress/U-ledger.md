# U-ledger: the old verdict theorems at U-base (U0.8)

Lane6, 2026-12-03. This is item U0.8 of the plan of record rev 2 (`/tmp/xv6iris-unify/U-plan.md`, §1.8 item 1 and
§3 U0.8), under the owner decisions in `/tmp/xv6iris-unify/decisions.md` (the plan's recommendation for each of
Q1–Q14). The companion file is `notes/progress/U-verdicts.md`, which holds the herd comparison.

**Item 2** (2026-12-04/05, `notes/progress/I2.md`): every successor verdict is stated `∀ Pr`, for every reservation
policy (`sail_<r> (Pr)`, `ref_<r> (Pr)`, `<r>_mach (Pr)`; the LR/SC witnesses at one chosen policy each), and the
successor names below follow it: `rvwmo_complete_sail` ↦ `rvwmo_completeP`, `rvwmo_forbid_of_sail` ↦
`rvwmo_forbid_of_sailP`, `fence_class` ↦ `fence_classP`, "a pstepV2 run" ↦ "a `pstepV2P` run" (the fixed-hook forms
are deleted).  The U-base statements quoted in §§1–11 are unchanged.

**Item 5** (2026-12-09, `notes/progress/I5.md`): the 61 entries that had neither a successor nor a run oracle row
(7 forbidden tests × 3, 20 allowed tests × 2) are oracle rows: the litmus runner's `ledger` mode runs U-base's
programs as the model's instructions under U-base's conditions (`notes/progress/I5-verdicts.tsv`, key
`ROW/<test>`), 9 of them at spec level only (no in-scope execution: NA-6).  Lane G's six `mach_` levels are
re-derived by the same rule (`GFILE/<entry>`); §13.6 is the owner's sign-off list (S1a-S7, every line provisional);
`oota42`'s successor is corrected (`Prog.oota42_exec`, deleted by the fix pass, ↦ `Prog.lbdd_exec`).  The U-base
statements quoted in §§1–11 are unchanged.

**Item 7** (2026-12-10, `notes/progress/I7.md`): the names in this ledger are pre-item-7, relative to `Weak.Prom`
(`SailL.sail_<r>`, `Prog.ref_<r>`, `Prog.<r>_mach`, …).  Item 7 renamed every Weak declaration
(`notes/progress/I7-names.tsv`; `sail_<r>` ↦ `Weak.Litmus.<r>_forbidden`, `ref_<r>` ↦ `Weak.Litmus.<r>_rvwmo`), and
§13.7 gives each successor's name at item 7's head.  Some names now mean something else: `rvwmo_complete_sail` names the
∀Pr root again (item 2's `rvwmo_completeP`, not the fixed-hook theorem item 2 deleted), and likewise
`rvwmo_forbid_of_sail`, `RvwmoExec`, `ExecRan`, `MachRan`, `exec_of`, `exec_ran`, `mach_ran` (`I7.md` "Reused names").
The U-base statements quoted in §§1–11 and §13.1–§13.6 are unchanged.

Lane F's deletion gate reads this ledger. It lists every old verdict theorem that the plan deletes, each with:
- its statement;
- its axioms at U-base;
- its planned successor: a new theorem, a lane G oracle row, or a recorded loss.

## U-base

- **Revision.** jj change **`uvsxwtovlovs`** (short `uvsxwtov`), commit **`47fc0756a058`**, bookmark `promising-csl`.
  The commit message is "rebase repair onto lean@origin (5cb9df99): drvOkPc follows the kernel re-pin" (2026-12-02).
  It was read with a local `jj log -r promising-csl`; no remote was touched.
- **Green.** `lake build Weak` on the build VM, from a mirror of this revision, printed
  `Build completed successfully (502 jobs)` and `VB EXIT 0` on 2026-12-03 (warm cache, 0 s).
- **After PURGE.** Every theorem below stays kernel-checkable by checking out U-base (`jj new uvsxwtovlovs`). This
  is the precondition the plan sets for PURGE (§2, and the disposition of review item S6).

## How the statements and axioms were captured

- **The scratch file.** `Weak/Prom/SpikeU8.lean` lives in the lane6 workspace only and is never merged; its text is
  in the appendix. It imports `Weak`. One command then enumerates the ledger theorems from the environment:
  - every theorem named `ref_*`, `refFromLit*`, `refLit_*`, `refChk*` or `mach_*` in `RefLitmus`, `RefLitmus2`,
    `CmpLitB`, `CmpLitT`, `MachCerts` and `MachTornWit`;
  - every `lit_*` theorem in `CoreLit*`;
  - an explicit list of the rest.
- **What it records for each theorem:**
  - its type, pretty-printed with full names;
  - `Lean.collectAxioms`, which is exactly what `#print axioms` prints;
  - its number of `bv_decide` certificate axioms;
  - the tree's `opaque` constants in its cone. This is the cone walk of `tools/audit/Audit.lean`: types, values
    (including an opaque's), and the constructors of inductive types.
- **The run.** `lake env lean Weak/Prom/SpikeU8.lean` ran on the VM: 3 s wall, exit 0, 359 theorems. The union of
  their cones has 29,730 constants.
- **Cross-check.** Literal `#print axioms` commands in the same file, on `lit_mpFF`, `ref_mpFF`, `mach_lb`,
  `refLit_mpFF`, `sail_mpFF_K` and `mach_torn`, print exactly the sets the command recorded.
- **Counts against the sources.** The enumeration agrees with a grep of the source files:

  | Family | Count |
  |---|---|
  | `lit_*` | 32 |
  | `ref_*` in `RefLitmus` | 70 |
  | `ref_*` in `RefLitmus2` | 56 |
  | MachCerts | 77 |
  | CmpLitT | 63 |
  | CmpLitB | 25 |
  | MachTornWit | 3 |

  It also includes 3 generic CmpLit theorems, 1 MachZiccidCyc theorem, 4 LitNoCmo theorems, 2 duplicate
  `sail_mpFF` proofs, 18 supporting theorems and the 5 kept roots.

## Axiom groups (all 359 theorems)

| Code | Axioms | `bv_decide` certificates | Tree `opaque`s in the cone | Theorems |
|---|---|---|---|---|
| **A** | `propext`, `Classical.choice`, `Quot.sound` | 0 | none | **351**. All 32 `lit_*`; all 126 `ref_*` of RefLitmus/RefLitmus2; all 77 `mach_*` of MachCerts; 90 of the 91 Cmp theorems; the 3 MachTornWit theorems; `fetch_image_psInit_mpFF`; the 4 LitNoCmo theorems; the 18 supporting theorems of §10 |
| **P** | `propext` | 0 | none | 1: `Cmp.refChk` |
| **A+R** | A | 0 | `xv6_resv_is_valid`, `xv6_resv_matches` | 3: `SailS0.sail_mpFF` (deleted duplicate); kept roots `sail_adequacy`, `sail_adequacy_text` |
| **A+Nbv+R** | A | N | as A+R | 4: `SailK.sail_mpFF_K` (deleted duplicate, 49); kept roots `SailL.sail_mpFF` (49), `sail_lbdd` (39), `sail_mpLoop` (45) |

- **Nothing else is used.** None of the 359 theorems uses `sorryAx`, a `native_decide` certificate, or any axiom
  outside these groups.
- **External opaques.** 14 opaques of Lean core, Std and Iris appear in the union cone (for example
  `Iris.fixpointP`, `Lean.opaqueId` and `System.Platform.getNumBits`). They are not parameters of this tree, and
  the audit does not pin them either.
- **The kept roots match the baseline.** The axioms and opaques of the 5 kept roots equal
  `tools/audit/baseline-weak.json`. The certificate counts are not pinned there; the audit only counts them.

The tables below use these codes. A theorem's statement is quoted after its common prefix, and the prefix is named
in each table's header. `Lit.<t>` is `Weak.Prom.Ref.Lit.<t>`, the RefTests program.

## Planned closure (U0.8; superseded by §13)

This is the PLAN made at U0.8, kept as the record of what was planned.  The real closure is §13: several
planned successors did not happen (for example `sail_mpPtr`: lane D2-P was killed, so `lit_mpPtr` is a loss).

| Family (namespace) | # | → new theorem | → lane G oracle row | → recorded loss, or dropped by design |
|---|---|---|---|---|
| `lit_*` (`Weak.Prom.PF`) | 32 | 31: `sail_<row>` for 30 rows, and `sail_mpPtr` (D2-P) | `lb` (with `ref_lb_allowed`) | `lit_mpPtr` if D2-P is killed. The litStep machine certificate behind `lit_lb_allowed` |
| `ref_*` FORBIDDEN (`Weak.Prom.Ref.Lit`) | 48 | 29 `ref_<row>` (C4), and 10 lane H rows | 8 (Q7): addrpoR, mix26a/b/c/dNot/h/i, disjLists | `ref_mixSca` (Q5) |
| `ref_*_exec` | 48 | 29 `<row>_exec` (C4), and 10 lane H | 8 | `ref_mixSca_exec` (Q5) |
| `ref_*` ALLOWED | 29 | 3 `ref_{lb,mp,sb}_allowed` (C4) | 3 + 20, plus 5 only if G covers them (see below) | `iriwCtrlFi` (Q2). Possibly `lbMisa` and mix26d/e/f/g (OPEN) |
| `ref_ioAq` | 1 | — | — | loss (Q10/Q2) |
| Cmp (`Weak.Prom.Cmp`) | 91 | 4 generic → `Ref.rvwmo_complete`, `rvwmo_completeP`, `rvwmo_forbid_of_sailP`, `refForbidden_of`. 29 `refFromLit_*` and 25 `refLit_*` → `ref_<row>`. 4 `refChk_*` → full-condition `ref_<row>` | — | 29 `*_agrees` dropped by design (P18) |
| `mach_*` (`Weak.Prom.Mach.Certs`) | 77 | 39 `_exec` → `<row>_exec` + `rvwmo_completeP`. `mach_{lb,mp,sbT}` → `ref_*_allowed` | 8 `_exec`, and 20 (+5) allowed | `mach_mixSca_exec`. `mach_iriwCtrlFi`. Every other litStep allowed certificate as a machine theorem (Q12) |
| MachTornWit (`Weak.Prom.Mach.TornWit`) | 3 | — | — | all 3 (Q9): cited from U-base in `U-final.md` |
| MachZiccidCyc | 1 | generic `fetch_image_vf0` (kept) | — | the instance is trimmed at PURGE |
| LitNoCmo (`Weak.Prom.Own`) | 4 | Sail line's `SailL.noInvalS`/`noCmo_of` (already exist) | — | not verdicts |
| `sail_mpFF` duplicates | 2 | `SailL.sail_mpFF` (root) | — | duplicates removed by design |
| Supporting (§10) | 18 | see §10 | — | — |

The 3 + 20 + 5 allowed rows are:
- **3** with kernel witnesses: `lb`, `mp`, `sbT`.
- **20** that become oracle rows: `sbFwd`, `ppoca`, `datacoirfi`, `datacoirfiR`, `frirfi`, `rsw`, `w22`, `isa2`,
  `wrc`, `iriw`, `lbAmoPo`, `lbAmoAd`, `lrsc`, `lrldsc`, `lrsdsc_a`–`d`, `lrAmoSc` and `updStuck`.
- **5** that are oracle rows only if lane G covers them, and otherwise losses (OPEN): `lbMisa` and `mix26d`/`e`/`f`/`g`.

### Evidence already lost before U-base (cannot be captured here)

- **48 `mach_<t>_forbidden`.** These were the machine-level FORBIDDEN verdicts for all 48 rows. They lived in
  `MachForbidden{,2,3,4}.lean` and used `MachForbid.lean` and `MachNI.lean` (`notes/progress/S0P2.md:53-75`).
- **`Mach.nota` and `nota_depth`.** These were in `MachNota.lean` + `MachNI.lean` (`S0P2.md:43`, `:67`).
- **Absent at U-base.** `ls Weak/Prom | grep -ci 'MachForbid\|MachNI'` returns 0, and no `theorem nota` exists in
  `Weak/`. `MachNota.lean`'s header still describes `nota`, but the file holds no theorem of that name (see §6).

## 1. `lit_*`: the Core-logic verdicts (CoreLit*.lean, namespace `Weak.Prom.PF`)

- **Notation.** `obs h k = v` is `run.obsLoad h k = some v`. `finalMem a n` is `Mach.finalMem (testImg T) M a n`.
  `done h` is `run.done litDone h ()`.
- **The new outcomes.** The `O_<row>` column uses the plan's notation: `ob h k v`, `dn h n` (`doneL`) and
  `mv a n` (`memVal`).
- **Shape of the new theorems.** Every successor is stated as `sail_<row> : SailForbidden Prog.Lit.<row> O_<row>`.
  This includes `NoErr`, which is the havoc semantics of Q13. The matching spec theorem is
  `ref_<row> : RefForbidden Prog.Lit.<row> O_<row>`, obtained via `refForbidden_of`.
- **Programs.** The new programs are Sail `instruction` lists at RAM addresses (`SLitmus`, §1.1). The plan's
  deviations are listed under Q14.

| # | Theorem (file:line) | Test | Statement: forbidden outcome over `validRun litStep (testImg T) () (progs T) M run` | Axioms | Successor (lane of `sail_<row>`; `ref_`/`_exec` are C4) | New `O_<row>` (plan §1.7) | Notes |
|---|---|---|---|---|---|---|---|
| 1 | `lit_lbdd` (CoreLit.lean:585) | `lbdd` | `¬(obs 0 0 = 1 ∧ obs 1 0 = 1)` | A | `sail_lbdd` + `ref_lbdd` + `lbdd_exec` (A1a (root, retargeted)) | `ob 0 0 1 ∧ ob 1 0 1` |  |
| 2 | `lit_lbfd` (CoreLit.lean:608) | `lbDatas` | `¬(obs 0 0 = 1 ∧ obs 1 0 = 1)` | A | `sail_lbDatas` + `ref_lbDatas` + `lbDatas_exec` (D2) | `ob 0 0 1 ∧ ob 1 0 1` | proves RefTests `lbDatas` (row 3), NOT row 59 `lbfd` (lane H `lbfd59`) |
| 3 | `lit_lbctrl` (CoreLit.lean:629) | `lbCtrls` | `¬(obs 0 0 = 1 ∧ obs 1 0 = 1)` | A | `sail_lbCtrls` + `ref_lbCtrls` + `lbCtrls_exec` (D1a) | `ob 0 0 1 ∧ ob 1 0 1` |  |
| 4 | `lit_lbLrsc` (CoreLit5.lean:565) | `lbLrsc` | `¬(obs 0 0 = 0 ∧ obs 1 0 = 0)` | A | `sail_lbLrsc` + `ref_lbLrsc` + `lbLrsc_exec` (D4) | `ob 0 0 0 ∧ ob 1 0 0` | reservation caveat (Q3) |
| 5 | `lit_oota42` (CoreLit6.lean:216) | `oota42` | `¬(obs 0 0 = 42 ∧ obs 1 0 = 42)` | A | `sail_oota42` + `ref_oota42` + `oota42_exec` (D1a) | `ob 0 0 42 ∧ ob 1 0 42` | stated over `Prog.Lit.lbdd`; corollary of the generalised `lb_core` |
| 6 | `lit_mpFF` (CoreLitMP.lean:139) | `mpFF` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpFF` + `ref_mpFF` + `mpFF_exec` (A1a (root, retargeted)) | `ob 1 0 1 ∧ ob 1 1 0` |  |
| 7 | `lit_mpFFrr` (CoreLitMP.lean:145) | `mpFFrr` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpFFrr` + `ref_mpFFrr` + `mpFFrr_exec` (D1a) | `ob 1 0 1 ∧ ob 1 1 0` |  |
| 8 | `lit_mpFAddr` (CoreLitMP.lean:236) | `mpFAddr` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpFAddr` + `ref_mpFAddr` + `mpFAddr_exec` (D2) | `ob 1 0 1 ∧ ob 1 1 0` |  |
| 9 | `lit_mpAmoRlAq` (CoreLitA.lean:689) | `mpAmoRlAq` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpAmoRlAq` + `ref_mpAmoRlAq` + `mpAmoRlAq_exec` (D3) | `ob 1 0 1 ∧ ob 1 1 0` | AMO swap .rl/.aq |
| 10 | `lit_mpFAmo` (CoreLitA.lean:720) | `mpFAmo` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpFAmo` + `ref_mpFAmo` + `mpFAmo_exec` (D3) | `ob 1 0 1 ∧ ob 1 1 0` | needs `fence_classP` rw,w |
| 11 | `lit_amoStorePart` (CoreLitA.lean:770) | `amoStorePart` | `¬(obs 1 0 = 2 ∧ obs 1 1 = 0)` | A | `sail_amoStorePart` + `ref_amoStorePart` + `amoStorePart_exec` (D3) | `ob 1 0 2 ∧ ob 1 1 0` |  |
| 12 | `lit_mpAmoData` (CoreLitA.lean:803) | `mpAmoData` | `¬(obs 1 0 = 5 ∧ obs 1 1 = 0)` | A | `sail_mpAmoData` + `ref_mpAmoData` + `mpAmoData_exec` (D3) | `ob 1 0 5 ∧ ob 1 1 0` |  |
| 13 | `lit_mpAmoCtrl` (CoreLitA.lean:835) | `mpAmoCtrl` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpAmoCtrl` + `ref_mpAmoCtrl` + `mpAmoCtrl_exec` (D3) | `ob 1 0 1 ∧ ob 1 1 0` |  |
| 14 | `lit_mpPtr` (CoreLitP.lean:391) | `PF.mpPtr` | `validRun (litStepF accPtr) (testImg mpPtr) () (progs mpPtr) M run → ∀ h e, e ∈ run.trace h → e.1 ≠ LSilent` (no load-access fault) | A | `sail_mpPtr` (+ `ref_mpPtr` if D2-P lands) (D2-P) | `∃ h < 2, ∃ l ∈ T h, ∃ b tvs, l = LIFetch b tvs ∧ ¬(codeBase h ≤ b ≤ endPC h)` | not a RefTests test; old claim "no access fault" over `litStepF accPtr`; `ref_mpPtr` only if D2-P lands; D2-P kill (> 600 lines) = owner-approved loss, `lit_mpPtr` stays checked at U-base |
| 15 | `lit_parInc` (CoreLitPI.lean:204) | `parInc` | `done 0 → done 1 → finalMem X 4 ≠ 1` | A | `sail_parInc` + `ref_parInc` + `parInc_exec` (D3) | `dn 0 2 ∧ dn 1 2 ∧ mv X 4 = 1` | AMO add; an AMO is 2 memory entries |
| 16 | `lit_datarfi` (CoreLitDR.lean:223) | `datarfi` | `¬(obs 1 0 = 1 ∧ obs 1 2 = 0)` | A | `sail_datarfi` + `ref_datarfi` + `datarfi_exec` (D2) | `ob 1 0 1 ∧ ob 1 2 0` |  |
| 17 | `lit_coWW` (CoreLitCo.lean:40) | `coWW` | `done 0 → finalMem X 4 = 2` | A | `sail_coWW` + `ref_coWW` + `coWW_exec` (D1b) | `dn 0 2 ∧ mv X 4 ≠ 2` |  |
| 18 | `lit_coWR0` (CoreLitCo.lean:101) | `coWR0` | `¬obs 0 0 = 0` | A | `sail_coWR0` + `ref_coWR0` + `coWR0_exec` (D1b) | `dn 0 2 ∧ ¬(ob 0 0 1 ∧ mv X 4 = 1)` | old = sub-outcome; new = full herd condition (S5) |
| 19 | `lit_coWR` (CoreLitCo.lean:140) | `coWR` | `¬(finalMem X 8 = 1 ∧ obs 0 0 = 2)` | A | `sail_coWR` + `ref_coWR` + `coWR_exec` (D1b) | `mv X 8 = 1 ∧ ob 0 0 2` |  |
| 20 | `lit_coRW1` (CoreLitCo.lean:205) | `coRW1` | `¬obs 0 0 = 1` | A | `sail_coRW1` + `ref_coRW1` + `coRW1_exec` (D1b) | `dn 0 2 ∧ ¬(ob 0 0 0 ∧ mv X 4 = 1)` | old = sub-outcome; new = full herd condition (S5) |
| 21 | `lit_coRW2` (CoreLitCo.lean:244) | `coRW2` | `done 1 → ¬(obs 1 0 = 1 ∧ finalMem X 4 = 1)` | A | `sail_coRW2` + `ref_coRW2` + `coRW2_exec` (D1b) | `dn 0 1 ∧ dn 1 2 ∧ ¬((ob 1 0 0 ∧ (mv X 4 = 2 ∨ mv X 4 = 1)) ∨ (ob 1 0 1 ∧ mv X 4 = 2))` | old = sub-outcome; new = full herd condition (S5) |
| 22 | `lit_coRR` (CoreLitCo.lean:317) | `coRR` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_coRR` + `ref_coRR` + `coRR_exec` (D1b) | `dn 0 1 ∧ dn 1 2 ∧ ¬(mv X 4 = 1 ∧ ((ob 1 0 0 ∧ (ob 1 1 0 ∨ ob 1 1 1)) ∨ (ob 1 0 1 ∧ ob 1 1 1)))` | old = sub-outcome; new = full herd condition (S5) |
| 23 | `lit_coRR2` (CoreLitCo.lean:364) | `coRR2` | `¬(obs 2 0 = 1 ∧ obs 2 1 = 2 ∧ obs 3 0 = 2 ∧ obs 3 1 = 1)` | A | `sail_coRR2` + `ref_coRR2` + `coRR2_exec` (D1b) | `ob 2 0 1 ∧ ob 2 1 2 ∧ ob 3 0 2 ∧ ob 3 1 1` |  |
| 24 | `lit_sbFF` (CoreLitF.lean:62) | `sbFF` | `¬(obs 0 0 = 0 ∧ obs 1 0 = 0)` | A | `sail_sbFF` + `ref_sbFF` + `sbFF_exec` (D1a) | `ob 0 0 0 ∧ ob 1 0 0` |  |
| 25 | `lit_isa2F` (CoreLitF.lean:121) | `isa2F` | `¬(obs 1 0 = 1 ∧ obs 2 0 = 1 ∧ obs 2 1 = 0)` | A | `sail_isa2F` + `ref_isa2F` + `isa2F_exec` (D1a) | `ob 1 0 1 ∧ ob 2 0 1 ∧ ob 2 1 0` |  |
| 26 | `lit_wrcF` (CoreLitF.lean:205) | `wrcF` | `¬(obs 1 0 = 1 ∧ obs 2 0 = 1 ∧ obs 2 1 = 0)` | A | `sail_wrcF` + `ref_wrcF` + `wrcF_exec` (D1a) | `ob 1 0 1 ∧ ob 2 0 1 ∧ ob 2 1 0` |  |
| 27 | `lit_iriwF` (CoreLitF.lean:283) | `iriwF` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0 ∧ obs 3 0 = 1 ∧ obs 3 1 = 0)` | A | `sail_iriwF` + `ref_iriwF` + `iriwF_exec` (D1a) | `ob 1 0 1 ∧ ob 1 1 0 ∧ ob 3 0 1 ∧ ob 3 1 0` |  |
| 28 | `lit_w22F` (CoreLitF.lean:393) | `w22F` | `done 0 → done 1 → ¬(finalMem X 4 = 2 ∧ finalMem Y 4 = 2)` | A | `sail_w22F` + `ref_w22F` + `w22F_exec` (D1a) | `dn 0 2 ∧ dn 1 2 ∧ mv X 4 = 2 ∧ mv Y 4 = 2` |  |
| 29 | `lit_lrScSc` (CoreLitM.lean:123) | `lrScSc` | `∀ (s : Mach.Cert.LP), PF.PFRun.done PF.litFin run 0 s → ¬(s.rd 11 = 1 ∧ s.rd 13 = 0)` | A | `sail_lrScSc` + `ref_lrScSc` + `lrScSc_exec` (D4) | `∃ l rest, memL (T 0) = l :: LExFail :: rest ∧ l.isExLoad ∧ ∃ l' ∈ rest, l'.isExStore` | old outcome on final registers (x11=1 ∧ x13=0); new over memory entries; reservation caveat (Q3) |
| 30 | `lit_mixSca` (CoreLitM.lean:193) | `mixSca` | `¬(obs 2 0 = 513 (0x0201) ∧ finalMem X 1 = 2)` | A | `sail_mixSca` (D2) | `ob 2 0 0x0201 ∧ mv X 1 = 2` | mixed size: `sail_mixSca` only, NO `ref_mixSca` successor (Q5, NA-6) |
| 31 | `lit_addrpo` (CoreLitAd.lean:169) | `addrpo` | `¬(obs 0 0 = 1 ∧ obs 1 0 = Z)` | A | `sail_addrpo` + `ref_addrpo` + `addrpo_exec` (D2) | `ob 0 0 1 ∧ ob 1 0 locZ` | deviation: `lwu` pointer, RAM address `locZ` (Q14); proof by escape (`sail_adequacy_g`); `NoErr` per Q13 (D2-P, else A1c, else `sail_addrpo_valid` listed) |
| 32 | `lit_lb_allowed` (CoreLit.lean:660) | `lb` | ALLOWED: `allowedMach Lit.lb` (`:= Mach.Certs.mach_lb`, a litStep certificate) | A | `ref_lb_allowed` (C4, kernel witness, Q12) + lane G oracle row | — | the litStep machine certificate itself has no `pstepV2P` successor theorem (a machine run follows from `rvwmo_completeP` applied to the witness, not a planned named theorem): partial loss, evidence kept at U-base |


## 2. `ref_*` and `ref_*_exec`: the reference verdicts (RefLitmus.lean, RefLitmus2.lean, namespace `Weak.Prom.Ref.Lit`)

There are 126 theorems: 48 FORBIDDEN, 48 `_exec`, 29 ALLOWED, and `ref_ioAq`. Each is proved by `decide +kernel`
through `forbid_sound`, `exists_sound` or `probe_sound` (RefCheck.lean). The three statement shapes are:

| Theorem | Statement | Meaning |
|---|---|---|
| `ref_<t>` (FORBIDDEN) | `forbiddenRef Lit.<t>` | `∀ chs ν g, progExec T chs ν g → ¬ outcome T chs ν g` |
| `ref_<t>_exec` | `allowedRef (anyOutcome Lit.<t>)` | the test has an execution, so the verdict is not vacuous |
| `ref_<t>` (ALLOWED) | `allowedRef Lit.<t>` | `∃ chs ν g, progExec T chs ν g ∧ outcome T chs ν g` |

How to read the table:
- **Condition.** The herd condition is the test's `cond`, read from RefTests.lean. `h:xR=v` is register R of hart h
  at the end; `[a]n=v` is the n-byte little-endian value at `a`.
- **Herd file.** This column names the repository file whenever the U-base oracle's `handRows` lists one. The
  structural equality of those files is re-checked in `U-verdicts.md` (31/31).

| Row test | Verdict | Herd condition (`exists`) | Old theorems (RefLitmus*.lean:line) | Axioms | herd file | Successor |
|---|---|---|---|---|---|---|
| `lb` | ALLOWED | `0:x5=1 ∧ 1:x5=1` | `ref_lb` (RefLitmus.lean:17) | A | `non-mixed-size/BASIC_2_THREAD/LB.litmus` | `ref_lb_allowed` (C4, kernel witness, Q12) + lane G oracle row |
| `lbdd` | FORBIDDEN | `0:x5=1 ∧ 1:x5=1` | `ref_lbdd` (RefLitmus.lean:20), `ref_lbdd_exec` (RefLitmus.lean:22) | A | hand | `ref_lbdd` + `lbdd_exec` (C4, via `refForbidden_of … sail_lbdd`) |
| `lbDatas` | FORBIDDEN | `0:x5=1 ∧ 1:x5=1` | `ref_lbDatas` (RefLitmus.lean:25), `ref_lbDatas_exec` (RefLitmus.lean:27) | A | `non-mixed-size/BASIC_2_THREAD/LB+datas.litmus` | `ref_lbDatas` + `lbDatas_exec` (C4, via `refForbidden_of … sail_lbDatas`) |
| `lbCtrls` | FORBIDDEN | `0:x5=1 ∧ 1:x5=1` | `ref_lbCtrls` (RefLitmus.lean:30), `ref_lbCtrls_exec` (RefLitmus.lean:32) | A | `non-mixed-size/BASIC_2_THREAD/LB+ctrls.litmus` | `ref_lbCtrls` + `lbCtrls_exec` (C4, via `refForbidden_of … sail_lbCtrls`) |
| `lbCtrlsBeq` | FORBIDDEN | `0:x5=1 ∧ 1:x5=1` | `ref_lbCtrlsBeq` (RefLitmus.lean:35), `ref_lbCtrlsBeq_exec` (RefLitmus.lean:37) | A | hand | lane H: `sail_lbCtrlsBeq` + `ref_lbCtrlsBeq` + `lbCtrlsBeq_exec` |
| `lbLrsc` | FORBIDDEN | `0:x10=0 ∧ 1:x13=0` | `ref_lbLrsc` (RefLitmus.lean:40), `ref_lbLrsc_exec` (RefLitmus.lean:42) | A | hand | `ref_lbLrsc` + `lbLrsc_exec` (C4, via `refForbidden_of … sail_lbLrsc`) |
| `oota42` | FORBIDDEN | `0:x5=42 ∧ 1:x5=42` | `ref_oota42` (RefLitmus.lean:45), `ref_oota42_exec` (RefLitmus.lean:47) | A | hand | `ref_oota42` + `oota42_exec` (C4, via `refForbidden_of … sail_oota42`) |
| `mp` | ALLOWED | `1:x5=1 ∧ 1:x7=0` | `ref_mp` (RefLitmus.lean:50) | A | `non-mixed-size/BASIC_2_THREAD/MP.litmus` | `ref_mp_allowed` (C4, kernel witness, Q12) + lane G oracle row |
| `mpFF` | FORBIDDEN | `1:x5=1 ∧ 1:x7=0` | `ref_mpFF` (RefLitmus.lean:53), `ref_mpFF_exec` (RefLitmus.lean:55) | A | `non-mixed-size/SAFE/MP+fence.w.w+fence.r.rw.litmus` | `ref_mpFF` + `mpFF_exec` (C4, via `refForbidden_of … sail_mpFF`) |
| `mpFFrr` | FORBIDDEN | `1:x5=1 ∧ 1:x7=0` | `ref_mpFFrr` (RefLitmus.lean:58), `ref_mpFFrr_exec` (RefLitmus.lean:60) | A | hand | `ref_mpFFrr` + `mpFFrr_exec` (C4, via `refForbidden_of … sail_mpFFrr`) |
| `mpFAddr` | FORBIDDEN | `1:x5=1 ∧ 1:x8=0` | `ref_mpFAddr` (RefLitmus.lean:63), `ref_mpFAddr_exec` (RefLitmus.lean:65) | A | `non-mixed-size/SAFE/MP+fence.w.w+addr.litmus` | `ref_mpFAddr` + `mpFAddr_exec` (C4, via `refForbidden_of … sail_mpFAddr`) |
| `mpAmoRlAq` | FORBIDDEN | `1:x10=1 ∧ 1:x11=0` | `ref_mpAmoRlAq` (RefLitmus.lean:68), `ref_mpAmoRlAq_exec` (RefLitmus.lean:70) | A | hand | `ref_mpAmoRlAq` + `mpAmoRlAq_exec` (C4, via `refForbidden_of … sail_mpAmoRlAq`) |
| `mpFAmo` | FORBIDDEN | `1:x10=1 ∧ 1:x11=0` | `ref_mpFAmo` (RefLitmus.lean:73), `ref_mpFAmo_exec` (RefLitmus.lean:75) | A | hand | `ref_mpFAmo` + `mpFAmo_exec` (C4, via `refForbidden_of … sail_mpFAmo`) |
| `amoStorePart` | FORBIDDEN | `1:x10=2 ∧ 1:x11=0` | `ref_amoStorePart` (RefLitmus.lean:78), `ref_amoStorePart_exec` (RefLitmus.lean:80) | A | hand | `ref_amoStorePart` + `amoStorePart_exec` (C4, via `refForbidden_of … sail_amoStorePart`) |
| `sbT` | ALLOWED | `0:x7=0 ∧ 1:x7=0` | `ref_sbT` (RefLitmus.lean:83) | A | `non-mixed-size/BASIC_2_THREAD/SB.litmus` | `ref_sb_allowed` (C4, kernel witness, Q12) + lane G oracle row |
| `sbFF` | FORBIDDEN | `0:x7=0 ∧ 1:x7=0` | `ref_sbFF` (RefLitmus.lean:86), `ref_sbFF_exec` (RefLitmus.lean:88) | A | `non-mixed-size/BASIC_2_THREAD/SB+fence.rw.rws.litmus` | `ref_sbFF` + `sbFF_exec` (C4, via `refForbidden_of … sail_sbFF`) |
| `sbFwd` | ALLOWED | `0:x7=1 ∧ 0:x8=0 ∧ 1:x7=1 ∧ 1:x8=0` | `ref_sbFwd` (RefLitmus.lean:91) | A | `non-mixed-size/HAND/SB+rfi-fence.r.rs.litmus` | lane G oracle row (differential evidence, not a theorem; Q12) |
| `ppoca` | ALLOWED | `1:x5=1 ∧ 1:x9=1 ∧ 1:x11=0` | `ref_ppoca` (RefLitmus.lean:94) | A | `non-mixed-size/HAND/PPOCA.litmus` | lane G oracle row (differential evidence, not a theorem; Q12) |
| `datarfi` | FORBIDDEN | `1:x10=1 ∧ 1:x13=0` | `ref_datarfi` (RefLitmus.lean:97), `ref_datarfi_exec` (RefLitmus.lean:99) | A | hand | `ref_datarfi` + `datarfi_exec` (C4, via `refForbidden_of … sail_datarfi`) |
| `datacoirfi` | ALLOWED | `1:x10=1 ∧ 1:x13=0` | `ref_datacoirfi` (RefLitmus.lean:102) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `datacoirfiR` | ALLOWED | `[Z]4=2 ∧ 1:x5=1 ∧ 1:x10=2 ∧ 1:x12=0` | `ref_datacoirfiR` (RefLitmus.lean:105) | A | `non-mixed-size/HAND/MP+fence.w.w+data-wsi-rfi-addr.litmus` | lane G oracle row (differential evidence, not a theorem; Q12) |
| `addrpo` | FORBIDDEN | `0:x10=1 ∧ 1:x11=Z` | `ref_addrpo` (RefLitmus.lean:108), `ref_addrpo_exec` (RefLitmus.lean:110) | A | hand | `ref_addrpo` + `addrpo_exec` (C4, via `refForbidden_of … sail_addrpo`) |
| `addrpoR` | FORBIDDEN | `0:x5=1 ∧ 1:x5=1` | `ref_addrpoR` (RefLitmus.lean:113), `ref_addrpoR_exec` (RefLitmus.lean:115) | A | `non-mixed-size/HAND/LB+fence.r.rw+addr-po.litmus` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`) |
| `frirfi` | ALLOWED | `1:x10=1 ∧ 1:x11=2 ∧ 1:x12=0` | `ref_frirfi` (RefLitmus.lean:118) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `rsw` | ALLOWED | `1:x5=1 ∧ 1:x13=0` | `ref_rsw` (RefLitmus.lean:121) | A | `non-mixed-size/HAND/RSW.litmus` | lane G oracle row (differential evidence, not a theorem; Q12) |
| `w22` | ALLOWED | `[X]4=2 ∧ [Y]4=2` | `ref_w22` (RefLitmus.lean:124) | A | `non-mixed-size/BASIC_2_THREAD/2+2W.litmus` | lane G oracle row (differential evidence, not a theorem; Q12) |
| `w22F` | FORBIDDEN | `[X]4=2 ∧ [Y]4=2` | `ref_w22F` (RefLitmus.lean:127), `ref_w22F_exec` (RefLitmus.lean:129) | A | `non-mixed-size/SAFE/2+2W+fence.w.ws.litmus` | `ref_w22F` + `w22F_exec` (C4, via `refForbidden_of … sail_w22F`) |
| `coWW` | FORBIDDEN | `¬([X]4=2)` | `ref_coWW` (RefLitmus.lean:132), `ref_coWW_exec` (RefLitmus.lean:134) | A | `non-mixed-size/CO/CoWW.litmus` | `ref_coWW` + `coWW_exec` (C4, via `refForbidden_of … sail_coWW`) |
| `coWR0` | FORBIDDEN | `¬(0:x7=1 ∧ [X]4=1)` | `ref_coWR0` (RefLitmus.lean:137), `ref_coWR0_exec` (RefLitmus.lean:139) | A | `non-mixed-size/CO/CoWR0.litmus` | `ref_coWR0` + `coWR0_exec` (C4, via `refForbidden_of … sail_coWR0`) |
| `coWR` | FORBIDDEN | `[X]8=1 ∧ 0:x7=2` | `ref_coWR` (RefLitmus.lean:142), `ref_coWR_exec` (RefLitmus.lean:144) | A | `non-mixed-size/HAND/CoWR.litmus` | `ref_coWR` + `coWR_exec` (C4, via `refForbidden_of … sail_coWR`) |
| `coRW1` | FORBIDDEN | `¬(0:x5=0 ∧ [X]4=1)` | `ref_coRW1` (RefLitmus.lean:147), `ref_coRW1_exec` (RefLitmus.lean:149) | A | `non-mixed-size/CO/CoRW1.litmus` | `ref_coRW1` + `coRW1_exec` (C4, via `refForbidden_of … sail_coRW1`) |
| `coRW2` | FORBIDDEN | `¬((1:x5=0 ∧ ([X]4=2 ∨ [X]4=1)) ∨ (1:x5=1 ∧ [X]4=2))` | `ref_coRW2` (RefLitmus.lean:152), `ref_coRW2_exec` (RefLitmus.lean:154) | A | `non-mixed-size/CO/CoRW2.litmus` | `ref_coRW2` + `coRW2_exec` (C4, via `refForbidden_of … sail_coRW2`) |
| `coRR` | FORBIDDEN | `¬([X]4=1 ∧ ((1:x5=0 ∧ (1:x7=0 ∨ 1:x7=1)) ∨ (1:x5=1 ∧ 1:x7=1)))` | `ref_coRR` (RefLitmus.lean:157), `ref_coRR_exec` (RefLitmus.lean:159) | A | `non-mixed-size/CO/CoRR.litmus` | `ref_coRR` + `coRR_exec` (C4, via `refForbidden_of … sail_coRR`) |
| `coRR2` | FORBIDDEN | `2:x10=1 ∧ 2:x11=2 ∧ 3:x10=2 ∧ 3:x11=1` | `ref_coRR2` (RefLitmus.lean:162), `ref_coRR2_exec` (RefLitmus.lean:164) | A | hand | `ref_coRR2` + `coRR2_exec` (C4, via `refForbidden_of … sail_coRR2`) |
| `parInc` | FORBIDDEN | `[X]4=1` | `ref_parInc` (RefLitmus.lean:167), `ref_parInc_exec` (RefLitmus.lean:169) | A | hand | `ref_parInc` + `parInc_exec` (C4, via `refForbidden_of … sail_parInc`) |
| `isa2F` | FORBIDDEN | `1:x5=1 ∧ 2:x5=1 ∧ 2:x7=0` | `ref_isa2F` (RefLitmus.lean:172), `ref_isa2F_exec` (RefLitmus.lean:174) | A | `non-mixed-size/SAFE/ISA2+fence.rw.rws.litmus` | `ref_isa2F` + `isa2F_exec` (C4, via `refForbidden_of … sail_isa2F`) |
| `isa2` | ALLOWED | `1:x5=1 ∧ 2:x5=1 ∧ 2:x7=0` | `ref_isa2` (RefLitmus.lean:177) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `wrcF` | FORBIDDEN | `1:x5=1 ∧ 2:x5=1 ∧ 2:x7=0` | `ref_wrcF` (RefLitmus.lean:180), `ref_wrcF_exec` (RefLitmus.lean:182) | A | `non-mixed-size/SAFE/WRC+fence.rw.rws.litmus` | `ref_wrcF` + `wrcF_exec` (C4, via `refForbidden_of … sail_wrcF`) |
| `wrc` | ALLOWED | `1:x5=1 ∧ 2:x5=1 ∧ 2:x7=0` | `ref_wrc` (RefLitmus.lean:185) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `iriwCtrlFi` | ALLOWED | `1:x5=1 ∧ 1:x7=0 ∧ 3:x5=1 ∧ 3:x7=0` | `ref_iriwCtrlFi` (RefLitmus.lean:188) | A | `non-mixed-size/SAFE/IRIW+ctrlfenceis.litmus` | **recorded loss** (uses `fence.i`; Q2: no FENCE.I in scope); evidence at U-base |
| `iriw` | ALLOWED | `1:x5=1 ∧ 1:x7=0 ∧ 3:x5=1 ∧ 3:x7=0` | `ref_iriw` (RefLitmus.lean:191) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `iriwF` | FORBIDDEN | `1:x5=1 ∧ 1:x7=0 ∧ 3:x5=1 ∧ 3:x7=0` | `ref_iriwF` (RefLitmus.lean:194), `ref_iriwF_exec` (RefLitmus.lean:196) | A | `non-mixed-size/SAFE/IRIW+fence.r.rws.litmus` | `ref_iriwF` + `iriwF_exec` (C4, via `refForbidden_of … sail_iriwF`) |
| `mix26a` | FORBIDDEN | `1:x2=0x1100` | `ref_mix26a` (RefLitmus2.lean:17), `ref_mix26a_exec` (RefLitmus2.lean:19) | A | `mixed-size/SF_THESIS/HAND/MP+sis.litmus` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); mixed size: G must run it beyond the 4068-test Sail-scope corpus (OPEN) |
| `mix26b` | FORBIDDEN | `1:x2=0x1100` | `ref_mix26b` (RefLitmus2.lean:22), `ref_mix26b_exec` (RefLitmus2.lean:24) | A | `mixed-size/SF_THESIS/HAND/MP+fence.rw.rw+si.litmus` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); mixed size: G must run it beyond the 4068-test Sail-scope corpus (OPEN) |
| `mix26c` | FORBIDDEN | `[X]2=0x1120 ∧ 1:x2=0x0020 ∧ 1:x3=0x1120` | `ref_mix26c` (RefLitmus2.lean:27), `ref_mix26c_exec` (RefLitmus2.lean:29) | A | `mixed-size/SF_THESIS/HAND/WRR+2W+sis.litmus` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); mixed size: G must run it beyond the 4068-test Sail-scope corpus (OPEN) |
| `mix26d` | ALLOWED | `0:x4=0x13221110` | `ref_mix26d` (RefLitmus2.lean:32) | A | `mixed-size/SF_THESIS/HAND/MIX1.litmus` | lane G oracle row if G runs mixed-size tests (G's mandated corpus is the 4068 non-mixed Sail-scope tests) — else **recorded loss** (OPEN) |
| `mix26dNot` | FORBIDDEN | `¬(0:x4=0x13221110)` | `ref_mix26dNot` (RefLitmus2.lean:35), `ref_mix26dNot_exec` (RefLitmus2.lean:37) | A | `mixed-size/SF_THESIS/HAND/MIX1.litmus` (negated condition)`` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); mixed size: G must run it beyond the 4068-test Sail-scope corpus (OPEN) |
| `mix26e` | ALLOWED | `0:x10=1 ∧ 1:x11=1 ∧ 1:x12=0 ∧ 1:x13=1 ∧ 1:x14=0` | `ref_mix26e` (RefLitmus2.lean:40) | A | hand | lane G oracle row if G runs mixed-size tests (G's mandated corpus is the 4068 non-mixed Sail-scope tests) — else **recorded loss** (OPEN) |
| `mix26f` | ALLOWED | `0:x10=1 ∧ 1:x11=1 ∧ 1:x12=0` | `ref_mix26f` (RefLitmus2.lean:43) | A | hand | lane G oracle row if G runs mixed-size tests (G's mandated corpus is the 4068 non-mixed Sail-scope tests) — else **recorded loss** (OPEN) |
| `mix26g` | ALLOWED | `0:x10=1 ∧ 1:x11=0x100000001 ∧ 1:x12=1` | `ref_mix26g` (RefLitmus2.lean:46) | A | hand | lane G oracle row if G runs mixed-size tests (G's mandated corpus is the 4068 non-mixed Sail-scope tests) — else **recorded loss** (OPEN) |
| `mix26h` | FORBIDDEN | `[X]8=0x100000001 ∧ 0:x5=0 ∧ 0:x8=0 ∧ 1:x5=0 ∧ 1:x8=0` | `ref_mix26h` (RefLitmus2.lean:49), `ref_mix26h_exec` (RefLitmus2.lean:51) | A | `mixed-size/HAND/LR-SC-mixed1.litmus` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); mixed size: G must run it beyond the 4068-test Sail-scope corpus (OPEN) |
| `mix26i` | FORBIDDEN | `[X]8=0x100000001 ∧ [Y]4=1 ∧ [Z]4=1 ∧ 0:x5=0 ∧ 0:x8=0 ∧ 1:x5=0 ∧ 1:x8=0` | `ref_mix26i` (RefLitmus2.lean:54), `ref_mix26i_exec` (RefLitmus2.lean:56) | A | `mixed-size/HAND/LR-SC-mixed2.litmus` | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); mixed size: G must run it beyond the 4068-test Sail-scope corpus (OPEN) |
| `mpAmoData` | FORBIDDEN | `1:x11=5 ∧ 1:x12=0` | `ref_mpAmoData` (RefLitmus2.lean:59), `ref_mpAmoData_exec` (RefLitmus2.lean:61) | A | hand | `ref_mpAmoData` + `mpAmoData_exec` (C4, via `refForbidden_of … sail_mpAmoData`) |
| `mpAmoCtrl` | FORBIDDEN | `1:x11=1 ∧ 1:x12=0` | `ref_mpAmoCtrl` (RefLitmus2.lean:64), `ref_mpAmoCtrl_exec` (RefLitmus2.lean:66) | A | hand | `ref_mpAmoCtrl` + `mpAmoCtrl_exec` (C4, via `refForbidden_of … sail_mpAmoCtrl`) |
| `lbAmoPo` | ALLOWED | `1:x11=1 ∧ 0:x10=1` | `ref_lbAmoPo` (RefLitmus2.lean:69) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lbAmoAd` | ALLOWED | `0:x10=0x41 ∧ 1:x11=0x41` | `ref_lbAmoAd` (RefLitmus2.lean:72) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrsc` | ALLOWED | `0:x11=0` | `ref_lrsc` (RefLitmus2.lean:75) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrldsc` | ALLOWED | `0:x11=0` | `ref_lrldsc` (RefLitmus2.lean:78) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `mixSca` | FORBIDDEN | `2:x10=0x0201 ∧ [X]1=2` | `ref_mixSca` (RefLitmus2.lean:81), `ref_mixSca_exec` (RefLitmus2.lean:83) | A | hand | `sail_mixSca` (D2) only; `ref_mixSca`/`ref_mixSca_exec`: **recorded loss** (Q5: NA-6, mixed size; evidence at U-base) |
| `lrsdsc_a` | ALLOWED | `0:x28=0` | `ref_lrsdsc_a` (RefLitmus2.lean:86) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrsdsc_b` | ALLOWED | `0:x28=0` | `ref_lrsdsc_b` (RefLitmus2.lean:89) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrsdsc_c` | ALLOWED | `0:x28=0` | `ref_lrsdsc_c` (RefLitmus2.lean:92) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrsdsc_d` | ALLOWED | `0:x28=0` | `ref_lrsdsc_d` (RefLitmus2.lean:95) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrAmoSc` | ALLOWED | `0:x11=0` | `ref_lrAmoSc` (RefLitmus2.lean:98) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `lrScSc` | FORBIDDEN | `0:x11=1 ∧ 0:x13=0` | `ref_lrScSc` (RefLitmus2.lean:101), `ref_lrScSc_exec` (RefLitmus2.lean:103) | A | hand | `ref_lrScSc` + `lrScSc_exec` (C4, via `refForbidden_of … sail_lrScSc`) |
| `lbMisa` | ALLOWED | `0:x10=misaV ∧ 1:x11=misaV` | `ref_lbMisa` (RefLitmus2.lean:106) | A | hand | lane G oracle row only if `wkX` runs `csrr misa` (no kit class; the S0P3 Sail driver had `csrr` out of scope) — else **recorded loss** (OPEN) |
| `wsub` | FORBIDDEN | `1:x10=1 ∧ [X]4=3` | `ref_wsub` (RefLitmus2.lean:109), `ref_wsub_exec` (RefLitmus2.lean:111) | A | hand | lane H: `sail_wsub` + `ref_wsub` + `wsub_exec` |
| `armWeak` | FORBIDDEN | `0:x10=1` | `ref_armWeak` (RefLitmus2.lean:114), `ref_armWeak_exec` (RefLitmus2.lean:116) | A | hand | lane H: `sail_armWeak` + `ref_armWeak` + `armWeak_exec` |
| `lbAcq` | FORBIDDEN | `0:x10=1` | `ref_lbAcq` (RefLitmus2.lean:119), `ref_lbAcq_exec` (RefLitmus2.lean:121) | A | hand | lane H: `sail_lbAcq` + `ref_lbAcq` + `lbAcq_exec` |
| `lbRel` | FORBIDDEN | `0:x10=1` | `ref_lbRel` (RefLitmus2.lean:124), `ref_lbRel_exec` (RefLitmus2.lean:126) | A | hand | lane H: `sail_lbRel` + `ref_lbRel` + `lbRel_exec` |
| `updStuck` | ALLOWED | `0:x10=1 ∧ 0:x11=0` | `ref_updStuck` (RefLitmus2.lean:129) | A | hand | lane G oracle row (differential evidence, not a theorem; Q12) |
| `coh` | FORBIDDEN | `0:x10=2 ∧ 1:x10=1` | `ref_coh` (RefLitmus2.lean:132), `ref_coh_exec` (RefLitmus2.lean:134) | A | hand | lane H: `sail_coh` + `ref_coh` + `coh_exec` |
| `seqT` | FORBIDDEN | `0:x10=1` | `ref_seqT` (RefLitmus2.lean:137), `ref_seqT_exec` (RefLitmus2.lean:139) | A | hand | lane H: `sail_seqT` + `ref_seqT` + `seqT_exec` |
| `lbfd` | FORBIDDEN | `0:x10=1 ∧ 1:x11=1` | `ref_lbfd` (RefLitmus2.lean:142), `ref_lbfd_exec` (RefLitmus2.lean:144) | A | hand | lane H: `sail_lbfd59` + `ref_lbfd59` + `lbfd59_exec` |
| `rng` | FORBIDDEN | `¬(0:x10=0)` | `ref_rng` (RefLitmus2.lean:147), `ref_rng_exec` (RefLitmus2.lean:149) | A | hand | lane H: `sail_rng` + `ref_rng` + `rng_exec` |
| `disjLists` | FORBIDDEN | `0:x10=B ∧ 1:x11=A` | `ref_disjLists` (RefLitmus2.lean:152), `ref_disjLists_exec` (RefLitmus2.lean:154) | A | hand | lane G oracle row (differential evidence, not a theorem; Q7 decision, recorded in `U-final.md`); pointers in memory, no herd file: G must assemble it by hand (OPEN) |
| `ioAq` (probe F-S3) | probe | `∃ ν g, progExec ioAq [[]] ν g ∧ gB g (0,1) (0,0)` (gmo puts the MMIO store before the acquiring AMO) | `ref_ioAq` (RefLitmus2.lean:170) | A | — | **recorded loss** (Q10/Q2: I/O region, no devices in scope); evidence at U-base |
| `ramAq` | FORBIDDEN | `1:x10=1 ∧ 1:x11=0` | `ref_ramAq` (RefLitmus2.lean:180), `ref_ramAq_exec` (RefLitmus2.lean:181) | A | hand | lane H: `sail_ramAq` + `ref_ramAq` + `ramAq_exec` |


## 3. Cmp corollaries: "ref ⇒ mach ⇒ lit" (CmpLit.lean, CmpLitT.lean, CmpLitB.lean, namespace `Weak.Prom.Cmp`)

There are 91 theorems: 4 generic, and 87 for the 29 rows that have a `lit_` proof, mixSca excepted. They go through
the old completeness theorem `Cmp.rvwmo_complete` (§10).

**The generic four:**

| Theorem (file:line) | Statement | Axioms | Successor |
|---|---|---|---|
| `refFromLit` (CmpLit.lean:133) | `progS3bB T → uniformB T s → 0 < s → (∀ M run, validRun litStep (testImg T) () (progs T) M run → (∀ h < |harts|, done h) → Q run.obsLoad (finalMem (testImg T) M)) → ∀ chs ν g, progExec T chs ν g → ∀ trs, runAll = some trs → Q (refObsLoad …) (refFinalMem …)` | A | `rvwmo_forbid_of_sailP` (C4), built on `Ref.rvwmo_complete` / `rvwmo_completeP` (C3) |
| `forbid_of_lit` (CmpLit.lean:158) | the same premises, plus a bridge from the outcome to `¬Q`, give `forbiddenRef T` | A | `refForbidden_of` (C4) |
| `refChk` (CmpLit.lean:400) | `forbiddenRef T → (R → cond) → ∀ chs ν g, progExec T chs ν g → ∀ trs, runAll = some trs → ¬ R (refObsLoad …) (refFinalMem …)` (moves a verdict onto a sub-outcome) | **P** | none needed: the coherence rows now use the full herd condition (review S5) |
| `refFromLitReg` (CmpLitB.lean:29) | like `refFromLit`, but `Q` is over the final registers (`regOf cfg`, `finalReg trs ν`) and needs `allDone` | A | none needed: `lrScSc`'s outcome now reads memory entries (`memL`, §1.7) |

**Per row.** Each row has the following theorems:

| Theorem | Statement |
|---|---|
| `refFromLit_<t>` | `∀ chs ν g, progExec Lit.<t> chs ν g → ∀ trs, Lit.<t>.runAll chs = some trs → Q_ref` |
| `refLit_<t>` | `forbiddenRef Lit.<t>` |
| `refLit_<t>_agrees` | `refLit_<t> = Lit.ref_<t>` |
| `refChk_<t>` (coherence sub-outcome rows) | the same `Q_ref`, obtained by `refChk` from `ref_<t>` |
| `refFromLit_<t>_agrees` (coherence sub-outcome rows) | `refFromLit_<t> = refChk_<t>` |

In the `Q_ref` column:
- `obs h k = v` is `refObsLoad (conc T trs ν g) h k = some v`;
- `finalMem a n` is `refFinalMem (conc …) a n`;
- `reg h xR` is `finalReg trs ν h R`.

| Test | `refFromLit_<t>`: the reference-level Q (statement after `∀ chs ν g, progExec Lit.<t> chs ν g → ∀ trs, Lit.<t>.runAll chs = some trs →`) | Old theorems (file:line) | Axioms | Successor |
|---|---|---|---|---|
| `lbdd` | `¬(obs 0 0 = 1 ∧ obs 1 0 = 1)` | `refFromLit_lbdd` (CmpLitT.lean:27), `refLit_lbdd` (CmpLitT.lean:32), `refLit_lbdd_agrees` (CmpLitT.lean:42) | A | `ref_lbdd` (C4, `refForbidden_of … sail_lbdd`); `refLit_lbdd_agrees` dropped by design (one outcome per row, P18) |
| `lbDatas` | `¬(obs 0 0 = 1 ∧ obs 1 0 = 1)` | `refFromLit_lbDatas` (CmpLitT.lean:46), `refLit_lbDatas` (CmpLitT.lean:51), `refLit_lbDatas_agrees` (CmpLitT.lean:61) | A | `ref_lbDatas` (C4, `refForbidden_of … sail_lbDatas`); `refLit_lbDatas_agrees` dropped by design (one outcome per row, P18) |
| `lbCtrls` | `¬(obs 0 0 = 1 ∧ obs 1 0 = 1)` | `refFromLit_lbCtrls` (CmpLitT.lean:65), `refLit_lbCtrls` (CmpLitT.lean:70), `refLit_lbCtrls_agrees` (CmpLitT.lean:80) | A | `ref_lbCtrls` (C4, `refForbidden_of … sail_lbCtrls`); `refLit_lbCtrls_agrees` dropped by design (one outcome per row, P18) |
| `oota42` | `¬(obs 0 0 = 42 ∧ obs 1 0 = 42)` | `refFromLit_oota42` (CmpLitT.lean:84), `refLit_oota42` (CmpLitT.lean:89), `refLit_oota42_agrees` (CmpLitT.lean:99) | A | `ref_oota42` (C4, `refForbidden_of … sail_oota42`); `refLit_oota42_agrees` dropped by design (one outcome per row, P18) |
| `mpFF` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_mpFF` (CmpLitT.lean:103), `refLit_mpFF` (CmpLitT.lean:108), `refLit_mpFF_agrees` (CmpLitT.lean:118) | A | `ref_mpFF` (C4, `refForbidden_of … sail_mpFF`); `refLit_mpFF_agrees` dropped by design (one outcome per row, P18) |
| `mpFFrr` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_mpFFrr` (CmpLitT.lean:122), `refLit_mpFFrr` (CmpLitT.lean:127), `refLit_mpFFrr_agrees` (CmpLitT.lean:137) | A | `ref_mpFFrr` (C4, `refForbidden_of … sail_mpFFrr`); `refLit_mpFFrr_agrees` dropped by design (one outcome per row, P18) |
| `mpFAddr` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_mpFAddr` (CmpLitT.lean:141), `refLit_mpFAddr` (CmpLitT.lean:146), `refLit_mpFAddr_agrees` (CmpLitT.lean:156) | A | `ref_mpFAddr` (C4, `refForbidden_of … sail_mpFAddr`); `refLit_mpFAddr_agrees` dropped by design (one outcome per row, P18) |
| `sbFF` | `¬(obs 0 0 = 0 ∧ obs 1 0 = 0)` | `refFromLit_sbFF` (CmpLitT.lean:160), `refLit_sbFF` (CmpLitT.lean:165), `refLit_sbFF_agrees` (CmpLitT.lean:175) | A | `ref_sbFF` (C4, `refForbidden_of … sail_sbFF`); `refLit_sbFF_agrees` dropped by design (one outcome per row, P18) |
| `isa2F` | `¬(obs 1 0 = 1 ∧ obs 2 0 = 1 ∧ obs 2 1 = 0)` | `refFromLit_isa2F` (CmpLitT.lean:179), `refLit_isa2F` (CmpLitT.lean:184), `refLit_isa2F_agrees` (CmpLitT.lean:195) | A | `ref_isa2F` (C4, `refForbidden_of … sail_isa2F`); `refLit_isa2F_agrees` dropped by design (one outcome per row, P18) |
| `wrcF` | `¬(obs 1 0 = 1 ∧ obs 2 0 = 1 ∧ obs 2 1 = 0)` | `refFromLit_wrcF` (CmpLitT.lean:199), `refLit_wrcF` (CmpLitT.lean:204), `refLit_wrcF_agrees` (CmpLitT.lean:215) | A | `ref_wrcF` (C4, `refForbidden_of … sail_wrcF`); `refLit_wrcF_agrees` dropped by design (one outcome per row, P18) |
| `iriwF` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0 ∧ obs 3 0 = 1 ∧ obs 3 1 = 0)` | `refFromLit_iriwF` (CmpLitT.lean:219), `refLit_iriwF` (CmpLitT.lean:224), `refLit_iriwF_agrees` (CmpLitT.lean:236) | A | `ref_iriwF` (C4, `refForbidden_of … sail_iriwF`); `refLit_iriwF_agrees` dropped by design (one outcome per row, P18) |
| `datarfi` | `¬(obs 1 0 = 1 ∧ obs 1 2 = 0)` | `refFromLit_datarfi` (CmpLitT.lean:240), `refLit_datarfi` (CmpLitT.lean:245), `refLit_datarfi_agrees` (CmpLitT.lean:255) | A | `ref_datarfi` (C4, `refForbidden_of … sail_datarfi`); `refLit_datarfi_agrees` dropped by design (one outcome per row, P18) |
| `addrpo` | `¬(obs 0 0 = 1 ∧ obs 1 0 = Z)` | `refFromLit_addrpo` (CmpLitT.lean:259), `refLit_addrpo` (CmpLitT.lean:264), `refLit_addrpo_agrees` (CmpLitT.lean:274) | A | `ref_addrpo` (C4, `refForbidden_of … sail_addrpo`); `refLit_addrpo_agrees` dropped by design (one outcome per row, P18) |
| `coRR2` | `¬(obs 2 0 = 1 ∧ obs 2 1 = 2 ∧ obs 3 0 = 2 ∧ obs 3 1 = 1)` | `refFromLit_coRR2` (CmpLitT.lean:278), `refLit_coRR2` (CmpLitT.lean:283), `refLit_coRR2_agrees` (CmpLitT.lean:295) | A | `ref_coRR2` (C4, `refForbidden_of … sail_coRR2`); `refLit_coRR2_agrees` dropped by design (one outcome per row, P18) |
| `w22F` | `¬(finalMem X 4 = 2 ∧ finalMem Y 4 = 2)` | `refFromLit_w22F` (CmpLitT.lean:299), `refLit_w22F` (CmpLitT.lean:305), `refLit_w22F_agrees` (CmpLitT.lean:315) | A | `ref_w22F` (C4, `refForbidden_of … sail_w22F`); `refLit_w22F_agrees` dropped by design (one outcome per row, P18) |
| `coWW` | `finalMem X 4 = 2` | `refFromLit_coWW` (CmpLitT.lean:319), `refLit_coWW` (CmpLitT.lean:324), `refLit_coWW_agrees` (CmpLitT.lean:331) | A | `ref_coWW` (C4, `refForbidden_of … sail_coWW`); `refLit_coWW_agrees` dropped by design (one outcome per row, P18) |
| `coWR` | `¬(finalMem X 8 = 1 ∧ obs 0 0 = 2)` | `refFromLit_coWR` (CmpLitT.lean:335), `refLit_coWR` (CmpLitT.lean:340), `refLit_coWR_agrees` (CmpLitT.lean:350) | A | `ref_coWR` (C4, `refForbidden_of … sail_coWR`); `refLit_coWR_agrees` dropped by design (one outcome per row, P18) |
| `coWR0` | `¬obs 0 0 = 0` | `refFromLit_coWR0` (CmpLitT.lean:354), `refChk_coWR0` (CmpLitT.lean:359), `refFromLit_coWR0_agrees` (CmpLitT.lean:367) | A | `ref_coWR0` with the FULL herd condition (S5) replaces the sub-outcome transport (`refChk_coWR0` = `refFromLit_coWR0`, by rfl); C4 |
| `coRW1` | `¬obs 0 0 = 1` | `refFromLit_coRW1` (CmpLitT.lean:371), `refChk_coRW1` (CmpLitT.lean:376), `refFromLit_coRW1_agrees` (CmpLitT.lean:384) | A | `ref_coRW1` with the FULL herd condition (S5) replaces the sub-outcome transport (`refChk_coRW1` = `refFromLit_coRW1`, by rfl); C4 |
| `coRW2` | `¬(obs 1 0 = 1 ∧ finalMem X 4 = 1)` | `refFromLit_coRW2` (CmpLitT.lean:388), `refChk_coRW2` (CmpLitT.lean:393), `refFromLit_coRW2_agrees` (CmpLitT.lean:406) | A | `ref_coRW2` with the FULL herd condition (S5) replaces the sub-outcome transport (`refChk_coRW2` = `refFromLit_coRW2`, by rfl); C4 |
| `coRR` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_coRR` (CmpLitT.lean:410), `refChk_coRR` (CmpLitT.lean:415), `refFromLit_coRR_agrees` (CmpLitT.lean:429) | A | `ref_coRR` with the FULL herd condition (S5) replaces the sub-outcome transport (`refChk_coRR` = `refFromLit_coRR`, by rfl); C4 |
| `mpAmoRlAq` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_mpAmoRlAq` (CmpLitB.lean:47), `refLit_mpAmoRlAq` (CmpLitB.lean:52), `refLit_mpAmoRlAq_agrees` (CmpLitB.lean:63) | A | `ref_mpAmoRlAq` (C4, `refForbidden_of … sail_mpAmoRlAq`); `refLit_mpAmoRlAq_agrees` dropped by design (one outcome per row, P18) |
| `mpFAmo` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_mpFAmo` (CmpLitB.lean:67), `refLit_mpFAmo` (CmpLitB.lean:72), `refLit_mpFAmo_agrees` (CmpLitB.lean:83) | A | `ref_mpFAmo` (C4, `refForbidden_of … sail_mpFAmo`); `refLit_mpFAmo_agrees` dropped by design (one outcome per row, P18) |
| `amoStorePart` | `¬(obs 1 0 = 2 ∧ obs 1 1 = 0)` | `refFromLit_amoStorePart` (CmpLitB.lean:87), `refLit_amoStorePart` (CmpLitB.lean:94), `refLit_amoStorePart_agrees` (CmpLitB.lean:105) | A | `ref_amoStorePart` (C4, `refForbidden_of … sail_amoStorePart`); `refLit_amoStorePart_agrees` dropped by design (one outcome per row, P18) |
| `mpAmoData` | `¬(obs 1 0 = 5 ∧ obs 1 1 = 0)` | `refFromLit_mpAmoData` (CmpLitB.lean:109), `refLit_mpAmoData` (CmpLitB.lean:114), `refLit_mpAmoData_agrees` (CmpLitB.lean:125) | A | `ref_mpAmoData` (C4, `refForbidden_of … sail_mpAmoData`); `refLit_mpAmoData_agrees` dropped by design (one outcome per row, P18) |
| `mpAmoCtrl` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | `refFromLit_mpAmoCtrl` (CmpLitB.lean:129), `refLit_mpAmoCtrl` (CmpLitB.lean:134), `refLit_mpAmoCtrl_agrees` (CmpLitB.lean:145) | A | `ref_mpAmoCtrl` (C4, `refForbidden_of … sail_mpAmoCtrl`); `refLit_mpAmoCtrl_agrees` dropped by design (one outcome per row, P18) |
| `parInc` | `finalMem X 4 ≠ 1` | `refFromLit_parInc` (CmpLitB.lean:149), `refLit_parInc` (CmpLitB.lean:154), `refLit_parInc_agrees` (CmpLitB.lean:161) | A | `ref_parInc` (C4, `refForbidden_of … sail_parInc`); `refLit_parInc_agrees` dropped by design (one outcome per row, P18) |
| `lbLrsc` | `¬(obs 0 0 = 0 ∧ obs 1 0 = 0)` | `refFromLit_lbLrsc` (CmpLitB.lean:165), `refLit_lbLrsc` (CmpLitB.lean:170), `refLit_lbLrsc_agrees` (CmpLitB.lean:181) | A | `ref_lbLrsc` (C4, `refForbidden_of … sail_lbLrsc`); `refLit_lbLrsc_agrees` dropped by design (one outcome per row, P18) |
| `lrScSc` | `¬(reg 0 x11 = 1 ∧ reg 0 x13 = 0)` | `refFromLit_lrScSc` (CmpLitB.lean:185), `refLit_lrScSc` (CmpLitB.lean:197), `refLit_lrScSc_agrees` (CmpLitB.lean:209) | A | `ref_lrScSc` (C4, `refForbidden_of … sail_lrScSc`); `refLit_lrScSc_agrees` dropped by design (one outcome per row, P18) |


## 4. MachCerts: litStep machine certificates (MachCerts.lean, namespace `Weak.Prom.Mach.Certs`)

There are 77 theorems: 29 ALLOWED `mach_<t> : allowedMach Lit.<t>` and 48 non-vacuity
`mach_<t>_exec : allowedMach (anyOutcome Lit.<t>)`.
- `allowedMach T` reads: `∃ evs cfg, validRun litStep (testImg T) () (progs T) evs cfg ∧ allDone cfg ∧
  T.cond.eval (regOf cfg) (memOf T cfg)`.
- Each is proved as `certOk_sound _ cert (by decide +kernel)`. The generator `MachCertGen.lean` is absent at U-base.

| Test | Theorem (MachCerts.lean:line) | Statement | Axioms | Successor |
|---|---|---|---|---|
| `lb` | `mach_lb` (MachCerts.lean:33) | `allowedMach Lit.lb` | A | `ref_lb_allowed` (C4; a `pstepV2P` run follows via `rvwmo_completeP`, no named theorem) |
| `mp` | `mach_mp` (MachCerts.lean:49) | `allowedMach Lit.mp` | A | `ref_mp_allowed` (C4; a `pstepV2P` run follows via `rvwmo_completeP`, no named theorem) |
| `sbT` | `mach_sbT` (MachCerts.lean:65) | `allowedMach Lit.sbT` | A | `ref_sb_allowed` (C4; a `pstepV2P` run follows via `rvwmo_completeP`, no named theorem) |
| `sbFwd` | `mach_sbFwd` (MachCerts.lean:95) | `allowedMach Lit.sbFwd` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `ppoca` | `mach_ppoca` (MachCerts.lean:125) | `allowedMach Lit.ppoca` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `datacoirfi` | `mach_datacoirfi` (MachCerts.lean:160) | `allowedMach Lit.datacoirfi` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `datacoirfiR` | `mach_datacoirfiR` (MachCerts.lean:201) | `allowedMach Lit.datacoirfiR` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `frirfi` | `mach_frirfi` (MachCerts.lean:233) | `allowedMach Lit.frirfi` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `rsw` | `mach_rsw` (MachCerts.lean:269) | `allowedMach Lit.rsw` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `w22` | `mach_w22` (MachCerts.lean:285) | `allowedMach Lit.w22` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `isa2` | `mach_isa2` (MachCerts.lean:307) | `allowedMach Lit.isa2` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `wrc` | `mach_wrc` (MachCerts.lean:326) | `allowedMach Lit.wrc` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `iriwCtrlFi` | `mach_iriwCtrlFi` (MachCerts.lean:356) | `allowedMach Lit.iriwCtrlFi` | A | **recorded loss** (fence.i, Q2) |
| `iriw` | `mach_iriw` (MachCerts.lean:378) | `allowedMach Lit.iriw` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `mix26d` | `mach_mix26d` (MachCerts.lean:391) | `allowedMach Lit.mix26d` | A | lane G oracle row if in G's scope, else **recorded loss** (OPEN; see the per-test table) |
| `mix26e` | `mach_mix26e` (MachCerts.lean:423) | `allowedMach Lit.mix26e` | A | lane G oracle row if in G's scope, else **recorded loss** (OPEN; see the per-test table) |
| `mix26f` | `mach_mix26f` (MachCerts.lean:448) | `allowedMach Lit.mix26f` | A | lane G oracle row if in G's scope, else **recorded loss** (OPEN; see the per-test table) |
| `mix26g` | `mach_mix26g` (MachCerts.lean:476) | `allowedMach Lit.mix26g` | A | lane G oracle row if in G's scope, else **recorded loss** (OPEN; see the per-test table) |
| `lbAmoPo` | `mach_lbAmoPo` (MachCerts.lean:497) | `allowedMach Lit.lbAmoPo` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lbAmoAd` | `mach_lbAmoAd` (MachCerts.lean:515) | `allowedMach Lit.lbAmoAd` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrsc` | `mach_lrsc` (MachCerts.lean:527) | `allowedMach Lit.lrsc` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrldsc` | `mach_lrldsc` (MachCerts.lean:542) | `allowedMach Lit.lrldsc` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrsdsc_a` | `mach_lrsdsc_a` (MachCerts.lean:557) | `allowedMach Lit.lrsdsc_a` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrsdsc_b` | `mach_lrsdsc_b` (MachCerts.lean:572) | `allowedMach Lit.lrsdsc_b` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrsdsc_c` | `mach_lrsdsc_c` (MachCerts.lean:587) | `allowedMach Lit.lrsdsc_c` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrsdsc_d` | `mach_lrsdsc_d` (MachCerts.lean:604) | `allowedMach Lit.lrsdsc_d` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lrAmoSc` | `mach_lrAmoSc` (MachCerts.lean:622) | `allowedMach Lit.lrAmoSc` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lbMisa` | `mach_lbMisa` (MachCerts.lean:640) | `allowedMach Lit.lbMisa` | A | lane G oracle row if in G's scope, else **recorded loss** (OPEN; see the per-test table) |
| `updStuck` | `mach_updStuck` (MachCerts.lean:669) | `allowedMach Lit.updStuck` | A | lane G oracle row (differential evidence); the litStep machine certificate: **recorded loss** (MachCerts deleted, Q12) |
| `lbdd` | `mach_lbdd_exec` (MachCerts.lean:685) | `allowedMach (anyOutcome Lit.lbdd)` | A | `lbdd_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `lbDatas` | `mach_lbDatas_exec` (MachCerts.lean:709) | `allowedMach (anyOutcome Lit.lbDatas)` | A | `lbDatas_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `lbCtrls` | `mach_lbCtrls_exec` (MachCerts.lean:729) | `allowedMach (anyOutcome Lit.lbCtrls)` | A | `lbCtrls_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `lbCtrlsBeq` | `mach_lbCtrlsBeq_exec` (MachCerts.lean:749) | `allowedMach (anyOutcome Lit.lbCtrlsBeq)` | A | `lbCtrlsBeq_exec` (lane H) via `rvwmo_completeP` |
| `lbLrsc` | `mach_lbLrsc_exec` (MachCerts.lean:773) | `allowedMach (anyOutcome Lit.lbLrsc)` | A | `lbLrsc_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `oota42` | `mach_oota42_exec` (MachCerts.lean:789) | `allowedMach (anyOutcome Lit.oota42)` | A | `oota42_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mpFF` | `mach_mpFF_exec` (MachCerts.lean:809) | `allowedMach (anyOutcome Lit.mpFF)` | A | `mpFF_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mpFFrr` | `mach_mpFFrr_exec` (MachCerts.lean:829) | `allowedMach (anyOutcome Lit.mpFFrr)` | A | `mpFFrr_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mpFAddr` | `mach_mpFAddr_exec` (MachCerts.lean:851) | `allowedMach (anyOutcome Lit.mpFAddr)` | A | `mpFAddr_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mpAmoRlAq` | `mach_mpAmoRlAq_exec` (MachCerts.lean:870) | `allowedMach (anyOutcome Lit.mpAmoRlAq)` | A | `mpAmoRlAq_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mpFAmo` | `mach_mpFAmo_exec` (MachCerts.lean:895) | `allowedMach (anyOutcome Lit.mpFAmo)` | A | `mpFAmo_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `amoStorePart` | `mach_amoStorePart_exec` (MachCerts.lean:920) | `allowedMach (anyOutcome Lit.amoStorePart)` | A | `amoStorePart_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `sbFF` | `mach_sbFF_exec` (MachCerts.lean:940) | `allowedMach (anyOutcome Lit.sbFF)` | A | `sbFF_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `datarfi` | `mach_datarfi_exec` (MachCerts.lean:970) | `allowedMach (anyOutcome Lit.datarfi)` | A | `datarfi_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `addrpo` | `mach_addrpo_exec` (MachCerts.lean:993) | `allowedMach (anyOutcome Lit.addrpo)` | A | `addrpo_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `addrpoR` | `mach_addrpoR_exec` (MachCerts.lean:1022) | `allowedMach (anyOutcome Lit.addrpoR)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `w22F` | `mach_w22F_exec` (MachCerts.lean:1042) | `allowedMach (anyOutcome Lit.w22F)` | A | `w22F_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coWW` | `mach_coWW_exec` (MachCerts.lean:1052) | `allowedMach (anyOutcome Lit.coWW)` | A | `coWW_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coWR0` | `mach_coWR0_exec` (MachCerts.lean:1062) | `allowedMach (anyOutcome Lit.coWR0)` | A | `coWR0_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coWR` | `mach_coWR_exec` (MachCerts.lean:1075) | `allowedMach (anyOutcome Lit.coWR)` | A | `coWR_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coRW1` | `mach_coRW1_exec` (MachCerts.lean:1085) | `allowedMach (anyOutcome Lit.coRW1)` | A | `coRW1_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coRW2` | `mach_coRW2_exec` (MachCerts.lean:1098) | `allowedMach (anyOutcome Lit.coRW2)` | A | `coRW2_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coRR` | `mach_coRR_exec` (MachCerts.lean:1111) | `allowedMach (anyOutcome Lit.coRR)` | A | `coRR_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `coRR2` | `mach_coRR2_exec` (MachCerts.lean:1137) | `allowedMach (anyOutcome Lit.coRR2)` | A | `coRR2_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `parInc` | `mach_parInc_exec` (MachCerts.lean:1153) | `allowedMach (anyOutcome Lit.parInc)` | A | `parInc_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `isa2F` | `mach_isa2F_exec` (MachCerts.lean:1181) | `allowedMach (anyOutcome Lit.isa2F)` | A | `isa2F_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `wrcF` | `mach_wrcF_exec` (MachCerts.lean:1204) | `allowedMach (anyOutcome Lit.wrcF)` | A | `wrcF_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `iriwF` | `mach_iriwF_exec` (MachCerts.lean:1230) | `allowedMach (anyOutcome Lit.iriwF)` | A | `iriwF_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mix26a` | `mach_mix26a_exec` (MachCerts.lean:1240) | `allowedMach (anyOutcome Lit.mix26a)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26b` | `mach_mix26b_exec` (MachCerts.lean:1255) | `allowedMach (anyOutcome Lit.mix26b)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26c` | `mach_mix26c_exec` (MachCerts.lean:1271) | `allowedMach (anyOutcome Lit.mix26c)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26dNot` | `mach_mix26dNot_exec` (MachCerts.lean:1284) | `allowedMach (anyOutcome Lit.mix26dNot)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26h` | `mach_mix26h_exec` (MachCerts.lean:1310) | `allowedMach (anyOutcome Lit.mix26h)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26i` | `mach_mix26i_exec` (MachCerts.lean:1340) | `allowedMach (anyOutcome Lit.mix26i)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mpAmoData` | `mach_mpAmoData_exec` (MachCerts.lean:1363) | `allowedMach (anyOutcome Lit.mpAmoData)` | A | `mpAmoData_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mpAmoCtrl` | `mach_mpAmoCtrl_exec` (MachCerts.lean:1388) | `allowedMach (anyOutcome Lit.mpAmoCtrl)` | A | `mpAmoCtrl_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `mixSca` | `mach_mixSca_exec` (MachCerts.lean:1401) | `allowedMach (anyOutcome Lit.mixSca)` | A | **recorded loss** (no `ref_mixSca`, Q5); evidence at U-base |
| `lrScSc` | `mach_lrScSc_exec` (MachCerts.lean:1417) | `allowedMach (anyOutcome Lit.lrScSc)` | A | `lrScSc_exec` (C4) fed to `rvwmo_completeP` = machine non-vacuity (§1.8.3) |
| `wsub` | `mach_wsub_exec` (MachCerts.lean:1444) | `allowedMach (anyOutcome Lit.wsub)` | A | `wsub_exec` (lane H) via `rvwmo_completeP` |
| `armWeak` | `mach_armWeak_exec` (MachCerts.lean:1468) | `allowedMach (anyOutcome Lit.armWeak)` | A | `armWeak_exec` (lane H) via `rvwmo_completeP` |
| `lbAcq` | `mach_lbAcq_exec` (MachCerts.lean:1487) | `allowedMach (anyOutcome Lit.lbAcq)` | A | `lbAcq_exec` (lane H) via `rvwmo_completeP` |
| `lbRel` | `mach_lbRel_exec` (MachCerts.lean:1505) | `allowedMach (anyOutcome Lit.lbRel)` | A | `lbRel_exec` (lane H) via `rvwmo_completeP` |
| `coh` | `mach_coh_exec` (MachCerts.lean:1525) | `allowedMach (anyOutcome Lit.coh)` | A | `coh_exec` (lane H) via `rvwmo_completeP` |
| `seqT` | `mach_seqT_exec` (MachCerts.lean:1551) | `allowedMach (anyOutcome Lit.seqT)` | A | `seqT_exec` (lane H) via `rvwmo_completeP` |
| `lbfd` | `mach_lbfd_exec` (MachCerts.lean:1572) | `allowedMach (anyOutcome Lit.lbfd)` | A | `lbfd59_exec` (lane H) via `rvwmo_completeP` |
| `rng` | `mach_rng_exec` (MachCerts.lean:1590) | `allowedMach (anyOutcome Lit.rng)` | A | `rng_exec` (lane H) via `rvwmo_completeP` |
| `disjLists` | `mach_disjLists_exec` (MachCerts.lean:1606) | `allowedMach (anyOutcome Lit.disjLists)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `ramAq` | `mach_ramAq_exec` (MachCerts.lean:1629) | `allowedMach (anyOutcome Lit.ramAq)` | A | `ramAq_exec` (lane H) via `rvwmo_completeP` |


## 5. MachTornWit (MachTornWit.lean, namespace `Weak.Prom.Mach.TornWit`)

**The test.** `tornT` is `mk [[sw 11 12, lw 10 12], [sw 11 12]]`:
- hart 0 stores `x11 = 0x01010101` to `X` and then loads it back into `x10`;
- hart 1 stores `x11 = 0x02020202` to `X`;
- the outcome is `0:x10=0x02020201`.

| Theorem (line) | Statement | Axioms | Successor |
|---|---|---|---|
| `mach_torn` (:50) | `allowedMach tornT`: machine v2 admits the torn word (`certOk_sound` on `cert_torn`) | A | **recorded loss** (Q9). Deleted at PURGE; `U-final.md` cites this U-base evidence. Restating it as a `pstepV2P` run witness is future work |
| `ref_torn` (:53) | `forbiddenRef tornT`: RVWMO forbids it | A | **recorded loss** (Q9), as above |
| `ref_torn_exec` (:56) | `allowedRef (anyOutcome tornT)` | A | **recorded loss** (Q9), as above |

This is the evidence behind `Weak/README.md`'s "machine v2 admits a torn word".

## 6. MachNota (MachNota.lean, namespace `Weak.Prom.Mach`)

**No verdict theorem exists at U-base.** The header describes `nota`, but that theorem lived in the absent
`MachNI.lean` (see "Evidence already lost before U-base" above). Four program-agnostic lemmas are deleted with the
file; they are listed under §10 (`memStep_msg`, `memStep_vcap`, `solo_vcap`, `fulfil_vcap`, all **A**). Lane E's
ViewKit keeps `loadRunV_fwd` and `loadBytes_fields` from this file, under the same names.

## 7. MachZiccidCyc (MachZiccidCyc.lean, namespace `Weak.Prom.Ziccid`)

| Theorem (line) | Statement | Axioms | Successor |
|---|---|---|---|
| `fetch_image_psInit_mpFF` (:293) | From `psInit`, with a log whose only message overwrites the word `0x00532023` at `0x80400000` (old mpFF's first instruction), the image fetch at `vf = 0` is admissible (`memStep … (LIFetch 0x80400000 …) none …`) | A | **dropped instance** (PURGE trims it; the plan cites :290-316 of xv6iris-sail, here :290-308). The generic `fetch_image_vf0`/`fetch_image_ok` are kept, so the instance can be re-derived at `codeBase 0 = 0x80400000` |

The other theorems of MachZiccidCyc survive, and `SailS0Fetch` is folded into this file at PURGE.

## 8. LitNoCmo (LitNoCmo.lean, namespace `Weak.Prom.Own`)

| Theorem (line) | Statement | Axioms | Successor |
|---|---|---|---|
| `lit_noInval` (:159) | `validRun litStep img () ps evs cfg → (∀ p ∈ ps, p.q = []) → ∀ t a, ¬ cmoAt cfg.pcLog isInvalK t a` | A | litStep-specific. The Sail line already uses `SailL.noInvalS` (SailLView.lean:214) and `noCmo_of` (:288) |
| `lit_noInvalPF` (:182) | the same over `PF.validRun litStep … M run`: `¬ cmoAt M isInvalK t a` | A | as above |
| `lit_noInvalT` (:193) | the same for `progs T`, with any `img` | A | as above |
| `noInval_of_noCmoLab` (:134) | for any `pstep` with an invariant `Inv` under which no step emits `LCmo`, a valid run has no invalidating CMO | A | not moved; no planned user (the Sail line's `noCmo_of` covers it) |

None of these is a verdict. They are listed because the task names the family.

## 9. The duplicate `sail_mpFF` proofs (namespaces `Weak.Prom.SailS0`, `Weak.Prom.SailK`)

| Theorem (file:line) | Statement | Axioms | Successor |
|---|---|---|---|
| `SailS0.sail_mpFF` (SailS0Mp.lean:537) | `∀ d0 M run, validRun pstepV2 SailS0.mpImg d0 SailS0.mpPs M run → ¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` (S-0 hand-assembled image) | A+R | `SailL.sail_mpFF` (root; lane A1a retargets it to `Prog.Lit.mpFF`). Deleted by lane E |
| `SailK.sail_mpFF_K` (SailKMp.lean:307) | the same statement (S-1 kit route) | A+49bv+R | as above |

## 10. Supporting headline theorems deleted with their families (not verdicts)

| Theorem (file:line) | Statement (short) | Axioms | Successor |
|---|---|---|---|
| `Cmp.rvwmo_complete` (CmpMain.lean:90) | for a RefProg `Test` with `progS3bB`, every `rvwmoRef` execution that is in scope (`singleSize`, `platformOrd`) has a `validRun litStep` with matching rows, registers and final memory | A | `Ref.rvwmo_complete` (generic over a `TsBlind` pstep) + `rvwmo_completeP` (C3) |
| `Cmp.rvwmo_complete_exec` (CmpMain.lean:229) | `progExec T chs ν g` ⇒ a complete machine run | A | `<row>_exec` + `rvwmo_completeP` (C4) |
| `PF.adequacy` (CoreAdeq.lean:140) | the Core logic's adequacy over any `pstep`, with protocol `π` | A | `SailL.sail_adequacy` / `sail_adequacy_g` (D0a; D2-P adds `π`) |
| `PF.kitAdeq` (CoreKitV.lean:296) | the kit adequacy for `litStep` programs | A | as above |
| `PF.lb_verdict` (CoreLit.lean:566), `PF.mp_verdict` (CoreLitMP.lean:106) | LB/MP verdict schemes over litStep programs | A | `lb_core` / `mp_glue` in `SailLRowKit` (D0a) |
| `OA.adequacyA` (OwnAAdeq.lean:335) | track (a)'s concurrent adequacy | A | none (track (a) is deleted; the plan keeps no ownership track) |
| `Ref.forbid_sound` (RefCheck.lean:961), `Ref.exists_sound` (:948), `Ref.probe_sound` (:1022) | soundness of the enumerator over RefProg `Test`s | A | `lins`/`respects`/`lins_complete` move to RefStream (C0); kernel witnesses through `refCoreB` (C0 sanity streams, C4) |
| `Mach.Cert.certOk_sound` (MachCert.lean:282) | `certOk T evs = true → allowedMach T` (the litStep certificate checker) | A | none (MachCerts deleted; allowed verdicts become G rows plus 3 kernel witnesses, Q12) |
| `Mach.explorerStep_sound` (MachSound.lean:226) | soundness of the machine explorer's `succ` | A | none: the oracle drives `wkX` (Q8), with fallback `sNext_sound` |
| `Weak.Prom.sep` (MachSolo.lean:39), `Weak.Prom.validRun_solo` (:107) | solo-run separation of a valid run | A | deleted (P15); generic `statePhase`/`solo_lift` in C1 |
| `Mach.memStep_msg` (MachNota.lean:43), `memStep_vcap` (:633), `solo_vcap` (:639), `fulfil_vcap` (:648) | program-agnostic NOTA lemmas | A | none needed |

## 11. The kept roots at U-base (for comparison; restated by A1a under the same names)

| Root | Axioms | Notes |
|---|---|---|
| `Weak.Prom.SailL.sail_adequacy` | A+R | matches `baseline-weak.json` |
| `Weak.Prom.SailL.sail_adequacy_text` | A+R | matches `baseline-weak.json` |
| `Weak.Prom.SailL.sail_mpFF` | A+49bv+R | over `imgF mpFFP locsMP` (Mini `MProg` + `encF`) |
| `Weak.Prom.SailL.sail_lbdd` | A+39bv+R | over `lbddP` |
| `Weak.Prom.SailL.sail_mpLoop` | A+45bv+R | over `loopP` |

## 12. Open items for lane F's gate

1. **Allowed rows that lane G may not cover.**
   - `lbMisa` needs a `csrr` walk.
   - `mix26d`, `mix26e`, `mix26f` and `mix26g` are mixed size, and G's mandated corpus is the 4068 non-mixed
     Sail-scope tests.
   - Each is an oracle row if G runs it. Otherwise it is a recorded loss and needs an owner sign-off.
   - **Closed by item 5 (§13)**: all five are oracle rows of the `ledger` mode (`notes/progress/I5.md`); lbMisa needed
     no `csrr` class (the runner walks the model), the mixed-size ones no extension (NA-6 binds only completeness).
2. **Forbidden oracle rows outside the Sail-scope corpus.** Q7 makes 8 rows oracle rows. Of these, mix26a, mix26b,
   mix26c, mix26dNot, mix26h and mix26i are mixed size, and disjLists has no herd file and keeps pointers in
   memory. G must assemble and run them by hand, or they become losses.  **Closed by item 5 (§13)**: the 7 are
   oracle rows of the `ledger` mode (`ROW/<test>`), addrpoR stays lane G's.
3. **`lit_mpPtr`.** It depends on D2-P. If D2-P is killed, it is an owner-approved loss, and `lit_mpPtr` stays
   checked at U-base.
4. **Machine-level allowed certificates.** There are 29 `mach_<allowed>` plus `lit_lb_allowed`. No planned theorem
   replaces a litStep certificate with a `pstepV2P` one. For `lb`, `mp` and `sb`, a machine run follows from
   `rvwmo_completeP` applied to the `ref_*_allowed` streams, but no theorem is named for it. These are recorded
   as losses under Q12, with the evidence kept at U-base.  (Superseded for `lb`/`mp`/`sb` by the fix pass:
   `Prog.{lb,mp,sb}_allowed_mach` name that run; §13.)
5. **Pre-U-base losses.** The 48 `mach_<t>_forbidden` theorems and `nota` were already gone. Lane F should cite
   S0P2.md for them, not this ledger.

## Appendix: the scratch file (`Weak/Prom/SpikeU8.lean`, lane6 workspace, never merged)

To reproduce at U-base, put this file at `Weak/Prom/SpikeU8.lean` and run `lake env lean Weak/Prom/SpikeU8.lean`
against the built tree. Its output lines are:
- `U8A|<cat>|<module>|<name>|<axioms>|<certs>|<opaques>`
- `U8T|<name>|<type>`

```lean
/-
SCRATCH (U0.8, lane6; never merged): the axioms of every old verdict theorem that the U plan deletes, at U-base.
For each ledger theorem: `Lean.collectAxioms` (exactly what `#print axioms` prints), the `bv_decide` certificate
count, the `opaque` constants of this tree in its cone (as tools/audit/Audit.lean computes them), and its type.
Output lines: `U8A|<cat>|<module>|<name>|<axioms>|<certs>|<opaques>` and `U8T|<name>|<type>`.
-/
import Weak

open Lean Elab Command Meta

namespace U8

/-- Modules whose every theorem with one of these name prefixes is a ledger entry. -/
def allMods : List Name :=
  [`Weak.Prom.RefLitmus, `Weak.Prom.RefLitmus2, `Weak.Prom.CmpLitB, `Weak.Prom.CmpLitT, `Weak.Prom.MachCerts,
   `Weak.Prom.MachTornWit]
def allPfx : List String := ["ref_", "refFromLit", "refLit_", "refChk", "mach_"]

/-- Modules whose `lit_*` theorems are ledger entries. -/
def litMods : List Name :=
  [`Weak.Prom.CoreLit, `Weak.Prom.CoreLit5, `Weak.Prom.CoreLit6, `Weak.Prom.CoreLitA, `Weak.Prom.CoreLitAd,
   `Weak.Prom.CoreLitBase, `Weak.Prom.CoreLitCo, `Weak.Prom.CoreLitDR, `Weak.Prom.CoreLitF, `Weak.Prom.CoreLitH,
   `Weak.Prom.CoreLitM, `Weak.Prom.CoreLitMP, `Weak.Prom.CoreLitP, `Weak.Prom.CoreLitPI]

/-- Explicit entries: (module, last name component, category). -/
def extra : List (Name × String × String) :=
  [(`Weak.Prom.CmpLit, "refFromLit", "cmp"), (`Weak.Prom.CmpLit, "forbid_of_lit", "cmp"),
   (`Weak.Prom.CmpLit, "refChk", "cmp"),
   (`Weak.Prom.MachZiccidCyc, "fetch_image_psInit_mpFF", "ziccid"),
   (`Weak.Prom.LitNoCmo, "lit_noInval", "nocmo"), (`Weak.Prom.LitNoCmo, "lit_noInvalPF", "nocmo"),
   (`Weak.Prom.LitNoCmo, "lit_noInvalT", "nocmo"), (`Weak.Prom.LitNoCmo, "noInval_of_noCmoLab", "nocmo"),
   (`Weak.Prom.SailS0Mp, "sail_mpFF", "saildup"), (`Weak.Prom.SailKMp, "sail_mpFF_K", "saildup"),
   (`Weak.Prom.CmpMain, "rvwmo_complete", "support"), (`Weak.Prom.CmpMain, "rvwmo_complete_exec", "support"),
   (`Weak.Prom.CoreAdeq, "adequacy", "support"), (`Weak.Prom.CoreKitV, "kitAdeq", "support"),
   (`Weak.Prom.CoreLit, "lb_verdict", "support"), (`Weak.Prom.CoreLitMP, "mp_verdict", "support"),
   (`Weak.Prom.RefCheck, "forbid_sound", "support"), (`Weak.Prom.RefCheck, "exists_sound", "support"),
   (`Weak.Prom.RefCheck, "probe_sound", "support"), (`Weak.Prom.MachCert, "certOk_sound", "support"),
   (`Weak.Prom.MachSound, "explorerStep_sound", "support"), (`Weak.Prom.OwnAAdeq, "adequacyA", "support"),
   (`Weak.Prom.MachSolo, "sep", "support"), (`Weak.Prom.MachSolo, "validRun_solo", "support"),
   (`Weak.Prom.MachNota, "memStep_msg", "support"), (`Weak.Prom.MachNota, "memStep_vcap", "support"),
   (`Weak.Prom.MachNota, "solo_vcap", "support"), (`Weak.Prom.MachNota, "fulfil_vcap", "support"),
   (`Weak.Prom.SailLAdeq, "sail_adequacy", "keep"), (`Weak.Prom.SailLAdeq, "sail_adequacy_text", "keep"),
   (`Weak.Prom.SailLMp, "sail_mpFF", "keep"), (`Weak.Prom.SailLLb, "sail_lbdd", "keep"),
   (`Weak.Prom.SailLLoop, "sail_mpLoop", "keep")]

def localRoots : List Name := [`MachCSL, `Xv6, `Weak, `LeanRV64D, `Sail]

def isBvCertName (c : Name) : Bool :=
  match c with
  | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
  | _ => false

def lastStr : Name → String
  | .str _ s => s
  | _ => ""

def catOf (m : Name) : String :=
  if m == `Weak.Prom.RefLitmus || m == `Weak.Prom.RefLitmus2 then "ref"
  else if m == `Weak.Prom.CmpLitB || m == `Weak.Prom.CmpLitT then "cmp"
  else if m == `Weak.Prom.MachCerts then "mach"
  else if m == `Weak.Prom.MachTornWit then "torn"
  else "lit"

/-- The constants a declaration mentions (type, value incl. an opaque's, an inductive's constructors). -/
def constDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some ci =>
    let acc := ci.type.getUsedConstants
    let acc := match ci.value? (allowOpaque := true) with
      | some v => acc ++ v.getUsedConstants
      | none => acc
    match ci with
    | .inductInfo v => acc ++ v.ctors.toArray
    | _ => acc

def parMap {α β : Type} (xs : Array α) (f : α → β) (chunk : Nat := 64) : Array β := Id.run do
  let mut ts : Array (Task (Array β)) := #[]
  let mut i := 0
  while i < xs.size do
    let part := xs.extract i (i + chunk)
    ts := ts.push (Task.spawn fun _ => part.map f)
    i := i + chunk
  let mut out : Array β := #[]
  for t in ts do out := out ++ t.get
  return out

end U8

open U8 in
elab "#u8ledger" : command => do
  let env ← getEnv
  let t0 ← IO.monoMsNow
  -- 1. the ledger's roots
  let mut roots : Array (Name × Name × String) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let all := allMods.contains m
    let lit := litMods.contains m
    let ex := extra.filter (·.1 == m)
    if all || lit || !ex.isEmpty then
      for ci in env.header.moduleData[i]!.constants do
        if let .thmInfo _ := ci then
          let n := ci.name
          unless n.isInternal do
            let last := lastStr n
            if all && allPfx.any (last.startsWith ·) then
              roots := roots.push (n, m, catOf m)
            else if lit && last.startsWith "lit_" then
              roots := roots.push (n, m, "lit")
            else
              match ex.find? (·.2.1 == last) with
              | some (_, _, c) => roots := roots.push (n, m, c)
              | none => pure ()
  logInfo m!"U8 roots: {roots.size}"
  -- 2. the term graph of the union of the cones
  let mut names : Array Name := #[]
  let mut index : Std.HashMap Name Nat := {}
  let mut deps : Array (Array Name) := #[]
  for (r, _, _) in roots do
    unless index.contains r do
      index := index.insert r names.size
      names := names.push r
  let mut lo := 0
  while lo < names.size do
    let hi := names.size
    let ds := parMap (names.extract lo hi) (constDeps env) 128
    for d in ds do
      deps := deps.push d
      for x in d do
        unless index.contains x do
          index := index.insert x names.size
          names := names.push x
    lo := hi
  let idx := index
  let adj : Array (Array Nat) := deps.map (fun d => d.map (idx.getD · 0))
  let mut rev : Array (Array Nat) := Array.replicate names.size #[]
  for i in [0:adj.size] do
    for j in adj[i]! do
      rev := rev.modify j (·.push i)
  -- 3. the local opaques in the union cone, and who reaches each (reverse BFS)
  let mut ops : Array Nat := #[]
  let mut extOps : Array Name := #[]
  for i in [0:names.size] do
    if let some (.opaqueInfo _) := env.find? names[i]! then
      let isLocal := match env.getModuleIdxFor? names[i]! with
        | some k => localRoots.contains (env.header.moduleNames[k.toNat]!).getRoot
        | none => false
      if isLocal then ops := ops.push i else extOps := extOps.push names[i]!
  let mut reach : Array ByteArray := #[]
  for o in ops do
    let mut seen := ByteArray.mk (Array.replicate names.size 0)
    seen := seen.set! o 1
    let mut stack : Array Nat := #[o]
    while !stack.isEmpty do
      let c := stack.back!
      stack := stack.pop
      for p in rev[c]! do
        if seen.get! p == 0 then
          seen := seen.set! p 1
          stack := stack.push p
    reach := reach.push seen
  let t1 ← IO.monoMsNow
  logInfo m!"U8 graph: {names.size} constants, local opaques {ops.map (names[·]!)}, external opaques {extOps.size}: {extOps}; {t1 - t0} ms"
  -- 4. per root: axioms, certificates, opaques, type
  let mut out : Array String := #[]
  for (n, m, c) in roots do
    let axs ← liftCoreM (collectAxioms n)
    let certs := (axs.filter isBvCertName).size
    let plain := (axs.filter (!isBvCertName ·)).qsort (fun a b => a.toString < b.toString)
    let r := idx.getD n 0
    let mut os : Array Name := #[]
    for k in [0:ops.size] do
      if reach[k]!.get! r == 1 then os := os.push names[ops[k]!]!
    let osS := os.qsort (fun a b => a.toString < b.toString)
    out := out.push s!"U8A|{c}|{m}|{n}|{",".intercalate (plain.toList.map toString)}|{certs}|{",".intercalate (osS.toList.map toString)}"
    let some ci := env.find? n | continue
    let fmt ← liftTermElabM (withOptions (fun o => o.setBool `pp.fullNames true) (ppExpr ci.type))
    let s := (fmt.pretty 100000).replace "\n" " "
    let s := " ".intercalate ((s.splitOn " ").filter (· != ""))
    out := out.push s!"U8T|{n}|{s}"
  logInfo ("\n".intercalate out.toList)

set_option maxHeartbeats 0 in
#u8ledger

-- cross-checks of the metaprogram against `#print axioms` itself
#print axioms Weak.Prom.PF.lit_mpFF
#print axioms Weak.Prom.Ref.Lit.ref_mpFF
#print axioms Weak.Prom.Mach.Certs.mach_lb
#print axioms Weak.Prom.Cmp.refLit_mpFF
#print axioms Weak.Prom.SailK.sail_mpFF_K
#print axioms Weak.Prom.Mach.TornWit.mach_torn
```

## 13. Closure (lane F, at integration M4 + lane F; plan §2 "Lane F" gate, §4 item 7)

Every old theorem of §§1–11 is mapped to its successor THEOREM (checked to exist in the tree by lane F's script),
a lane G ORACLE ROW (differential evidence, not a theorem: `notes/progress/U-G-verdicts.tsv`, the test's verdict
with herd's and U-base's), or a RECORDED LOSS (the old proof stays kernel-checkable at U-base `uvsxwtovlovs`).
Names are relative to `Weak.Prom`.  `sail_<r>` is `Prog.SailForbidden Pr Prog.Lit.<r> O_<r>` (both halves),
`ref_<r>` is `Prog.RefForbidden Pr …`, `<r>_mach` is a valid machine-v2 run of the program in which every hart ran to
its end (machine non-vacuity, through `<r>_exec` and `rvwmo_completeP`); since item 2 each at every reservation
policy `Pr` (the two LR/SC witnesses at one chosen policy each).  Generated by
`/tmp/xv6iris-unify/final/scripts/closure.py` (scratch), which also checks that every theorem named in §§1–11 is
in this section.

**Item 5** (`notes/progress/I5.md`): an ORACLE ROW is now also an item-5 row (`notes/progress/I5-verdicts.tsv`, key
`ROW/<test>`: U-base's program and condition run by the litmus runner's `ledger` mode over every execution, the
`ref_` successor's verdict, and over the in-scope executions only, the `mach_` successor's level; validated by a
no-cut, a byte-wise and a seeded rerun).  Those rows are two-way evidence (Sail oracle = U-base proof, no independent
herd verdict), lane G's three-way.  A `mach_` oracle row is MACHINE level when an in-scope consistent execution [with
the outcome] was found (`rvwmo_completeP` would give the machine-v2 run; no witness is kernel-checked), else "spec
level; NA-6"; lane G's six `mach_` rows got the same rule from their `GFILE/<entry>` rows.  §13.2, §13.4 and §13.5
were rewritten by item 5's `led2md5.py` and its closure check is `closure5.py` (both scratch, quoted in `I5.md`,
appendix); §13.6 is the owner's sign-off list.

(item 7) These names are pre-item-7 FQNs relative to `Weak.Prom`; §13.7 and `notes/progress/I7-names.tsv` give the
FQNs at item 7's head (`ledger_map: 472 successors (172 distinct), ok`; `closure5_i7.py --final --names
notes/progress/I7-names.tsv`: `closure5: OK`, at the item-7 DOCS change `okttrsunslrr`).


**Summary** (359 old theorems, §§1–11):

| Outcome | # | Which |
|---|---:|---|
| successor THEOREM | 234 | every old theorem (`lit_`, `ref_`, `ref_*_exec`, `mach_*_exec`, Cmp) of a forbidden row that has a Sail-level successor (`sail_<r>`, `ref_<r>`, `<r>_exec`/`<r>_mach`); addrpo's three go to the FALLBACK names `sail_addrpo_valid` / `ref_addrpo_valid` (until item 1's lane F16: `ref_addrpo_valid_inScope`); the allowed `lb`/`mp`/`sbT` go to the spec-level kernel witnesses `ref_{lb,mp,sb}_allowed`, and their MACHINE-level certificates (`mach_{lb,mp,sbT}`, `lit_lb_allowed`) to `Prog.{lb,mp,sb}_allowed_mach` (a valid machine-v2 run showing the relaxed outcome, from the witness through `rvwmo_completeP`; added in the fix pass after lane F's review, which found these four counted as theorems with only a spec-level successor); the generic theorems, the duplicates and the kept roots; item 5 corrected `oota42`'s non-vacuity successor to `Prog.lbdd_exec` (`Prog.oota42_exec` was deleted by the fix pass) |
| ORACLE ROW | 74 | lane G's 13 (allowed `sbFwd`, `ppoca`, `datacoirfiR`, `rsw`, `w22`, `ref_` and `mach_`; Q7's `addrpoR` ×3: `notes/progress/U-G-verdicts.tsv`, rerun r3 at item 5; Sail oracle = herd = U-base; their six `mach_` levels by item 5's `GFILE` rows, 0 at spec level) and item 5's 61 (`notes/progress/I5-verdicts.tsv`, `ROW/<test>`: Q7's 7 forbidden rows ×3, the 20 allowed tests ×2; oracle = U-base proof, no independent herd verdict: hand tests, mixed size; ISA2/WRC nearest tests only), of which 9 are SPEC level only (`mach_` entries for which no in-scope execution [with the outcome] was found) |
| RECORDED LOSS by decision | 10 | `lit_mpPtr` (D2-P kill), `ref_mixSca`/`_exec`/`mach_mixSca_exec` (Q5), `ref_ioAq` (Q10), the three MachTornWit theorems (Q9), `ref_iriwCtrlFi`/`mach_iriwCtrlFi` (Q2: FENCE.I; G decides the herd test, flag `fencei`, = herd); item 5 added evidence rows to mixSca's and torn's, without reclassifying them |
| LOSS: oracle row run, no successor | 0 | item 5's rows that are intractable or disagree with U-base (S6) |
| dropped by design / not needed | 41 | the 29 `*_agrees` (P18), `refChk`/`refFromLitReg`, track (a), `certOk_sound`/`explorerStep_sound` (Q8/Q12), `sep`/`validRun_solo` (P15), 4 NOTA lemmas, the MachZiccidCyc instance |

### 13.1 `lit_*` (§1)

| Old | Successor | Kind | Note |
|---|---|---|---|
| `lit_lbdd` | `SailL.sail_lbdd`, `Prog.ref_lbdd` | theorem |  |
| `lit_lbfd` | `SailL.sail_lbDatas`, `Prog.ref_lbDatas` | theorem | proves RefTests `lbDatas` (row 3), NOT row 59 `lbfd` (lane H `lbfd59`) |
| `lit_lbctrl` | `SailL.sail_lbCtrls`, `Prog.ref_lbCtrls` | theorem |  |
| `lit_lbLrsc` | `SailL.sail_lbLrsc`, `Prog.ref_lbLrsc` | theorem | reservation caveat (Q3): closed by item 2, both at every reservation policy |
| `lit_oota42` | `SailL.sail_oota42`, `Prog.ref_oota42` | theorem | stated over `Prog.Lit.lbdd`; corollary of the generalised `lb_core` |
| `lit_mpFF` | `SailL.sail_mpFF`, `Prog.ref_mpFF` | theorem |  |
| `lit_mpFFrr` | `SailL.sail_mpFFrr`, `Prog.ref_mpFFrr` | theorem |  |
| `lit_mpFAddr` | `SailL.sail_mpFAddr`, `Prog.ref_mpFAddr` | theorem |  |
| `lit_mpAmoRlAq` | `SailL.sail_mpAmoRlAq`, `Prog.ref_mpAmoRlAq` | theorem | AMO swap .rl/.aq |
| `lit_mpFAmo` | `SailL.sail_mpFAmo`, `Prog.ref_mpFAmo` | theorem | needs `fence_classP` rw,w |
| `lit_amoStorePart` | `SailL.sail_amoStorePart`, `Prog.ref_amoStorePart` | theorem |  |
| `lit_mpAmoData` | `SailL.sail_mpAmoData`, `Prog.ref_mpAmoData` | theorem |  |
| `lit_mpAmoCtrl` | `SailL.sail_mpAmoCtrl`, `Prog.ref_mpAmoCtrl` | theorem |  |
| `lit_mpPtr` | — | **LOSS** | lane D2-P killed (the walker cannot follow hart 0's junk-pointer branch: plan Q13 (a), lane A1c, not done); `lit_mpPtr` stays checked at U-base; G's `mpPtr` row (`true`: Always) is not a verdict |
| `lit_parInc` | `SailL.sail_parInc`, `Prog.ref_parInc` | theorem | AMO add; an AMO is 2 memory entries |
| `lit_datarfi` | `SailL.sail_datarfi`, `Prog.ref_datarfi` | theorem |  |
| `lit_coWW` | `SailL.sail_coWW`, `Prog.ref_coWW` | theorem |  |
| `lit_coWR0` | `SailL.sail_coWR0`, `Prog.ref_coWR0` | theorem | old = sub-outcome; new = full herd condition (S5) |
| `lit_coWR` | `SailL.sail_coWR`, `Prog.ref_coWR` | theorem |  |
| `lit_coRW1` | `SailL.sail_coRW1`, `Prog.ref_coRW1` | theorem | old = sub-outcome; new = full herd condition (S5) |
| `lit_coRW2` | `SailL.sail_coRW2`, `Prog.ref_coRW2` | theorem | old = sub-outcome; new = full herd condition (S5) |
| `lit_coRR` | `SailL.sail_coRR`, `Prog.ref_coRR` | theorem | old = sub-outcome; new = full herd condition (S5) |
| `lit_coRR2` | `SailL.sail_coRR2`, `Prog.ref_coRR2` | theorem |  |
| `lit_sbFF` | `SailL.sail_sbFF`, `Prog.ref_sbFF` | theorem |  |
| `lit_isa2F` | `SailL.sail_isa2F`, `Prog.ref_isa2F` | theorem |  |
| `lit_wrcF` | `SailL.sail_wrcF`, `Prog.ref_wrcF` | theorem |  |
| `lit_iriwF` | `SailL.sail_iriwF`, `Prog.ref_iriwF` | theorem |  |
| `lit_w22F` | `SailL.sail_w22F`, `Prog.ref_w22F` | theorem |  |
| `lit_lrScSc` | `SailL.sail_lrScSc`, `Prog.ref_lrScSc` | theorem | old outcome on final registers (x11=1 ∧ x13=0); new over memory entries; reservation caveat (Q3): closed by item 2, both at every reservation policy |
| `lit_mixSca` | `SailL.sail_mixSca` | theorem | no `ref_` (Q5, NA-6, mixed size): `ref_mixSca` is a loss (§13.2) |
| `lit_addrpo` | `SailL.sail_addrpo_valid`, `Prog.ref_addrpo_valid`, `Prog.addrpo_mach` | theorem (FALLBACK names) | outcome half only: `NoHavoc addrpo` (item 1's havoc half; before it `NoErrF addrpo`) needs the KIT to follow the trap path of a dereference of `y`'s initial 0 (the walker walks it: item 6, I6.md §10; Q13 (a), lane A1c, not done; I1.md); `ref_addrpo_valid` is `RefForbiddenValid` with no hypothesis (item 1, lane F16; before it `ref_addrpo_valid_inScope` took `InScope` as a hypothesis) |
| `lit_lb_allowed` | `Prog.ref_lb_allowed`, `Prog.lb_allowed_mach` | theorem (spec and machine level) + oracle | G `BASIC_2_THREAD/LB.litmus`: Sometimes (herd Sometimes, U-base Sometimes); the litStep certificate itself is replaced by `lb_allowed_mach` (a `pstepV2P` run, fix pass) |

### 13.2 `ref_*` / `ref_*_exec` (§2)

| Test | Old | Successor | Kind | Note |
|---|---|---|---|---|
| `lb` | `ref_lb` | `Prog.ref_lb_allowed` | theorem (spec level) + oracle | G `BASIC_2_THREAD/LB.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `lbdd` | `ref_lbdd`, `ref_lbdd_exec` | `Prog.ref_lbdd`, `Prog.lbdd_exec`, `Prog.lbdd_mach` | theorem | hand test |
| `lbDatas` | `ref_lbDatas`, `ref_lbDatas_exec` | `Prog.ref_lbDatas`, `Prog.lbDatas_exec`, `Prog.lbDatas_mach` | theorem | G `BASIC_2_THREAD/LB+datas.litmus`: Never (herd Never, U-base Never) |
| `lbCtrls` | `ref_lbCtrls`, `ref_lbCtrls_exec` | `Prog.ref_lbCtrls`, `Prog.lbCtrls_exec`, `Prog.lbCtrls_mach` | theorem | G `BASIC_2_THREAD/LB+ctrls.litmus`: Never (herd Never, U-base Never) |
| `lbCtrlsBeq` | `ref_lbCtrlsBeq`, `ref_lbCtrlsBeq_exec` | `Prog.ref_lbCtrlsBeq`, `Prog.lbCtrlsBeq_exec`, `Prog.lbCtrlsBeq_mach` | theorem | hand test |
| `lbLrsc` | `ref_lbLrsc`, `ref_lbLrsc_exec` | `Prog.ref_lbLrsc`, `Prog.lbLrsc_exec`, `Prog.lbLrsc_mach` | theorem | hand test |
| `oota42` | `ref_oota42`, `ref_oota42_exec` | `Prog.ref_oota42`, `Prog.lbdd_exec`, `Prog.oota42_mach` | theorem | hand test; over lbdd's program (`oota42_exec`, a copy of `lbdd_exec`, was deleted by the fix pass, U-final.md:695; item 5 corrected this successor) |
| `mp` | `ref_mp` | `Prog.ref_mp_allowed` | theorem (spec level) + oracle | G `BASIC_2_THREAD/MP.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `mpFF` | `ref_mpFF`, `ref_mpFF_exec` | `Prog.ref_mpFF`, `Prog.mpFF_exec`, `Prog.mpFF_mach` | theorem | G `SAFE/MP+fence.w.w+fence.r.rw.litmus`: Never (herd Never, U-base Never) |
| `mpFFrr` | `ref_mpFFrr`, `ref_mpFFrr_exec` | `Prog.ref_mpFFrr`, `Prog.mpFFrr_exec`, `Prog.mpFFrr_mach` | theorem | hand test |
| `mpFAddr` | `ref_mpFAddr`, `ref_mpFAddr_exec` | `Prog.ref_mpFAddr`, `Prog.mpFAddr_exec`, `Prog.mpFAddr_mach` | theorem | G `SAFE/MP+fence.w.w+addr.litmus`: Never (herd Never, U-base Never) |
| `mpAmoRlAq` | `ref_mpAmoRlAq`, `ref_mpAmoRlAq_exec` | `Prog.ref_mpAmoRlAq`, `Prog.mpAmoRlAq_exec`, `Prog.mpAmoRlAq_mach` | theorem | hand test |
| `mpFAmo` | `ref_mpFAmo`, `ref_mpFAmo_exec` | `Prog.ref_mpFAmo`, `Prog.mpFAmo_exec`, `Prog.mpFAmo_mach` | theorem | hand test |
| `amoStorePart` | `ref_amoStorePart`, `ref_amoStorePart_exec` | `Prog.ref_amoStorePart`, `Prog.amoStorePart_exec`, `Prog.amoStorePart_mach` | theorem | hand test |
| `sbT` | `ref_sbT` | `Prog.ref_sb_allowed` | theorem (spec level) + oracle | G `BASIC_2_THREAD/SB.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `sbFF` | `ref_sbFF`, `ref_sbFF_exec` | `Prog.ref_sbFF`, `Prog.sbFF_exec`, `Prog.sbFF_mach` | theorem | G `BASIC_2_THREAD/SB+fence.rw.rws.litmus`: Never (herd Never, U-base Never) |
| `sbFwd` | `ref_sbFwd` | — | oracle row (Q12) | G `HAND/SB+rfi-fence.r.rs.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `ppoca` | `ref_ppoca` | — | oracle row (Q12) | G `HAND/PPOCA.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `datarfi` | `ref_datarfi`, `ref_datarfi_exec` | `Prog.ref_datarfi`, `Prog.datarfi_exec`, `Prog.datarfi_mach` | theorem | hand test |
| `datacoirfi` | `ref_datacoirfi` | — | oracle row (Q12) | I5 `ROW/datacoirfi`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `datacoirfiR` | `ref_datacoirfiR` | — | oracle row (Q12) | G `HAND/MP+fence.w.w+data-wsi-rfi-addr.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `addrpo` | `ref_addrpo`, `ref_addrpo_exec` | `Prog.ref_addrpo_valid`, `Prog.addrpo_exec`, `Prog.addrpo_mach` | theorem (FALLBACK) | the outcome half `RefForbiddenValid`, no hypothesis (item 1, lane F16; before it `ref_addrpo_valid_inScope`, `InScope` a hypothesis); no `RefNoHavoc` (item 1; before it no `NoErrF`) |
| `addrpoR` | `ref_addrpoR`, `ref_addrpoR_exec` | — | oracle row (Q7) | G `HAND/LB+fence.r.rw+addr-po.litmus`: Never (herd Never, U-base Never) |
| `frirfi` | `ref_frirfi` | — | oracle row (Q12) | I5 `ROW/frirfi`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `rsw` | `ref_rsw` | — | oracle row (Q12) | G `HAND/RSW.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `w22` | `ref_w22` | — | oracle row (Q12) | G `BASIC_2_THREAD/2+2W.litmus`: Sometimes (herd Sometimes, U-base Sometimes) |
| `w22F` | `ref_w22F`, `ref_w22F_exec` | `Prog.ref_w22F`, `Prog.w22F_exec`, `Prog.w22F_mach` | theorem | G `SAFE/2+2W+fence.w.ws.litmus`: Never (herd Never, U-base Never) |
| `coWW` | `ref_coWW`, `ref_coWW_exec` | `Prog.ref_coWW`, `Prog.coWW_exec`, `Prog.coWW_mach` | theorem | G `CO/CoWW.litmus`: Never (herd Never, U-base Never) |
| `coWR0` | `ref_coWR0`, `ref_coWR0_exec` | `Prog.ref_coWR0`, `Prog.coWR0_exec`, `Prog.coWR0_mach` | theorem | G `CO/CoWR0.litmus`: Never (herd Never, U-base Never) |
| `coWR` | `ref_coWR`, `ref_coWR_exec` | `Prog.ref_coWR`, `Prog.coWR_exec`, `Prog.coWR_mach` | theorem | G `HAND/CoWR.litmus`: Never (herd Never, U-base Never) |
| `coRW1` | `ref_coRW1`, `ref_coRW1_exec` | `Prog.ref_coRW1`, `Prog.coRW1_exec`, `Prog.coRW1_mach` | theorem | G `CO/CoRW1.litmus`: Never (herd Never, U-base Never) |
| `coRW2` | `ref_coRW2`, `ref_coRW2_exec` | `Prog.ref_coRW2`, `Prog.coRW2_exec`, `Prog.coRW2_mach` | theorem | G `CO/CoRW2.litmus`: Never (herd Never, U-base Never) |
| `coRR` | `ref_coRR`, `ref_coRR_exec` | `Prog.ref_coRR`, `Prog.coRR_exec`, `Prog.coRR_mach` | theorem | G `CO/CoRR.litmus`: Never (herd Never, U-base Never) |
| `coRR2` | `ref_coRR2`, `ref_coRR2_exec` | `Prog.ref_coRR2`, `Prog.coRR2_exec`, `Prog.coRR2_mach` | theorem | hand test |
| `parInc` | `ref_parInc`, `ref_parInc_exec` | `Prog.ref_parInc`, `Prog.parInc_exec`, `Prog.parInc_mach` | theorem | hand test |
| `isa2F` | `ref_isa2F`, `ref_isa2F_exec` | `Prog.ref_isa2F`, `Prog.isa2F_exec`, `Prog.isa2F_mach` | theorem | G `SAFE/ISA2+fence.rw.rws.litmus`: Never (herd Never, U-base Never) |
| `isa2` | `ref_isa2` | — | oracle row (Q12) | I5 `ROW/isa2`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; file `non-mixed-size/SF_THESIS/BASIC/ISA2.litmus`: Sometimes, same=false, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `wrcF` | `ref_wrcF`, `ref_wrcF_exec` | `Prog.ref_wrcF`, `Prog.wrcF_exec`, `Prog.wrcF_mach` | theorem | G `SAFE/WRC+fence.rw.rws.litmus`: Never (herd Never, U-base Never) |
| `wrc` | `ref_wrc` | — | oracle row (Q12) | I5 `ROW/wrc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; file `non-mixed-size/SF_THESIS/BASIC/WRC.litmus`: Sometimes, same=false, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `iriwCtrlFi` | `ref_iriwCtrlFi` | — | **LOSS** as a theorem (Q2: FENCE.I out of scope); oracle row | G `SAFE/IRIW+ctrlfenceis.litmus`: Sometimes (herd Sometimes, U-base Sometimes) (flag `fencei`) |
| `iriw` | `ref_iriw` | — | oracle row (Q12) | I5 `ROW/iriw`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `iriwF` | `ref_iriwF`, `ref_iriwF_exec` | `Prog.ref_iriwF`, `Prog.iriwF_exec`, `Prog.iriwF_mach` | theorem | G `SAFE/IRIW+fence.r.rws.litmus`: Never (herd Never, U-base Never) |
| `mix26a` | `ref_mix26a`, `ref_mix26a_exec` | — | oracle row (Q7) | I5 `ROW/mix26a`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope Never, cons=1; file `mixed-size/SF_THESIS/HAND/MP+sis.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26b` | `ref_mix26b`, `ref_mix26b_exec` | — | oracle row (Q7) | I5 `ROW/mix26b`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/MP+fence.rw.rw+si.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26c` | `ref_mix26c`, `ref_mix26c_exec` | — | oracle row (Q7) | I5 `ROW/mix26c`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/WRR+2W+sis.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26d` | `ref_mix26d` | — | oracle row (Q12) | I5 `ROW/mix26d`: Always (U-base ALLOWED; found cons=1; no cut Always, cons=1; byte-wise Always; seeded Always; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/MIX1.litmus`: Always, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26dNot` | `ref_mix26dNot`, `ref_mix26dNot_exec` | — | oracle row (Q7) | I5 `ROW/mix26dNot`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/MIX1.litmus` (its condition is mix26d's, the negation of this row's): Always, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26e` | `ref_mix26e` | — | oracle row (Q12) | I5 `ROW/mix26e`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26f` | `ref_mix26f` | — | oracle row (Q12) | I5 `ROW/mix26f`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26g` | `ref_mix26g` | — | oracle row (Q12) | I5 `ROW/mix26g`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26h` | `ref_mix26h`, `ref_mix26h_exec` | — | oracle row (Q7) | I5 `ROW/mix26h`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope Never, cons=1; file `mixed-size/HAND/LR-SC-mixed1.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mix26i` | `ref_mix26i`, `ref_mix26i_exec` | — | oracle row (Q7) | I5 `ROW/mix26i`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/HAND/LR-SC-mixed2.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `mpAmoData` | `ref_mpAmoData`, `ref_mpAmoData_exec` | `Prog.ref_mpAmoData`, `Prog.mpAmoData_exec`, `Prog.mpAmoData_mach` | theorem | hand test |
| `mpAmoCtrl` | `ref_mpAmoCtrl`, `ref_mpAmoCtrl_exec` | `Prog.ref_mpAmoCtrl`, `Prog.mpAmoCtrl_exec`, `Prog.mpAmoCtrl_mach` | theorem | hand test |
| `lbAmoPo` | `ref_lbAmoPo` | — | oracle row (Q12) | I5 `ROW/lbAmoPo`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `lbAmoAd` | `ref_lbAmoAd` | — | oracle row (Q12) | I5 `ROW/lbAmoAd`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `lrsc` | `ref_lrsc` | — | oracle row (Q12) | I5 `ROW/lrsc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `lrldsc` | `ref_lrldsc` | — | oracle row (Q12) | I5 `ROW/lrldsc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mixSca` | `ref_mixSca`, `ref_mixSca_exec` | — (`sail_mixSca` at the Sail level) | **LOSS**; oracle row (evidence only, the loss stands) | Q5: NA-6, mixed size; I5 `ROW/mixSca`: Never (U-base FORBIDDEN; cons=2; in scope INTR:no-consistent-execution, cons=0) |
| `lrsdsc_a` | `ref_lrsdsc_a` | — | oracle row (Q12) | I5 `ROW/lrsdsc_a`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `lrsdsc_b` | `ref_lrsdsc_b` | — | oracle row (Q12) | I5 `ROW/lrsdsc_b`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `lrsdsc_c` | `ref_lrsdsc_c` | — | oracle row (Q12) | I5 `ROW/lrsdsc_c`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `lrsdsc_d` | `ref_lrsdsc_d` | — | oracle row (Q12) | I5 `ROW/lrsdsc_d`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `lrAmoSc` | `ref_lrAmoSc` | — | oracle row (Q12) | I5 `ROW/lrAmoSc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `lrScSc` | `ref_lrScSc`, `ref_lrScSc_exec` | `Prog.ref_lrScSc`, `Prog.lrScSc_exec`, `Prog.lrScSc_mach` | theorem | hand test |
| `lbMisa` | `ref_lbMisa` | — | oracle row (Q12) | I5 `ROW/lbMisa`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict); DEVIATION: `misaV` is the model's boot `misa` 0x8000000000141105 (U-base 0x101105), checked against the start file; U-base's condition reads `a0` after the `csrr`, so it does not test the `csrr`'s dependency kill: the evidence row `ROW/lbMisaObs` does (Sometimes); (item 6: a closed run, `Cor.exec_ofC`, gives a kernel-checked witness route with no class, valid while lbMisa has no SC: I6.md §10) |
| `wsub` | `ref_wsub`, `ref_wsub_exec` | `Prog.ref_wsub`, `Prog.wsub_exec`, `Prog.wsub_mach` | theorem | hand test |
| `armWeak` | `ref_armWeak`, `ref_armWeak_exec` | `Prog.ref_armWeak`, `Prog.armWeak_exec`, `Prog.armWeak_mach` | theorem | hand test |
| `lbAcq` | `ref_lbAcq`, `ref_lbAcq_exec` | `Prog.ref_lbAcq`, `Prog.lbAcq_exec`, `Prog.lbAcq_mach` | theorem | hand test |
| `lbRel` | `ref_lbRel`, `ref_lbRel_exec` | `Prog.ref_lbRel`, `Prog.lbRel_exec`, `Prog.lbRel_mach` | theorem | hand test |
| `updStuck` | `ref_updStuck` | — | oracle row (Q12) | I5 `ROW/updStuck`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `coh` | `ref_coh`, `ref_coh_exec` | `Prog.ref_coh`, `Prog.coh_exec`, `Prog.coh_mach` | theorem | hand test |
| `seqT` | `ref_seqT`, `ref_seqT_exec` | `Prog.ref_seqT`, `Prog.seqT_exec`, `Prog.seqT_mach` | theorem | hand test |
| `lbfd59` | `ref_lbfd`, `ref_lbfd_exec` | `Prog.ref_lbfd59`, `Prog.lbfd59_exec`, `Prog.lbfd59_mach` | theorem | hand test |
| `rng` | `ref_rng`, `ref_rng_exec` | `Prog.ref_rng`, `Prog.rng_exec`, `Prog.rng_mach` | theorem | hand test |
| `disjLists` | `ref_disjLists`, `ref_disjLists_exec` | — | oracle row (Q7) | I5 `ROW/disjLists`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope Never, cons=1; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict) |
| `ioAq` | `ref_ioAq` | — | **LOSS** | Q10/Q2: I/O region, no devices in scope |
| `ramAq` | `ref_ramAq`, `ref_ramAq_exec` | `Prog.ref_ramAq`, `Prog.ramAq_exec`, `Prog.ramAq_mach` | theorem | hand test |

### 13.3 Cmp corollaries (§3)

| Old | Successor | Kind | Note |
|---|---|---|---|
| `refFromLit` | `rvwmo_forbid_of_sailP`, `Ref.rvwmo_complete`, `rvwmo_completeP` | theorem |  |
| `forbid_of_lit` | `Prog.refForbidden_of` | theorem |  |
| `refChk` | — | not needed | the coherence rows use the full herd condition (review S5) |
| `refFromLitReg` | — | not needed | lrScSc's outcome reads memory entries (`memL`) |
| `refFromLit_lbdd` | `Prog.ref_lbdd` | theorem |  |
| `refLit_lbdd` | `Prog.ref_lbdd` | theorem |  |
| `refLit_lbdd_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_lbDatas` | `Prog.ref_lbDatas` | theorem |  |
| `refLit_lbDatas` | `Prog.ref_lbDatas` | theorem |  |
| `refLit_lbDatas_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_lbCtrls` | `Prog.ref_lbCtrls` | theorem |  |
| `refLit_lbCtrls` | `Prog.ref_lbCtrls` | theorem |  |
| `refLit_lbCtrls_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_oota42` | `Prog.ref_oota42` | theorem |  |
| `refLit_oota42` | `Prog.ref_oota42` | theorem |  |
| `refLit_oota42_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpFF` | `Prog.ref_mpFF` | theorem |  |
| `refLit_mpFF` | `Prog.ref_mpFF` | theorem |  |
| `refLit_mpFF_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpFFrr` | `Prog.ref_mpFFrr` | theorem |  |
| `refLit_mpFFrr` | `Prog.ref_mpFFrr` | theorem |  |
| `refLit_mpFFrr_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpFAddr` | `Prog.ref_mpFAddr` | theorem |  |
| `refLit_mpFAddr` | `Prog.ref_mpFAddr` | theorem |  |
| `refLit_mpFAddr_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_sbFF` | `Prog.ref_sbFF` | theorem |  |
| `refLit_sbFF` | `Prog.ref_sbFF` | theorem |  |
| `refLit_sbFF_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_isa2F` | `Prog.ref_isa2F` | theorem |  |
| `refLit_isa2F` | `Prog.ref_isa2F` | theorem |  |
| `refLit_isa2F_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_wrcF` | `Prog.ref_wrcF` | theorem |  |
| `refLit_wrcF` | `Prog.ref_wrcF` | theorem |  |
| `refLit_wrcF_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_iriwF` | `Prog.ref_iriwF` | theorem |  |
| `refLit_iriwF` | `Prog.ref_iriwF` | theorem |  |
| `refLit_iriwF_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_datarfi` | `Prog.ref_datarfi` | theorem |  |
| `refLit_datarfi` | `Prog.ref_datarfi` | theorem |  |
| `refLit_datarfi_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_addrpo` | `Prog.ref_addrpo_valid` | theorem | FALLBACK (addrpo) |
| `refLit_addrpo` | `Prog.ref_addrpo_valid` | theorem | FALLBACK (addrpo) |
| `refLit_addrpo_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coRR2` | `Prog.ref_coRR2` | theorem |  |
| `refLit_coRR2` | `Prog.ref_coRR2` | theorem |  |
| `refLit_coRR2_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_w22F` | `Prog.ref_w22F` | theorem |  |
| `refLit_w22F` | `Prog.ref_w22F` | theorem |  |
| `refLit_w22F_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coWW` | `Prog.ref_coWW` | theorem |  |
| `refLit_coWW` | `Prog.ref_coWW` | theorem |  |
| `refLit_coWW_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coWR` | `Prog.ref_coWR` | theorem |  |
| `refLit_coWR` | `Prog.ref_coWR` | theorem |  |
| `refLit_coWR_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coWR0` | `Prog.ref_coWR0` | theorem | full herd condition (S5) |
| `refChk_coWR0` | `Prog.ref_coWR0` | theorem | full herd condition (S5) |
| `refFromLit_coWR0_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coRW1` | `Prog.ref_coRW1` | theorem | full herd condition (S5) |
| `refChk_coRW1` | `Prog.ref_coRW1` | theorem | full herd condition (S5) |
| `refFromLit_coRW1_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coRW2` | `Prog.ref_coRW2` | theorem | full herd condition (S5) |
| `refChk_coRW2` | `Prog.ref_coRW2` | theorem | full herd condition (S5) |
| `refFromLit_coRW2_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_coRR` | `Prog.ref_coRR` | theorem | full herd condition (S5) |
| `refChk_coRR` | `Prog.ref_coRR` | theorem | full herd condition (S5) |
| `refFromLit_coRR_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpAmoRlAq` | `Prog.ref_mpAmoRlAq` | theorem |  |
| `refLit_mpAmoRlAq` | `Prog.ref_mpAmoRlAq` | theorem |  |
| `refLit_mpAmoRlAq_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpFAmo` | `Prog.ref_mpFAmo` | theorem |  |
| `refLit_mpFAmo` | `Prog.ref_mpFAmo` | theorem |  |
| `refLit_mpFAmo_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_amoStorePart` | `Prog.ref_amoStorePart` | theorem |  |
| `refLit_amoStorePart` | `Prog.ref_amoStorePart` | theorem |  |
| `refLit_amoStorePart_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpAmoData` | `Prog.ref_mpAmoData` | theorem |  |
| `refLit_mpAmoData` | `Prog.ref_mpAmoData` | theorem |  |
| `refLit_mpAmoData_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_mpAmoCtrl` | `Prog.ref_mpAmoCtrl` | theorem |  |
| `refLit_mpAmoCtrl` | `Prog.ref_mpAmoCtrl` | theorem |  |
| `refLit_mpAmoCtrl_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_parInc` | `Prog.ref_parInc` | theorem |  |
| `refLit_parInc` | `Prog.ref_parInc` | theorem |  |
| `refLit_parInc_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_lbLrsc` | `Prog.ref_lbLrsc` | theorem |  |
| `refLit_lbLrsc` | `Prog.ref_lbLrsc` | theorem |  |
| `refLit_lbLrsc_agrees` | — | dropped by design | one outcome per row (P18) |
| `refFromLit_lrScSc` | `Prog.ref_lrScSc` | theorem |  |
| `refLit_lrScSc` | `Prog.ref_lrScSc` | theorem |  |
| `refLit_lrScSc_agrees` | — | dropped by design | one outcome per row (P18) |

### 13.4 MachCerts (§4)

| Old | Successor | Kind | Note |
|---|---|---|---|
| `mach_lb` | `Prog.lb_allowed_mach` (from `Prog.ref_lb_allowed`) | theorem (machine level) + oracle | G `BASIC_2_THREAD/LB.litmus`: Sometimes (herd Sometimes, U-base Sometimes); a `pstepV2P` run replaces the litStep certificate (fix pass) |
| `mach_mp` | `Prog.mp_allowed_mach` (from `Prog.ref_mp_allowed`) | theorem (machine level) + oracle | G `BASIC_2_THREAD/MP.litmus`: Sometimes (herd Sometimes, U-base Sometimes); a `pstepV2P` run replaces the litStep certificate (fix pass) |
| `mach_sbT` | `Prog.sb_allowed_mach` (from `Prog.ref_sb_allowed`) | theorem (machine level) + oracle | G `BASIC_2_THREAD/SB.litmus`: Sometimes (herd Sometimes, U-base Sometimes); a `pstepV2P` run replaces the litStep certificate (fix pass) |
| `mach_sbFwd` | — | oracle row; certificate LOSS (Q12) | G `HAND/SB+rfi-fence.r.rs.litmus`: Sometimes (herd Sometimes, U-base Sometimes); item 5, `GFILE/mach_sbFwd`: Sometimes, in scope Sometimes, cons=2 (no cut Sometimes, byte-wise Sometimes, seeded Sometimes): MACHINE level by the I5 rows' rule (evidence; `rvwmo_completeP` would give the machine-v2 run, no kernel-checked witness) |
| `mach_ppoca` | — | oracle row; certificate LOSS (Q12) | G `HAND/PPOCA.litmus`: Sometimes (herd Sometimes, U-base Sometimes); item 5, `GFILE/mach_ppoca`: Sometimes, in scope Sometimes, cons=2 (no cut Sometimes, byte-wise Sometimes, seeded Sometimes): MACHINE level by the I5 rows' rule (evidence; `rvwmo_completeP` would give the machine-v2 run, no kernel-checked witness) |
| `mach_datacoirfi` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/datacoirfi`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_datacoirfiR` | — | oracle row; certificate LOSS (Q12) | G `HAND/MP+fence.w.w+data-wsi-rfi-addr.litmus`: Sometimes (herd Sometimes, U-base Sometimes); item 5, `GFILE/mach_datacoirfiR`: Sometimes, in scope Sometimes, cons=2 (no cut Sometimes, byte-wise Sometimes, seeded Sometimes): MACHINE level by the I5 rows' rule (evidence; `rvwmo_completeP` would give the machine-v2 run, no kernel-checked witness) |
| `mach_frirfi` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/frirfi`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_rsw` | — | oracle row; certificate LOSS (Q12) | G `HAND/RSW.litmus`: Sometimes (herd Sometimes, U-base Sometimes); item 5, `GFILE/mach_rsw`: Sometimes, in scope Sometimes, cons=2 (no cut Sometimes, byte-wise Sometimes, seeded Sometimes): MACHINE level by the I5 rows' rule (evidence; `rvwmo_completeP` would give the machine-v2 run, no kernel-checked witness) |
| `mach_w22` | — | oracle row; certificate LOSS (Q12) | G `BASIC_2_THREAD/2+2W.litmus`: Sometimes (herd Sometimes, U-base Sometimes); item 5, `GFILE/mach_w22`: Sometimes, in scope Sometimes, cons=10 (no cut Sometimes, byte-wise Sometimes, seeded Sometimes): MACHINE level by the I5 rows' rule (evidence; `rvwmo_completeP` would give the machine-v2 run, no kernel-checked witness) |
| `mach_isa2` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/isa2`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; file `non-mixed-size/SF_THESIS/BASIC/ISA2.litmus`: Sometimes, same=false, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_wrc` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/wrc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; file `non-mixed-size/SF_THESIS/BASIC/WRC.litmus`: Sometimes, same=false, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_iriwCtrlFi` | — | **LOSS** (Q2) | G `SAFE/IRIW+ctrlfenceis.litmus`: Sometimes (herd Sometimes, U-base Sometimes) (flag `fencei`) |
| `mach_iriw` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/iriw`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_mix26d` | — | oracle row (spec level; NA-6); certificate LOSS (Q12) | I5 `ROW/mix26d`: Always (U-base ALLOWED; found cons=1; no cut Always, cons=1; byte-wise Always; seeded Always; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/MIX1.litmus`: Always, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): the outcome is RVWMO-allowed, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mix26e` | — | oracle row (spec level; NA-6); certificate LOSS (Q12) | I5 `ROW/mix26e`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): the outcome is RVWMO-allowed, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mix26f` | — | oracle row (spec level; NA-6); certificate LOSS (Q12) | I5 `ROW/mix26f`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): the outcome is RVWMO-allowed, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mix26g` | — | oracle row (spec level; NA-6); certificate LOSS (Q12) | I5 `ROW/mix26g`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): the outcome is RVWMO-allowed, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_lbAmoPo` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lbAmoPo`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_lbAmoAd` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lbAmoAd`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_lrsc` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lrsc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mach_lrldsc` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lrldsc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mach_lrsdsc_a` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lrsdsc_a`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mach_lrsdsc_b` | — | oracle row (spec level; NA-6); certificate LOSS (Q12) | I5 `ROW/lrsdsc_b`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope INTR:no-consistent-execution, cons=0; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): the outcome is RVWMO-allowed, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_lrsdsc_c` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lrsdsc_c`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mach_lrsdsc_d` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lrsdsc_d`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mach_lrAmoSc` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lrAmoSc`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); allowed at the platform `Pr := fun _ => true` (the SC succeeds where the policy holds) |
| `mach_lbMisa` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/lbMisa`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness); DEVIATION: `misaV` is the model's boot `misa` 0x8000000000141105 (U-base 0x101105), checked against the start file; U-base's condition reads `a0` after the `csrr`, so it does not test the `csrr`'s dependency kill: the evidence row `ROW/lbMisaObs` does (Sometimes) |
| `mach_updStuck` | — | oracle row; certificate LOSS (Q12) | I5 `ROW/updStuck`: Sometimes (U-base ALLOWED; found cons=2; no cut Sometimes, cons=2; byte-wise Sometimes; seeded Sometimes; in scope Sometimes, cons=2; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution with the outcome; `rvwmo_completeP` would give a machine-v2 run with it (no kernel-checked witness) |
| `mach_lbdd_exec` | `Prog.lbdd_exec`, `Prog.lbdd_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbDatas_exec` | `Prog.lbDatas_exec`, `Prog.lbDatas_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbCtrls_exec` | `Prog.lbCtrls_exec`, `Prog.lbCtrls_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbCtrlsBeq_exec` | `Prog.lbCtrlsBeq_exec`, `Prog.lbCtrlsBeq_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbLrsc_exec` | `Prog.lbLrsc_exec`, `Prog.lbLrsc_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_oota42_exec` | `Prog.lbdd_exec`, `Prog.oota42_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mpFF_exec` | `Prog.mpFF_exec`, `Prog.mpFF_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mpFFrr_exec` | `Prog.mpFFrr_exec`, `Prog.mpFFrr_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mpFAddr_exec` | `Prog.mpFAddr_exec`, `Prog.mpFAddr_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mpAmoRlAq_exec` | `Prog.mpAmoRlAq_exec`, `Prog.mpAmoRlAq_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mpFAmo_exec` | `Prog.mpFAmo_exec`, `Prog.mpFAmo_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_amoStorePart_exec` | `Prog.amoStorePart_exec`, `Prog.amoStorePart_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_sbFF_exec` | `Prog.sbFF_exec`, `Prog.sbFF_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_datarfi_exec` | `Prog.datarfi_exec`, `Prog.datarfi_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_addrpo_exec` | `Prog.addrpo_exec`, `Prog.addrpo_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_addrpoR_exec` | — | oracle row | G `HAND/LB+fence.r.rw+addr-po.litmus`: Never (herd Never, U-base Never) (a verdict implies a consistent execution: G never gives one to a test without); item 5, `GFILE/mach_addrpoR_exec`: Never, in scope Never, cons=1 (no cut Never, byte-wise Never, seeded Never): MACHINE level by the I5 rows' rule (evidence; `rvwmo_completeP` would give the machine-v2 run, no kernel-checked witness) |
| `mach_w22F_exec` | `Prog.w22F_exec`, `Prog.w22F_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coWW_exec` | `Prog.coWW_exec`, `Prog.coWW_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coWR0_exec` | `Prog.coWR0_exec`, `Prog.coWR0_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coWR_exec` | `Prog.coWR_exec`, `Prog.coWR_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coRW1_exec` | `Prog.coRW1_exec`, `Prog.coRW1_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coRW2_exec` | `Prog.coRW2_exec`, `Prog.coRW2_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coRR_exec` | `Prog.coRR_exec`, `Prog.coRR_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coRR2_exec` | `Prog.coRR2_exec`, `Prog.coRR2_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_parInc_exec` | `Prog.parInc_exec`, `Prog.parInc_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_isa2F_exec` | `Prog.isa2F_exec`, `Prog.isa2F_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_wrcF_exec` | `Prog.wrcF_exec`, `Prog.wrcF_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_iriwF_exec` | `Prog.iriwF_exec`, `Prog.iriwF_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mix26a_exec` | — | oracle row | I5 `ROW/mix26a`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope Never, cons=1; file `mixed-size/SF_THESIS/HAND/MP+sis.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution; `rvwmo_completeP` would give the machine-v2 run (no kernel-checked witness) |
| `mach_mix26b_exec` | — | oracle row (spec level; NA-6) | I5 `ROW/mix26b`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/MP+fence.rw.rw+si.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): a consistent RVWMO execution was found, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mix26c_exec` | — | oracle row (spec level; NA-6) | I5 `ROW/mix26c`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/WRR+2W+sis.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): a consistent RVWMO execution was found, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mix26dNot_exec` | — | oracle row (spec level; NA-6) | I5 `ROW/mix26dNot`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/SF_THESIS/HAND/MIX1.litmus` (its condition is mix26d's, the negation of this row's): Always, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): a consistent RVWMO execution was found, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mix26h_exec` | — | oracle row | I5 `ROW/mix26h`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope Never, cons=1; file `mixed-size/HAND/LR-SC-mixed1.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution; `rvwmo_completeP` would give the machine-v2 run (no kernel-checked witness) |
| `mach_mix26i_exec` | — | oracle row (spec level; NA-6) | I5 `ROW/mix26i`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope INTR:no-consistent-execution, cons=0; file `mixed-size/HAND/LR-SC-mixed2.litmus`: Never, same=true, herd none; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): a consistent RVWMO execution was found, but no execution is in scope (`Ref.InScope`; here its single-size clause, NA-6), and `rvwmo_completeP` needs `InScope`, so no machine-level claim is made |
| `mach_mpAmoData_exec` | `Prog.mpAmoData_exec`, `Prog.mpAmoData_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mpAmoCtrl_exec` | `Prog.mpAmoCtrl_exec`, `Prog.mpAmoCtrl_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_mixSca_exec` | — | **LOSS**; oracle row (evidence only, the loss stands) | Q5 (no `ref_mixSca`); I5 `ROW/mixSca`: Never (U-base FORBIDDEN; cons=2; in scope INTR:no-consistent-execution, cons=0) |
| `mach_lrScSc_exec` | `Prog.lrScSc_exec`, `Prog.lrScSc_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_wsub_exec` | `Prog.wsub_exec`, `Prog.wsub_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_armWeak_exec` | `Prog.armWeak_exec`, `Prog.armWeak_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbAcq_exec` | `Prog.lbAcq_exec`, `Prog.lbAcq_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbRel_exec` | `Prog.lbRel_exec`, `Prog.lbRel_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_coh_exec` | `Prog.coh_exec`, `Prog.coh_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_seqT_exec` | `Prog.seqT_exec`, `Prog.seqT_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_lbfd_exec` | `Prog.lbfd59_exec`, `Prog.lbfd59_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_rng_exec` | `Prog.rng_exec`, `Prog.rng_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |
| `mach_disjLists_exec` | — | oracle row | I5 `ROW/disjLists`: Never (U-base FORBIDDEN; found cons=1; no cut Never, cons=1; byte-wise Never; seeded Never; in scope Never, cons=1; hand test; two-way evidence: Sail oracle = U-base proof, no independent herd verdict): evidence: the oracle found an in-scope consistent execution; `rvwmo_completeP` would give the machine-v2 run (no kernel-checked witness) |
| `mach_ramAq_exec` | `Prog.ramAq_exec`, `Prog.ramAq_mach` | theorem | a `pstepV2P` run of the Sail program (was: a litStep certificate) |

### 13.5 The rest (§§5–11)

| Old | Successor | Kind | Note |
|---|---|---|---|
| `mach_torn` | — | **LOSS** (Q9) | machine v2 admits the torn word; cited from U-base in U-final.md |
| `ref_torn` | — | **LOSS** (Q9); oracle row (evidence only, the loss stands) | as above; I5 `ROW/tornT`: Never (U-base FORBIDDEN; cons=1; in scope Never, cons=1; byte-wise answer domain in every run) |
| `ref_torn_exec` | — | **LOSS** (Q9); oracle row (evidence only, the loss stands) | as above; I5 `ROW/tornT`: Never (U-base FORBIDDEN; cons=1; in scope Never, cons=1; byte-wise answer domain in every run) |
| `fetch_image_psInit_mpFF` | `Ziccid.fetch_image_vf0`, `Ziccid.fetch_image_ok` | dropped instance | the generic lemmas are kept |
| `lit_noInval` | `SailL.noInvalS`, `SailL.noCmo_of` | theorem (Sail line) | not a verdict |
| `lit_noInvalPF` | `SailL.noInvalS` | theorem (Sail line) | not a verdict |
| `lit_noInvalT` | `SailL.noInvalS` | theorem (Sail line) | not a verdict |
| `noInval_of_noCmoLab` | `SailL.noCmo_of` | theorem (Sail line) | not a verdict |
| `sail_mpFF` | `SailL.sail_mpFF` | theorem (root) | `SailS0.sail_mpFF`: duplicate removed by design |
| `sail_mpFF_K` | `SailL.sail_mpFF` | theorem (root) | duplicate removed by design |
| `rvwmo_complete` | `Ref.rvwmo_complete`, `rvwmo_completeP` | theorem | `Cmp.rvwmo_complete`: now generic over a timestamp-blind pstep |
| `rvwmo_complete_exec` | `Cor.mach_ranP` (every `<r>_mach`) | theorem |  |
| `adequacy` | `SailL.sail_adequacy`, `SailL.sail_adequacy_g`, `SailL.sail_adequacy_pi` | theorem | `PF.adequacy`; `sail_adequacy_pi` carries the byte protocol π |
| `kitAdeq` | `SailL.sail_adequacy_textF` | theorem |  |
| `lb_verdict` | `SailL.lb_verdict`, `SailL.lb_core` | theorem |  |
| `mp_verdict` | `SailL.mp_glue` | theorem |  |
| `adequacyA` | — | dropped by design | ownership track (a) deleted |
| `forbid_sound` | `Ref.streamForbidB_sound`, `Ref.refCoreB_sound` | theorem |  |
| `exists_sound` | `Ref.refCoreB_complete`, `Ref.lins_complete` | theorem |  |
| `probe_sound` | `Ref.refCoreB_sound` | theorem |  |
| `certOk_sound` | — | dropped by design | Q12: allowed verdicts are G rows + 3 kernel witnesses |
| `explorerStep_sound` | — | dropped by design | Q8: the oracle drives `wkX` |
| `sep` | `Cmp.statePhase`, `Cmp.solo_lift` | dropped by design (P15) |  |
| `validRun_solo` | `Cmp.statePhase` | dropped by design (P15) |  |
| `memStep_msg` | — | not needed | NOTA lemma |
| `memStep_vcap` | — | not needed | NOTA lemma |
| `solo_vcap` | — | not needed | NOTA lemma |
| `fulfil_vcap` | — | not needed | NOTA lemma |
| `sail_adequacy` (kept root) | `SailL.sail_adequacy` | theorem (root) | same name; the examples now over `Prog.Lit.<r>` as `SailForbidden` |
| `sail_adequacy_text` (kept root) | `SailL.sail_adequacy_text` | theorem (root) | same name; the examples now over `Prog.Lit.<r>` as `SailForbidden` |
| `sail_mpFF` (kept root) | `SailL.sail_mpFF` | theorem (root) | same name; the examples now over `Prog.Lit.<r>` as `SailForbidden` |
| `sail_lbdd` (kept root) | `SailL.sail_lbdd` | theorem (root) | same name; the examples now over `Prog.Lit.<r>` as `SailForbidden` |
| `sail_mpLoop` (kept root) | `SailL.sail_mpLoop` | theorem (root) | same name; the examples now over `Prog.Lit.<r>` as `SailForbidden` |

### 13.6 Owner sign-off (item 5; plan §2 Lane F gate: "every old verdict maps to a new theorem, or an oracle row plus an owner sign-off, or an explicit owner-approved loss")

Every line is PROVISIONAL, punted 2026-12-09 (the owner punts: `notes/HANDOFF.md` §5, `notes/progress/I5.md` §7
give the context).  The
basis of S1 is the owner's text of plan item 5, "Record each result as its successor in the ledger" (`notes/HANDOFF.md`
§4 item 5, second bullet); "Present whatever still has no successor to the owner for sign-off" (third bullet) is this
table.

| Item | What | # | Provisional default |
|---|---|---:|---|
| S1a | lane G's ORACLE ROWS but S2's: Sail oracle = herd = U-base (three-way) | 13 | accepted as successors (plan item 5, "Record each result as its successor") |
| S1b | item 5's ORACLE ROWS but S2's: Sail oracle = U-base proof (two-way: the same spec family, no independent herd verdict; a common-mode spec error, e.g. in mixed-size LR/SC atomicity, would not show) | 52 | accepted as successors (the same basis); the rows a fresh herd log (Q9) would make three-way are listed in `I5.md` §7 |
| S2 | the spec-level `mach_` entries: `mach_mix26d`, `mach_mix26e`, `mach_mix26f`, `mach_mix26g`, `mach_lrsdsc_b`, `mach_mix26b_exec`, `mach_mix26c_exec`, `mach_mix26dNot_exec`, `mach_mix26i_exec` | 9 | accepted as oracle rows at SPEC level, no machine-level claim: the allowed ones by Q12's "oracle row; certificate LOSS" (precedent `mach_sbFwd`), the `_exec` ones by lane F's `mach_addrpoR_exec` precedent ("a verdict implies a consistent execution"), each marked "spec level".  NOTE the asymmetry: `mach_mixSca_exec` (the same situation) stays a LOSS by Q5, and `ref_mixSca` stays a LOSS (Q5) although its evidence row `ROW/mixSca` states its claim; default: keep both as they are (owner decisions), say so here |
| S3 | `lit_mpPtr`: a lane kill (D2-P), not an owner decision | 1 | accepted as a loss under U-ledger §12 item 3; re-opened by plan item 6a (pointer rows) |
| S4 | the other recorded losses (Q2 ×2, Q5 ×3, Q9 ×3, Q10 ×1) | 9 | confirmed: owner decisions of the plan of record (mixSca's and torn's now carry evidence rows; see S2's note) |
| S5 | dropped by design / not needed | 41 | confirmed: plan design decisions (P15, P18, Q8, Q12, track (a), NOTA, not needed) |
| S6 | item 5's rows run without a successor (intractable, ≠ U-base, or a validation failure waived after triage) | 0 | LOSS, evidence the U-base proof; each with its analysis in `I5.md` §4 |
| S7 | successors that state LESS than the old theorem (counted THEOREM above): addrpo's FALLBACK names, `lit_addrpo`, `ref_addrpo`, `refFromLit_addrpo`, `refLit_addrpo` → `sail_addrpo_valid` / `ref_addrpo_valid` (the outcome half only; `NoHavoc Pr addrpo` unproved, U-final §6) | 4 | provisional: accepted until item 6a (pointer rows); plan Q13's fallback taken without A1c (U-final §5 item 5a, §9); the oracle cannot decide addrpo either (`stop-reachable(trap)`, U-G.md:155) |

### 13.7 Successor names since item 7 (generated by ledger_map.py; I7.md)

Every successor THEOREM of §13.1-§13.5 (a name relative to `Weak.Prom`, as the ledger gives it), mapped by
`notes/progress/I7-names.tsv` to its fully qualified name at item 7's head, where it exists (`ledger_map.py`: 472
successors, 172 distinct, ok).  One row per (old theorem, successor) pair.

| Old | Successor (pre-item-7, rel. `Weak.Prom`) | FQN at head |
|---|---|---|
| `lit_lbdd` | `SailL.sail_lbdd` | `Weak.Litmus.lbdd_forbidden` |
| `lit_lbdd` | `Prog.ref_lbdd` | `Weak.Litmus.lbdd_rvwmo` |
| `lit_lbfd` | `SailL.sail_lbDatas` | `Weak.Litmus.lbDatas_forbidden` |
| `lit_lbfd` | `Prog.ref_lbDatas` | `Weak.Litmus.lbDatas_rvwmo` |
| `lit_lbctrl` | `SailL.sail_lbCtrls` | `Weak.Litmus.lbCtrls_forbidden` |
| `lit_lbctrl` | `Prog.ref_lbCtrls` | `Weak.Litmus.lbCtrls_rvwmo` |
| `lit_lbLrsc` | `SailL.sail_lbLrsc` | `Weak.Litmus.lbLrsc_forbidden` |
| `lit_lbLrsc` | `Prog.ref_lbLrsc` | `Weak.Litmus.lbLrsc_rvwmo` |
| `lit_oota42` | `SailL.sail_oota42` | `Weak.Litmus.oota42_forbidden` |
| `lit_oota42` | `Prog.ref_oota42` | `Weak.Litmus.oota42_rvwmo` |
| `lit_mpFF` | `SailL.sail_mpFF` | `Weak.Litmus.mpFF_forbidden` |
| `lit_mpFF` | `Prog.ref_mpFF` | `Weak.Litmus.mpFF_rvwmo` |
| `lit_mpFFrr` | `SailL.sail_mpFFrr` | `Weak.Litmus.mpFFrr_forbidden` |
| `lit_mpFFrr` | `Prog.ref_mpFFrr` | `Weak.Litmus.mpFFrr_rvwmo` |
| `lit_mpFAddr` | `SailL.sail_mpFAddr` | `Weak.Litmus.mpFAddr_forbidden` |
| `lit_mpFAddr` | `Prog.ref_mpFAddr` | `Weak.Litmus.mpFAddr_rvwmo` |
| `lit_mpAmoRlAq` | `SailL.sail_mpAmoRlAq` | `Weak.Litmus.mpAmoRlAq_forbidden` |
| `lit_mpAmoRlAq` | `Prog.ref_mpAmoRlAq` | `Weak.Litmus.mpAmoRlAq_rvwmo` |
| `lit_mpFAmo` | `SailL.sail_mpFAmo` | `Weak.Litmus.mpFAmo_forbidden` |
| `lit_mpFAmo` | `Prog.ref_mpFAmo` | `Weak.Litmus.mpFAmo_rvwmo` |
| `lit_amoStorePart` | `SailL.sail_amoStorePart` | `Weak.Litmus.amoStorePart_forbidden` |
| `lit_amoStorePart` | `Prog.ref_amoStorePart` | `Weak.Litmus.amoStorePart_rvwmo` |
| `lit_mpAmoData` | `SailL.sail_mpAmoData` | `Weak.Litmus.mpAmoData_forbidden` |
| `lit_mpAmoData` | `Prog.ref_mpAmoData` | `Weak.Litmus.mpAmoData_rvwmo` |
| `lit_mpAmoCtrl` | `SailL.sail_mpAmoCtrl` | `Weak.Litmus.mpAmoCtrl_forbidden` |
| `lit_mpAmoCtrl` | `Prog.ref_mpAmoCtrl` | `Weak.Litmus.mpAmoCtrl_rvwmo` |
| `lit_parInc` | `SailL.sail_parInc` | `Weak.Litmus.parInc_forbidden` |
| `lit_parInc` | `Prog.ref_parInc` | `Weak.Litmus.parInc_rvwmo` |
| `lit_datarfi` | `SailL.sail_datarfi` | `Weak.Litmus.datarfi_forbidden` |
| `lit_datarfi` | `Prog.ref_datarfi` | `Weak.Litmus.datarfi_rvwmo` |
| `lit_coWW` | `SailL.sail_coWW` | `Weak.Litmus.coWW_forbidden` |
| `lit_coWW` | `Prog.ref_coWW` | `Weak.Litmus.coWW_rvwmo` |
| `lit_coWR0` | `SailL.sail_coWR0` | `Weak.Litmus.coWR0_forbidden` |
| `lit_coWR0` | `Prog.ref_coWR0` | `Weak.Litmus.coWR0_rvwmo` |
| `lit_coWR` | `SailL.sail_coWR` | `Weak.Litmus.coWR_forbidden` |
| `lit_coWR` | `Prog.ref_coWR` | `Weak.Litmus.coWR_rvwmo` |
| `lit_coRW1` | `SailL.sail_coRW1` | `Weak.Litmus.coRW1_forbidden` |
| `lit_coRW1` | `Prog.ref_coRW1` | `Weak.Litmus.coRW1_rvwmo` |
| `lit_coRW2` | `SailL.sail_coRW2` | `Weak.Litmus.coRW2_forbidden` |
| `lit_coRW2` | `Prog.ref_coRW2` | `Weak.Litmus.coRW2_rvwmo` |
| `lit_coRR` | `SailL.sail_coRR` | `Weak.Litmus.coRR_forbidden` |
| `lit_coRR` | `Prog.ref_coRR` | `Weak.Litmus.coRR_rvwmo` |
| `lit_coRR2` | `SailL.sail_coRR2` | `Weak.Litmus.coRR2_forbidden` |
| `lit_coRR2` | `Prog.ref_coRR2` | `Weak.Litmus.coRR2_rvwmo` |
| `lit_sbFF` | `SailL.sail_sbFF` | `Weak.Litmus.sbFF_forbidden` |
| `lit_sbFF` | `Prog.ref_sbFF` | `Weak.Litmus.sbFF_rvwmo` |
| `lit_isa2F` | `SailL.sail_isa2F` | `Weak.Litmus.isa2F_forbidden` |
| `lit_isa2F` | `Prog.ref_isa2F` | `Weak.Litmus.isa2F_rvwmo` |
| `lit_wrcF` | `SailL.sail_wrcF` | `Weak.Litmus.wrcF_forbidden` |
| `lit_wrcF` | `Prog.ref_wrcF` | `Weak.Litmus.wrcF_rvwmo` |
| `lit_iriwF` | `SailL.sail_iriwF` | `Weak.Litmus.iriwF_forbidden` |
| `lit_iriwF` | `Prog.ref_iriwF` | `Weak.Litmus.iriwF_rvwmo` |
| `lit_w22F` | `SailL.sail_w22F` | `Weak.Litmus.w22F_forbidden` |
| `lit_w22F` | `Prog.ref_w22F` | `Weak.Litmus.w22F_rvwmo` |
| `lit_lrScSc` | `SailL.sail_lrScSc` | `Weak.Litmus.lrScSc_forbidden` |
| `lit_lrScSc` | `Prog.ref_lrScSc` | `Weak.Litmus.lrScSc_rvwmo` |
| `lit_mixSca` | `SailL.sail_mixSca` | `Weak.Litmus.mixSca_forbidden` |
| `lit_addrpo` | `SailL.sail_addrpo_valid` | `Weak.Litmus.addrpo_forbidden_valid` |
| `lit_addrpo` | `Prog.ref_addrpo_valid` | `Weak.Litmus.addrpo_rvwmo_valid` |
| `lit_addrpo` | `Prog.addrpo_mach` | `Weak.Litmus.addrpo_mach` |
| `lit_lb_allowed` | `Prog.ref_lb_allowed` | `Weak.Litmus.lb_rvwmo_allowed` |
| `lit_lb_allowed` | `Prog.lb_allowed_mach` | `Weak.Litmus.lb_allowed_mach` |
| `ref_lb` | `Prog.ref_lb_allowed` | `Weak.Litmus.lb_rvwmo_allowed` |
| `ref_lbdd` | `Prog.ref_lbdd` | `Weak.Litmus.lbdd_rvwmo` |
| `ref_lbdd` | `Prog.lbdd_exec` | `Weak.Litmus.lbdd_exec` |
| `ref_lbdd` | `Prog.lbdd_mach` | `Weak.Litmus.lbdd_mach` |
| `ref_lbdd_exec` | `Prog.ref_lbdd` | `Weak.Litmus.lbdd_rvwmo` |
| `ref_lbdd_exec` | `Prog.lbdd_exec` | `Weak.Litmus.lbdd_exec` |
| `ref_lbdd_exec` | `Prog.lbdd_mach` | `Weak.Litmus.lbdd_mach` |
| `ref_lbDatas` | `Prog.ref_lbDatas` | `Weak.Litmus.lbDatas_rvwmo` |
| `ref_lbDatas` | `Prog.lbDatas_exec` | `Weak.Litmus.lbDatas_exec` |
| `ref_lbDatas` | `Prog.lbDatas_mach` | `Weak.Litmus.lbDatas_mach` |
| `ref_lbDatas_exec` | `Prog.ref_lbDatas` | `Weak.Litmus.lbDatas_rvwmo` |
| `ref_lbDatas_exec` | `Prog.lbDatas_exec` | `Weak.Litmus.lbDatas_exec` |
| `ref_lbDatas_exec` | `Prog.lbDatas_mach` | `Weak.Litmus.lbDatas_mach` |
| `ref_lbCtrls` | `Prog.ref_lbCtrls` | `Weak.Litmus.lbCtrls_rvwmo` |
| `ref_lbCtrls` | `Prog.lbCtrls_exec` | `Weak.Litmus.lbCtrls_exec` |
| `ref_lbCtrls` | `Prog.lbCtrls_mach` | `Weak.Litmus.lbCtrls_mach` |
| `ref_lbCtrls_exec` | `Prog.ref_lbCtrls` | `Weak.Litmus.lbCtrls_rvwmo` |
| `ref_lbCtrls_exec` | `Prog.lbCtrls_exec` | `Weak.Litmus.lbCtrls_exec` |
| `ref_lbCtrls_exec` | `Prog.lbCtrls_mach` | `Weak.Litmus.lbCtrls_mach` |
| `ref_lbCtrlsBeq` | `Prog.ref_lbCtrlsBeq` | `Weak.Litmus.lbCtrlsBeq_rvwmo` |
| `ref_lbCtrlsBeq` | `Prog.lbCtrlsBeq_exec` | `Weak.Litmus.lbCtrlsBeq_exec` |
| `ref_lbCtrlsBeq` | `Prog.lbCtrlsBeq_mach` | `Weak.Litmus.lbCtrlsBeq_mach` |
| `ref_lbCtrlsBeq_exec` | `Prog.ref_lbCtrlsBeq` | `Weak.Litmus.lbCtrlsBeq_rvwmo` |
| `ref_lbCtrlsBeq_exec` | `Prog.lbCtrlsBeq_exec` | `Weak.Litmus.lbCtrlsBeq_exec` |
| `ref_lbCtrlsBeq_exec` | `Prog.lbCtrlsBeq_mach` | `Weak.Litmus.lbCtrlsBeq_mach` |
| `ref_lbLrsc` | `Prog.ref_lbLrsc` | `Weak.Litmus.lbLrsc_rvwmo` |
| `ref_lbLrsc` | `Prog.lbLrsc_exec` | `Weak.Litmus.lbLrsc_exec` |
| `ref_lbLrsc` | `Prog.lbLrsc_mach` | `Weak.Litmus.lbLrsc_mach` |
| `ref_lbLrsc_exec` | `Prog.ref_lbLrsc` | `Weak.Litmus.lbLrsc_rvwmo` |
| `ref_lbLrsc_exec` | `Prog.lbLrsc_exec` | `Weak.Litmus.lbLrsc_exec` |
| `ref_lbLrsc_exec` | `Prog.lbLrsc_mach` | `Weak.Litmus.lbLrsc_mach` |
| `ref_oota42` | `Prog.ref_oota42` | `Weak.Litmus.oota42_rvwmo` |
| `ref_oota42` | `Prog.lbdd_exec` | `Weak.Litmus.lbdd_exec` |
| `ref_oota42` | `Prog.oota42_mach` | `Weak.Litmus.oota42_mach` |
| `ref_oota42_exec` | `Prog.ref_oota42` | `Weak.Litmus.oota42_rvwmo` |
| `ref_oota42_exec` | `Prog.lbdd_exec` | `Weak.Litmus.lbdd_exec` |
| `ref_oota42_exec` | `Prog.oota42_mach` | `Weak.Litmus.oota42_mach` |
| `ref_mp` | `Prog.ref_mp_allowed` | `Weak.Litmus.mp_rvwmo_allowed` |
| `ref_mpFF` | `Prog.ref_mpFF` | `Weak.Litmus.mpFF_rvwmo` |
| `ref_mpFF` | `Prog.mpFF_exec` | `Weak.Litmus.mpFF_exec` |
| `ref_mpFF` | `Prog.mpFF_mach` | `Weak.Litmus.mpFF_mach` |
| `ref_mpFF_exec` | `Prog.ref_mpFF` | `Weak.Litmus.mpFF_rvwmo` |
| `ref_mpFF_exec` | `Prog.mpFF_exec` | `Weak.Litmus.mpFF_exec` |
| `ref_mpFF_exec` | `Prog.mpFF_mach` | `Weak.Litmus.mpFF_mach` |
| `ref_mpFFrr` | `Prog.ref_mpFFrr` | `Weak.Litmus.mpFFrr_rvwmo` |
| `ref_mpFFrr` | `Prog.mpFFrr_exec` | `Weak.Litmus.mpFFrr_exec` |
| `ref_mpFFrr` | `Prog.mpFFrr_mach` | `Weak.Litmus.mpFFrr_mach` |
| `ref_mpFFrr_exec` | `Prog.ref_mpFFrr` | `Weak.Litmus.mpFFrr_rvwmo` |
| `ref_mpFFrr_exec` | `Prog.mpFFrr_exec` | `Weak.Litmus.mpFFrr_exec` |
| `ref_mpFFrr_exec` | `Prog.mpFFrr_mach` | `Weak.Litmus.mpFFrr_mach` |
| `ref_mpFAddr` | `Prog.ref_mpFAddr` | `Weak.Litmus.mpFAddr_rvwmo` |
| `ref_mpFAddr` | `Prog.mpFAddr_exec` | `Weak.Litmus.mpFAddr_exec` |
| `ref_mpFAddr` | `Prog.mpFAddr_mach` | `Weak.Litmus.mpFAddr_mach` |
| `ref_mpFAddr_exec` | `Prog.ref_mpFAddr` | `Weak.Litmus.mpFAddr_rvwmo` |
| `ref_mpFAddr_exec` | `Prog.mpFAddr_exec` | `Weak.Litmus.mpFAddr_exec` |
| `ref_mpFAddr_exec` | `Prog.mpFAddr_mach` | `Weak.Litmus.mpFAddr_mach` |
| `ref_mpAmoRlAq` | `Prog.ref_mpAmoRlAq` | `Weak.Litmus.mpAmoRlAq_rvwmo` |
| `ref_mpAmoRlAq` | `Prog.mpAmoRlAq_exec` | `Weak.Litmus.mpAmoRlAq_exec` |
| `ref_mpAmoRlAq` | `Prog.mpAmoRlAq_mach` | `Weak.Litmus.mpAmoRlAq_mach` |
| `ref_mpAmoRlAq_exec` | `Prog.ref_mpAmoRlAq` | `Weak.Litmus.mpAmoRlAq_rvwmo` |
| `ref_mpAmoRlAq_exec` | `Prog.mpAmoRlAq_exec` | `Weak.Litmus.mpAmoRlAq_exec` |
| `ref_mpAmoRlAq_exec` | `Prog.mpAmoRlAq_mach` | `Weak.Litmus.mpAmoRlAq_mach` |
| `ref_mpFAmo` | `Prog.ref_mpFAmo` | `Weak.Litmus.mpFAmo_rvwmo` |
| `ref_mpFAmo` | `Prog.mpFAmo_exec` | `Weak.Litmus.mpFAmo_exec` |
| `ref_mpFAmo` | `Prog.mpFAmo_mach` | `Weak.Litmus.mpFAmo_mach` |
| `ref_mpFAmo_exec` | `Prog.ref_mpFAmo` | `Weak.Litmus.mpFAmo_rvwmo` |
| `ref_mpFAmo_exec` | `Prog.mpFAmo_exec` | `Weak.Litmus.mpFAmo_exec` |
| `ref_mpFAmo_exec` | `Prog.mpFAmo_mach` | `Weak.Litmus.mpFAmo_mach` |
| `ref_amoStorePart` | `Prog.ref_amoStorePart` | `Weak.Litmus.amoStorePart_rvwmo` |
| `ref_amoStorePart` | `Prog.amoStorePart_exec` | `Weak.Litmus.amoStorePart_exec` |
| `ref_amoStorePart` | `Prog.amoStorePart_mach` | `Weak.Litmus.amoStorePart_mach` |
| `ref_amoStorePart_exec` | `Prog.ref_amoStorePart` | `Weak.Litmus.amoStorePart_rvwmo` |
| `ref_amoStorePart_exec` | `Prog.amoStorePart_exec` | `Weak.Litmus.amoStorePart_exec` |
| `ref_amoStorePart_exec` | `Prog.amoStorePart_mach` | `Weak.Litmus.amoStorePart_mach` |
| `ref_sbT` | `Prog.ref_sb_allowed` | `Weak.Litmus.sb_rvwmo_allowed` |
| `ref_sbFF` | `Prog.ref_sbFF` | `Weak.Litmus.sbFF_rvwmo` |
| `ref_sbFF` | `Prog.sbFF_exec` | `Weak.Litmus.sbFF_exec` |
| `ref_sbFF` | `Prog.sbFF_mach` | `Weak.Litmus.sbFF_mach` |
| `ref_sbFF_exec` | `Prog.ref_sbFF` | `Weak.Litmus.sbFF_rvwmo` |
| `ref_sbFF_exec` | `Prog.sbFF_exec` | `Weak.Litmus.sbFF_exec` |
| `ref_sbFF_exec` | `Prog.sbFF_mach` | `Weak.Litmus.sbFF_mach` |
| `ref_datarfi` | `Prog.ref_datarfi` | `Weak.Litmus.datarfi_rvwmo` |
| `ref_datarfi` | `Prog.datarfi_exec` | `Weak.Litmus.datarfi_exec` |
| `ref_datarfi` | `Prog.datarfi_mach` | `Weak.Litmus.datarfi_mach` |
| `ref_datarfi_exec` | `Prog.ref_datarfi` | `Weak.Litmus.datarfi_rvwmo` |
| `ref_datarfi_exec` | `Prog.datarfi_exec` | `Weak.Litmus.datarfi_exec` |
| `ref_datarfi_exec` | `Prog.datarfi_mach` | `Weak.Litmus.datarfi_mach` |
| `ref_addrpo` | `Prog.ref_addrpo_valid` | `Weak.Litmus.addrpo_rvwmo_valid` |
| `ref_addrpo` | `Prog.addrpo_exec` | `Weak.Litmus.addrpo_exec` |
| `ref_addrpo` | `Prog.addrpo_mach` | `Weak.Litmus.addrpo_mach` |
| `ref_addrpo_exec` | `Prog.ref_addrpo_valid` | `Weak.Litmus.addrpo_rvwmo_valid` |
| `ref_addrpo_exec` | `Prog.addrpo_exec` | `Weak.Litmus.addrpo_exec` |
| `ref_addrpo_exec` | `Prog.addrpo_mach` | `Weak.Litmus.addrpo_mach` |
| `ref_w22F` | `Prog.ref_w22F` | `Weak.Litmus.w22F_rvwmo` |
| `ref_w22F` | `Prog.w22F_exec` | `Weak.Litmus.w22F_exec` |
| `ref_w22F` | `Prog.w22F_mach` | `Weak.Litmus.w22F_mach` |
| `ref_w22F_exec` | `Prog.ref_w22F` | `Weak.Litmus.w22F_rvwmo` |
| `ref_w22F_exec` | `Prog.w22F_exec` | `Weak.Litmus.w22F_exec` |
| `ref_w22F_exec` | `Prog.w22F_mach` | `Weak.Litmus.w22F_mach` |
| `ref_coWW` | `Prog.ref_coWW` | `Weak.Litmus.coWW_rvwmo` |
| `ref_coWW` | `Prog.coWW_exec` | `Weak.Litmus.coWW_exec` |
| `ref_coWW` | `Prog.coWW_mach` | `Weak.Litmus.coWW_mach` |
| `ref_coWW_exec` | `Prog.ref_coWW` | `Weak.Litmus.coWW_rvwmo` |
| `ref_coWW_exec` | `Prog.coWW_exec` | `Weak.Litmus.coWW_exec` |
| `ref_coWW_exec` | `Prog.coWW_mach` | `Weak.Litmus.coWW_mach` |
| `ref_coWR0` | `Prog.ref_coWR0` | `Weak.Litmus.coWR0_rvwmo` |
| `ref_coWR0` | `Prog.coWR0_exec` | `Weak.Litmus.coWR0_exec` |
| `ref_coWR0` | `Prog.coWR0_mach` | `Weak.Litmus.coWR0_mach` |
| `ref_coWR0_exec` | `Prog.ref_coWR0` | `Weak.Litmus.coWR0_rvwmo` |
| `ref_coWR0_exec` | `Prog.coWR0_exec` | `Weak.Litmus.coWR0_exec` |
| `ref_coWR0_exec` | `Prog.coWR0_mach` | `Weak.Litmus.coWR0_mach` |
| `ref_coWR` | `Prog.ref_coWR` | `Weak.Litmus.coWR_rvwmo` |
| `ref_coWR` | `Prog.coWR_exec` | `Weak.Litmus.coWR_exec` |
| `ref_coWR` | `Prog.coWR_mach` | `Weak.Litmus.coWR_mach` |
| `ref_coWR_exec` | `Prog.ref_coWR` | `Weak.Litmus.coWR_rvwmo` |
| `ref_coWR_exec` | `Prog.coWR_exec` | `Weak.Litmus.coWR_exec` |
| `ref_coWR_exec` | `Prog.coWR_mach` | `Weak.Litmus.coWR_mach` |
| `ref_coRW1` | `Prog.ref_coRW1` | `Weak.Litmus.coRW1_rvwmo` |
| `ref_coRW1` | `Prog.coRW1_exec` | `Weak.Litmus.coRW1_exec` |
| `ref_coRW1` | `Prog.coRW1_mach` | `Weak.Litmus.coRW1_mach` |
| `ref_coRW1_exec` | `Prog.ref_coRW1` | `Weak.Litmus.coRW1_rvwmo` |
| `ref_coRW1_exec` | `Prog.coRW1_exec` | `Weak.Litmus.coRW1_exec` |
| `ref_coRW1_exec` | `Prog.coRW1_mach` | `Weak.Litmus.coRW1_mach` |
| `ref_coRW2` | `Prog.ref_coRW2` | `Weak.Litmus.coRW2_rvwmo` |
| `ref_coRW2` | `Prog.coRW2_exec` | `Weak.Litmus.coRW2_exec` |
| `ref_coRW2` | `Prog.coRW2_mach` | `Weak.Litmus.coRW2_mach` |
| `ref_coRW2_exec` | `Prog.ref_coRW2` | `Weak.Litmus.coRW2_rvwmo` |
| `ref_coRW2_exec` | `Prog.coRW2_exec` | `Weak.Litmus.coRW2_exec` |
| `ref_coRW2_exec` | `Prog.coRW2_mach` | `Weak.Litmus.coRW2_mach` |
| `ref_coRR` | `Prog.ref_coRR` | `Weak.Litmus.coRR_rvwmo` |
| `ref_coRR` | `Prog.coRR_exec` | `Weak.Litmus.coRR_exec` |
| `ref_coRR` | `Prog.coRR_mach` | `Weak.Litmus.coRR_mach` |
| `ref_coRR_exec` | `Prog.ref_coRR` | `Weak.Litmus.coRR_rvwmo` |
| `ref_coRR_exec` | `Prog.coRR_exec` | `Weak.Litmus.coRR_exec` |
| `ref_coRR_exec` | `Prog.coRR_mach` | `Weak.Litmus.coRR_mach` |
| `ref_coRR2` | `Prog.ref_coRR2` | `Weak.Litmus.coRR2_rvwmo` |
| `ref_coRR2` | `Prog.coRR2_exec` | `Weak.Litmus.coRR2_exec` |
| `ref_coRR2` | `Prog.coRR2_mach` | `Weak.Litmus.coRR2_mach` |
| `ref_coRR2_exec` | `Prog.ref_coRR2` | `Weak.Litmus.coRR2_rvwmo` |
| `ref_coRR2_exec` | `Prog.coRR2_exec` | `Weak.Litmus.coRR2_exec` |
| `ref_coRR2_exec` | `Prog.coRR2_mach` | `Weak.Litmus.coRR2_mach` |
| `ref_parInc` | `Prog.ref_parInc` | `Weak.Litmus.parInc_rvwmo` |
| `ref_parInc` | `Prog.parInc_exec` | `Weak.Litmus.parInc_exec` |
| `ref_parInc` | `Prog.parInc_mach` | `Weak.Litmus.parInc_mach` |
| `ref_parInc_exec` | `Prog.ref_parInc` | `Weak.Litmus.parInc_rvwmo` |
| `ref_parInc_exec` | `Prog.parInc_exec` | `Weak.Litmus.parInc_exec` |
| `ref_parInc_exec` | `Prog.parInc_mach` | `Weak.Litmus.parInc_mach` |
| `ref_isa2F` | `Prog.ref_isa2F` | `Weak.Litmus.isa2F_rvwmo` |
| `ref_isa2F` | `Prog.isa2F_exec` | `Weak.Litmus.isa2F_exec` |
| `ref_isa2F` | `Prog.isa2F_mach` | `Weak.Litmus.isa2F_mach` |
| `ref_isa2F_exec` | `Prog.ref_isa2F` | `Weak.Litmus.isa2F_rvwmo` |
| `ref_isa2F_exec` | `Prog.isa2F_exec` | `Weak.Litmus.isa2F_exec` |
| `ref_isa2F_exec` | `Prog.isa2F_mach` | `Weak.Litmus.isa2F_mach` |
| `ref_wrcF` | `Prog.ref_wrcF` | `Weak.Litmus.wrcF_rvwmo` |
| `ref_wrcF` | `Prog.wrcF_exec` | `Weak.Litmus.wrcF_exec` |
| `ref_wrcF` | `Prog.wrcF_mach` | `Weak.Litmus.wrcF_mach` |
| `ref_wrcF_exec` | `Prog.ref_wrcF` | `Weak.Litmus.wrcF_rvwmo` |
| `ref_wrcF_exec` | `Prog.wrcF_exec` | `Weak.Litmus.wrcF_exec` |
| `ref_wrcF_exec` | `Prog.wrcF_mach` | `Weak.Litmus.wrcF_mach` |
| `ref_iriwF` | `Prog.ref_iriwF` | `Weak.Litmus.iriwF_rvwmo` |
| `ref_iriwF` | `Prog.iriwF_exec` | `Weak.Litmus.iriwF_exec` |
| `ref_iriwF` | `Prog.iriwF_mach` | `Weak.Litmus.iriwF_mach` |
| `ref_iriwF_exec` | `Prog.ref_iriwF` | `Weak.Litmus.iriwF_rvwmo` |
| `ref_iriwF_exec` | `Prog.iriwF_exec` | `Weak.Litmus.iriwF_exec` |
| `ref_iriwF_exec` | `Prog.iriwF_mach` | `Weak.Litmus.iriwF_mach` |
| `ref_mpAmoData` | `Prog.ref_mpAmoData` | `Weak.Litmus.mpAmoData_rvwmo` |
| `ref_mpAmoData` | `Prog.mpAmoData_exec` | `Weak.Litmus.mpAmoData_exec` |
| `ref_mpAmoData` | `Prog.mpAmoData_mach` | `Weak.Litmus.mpAmoData_mach` |
| `ref_mpAmoData_exec` | `Prog.ref_mpAmoData` | `Weak.Litmus.mpAmoData_rvwmo` |
| `ref_mpAmoData_exec` | `Prog.mpAmoData_exec` | `Weak.Litmus.mpAmoData_exec` |
| `ref_mpAmoData_exec` | `Prog.mpAmoData_mach` | `Weak.Litmus.mpAmoData_mach` |
| `ref_mpAmoCtrl` | `Prog.ref_mpAmoCtrl` | `Weak.Litmus.mpAmoCtrl_rvwmo` |
| `ref_mpAmoCtrl` | `Prog.mpAmoCtrl_exec` | `Weak.Litmus.mpAmoCtrl_exec` |
| `ref_mpAmoCtrl` | `Prog.mpAmoCtrl_mach` | `Weak.Litmus.mpAmoCtrl_mach` |
| `ref_mpAmoCtrl_exec` | `Prog.ref_mpAmoCtrl` | `Weak.Litmus.mpAmoCtrl_rvwmo` |
| `ref_mpAmoCtrl_exec` | `Prog.mpAmoCtrl_exec` | `Weak.Litmus.mpAmoCtrl_exec` |
| `ref_mpAmoCtrl_exec` | `Prog.mpAmoCtrl_mach` | `Weak.Litmus.mpAmoCtrl_mach` |
| `ref_lrScSc` | `Prog.ref_lrScSc` | `Weak.Litmus.lrScSc_rvwmo` |
| `ref_lrScSc` | `Prog.lrScSc_exec` | `Weak.Litmus.lrScSc_exec` |
| `ref_lrScSc` | `Prog.lrScSc_mach` | `Weak.Litmus.lrScSc_mach` |
| `ref_lrScSc_exec` | `Prog.ref_lrScSc` | `Weak.Litmus.lrScSc_rvwmo` |
| `ref_lrScSc_exec` | `Prog.lrScSc_exec` | `Weak.Litmus.lrScSc_exec` |
| `ref_lrScSc_exec` | `Prog.lrScSc_mach` | `Weak.Litmus.lrScSc_mach` |
| `ref_wsub` | `Prog.ref_wsub` | `Weak.Litmus.wsub_rvwmo` |
| `ref_wsub` | `Prog.wsub_exec` | `Weak.Litmus.wsub_exec` |
| `ref_wsub` | `Prog.wsub_mach` | `Weak.Litmus.wsub_mach` |
| `ref_wsub_exec` | `Prog.ref_wsub` | `Weak.Litmus.wsub_rvwmo` |
| `ref_wsub_exec` | `Prog.wsub_exec` | `Weak.Litmus.wsub_exec` |
| `ref_wsub_exec` | `Prog.wsub_mach` | `Weak.Litmus.wsub_mach` |
| `ref_armWeak` | `Prog.ref_armWeak` | `Weak.Litmus.armWeak_rvwmo` |
| `ref_armWeak` | `Prog.armWeak_exec` | `Weak.Litmus.armWeak_exec` |
| `ref_armWeak` | `Prog.armWeak_mach` | `Weak.Litmus.armWeak_mach` |
| `ref_armWeak_exec` | `Prog.ref_armWeak` | `Weak.Litmus.armWeak_rvwmo` |
| `ref_armWeak_exec` | `Prog.armWeak_exec` | `Weak.Litmus.armWeak_exec` |
| `ref_armWeak_exec` | `Prog.armWeak_mach` | `Weak.Litmus.armWeak_mach` |
| `ref_lbAcq` | `Prog.ref_lbAcq` | `Weak.Litmus.lbAcq_rvwmo` |
| `ref_lbAcq` | `Prog.lbAcq_exec` | `Weak.Litmus.lbAcq_exec` |
| `ref_lbAcq` | `Prog.lbAcq_mach` | `Weak.Litmus.lbAcq_mach` |
| `ref_lbAcq_exec` | `Prog.ref_lbAcq` | `Weak.Litmus.lbAcq_rvwmo` |
| `ref_lbAcq_exec` | `Prog.lbAcq_exec` | `Weak.Litmus.lbAcq_exec` |
| `ref_lbAcq_exec` | `Prog.lbAcq_mach` | `Weak.Litmus.lbAcq_mach` |
| `ref_lbRel` | `Prog.ref_lbRel` | `Weak.Litmus.lbRel_rvwmo` |
| `ref_lbRel` | `Prog.lbRel_exec` | `Weak.Litmus.lbRel_exec` |
| `ref_lbRel` | `Prog.lbRel_mach` | `Weak.Litmus.lbRel_mach` |
| `ref_lbRel_exec` | `Prog.ref_lbRel` | `Weak.Litmus.lbRel_rvwmo` |
| `ref_lbRel_exec` | `Prog.lbRel_exec` | `Weak.Litmus.lbRel_exec` |
| `ref_lbRel_exec` | `Prog.lbRel_mach` | `Weak.Litmus.lbRel_mach` |
| `ref_coh` | `Prog.ref_coh` | `Weak.Litmus.coh_rvwmo` |
| `ref_coh` | `Prog.coh_exec` | `Weak.Litmus.coh_exec` |
| `ref_coh` | `Prog.coh_mach` | `Weak.Litmus.coh_mach` |
| `ref_coh_exec` | `Prog.ref_coh` | `Weak.Litmus.coh_rvwmo` |
| `ref_coh_exec` | `Prog.coh_exec` | `Weak.Litmus.coh_exec` |
| `ref_coh_exec` | `Prog.coh_mach` | `Weak.Litmus.coh_mach` |
| `ref_seqT` | `Prog.ref_seqT` | `Weak.Litmus.seqT_rvwmo` |
| `ref_seqT` | `Prog.seqT_exec` | `Weak.Litmus.seqT_exec` |
| `ref_seqT` | `Prog.seqT_mach` | `Weak.Litmus.seqT_mach` |
| `ref_seqT_exec` | `Prog.ref_seqT` | `Weak.Litmus.seqT_rvwmo` |
| `ref_seqT_exec` | `Prog.seqT_exec` | `Weak.Litmus.seqT_exec` |
| `ref_seqT_exec` | `Prog.seqT_mach` | `Weak.Litmus.seqT_mach` |
| `ref_lbfd` | `Prog.ref_lbfd59` | `Weak.Litmus.lbfd59_rvwmo` |
| `ref_lbfd` | `Prog.lbfd59_exec` | `Weak.Litmus.lbfd59_exec` |
| `ref_lbfd` | `Prog.lbfd59_mach` | `Weak.Litmus.lbfd59_mach` |
| `ref_lbfd_exec` | `Prog.ref_lbfd59` | `Weak.Litmus.lbfd59_rvwmo` |
| `ref_lbfd_exec` | `Prog.lbfd59_exec` | `Weak.Litmus.lbfd59_exec` |
| `ref_lbfd_exec` | `Prog.lbfd59_mach` | `Weak.Litmus.lbfd59_mach` |
| `ref_rng` | `Prog.ref_rng` | `Weak.Litmus.rng_rvwmo` |
| `ref_rng` | `Prog.rng_exec` | `Weak.Litmus.rng_exec` |
| `ref_rng` | `Prog.rng_mach` | `Weak.Litmus.rng_mach` |
| `ref_rng_exec` | `Prog.ref_rng` | `Weak.Litmus.rng_rvwmo` |
| `ref_rng_exec` | `Prog.rng_exec` | `Weak.Litmus.rng_exec` |
| `ref_rng_exec` | `Prog.rng_mach` | `Weak.Litmus.rng_mach` |
| `ref_ramAq` | `Prog.ref_ramAq` | `Weak.Litmus.ramAq_rvwmo` |
| `ref_ramAq` | `Prog.ramAq_exec` | `Weak.Litmus.ramAq_exec` |
| `ref_ramAq` | `Prog.ramAq_mach` | `Weak.Litmus.ramAq_mach` |
| `ref_ramAq_exec` | `Prog.ref_ramAq` | `Weak.Litmus.ramAq_rvwmo` |
| `ref_ramAq_exec` | `Prog.ramAq_exec` | `Weak.Litmus.ramAq_exec` |
| `ref_ramAq_exec` | `Prog.ramAq_mach` | `Weak.Litmus.ramAq_mach` |
| `refFromLit` | `rvwmo_forbid_of_sailP` | `Weak.Complete.rvwmo_forbid_of_sail` |
| `refFromLit` | `Ref.rvwmo_complete` | `Weak.Complete.rvwmo_complete` |
| `refFromLit` | `rvwmo_completeP` | `Weak.Complete.rvwmo_complete_sail` |
| `forbid_of_lit` | `Prog.refForbidden_of` | `Weak.Complete.refForbidden_of` |
| `refFromLit_lbdd` | `Prog.ref_lbdd` | `Weak.Litmus.lbdd_rvwmo` |
| `refLit_lbdd` | `Prog.ref_lbdd` | `Weak.Litmus.lbdd_rvwmo` |
| `refFromLit_lbDatas` | `Prog.ref_lbDatas` | `Weak.Litmus.lbDatas_rvwmo` |
| `refLit_lbDatas` | `Prog.ref_lbDatas` | `Weak.Litmus.lbDatas_rvwmo` |
| `refFromLit_lbCtrls` | `Prog.ref_lbCtrls` | `Weak.Litmus.lbCtrls_rvwmo` |
| `refLit_lbCtrls` | `Prog.ref_lbCtrls` | `Weak.Litmus.lbCtrls_rvwmo` |
| `refFromLit_oota42` | `Prog.ref_oota42` | `Weak.Litmus.oota42_rvwmo` |
| `refLit_oota42` | `Prog.ref_oota42` | `Weak.Litmus.oota42_rvwmo` |
| `refFromLit_mpFF` | `Prog.ref_mpFF` | `Weak.Litmus.mpFF_rvwmo` |
| `refLit_mpFF` | `Prog.ref_mpFF` | `Weak.Litmus.mpFF_rvwmo` |
| `refFromLit_mpFFrr` | `Prog.ref_mpFFrr` | `Weak.Litmus.mpFFrr_rvwmo` |
| `refLit_mpFFrr` | `Prog.ref_mpFFrr` | `Weak.Litmus.mpFFrr_rvwmo` |
| `refFromLit_mpFAddr` | `Prog.ref_mpFAddr` | `Weak.Litmus.mpFAddr_rvwmo` |
| `refLit_mpFAddr` | `Prog.ref_mpFAddr` | `Weak.Litmus.mpFAddr_rvwmo` |
| `refFromLit_sbFF` | `Prog.ref_sbFF` | `Weak.Litmus.sbFF_rvwmo` |
| `refLit_sbFF` | `Prog.ref_sbFF` | `Weak.Litmus.sbFF_rvwmo` |
| `refFromLit_isa2F` | `Prog.ref_isa2F` | `Weak.Litmus.isa2F_rvwmo` |
| `refLit_isa2F` | `Prog.ref_isa2F` | `Weak.Litmus.isa2F_rvwmo` |
| `refFromLit_wrcF` | `Prog.ref_wrcF` | `Weak.Litmus.wrcF_rvwmo` |
| `refLit_wrcF` | `Prog.ref_wrcF` | `Weak.Litmus.wrcF_rvwmo` |
| `refFromLit_iriwF` | `Prog.ref_iriwF` | `Weak.Litmus.iriwF_rvwmo` |
| `refLit_iriwF` | `Prog.ref_iriwF` | `Weak.Litmus.iriwF_rvwmo` |
| `refFromLit_datarfi` | `Prog.ref_datarfi` | `Weak.Litmus.datarfi_rvwmo` |
| `refLit_datarfi` | `Prog.ref_datarfi` | `Weak.Litmus.datarfi_rvwmo` |
| `refFromLit_addrpo` | `Prog.ref_addrpo_valid` | `Weak.Litmus.addrpo_rvwmo_valid` |
| `refLit_addrpo` | `Prog.ref_addrpo_valid` | `Weak.Litmus.addrpo_rvwmo_valid` |
| `refFromLit_coRR2` | `Prog.ref_coRR2` | `Weak.Litmus.coRR2_rvwmo` |
| `refLit_coRR2` | `Prog.ref_coRR2` | `Weak.Litmus.coRR2_rvwmo` |
| `refFromLit_w22F` | `Prog.ref_w22F` | `Weak.Litmus.w22F_rvwmo` |
| `refLit_w22F` | `Prog.ref_w22F` | `Weak.Litmus.w22F_rvwmo` |
| `refFromLit_coWW` | `Prog.ref_coWW` | `Weak.Litmus.coWW_rvwmo` |
| `refLit_coWW` | `Prog.ref_coWW` | `Weak.Litmus.coWW_rvwmo` |
| `refFromLit_coWR` | `Prog.ref_coWR` | `Weak.Litmus.coWR_rvwmo` |
| `refLit_coWR` | `Prog.ref_coWR` | `Weak.Litmus.coWR_rvwmo` |
| `refFromLit_coWR0` | `Prog.ref_coWR0` | `Weak.Litmus.coWR0_rvwmo` |
| `refChk_coWR0` | `Prog.ref_coWR0` | `Weak.Litmus.coWR0_rvwmo` |
| `refFromLit_coRW1` | `Prog.ref_coRW1` | `Weak.Litmus.coRW1_rvwmo` |
| `refChk_coRW1` | `Prog.ref_coRW1` | `Weak.Litmus.coRW1_rvwmo` |
| `refFromLit_coRW2` | `Prog.ref_coRW2` | `Weak.Litmus.coRW2_rvwmo` |
| `refChk_coRW2` | `Prog.ref_coRW2` | `Weak.Litmus.coRW2_rvwmo` |
| `refFromLit_coRR` | `Prog.ref_coRR` | `Weak.Litmus.coRR_rvwmo` |
| `refChk_coRR` | `Prog.ref_coRR` | `Weak.Litmus.coRR_rvwmo` |
| `refFromLit_mpAmoRlAq` | `Prog.ref_mpAmoRlAq` | `Weak.Litmus.mpAmoRlAq_rvwmo` |
| `refLit_mpAmoRlAq` | `Prog.ref_mpAmoRlAq` | `Weak.Litmus.mpAmoRlAq_rvwmo` |
| `refFromLit_mpFAmo` | `Prog.ref_mpFAmo` | `Weak.Litmus.mpFAmo_rvwmo` |
| `refLit_mpFAmo` | `Prog.ref_mpFAmo` | `Weak.Litmus.mpFAmo_rvwmo` |
| `refFromLit_amoStorePart` | `Prog.ref_amoStorePart` | `Weak.Litmus.amoStorePart_rvwmo` |
| `refLit_amoStorePart` | `Prog.ref_amoStorePart` | `Weak.Litmus.amoStorePart_rvwmo` |
| `refFromLit_mpAmoData` | `Prog.ref_mpAmoData` | `Weak.Litmus.mpAmoData_rvwmo` |
| `refLit_mpAmoData` | `Prog.ref_mpAmoData` | `Weak.Litmus.mpAmoData_rvwmo` |
| `refFromLit_mpAmoCtrl` | `Prog.ref_mpAmoCtrl` | `Weak.Litmus.mpAmoCtrl_rvwmo` |
| `refLit_mpAmoCtrl` | `Prog.ref_mpAmoCtrl` | `Weak.Litmus.mpAmoCtrl_rvwmo` |
| `refFromLit_parInc` | `Prog.ref_parInc` | `Weak.Litmus.parInc_rvwmo` |
| `refLit_parInc` | `Prog.ref_parInc` | `Weak.Litmus.parInc_rvwmo` |
| `refFromLit_lbLrsc` | `Prog.ref_lbLrsc` | `Weak.Litmus.lbLrsc_rvwmo` |
| `refLit_lbLrsc` | `Prog.ref_lbLrsc` | `Weak.Litmus.lbLrsc_rvwmo` |
| `refFromLit_lrScSc` | `Prog.ref_lrScSc` | `Weak.Litmus.lrScSc_rvwmo` |
| `refLit_lrScSc` | `Prog.ref_lrScSc` | `Weak.Litmus.lrScSc_rvwmo` |
| `mach_lb` | `Prog.lb_allowed_mach` | `Weak.Litmus.lb_allowed_mach` |
| `mach_lb` | `Prog.ref_lb_allowed` | `Weak.Litmus.lb_rvwmo_allowed` |
| `mach_mp` | `Prog.mp_allowed_mach` | `Weak.Litmus.mp_allowed_mach` |
| `mach_mp` | `Prog.ref_mp_allowed` | `Weak.Litmus.mp_rvwmo_allowed` |
| `mach_sbT` | `Prog.sb_allowed_mach` | `Weak.Litmus.sb_allowed_mach` |
| `mach_sbT` | `Prog.ref_sb_allowed` | `Weak.Litmus.sb_rvwmo_allowed` |
| `mach_lbdd_exec` | `Prog.lbdd_exec` | `Weak.Litmus.lbdd_exec` |
| `mach_lbdd_exec` | `Prog.lbdd_mach` | `Weak.Litmus.lbdd_mach` |
| `mach_lbDatas_exec` | `Prog.lbDatas_exec` | `Weak.Litmus.lbDatas_exec` |
| `mach_lbDatas_exec` | `Prog.lbDatas_mach` | `Weak.Litmus.lbDatas_mach` |
| `mach_lbCtrls_exec` | `Prog.lbCtrls_exec` | `Weak.Litmus.lbCtrls_exec` |
| `mach_lbCtrls_exec` | `Prog.lbCtrls_mach` | `Weak.Litmus.lbCtrls_mach` |
| `mach_lbCtrlsBeq_exec` | `Prog.lbCtrlsBeq_exec` | `Weak.Litmus.lbCtrlsBeq_exec` |
| `mach_lbCtrlsBeq_exec` | `Prog.lbCtrlsBeq_mach` | `Weak.Litmus.lbCtrlsBeq_mach` |
| `mach_lbLrsc_exec` | `Prog.lbLrsc_exec` | `Weak.Litmus.lbLrsc_exec` |
| `mach_lbLrsc_exec` | `Prog.lbLrsc_mach` | `Weak.Litmus.lbLrsc_mach` |
| `mach_oota42_exec` | `Prog.lbdd_exec` | `Weak.Litmus.lbdd_exec` |
| `mach_oota42_exec` | `Prog.oota42_mach` | `Weak.Litmus.oota42_mach` |
| `mach_mpFF_exec` | `Prog.mpFF_exec` | `Weak.Litmus.mpFF_exec` |
| `mach_mpFF_exec` | `Prog.mpFF_mach` | `Weak.Litmus.mpFF_mach` |
| `mach_mpFFrr_exec` | `Prog.mpFFrr_exec` | `Weak.Litmus.mpFFrr_exec` |
| `mach_mpFFrr_exec` | `Prog.mpFFrr_mach` | `Weak.Litmus.mpFFrr_mach` |
| `mach_mpFAddr_exec` | `Prog.mpFAddr_exec` | `Weak.Litmus.mpFAddr_exec` |
| `mach_mpFAddr_exec` | `Prog.mpFAddr_mach` | `Weak.Litmus.mpFAddr_mach` |
| `mach_mpAmoRlAq_exec` | `Prog.mpAmoRlAq_exec` | `Weak.Litmus.mpAmoRlAq_exec` |
| `mach_mpAmoRlAq_exec` | `Prog.mpAmoRlAq_mach` | `Weak.Litmus.mpAmoRlAq_mach` |
| `mach_mpFAmo_exec` | `Prog.mpFAmo_exec` | `Weak.Litmus.mpFAmo_exec` |
| `mach_mpFAmo_exec` | `Prog.mpFAmo_mach` | `Weak.Litmus.mpFAmo_mach` |
| `mach_amoStorePart_exec` | `Prog.amoStorePart_exec` | `Weak.Litmus.amoStorePart_exec` |
| `mach_amoStorePart_exec` | `Prog.amoStorePart_mach` | `Weak.Litmus.amoStorePart_mach` |
| `mach_sbFF_exec` | `Prog.sbFF_exec` | `Weak.Litmus.sbFF_exec` |
| `mach_sbFF_exec` | `Prog.sbFF_mach` | `Weak.Litmus.sbFF_mach` |
| `mach_datarfi_exec` | `Prog.datarfi_exec` | `Weak.Litmus.datarfi_exec` |
| `mach_datarfi_exec` | `Prog.datarfi_mach` | `Weak.Litmus.datarfi_mach` |
| `mach_addrpo_exec` | `Prog.addrpo_exec` | `Weak.Litmus.addrpo_exec` |
| `mach_addrpo_exec` | `Prog.addrpo_mach` | `Weak.Litmus.addrpo_mach` |
| `mach_w22F_exec` | `Prog.w22F_exec` | `Weak.Litmus.w22F_exec` |
| `mach_w22F_exec` | `Prog.w22F_mach` | `Weak.Litmus.w22F_mach` |
| `mach_coWW_exec` | `Prog.coWW_exec` | `Weak.Litmus.coWW_exec` |
| `mach_coWW_exec` | `Prog.coWW_mach` | `Weak.Litmus.coWW_mach` |
| `mach_coWR0_exec` | `Prog.coWR0_exec` | `Weak.Litmus.coWR0_exec` |
| `mach_coWR0_exec` | `Prog.coWR0_mach` | `Weak.Litmus.coWR0_mach` |
| `mach_coWR_exec` | `Prog.coWR_exec` | `Weak.Litmus.coWR_exec` |
| `mach_coWR_exec` | `Prog.coWR_mach` | `Weak.Litmus.coWR_mach` |
| `mach_coRW1_exec` | `Prog.coRW1_exec` | `Weak.Litmus.coRW1_exec` |
| `mach_coRW1_exec` | `Prog.coRW1_mach` | `Weak.Litmus.coRW1_mach` |
| `mach_coRW2_exec` | `Prog.coRW2_exec` | `Weak.Litmus.coRW2_exec` |
| `mach_coRW2_exec` | `Prog.coRW2_mach` | `Weak.Litmus.coRW2_mach` |
| `mach_coRR_exec` | `Prog.coRR_exec` | `Weak.Litmus.coRR_exec` |
| `mach_coRR_exec` | `Prog.coRR_mach` | `Weak.Litmus.coRR_mach` |
| `mach_coRR2_exec` | `Prog.coRR2_exec` | `Weak.Litmus.coRR2_exec` |
| `mach_coRR2_exec` | `Prog.coRR2_mach` | `Weak.Litmus.coRR2_mach` |
| `mach_parInc_exec` | `Prog.parInc_exec` | `Weak.Litmus.parInc_exec` |
| `mach_parInc_exec` | `Prog.parInc_mach` | `Weak.Litmus.parInc_mach` |
| `mach_isa2F_exec` | `Prog.isa2F_exec` | `Weak.Litmus.isa2F_exec` |
| `mach_isa2F_exec` | `Prog.isa2F_mach` | `Weak.Litmus.isa2F_mach` |
| `mach_wrcF_exec` | `Prog.wrcF_exec` | `Weak.Litmus.wrcF_exec` |
| `mach_wrcF_exec` | `Prog.wrcF_mach` | `Weak.Litmus.wrcF_mach` |
| `mach_iriwF_exec` | `Prog.iriwF_exec` | `Weak.Litmus.iriwF_exec` |
| `mach_iriwF_exec` | `Prog.iriwF_mach` | `Weak.Litmus.iriwF_mach` |
| `mach_mpAmoData_exec` | `Prog.mpAmoData_exec` | `Weak.Litmus.mpAmoData_exec` |
| `mach_mpAmoData_exec` | `Prog.mpAmoData_mach` | `Weak.Litmus.mpAmoData_mach` |
| `mach_mpAmoCtrl_exec` | `Prog.mpAmoCtrl_exec` | `Weak.Litmus.mpAmoCtrl_exec` |
| `mach_mpAmoCtrl_exec` | `Prog.mpAmoCtrl_mach` | `Weak.Litmus.mpAmoCtrl_mach` |
| `mach_lrScSc_exec` | `Prog.lrScSc_exec` | `Weak.Litmus.lrScSc_exec` |
| `mach_lrScSc_exec` | `Prog.lrScSc_mach` | `Weak.Litmus.lrScSc_mach` |
| `mach_wsub_exec` | `Prog.wsub_exec` | `Weak.Litmus.wsub_exec` |
| `mach_wsub_exec` | `Prog.wsub_mach` | `Weak.Litmus.wsub_mach` |
| `mach_armWeak_exec` | `Prog.armWeak_exec` | `Weak.Litmus.armWeak_exec` |
| `mach_armWeak_exec` | `Prog.armWeak_mach` | `Weak.Litmus.armWeak_mach` |
| `mach_lbAcq_exec` | `Prog.lbAcq_exec` | `Weak.Litmus.lbAcq_exec` |
| `mach_lbAcq_exec` | `Prog.lbAcq_mach` | `Weak.Litmus.lbAcq_mach` |
| `mach_lbRel_exec` | `Prog.lbRel_exec` | `Weak.Litmus.lbRel_exec` |
| `mach_lbRel_exec` | `Prog.lbRel_mach` | `Weak.Litmus.lbRel_mach` |
| `mach_coh_exec` | `Prog.coh_exec` | `Weak.Litmus.coh_exec` |
| `mach_coh_exec` | `Prog.coh_mach` | `Weak.Litmus.coh_mach` |
| `mach_seqT_exec` | `Prog.seqT_exec` | `Weak.Litmus.seqT_exec` |
| `mach_seqT_exec` | `Prog.seqT_mach` | `Weak.Litmus.seqT_mach` |
| `mach_lbfd_exec` | `Prog.lbfd59_exec` | `Weak.Litmus.lbfd59_exec` |
| `mach_lbfd_exec` | `Prog.lbfd59_mach` | `Weak.Litmus.lbfd59_mach` |
| `mach_rng_exec` | `Prog.rng_exec` | `Weak.Litmus.rng_exec` |
| `mach_rng_exec` | `Prog.rng_mach` | `Weak.Litmus.rng_mach` |
| `mach_ramAq_exec` | `Prog.ramAq_exec` | `Weak.Litmus.ramAq_exec` |
| `mach_ramAq_exec` | `Prog.ramAq_mach` | `Weak.Litmus.ramAq_mach` |
| `lit_noInval` | `SailL.noInvalS` | `Weak.Logic.noInvalS` |
| `lit_noInval` | `SailL.noCmo_of` | `Weak.Logic.noCmo_of` |
| `lit_noInvalPF` | `SailL.noInvalS` | `Weak.Logic.noInvalS` |
| `lit_noInvalT` | `SailL.noInvalS` | `Weak.Logic.noInvalS` |
| `noInval_of_noCmoLab` | `SailL.noCmo_of` | `Weak.Logic.noCmo_of` |
| `sail_mpFF` | `SailL.sail_mpFF` | `Weak.Litmus.mpFF_forbidden` |
| `sail_mpFF_K` | `SailL.sail_mpFF` | `Weak.Litmus.mpFF_forbidden` |
| `rvwmo_complete` | `Ref.rvwmo_complete` | `Weak.Complete.rvwmo_complete` |
| `rvwmo_complete` | `rvwmo_completeP` | `Weak.Complete.rvwmo_complete_sail` |
| `rvwmo_complete_exec` | `Cor.mach_ranP` | `Weak.Complete.mach_ran` |
| `adequacy` | `SailL.sail_adequacy` | `Weak.Logic.sail_adequacy` |
| `adequacy` | `SailL.sail_adequacy_g` | `Weak.Logic.sail_adequacy_g` |
| `adequacy` | `SailL.sail_adequacy_pi` | `Weak.Logic.sail_adequacy_pi` |
| `kitAdeq` | `SailL.sail_adequacy_textF` | `Weak.Logic.sail_adequacy_textF` |
| `lb_verdict` | `SailL.lb_verdict` | `Weak.Litmus.lb_verdict` |
| `lb_verdict` | `SailL.lb_core` | `Weak.Logic.lb_core` |
| `mp_verdict` | `SailL.mp_glue` | `Weak.Logic.mp_glue` |
| `forbid_sound` | `Ref.streamForbidB_sound` | `Weak.Spec.streamForbidB_sound` |
| `forbid_sound` | `Ref.refCoreB_sound` | `Weak.Spec.refCoreB_sound` |
| `exists_sound` | `Ref.refCoreB_complete` | `Weak.Spec.refCoreB_complete` |
| `exists_sound` | `Ref.lins_complete` | `Weak.Spec.lins_complete` |
| `probe_sound` | `Ref.refCoreB_sound` | `Weak.Spec.refCoreB_sound` |
| `sail_adequacy` | `SailL.sail_adequacy` | `Weak.Logic.sail_adequacy` |
| `sail_adequacy_text` | `SailL.sail_adequacy_text` | `Weak.Logic.sail_adequacy_text` |
| `sail_mpFF` | `SailL.sail_mpFF` | `Weak.Litmus.mpFF_forbidden` |
| `sail_lbdd` | `SailL.sail_lbdd` | `Weak.Litmus.lbdd_forbidden` |
| `sail_mpLoop` | `SailL.sail_mpLoop` | `Weak.Litmus.mpLoop_forbidden` |
