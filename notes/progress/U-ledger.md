# U-ledger: the old verdict theorems at U-base (U0.8)

Lane6, 2026-12-03. This is item U0.8 of the plan of record rev 2 (`/tmp/xv6iris-unify/U-plan.md`, §1.8 item 1 and
§3 U0.8), under the owner decisions in `/tmp/xv6iris-unify/decisions.md` (the plan's recommendation for each of
Q1–Q14). The companion file is `notes/progress/U-verdicts.md`, which holds the herd comparison.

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

## Closure summary (lane F's gate)

| Family (namespace) | # | → new theorem | → lane G oracle row | → recorded loss, or dropped by design |
|---|---|---|---|---|
| `lit_*` (`Weak.Prom.PF`) | 32 | 31: `sail_<row>` for 30 rows, and `sail_mpPtr` (D2-P) | `lb` (with `ref_lb_allowed`) | `lit_mpPtr` if D2-P is killed. The litStep machine certificate behind `lit_lb_allowed` |
| `ref_*` FORBIDDEN (`Weak.Prom.Ref.Lit`) | 48 | 29 `ref_<row>` (C4), and 10 lane H rows | 8 (Q7): addrpoR, mix26a/b/c/dNot/h/i, disjLists | `ref_mixSca` (Q5) |
| `ref_*_exec` | 48 | 29 `<row>_exec` (C4), and 10 lane H | 8 | `ref_mixSca_exec` (Q5) |
| `ref_*` ALLOWED | 29 | 3 `ref_{lb,mp,sb}_allowed` (C4) | 3 + 20, plus 5 only if G covers them (see below) | `iriwCtrlFi` (Q2). Possibly `lbMisa` and mix26d/e/f/g (OPEN) |
| `ref_ioAq` | 1 | — | — | loss (Q10/Q2) |
| Cmp (`Weak.Prom.Cmp`) | 91 | 4 generic → `Ref.rvwmo_complete`, `rvwmo_complete_sail`, `rvwmo_forbid_of_sail`, `refForbidden_of`. 29 `refFromLit_*` and 25 `refLit_*` → `ref_<row>`. 4 `refChk_*` → full-condition `ref_<row>` | — | 29 `*_agrees` dropped by design (P18) |
| `mach_*` (`Weak.Prom.Mach.Certs`) | 77 | 39 `_exec` → `<row>_exec` + `rvwmo_complete_sail`. `mach_{lb,mp,sbT}` → `ref_*_allowed` | 8 `_exec`, and 20 (+5) allowed | `mach_mixSca_exec`. `mach_iriwCtrlFi`. Every other litStep allowed certificate as a machine theorem (Q12) |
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
| 10 | `lit_mpFAmo` (CoreLitA.lean:720) | `mpFAmo` | `¬(obs 1 0 = 1 ∧ obs 1 1 = 0)` | A | `sail_mpFAmo` + `ref_mpFAmo` + `mpFAmo_exec` (D3) | `ob 1 0 1 ∧ ob 1 1 0` | needs `fence_class` rw,w |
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
| 32 | `lit_lb_allowed` (CoreLit.lean:660) | `lb` | ALLOWED: `allowedMach Lit.lb` (`:= Mach.Certs.mach_lb`, a litStep certificate) | A | `ref_lb_allowed` (C4, kernel witness, Q12) + lane G oracle row | — | the litStep machine certificate itself has no pstepV2 successor theorem (a machine run follows from `rvwmo_complete_sail` applied to the witness, not a planned named theorem): partial loss, evidence kept at U-base |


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
| `refFromLit` (CmpLit.lean:133) | `progS3bB T → uniformB T s → 0 < s → (∀ M run, validRun litStep (testImg T) () (progs T) M run → (∀ h < |harts|, done h) → Q run.obsLoad (finalMem (testImg T) M)) → ∀ chs ν g, progExec T chs ν g → ∀ trs, runAll = some trs → Q (refObsLoad …) (refFinalMem …)` | A | `rvwmo_forbid_of_sail` (C4), built on `Ref.rvwmo_complete` / `rvwmo_complete_sail` (C3) |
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
| `lb` | `mach_lb` (MachCerts.lean:33) | `allowedMach Lit.lb` | A | `ref_lb_allowed` (C4; a pstepV2 run follows via `rvwmo_complete_sail`, no named theorem) |
| `mp` | `mach_mp` (MachCerts.lean:49) | `allowedMach Lit.mp` | A | `ref_mp_allowed` (C4; a pstepV2 run follows via `rvwmo_complete_sail`, no named theorem) |
| `sbT` | `mach_sbT` (MachCerts.lean:65) | `allowedMach Lit.sbT` | A | `ref_sb_allowed` (C4; a pstepV2 run follows via `rvwmo_complete_sail`, no named theorem) |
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
| `lbdd` | `mach_lbdd_exec` (MachCerts.lean:685) | `allowedMach (anyOutcome Lit.lbdd)` | A | `lbdd_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `lbDatas` | `mach_lbDatas_exec` (MachCerts.lean:709) | `allowedMach (anyOutcome Lit.lbDatas)` | A | `lbDatas_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `lbCtrls` | `mach_lbCtrls_exec` (MachCerts.lean:729) | `allowedMach (anyOutcome Lit.lbCtrls)` | A | `lbCtrls_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `lbCtrlsBeq` | `mach_lbCtrlsBeq_exec` (MachCerts.lean:749) | `allowedMach (anyOutcome Lit.lbCtrlsBeq)` | A | `lbCtrlsBeq_exec` (lane H) via `rvwmo_complete_sail` |
| `lbLrsc` | `mach_lbLrsc_exec` (MachCerts.lean:773) | `allowedMach (anyOutcome Lit.lbLrsc)` | A | `lbLrsc_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `oota42` | `mach_oota42_exec` (MachCerts.lean:789) | `allowedMach (anyOutcome Lit.oota42)` | A | `oota42_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mpFF` | `mach_mpFF_exec` (MachCerts.lean:809) | `allowedMach (anyOutcome Lit.mpFF)` | A | `mpFF_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mpFFrr` | `mach_mpFFrr_exec` (MachCerts.lean:829) | `allowedMach (anyOutcome Lit.mpFFrr)` | A | `mpFFrr_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mpFAddr` | `mach_mpFAddr_exec` (MachCerts.lean:851) | `allowedMach (anyOutcome Lit.mpFAddr)` | A | `mpFAddr_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mpAmoRlAq` | `mach_mpAmoRlAq_exec` (MachCerts.lean:870) | `allowedMach (anyOutcome Lit.mpAmoRlAq)` | A | `mpAmoRlAq_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mpFAmo` | `mach_mpFAmo_exec` (MachCerts.lean:895) | `allowedMach (anyOutcome Lit.mpFAmo)` | A | `mpFAmo_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `amoStorePart` | `mach_amoStorePart_exec` (MachCerts.lean:920) | `allowedMach (anyOutcome Lit.amoStorePart)` | A | `amoStorePart_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `sbFF` | `mach_sbFF_exec` (MachCerts.lean:940) | `allowedMach (anyOutcome Lit.sbFF)` | A | `sbFF_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `datarfi` | `mach_datarfi_exec` (MachCerts.lean:970) | `allowedMach (anyOutcome Lit.datarfi)` | A | `datarfi_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `addrpo` | `mach_addrpo_exec` (MachCerts.lean:993) | `allowedMach (anyOutcome Lit.addrpo)` | A | `addrpo_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `addrpoR` | `mach_addrpoR_exec` (MachCerts.lean:1022) | `allowedMach (anyOutcome Lit.addrpoR)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `w22F` | `mach_w22F_exec` (MachCerts.lean:1042) | `allowedMach (anyOutcome Lit.w22F)` | A | `w22F_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coWW` | `mach_coWW_exec` (MachCerts.lean:1052) | `allowedMach (anyOutcome Lit.coWW)` | A | `coWW_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coWR0` | `mach_coWR0_exec` (MachCerts.lean:1062) | `allowedMach (anyOutcome Lit.coWR0)` | A | `coWR0_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coWR` | `mach_coWR_exec` (MachCerts.lean:1075) | `allowedMach (anyOutcome Lit.coWR)` | A | `coWR_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coRW1` | `mach_coRW1_exec` (MachCerts.lean:1085) | `allowedMach (anyOutcome Lit.coRW1)` | A | `coRW1_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coRW2` | `mach_coRW2_exec` (MachCerts.lean:1098) | `allowedMach (anyOutcome Lit.coRW2)` | A | `coRW2_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coRR` | `mach_coRR_exec` (MachCerts.lean:1111) | `allowedMach (anyOutcome Lit.coRR)` | A | `coRR_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `coRR2` | `mach_coRR2_exec` (MachCerts.lean:1137) | `allowedMach (anyOutcome Lit.coRR2)` | A | `coRR2_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `parInc` | `mach_parInc_exec` (MachCerts.lean:1153) | `allowedMach (anyOutcome Lit.parInc)` | A | `parInc_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `isa2F` | `mach_isa2F_exec` (MachCerts.lean:1181) | `allowedMach (anyOutcome Lit.isa2F)` | A | `isa2F_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `wrcF` | `mach_wrcF_exec` (MachCerts.lean:1204) | `allowedMach (anyOutcome Lit.wrcF)` | A | `wrcF_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `iriwF` | `mach_iriwF_exec` (MachCerts.lean:1230) | `allowedMach (anyOutcome Lit.iriwF)` | A | `iriwF_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mix26a` | `mach_mix26a_exec` (MachCerts.lean:1240) | `allowedMach (anyOutcome Lit.mix26a)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26b` | `mach_mix26b_exec` (MachCerts.lean:1255) | `allowedMach (anyOutcome Lit.mix26b)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26c` | `mach_mix26c_exec` (MachCerts.lean:1271) | `allowedMach (anyOutcome Lit.mix26c)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26dNot` | `mach_mix26dNot_exec` (MachCerts.lean:1284) | `allowedMach (anyOutcome Lit.mix26dNot)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26h` | `mach_mix26h_exec` (MachCerts.lean:1310) | `allowedMach (anyOutcome Lit.mix26h)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mix26i` | `mach_mix26i_exec` (MachCerts.lean:1340) | `allowedMach (anyOutcome Lit.mix26i)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `mpAmoData` | `mach_mpAmoData_exec` (MachCerts.lean:1363) | `allowedMach (anyOutcome Lit.mpAmoData)` | A | `mpAmoData_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mpAmoCtrl` | `mach_mpAmoCtrl_exec` (MachCerts.lean:1388) | `allowedMach (anyOutcome Lit.mpAmoCtrl)` | A | `mpAmoCtrl_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `mixSca` | `mach_mixSca_exec` (MachCerts.lean:1401) | `allowedMach (anyOutcome Lit.mixSca)` | A | **recorded loss** (no `ref_mixSca`, Q5); evidence at U-base |
| `lrScSc` | `mach_lrScSc_exec` (MachCerts.lean:1417) | `allowedMach (anyOutcome Lit.lrScSc)` | A | `lrScSc_exec` (C4) fed to `rvwmo_complete_sail` = machine non-vacuity (§1.8.3) |
| `wsub` | `mach_wsub_exec` (MachCerts.lean:1444) | `allowedMach (anyOutcome Lit.wsub)` | A | `wsub_exec` (lane H) via `rvwmo_complete_sail` |
| `armWeak` | `mach_armWeak_exec` (MachCerts.lean:1468) | `allowedMach (anyOutcome Lit.armWeak)` | A | `armWeak_exec` (lane H) via `rvwmo_complete_sail` |
| `lbAcq` | `mach_lbAcq_exec` (MachCerts.lean:1487) | `allowedMach (anyOutcome Lit.lbAcq)` | A | `lbAcq_exec` (lane H) via `rvwmo_complete_sail` |
| `lbRel` | `mach_lbRel_exec` (MachCerts.lean:1505) | `allowedMach (anyOutcome Lit.lbRel)` | A | `lbRel_exec` (lane H) via `rvwmo_complete_sail` |
| `coh` | `mach_coh_exec` (MachCerts.lean:1525) | `allowedMach (anyOutcome Lit.coh)` | A | `coh_exec` (lane H) via `rvwmo_complete_sail` |
| `seqT` | `mach_seqT_exec` (MachCerts.lean:1551) | `allowedMach (anyOutcome Lit.seqT)` | A | `seqT_exec` (lane H) via `rvwmo_complete_sail` |
| `lbfd` | `mach_lbfd_exec` (MachCerts.lean:1572) | `allowedMach (anyOutcome Lit.lbfd)` | A | `lbfd59_exec` (lane H) via `rvwmo_complete_sail` |
| `rng` | `mach_rng_exec` (MachCerts.lean:1590) | `allowedMach (anyOutcome Lit.rng)` | A | `rng_exec` (lane H) via `rvwmo_complete_sail` |
| `disjLists` | `mach_disjLists_exec` (MachCerts.lean:1606) | `allowedMach (anyOutcome Lit.disjLists)` | A | lane G oracle row (executions enumerated; differential evidence) |
| `ramAq` | `mach_ramAq_exec` (MachCerts.lean:1629) | `allowedMach (anyOutcome Lit.ramAq)` | A | `ramAq_exec` (lane H) via `rvwmo_complete_sail` |


## 5. MachTornWit (MachTornWit.lean, namespace `Weak.Prom.Mach.TornWit`)

**The test.** `tornT` is `mk [[sw 11 12, lw 10 12], [sw 11 12]]`:
- hart 0 stores `x11 = 0x01010101` to `X` and then loads it back into `x10`;
- hart 1 stores `x11 = 0x02020202` to `X`;
- the outcome is `0:x10=0x02020201`.

| Theorem (line) | Statement | Axioms | Successor |
|---|---|---|---|
| `mach_torn` (:50) | `allowedMach tornT`: machine v2 admits the torn word (`certOk_sound` on `cert_torn`) | A | **recorded loss** (Q9). Deleted at PURGE; `U-final.md` cites this U-base evidence. Restating it as a `pstepV2` run witness is future work |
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
| `Cmp.rvwmo_complete` (CmpMain.lean:90) | for a RefProg `Test` with `progS3bB`, every `rvwmoRef` execution that is in scope (`singleSize`, `platformOrd`) has a `validRun litStep` with matching rows, registers and final memory | A | `Ref.rvwmo_complete` (generic over a `TsBlind` pstep) + `rvwmo_complete_sail` (C3) |
| `Cmp.rvwmo_complete_exec` (CmpMain.lean:229) | `progExec T chs ν g` ⇒ a complete machine run | A | `<row>_exec` + `rvwmo_complete_sail` (C4) |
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
2. **Forbidden oracle rows outside the Sail-scope corpus.** Q7 makes 8 rows oracle rows. Of these, mix26a, mix26b,
   mix26c, mix26dNot, mix26h and mix26i are mixed size, and disjLists has no herd file and keeps pointers in
   memory. G must assemble and run them by hand, or they become losses.
3. **`lit_mpPtr`.** It depends on D2-P. If D2-P is killed, it is an owner-approved loss, and `lit_mpPtr` stays
   checked at U-base.
4. **Machine-level allowed certificates.** There are 29 `mach_<allowed>` plus `lit_lb_allowed`. No planned theorem
   replaces a litStep certificate with a pstepV2 one. For `lb`, `mp` and `sb`, a machine run follows from
   `rvwmo_complete_sail` applied to the `ref_*_allowed` streams, but no theorem is named for it. These are recorded
   as losses under Q12, with the evidence kept at U-base.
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
