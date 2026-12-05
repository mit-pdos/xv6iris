/-
Weak/Prom: **THE ROWS AT THE SPEC LEVEL, AND THEIR NON-VACUITY** (plan of record rev 2, series U, §1.7, §1.8 item 3,
§2 "Lane C4").

* `ref_<row> (Pr) : Prog.RefForbidden Pr Prog.Lit.<row> O_<row>` at every reservation policy `Pr` (item 2; both
  halves: `RefForbiddenValid`, no RVWMO execution satisfies `O_<row>`, and `RefNoHavoc`, none havocs) for every
  Sail-level row `sail_<row>` of the tree but mixSca (mixed sizes: NA-6, plan Q5), each by `refForbidden_of`
  (CplCor.lean) from `sail_<row> Pr` (outcome and `NoHavoc`), the erase invariance of `O_<row>`, and `InScope` of
  EVERY RVWMO execution of the program, which the havoc half needs (`inScopeP_of_scope`, CplScope.lean: one kernel
  check `scopeB` of the code against a pin table, `pinsOf` or the straight-line `flowPins`).
* NON-VACUITY (plan §1.8 item 3): `<row>_exec (Pr) : ExecRanP Pr Prog.Lit.<row>` (CplExec.lean: an in-scope RVWMO
  execution of the program, its streams the program half's own at `Pr`, in which every hart ran to its end `j .`),
  checked by the kernel, and `<row>_mach (Pr) : MachRanP Pr Prog.Lit.<row>` (fed to `rvwmo_completeP`: a valid run of
  machine v2 in which every hart ran to its end), at EVERY reservation policy `Pr` for every SC-free program above and
  addrpo (item 2); the LR/SC rows at ONE chosen policy each, inside the verdicts' range (`ExecRanP`, `MachRanP`:
  lbLrsc's SC succeeds at `fun _ => true`; lrScSc's SCs fail at `fun _ => false`, where its outcome cannot hold, so
  that witness shows only that its valid runs exist, §2); mpLoop's harts loop forever, so its witness is one pass of
  each loop (`doneL 2`).
* THE ALLOWED WITNESSES `ref_mp_allowed`, `ref_lb_allowed`, `ref_sb_allowed` (spec level) and their machine-level
  forms `mp_allowed_mach`, `lb_allowed_mach`, `sb_allowed_mach` (through `mach_obsL`, `rvwmo_completeP`), and the
  C0 sanity stream re-derived from the templates, `tpl_mpFF_forbidden`, all at every reservation policy `Pr`.
* FALLBACK NAME (plan §1.7): `ref_addrpo_valid (Pr) : RefForbiddenValid Pr addrpo O_addrpo`, the outcome half only —
  addrpo has only `sail_addrpo_valid` (`NoHavoc Pr addrpo` is not proved), and `InScope` of every execution is not known
  (the pointer).  Its scope needs the outcome (hart 1's pointer load answers `&z`), which the program check `scopeB`
  cannot see; follow-up 16 (item 1, lane F16) proves it where `O_addrpo` holds (`addrpo_inScope_O`, from the
  outcome-pinned check `scopeO`, CplScope.lean §5), so `ref_addrpo_valid` has no hypothesis (U-base's `ref_addrpo` had
  none).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScopeP_of_scope`), for addrpo's outcome half for every execution in which `O_addrpo` holds
(`inScopeOP_of_scope`); fetch-image-only is built into `RvwmoExecP`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplScope
import Weak.Prom.CplCor
import Weak.Prom.CplExec
import Weak.Prom.SailLMp
import Weak.Prom.SailLLb
import Weak.Prom.SailLLoop
import Weak.Prom.SailLRowF
import Weak.Prom.SailLRowCo
import Weak.Prom.SailLRowD
import Weak.Prom.SailLRowA
import Weak.Prom.SailLRowX
import Weak.Prom.SailLRowH

namespace Weak.Prom.Prog

open Weak.Prom Weak.Prom.Ref Weak.Prom.Cor Weak.Prom.SailL
open MachCSL (DevStates)
open Weak.Prom.Prog.Lit

/-! ## 1. The forbidden rows at the spec level -/

/-- **`ref_mpFF`**: mpFF is forbidden by the RVWMO spec over Sail streams (`sail_mpFF`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_mpFF (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFF O_mpFF :=
  refForbidden_of (sail_mpFF Pr) mpFF_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpFF_wf (pinsOf mpFF) (by decide +kernel) hE

/-- **`ref_lbdd`**: lbdd is forbidden by the RVWMO spec over Sail streams (`sail_lbdd`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbdd (Pr : BitVec 64 → Bool) : RefForbidden Pr lbdd O_lbdd :=
  refForbidden_of (sail_lbdd Pr) lbdd_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbdd_wf (pinsOf lbdd) (by decide +kernel) hE

/-- **`ref_oota42`**: oota42 is forbidden by the RVWMO spec over Sail streams (`sail_oota42`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_oota42 (Pr : BitVec 64 → Bool) : RefForbidden Pr lbdd O_oota42 :=
  refForbidden_of (sail_oota42 Pr) oota42_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbdd_wf (pinsOf lbdd) (by decide +kernel) hE

/-- **`ref_lbCtrls`**: lbCtrls is forbidden by the RVWMO spec over Sail streams (`sail_lbCtrls`, `refForbidden_of`;
scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbCtrls (Pr : BitVec 64 → Bool) : RefForbidden Pr lbCtrls O_lbCtrls :=
  refForbidden_of (sail_lbCtrls Pr) lbCtrls_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbCtrls_wf (pinsOf lbCtrls) (by decide +kernel) hE

/-- **`ref_mpLoop`**: mpLoop is forbidden by the RVWMO spec over Sail streams (`sail_mpLoop`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_mpLoop (Pr : BitVec 64 → Bool) : RefForbidden Pr mpLoop O_mpLoop :=
  refForbidden_of (sail_mpLoop Pr) mpLoop_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpLoop_wf (pinsOf mpLoop) (by decide +kernel) hE

/-- **`ref_mpFFrr`**: mpFFrr is forbidden by the RVWMO spec over Sail streams (`sail_mpFFrr`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_mpFFrr (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFFrr O_mpFFrr :=
  refForbidden_of (sail_mpFFrr Pr) mpFFrr_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpFFrr_wf (pinsOf mpFFrr) (by decide +kernel) hE

/-- **`ref_sbFF`**: sbFF is forbidden by the RVWMO spec over Sail streams (`sail_sbFF`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_sbFF (Pr : BitVec 64 → Bool) : RefForbidden Pr sbFF O_sbFF :=
  refForbidden_of (sail_sbFF Pr) sbFF_eraseInv fun _ _ hE =>
    inScopeP_of_scope sbFF_wf (pinsOf sbFF) (by decide +kernel) hE

/-- **`ref_isa2F`**: isa2F is forbidden by the RVWMO spec over Sail streams (`sail_isa2F`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_isa2F (Pr : BitVec 64 → Bool) : RefForbidden Pr isa2F O_isa2F :=
  refForbidden_of (sail_isa2F Pr) isa2F_eraseInv fun _ _ hE =>
    inScopeP_of_scope isa2F_wf (pinsOf isa2F) (by decide +kernel) hE

/-- **`ref_wrcF`**: wrcF is forbidden by the RVWMO spec over Sail streams (`sail_wrcF`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_wrcF (Pr : BitVec 64 → Bool) : RefForbidden Pr wrcF O_wrcF :=
  refForbidden_of (sail_wrcF Pr) wrcF_eraseInv fun _ _ hE =>
    inScopeP_of_scope wrcF_wf (pinsOf wrcF) (by decide +kernel) hE

/-- **`ref_iriwF`**: iriwF is forbidden by the RVWMO spec over Sail streams (`sail_iriwF`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_iriwF (Pr : BitVec 64 → Bool) : RefForbidden Pr iriwF O_iriwF :=
  refForbidden_of (sail_iriwF Pr) iriwF_eraseInv fun _ _ hE =>
    inScopeP_of_scope iriwF_wf (pinsOf iriwF) (by decide +kernel) hE

/-- **`ref_w22F`**: w22F is forbidden by the RVWMO spec over Sail streams (`sail_w22F`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_w22F (Pr : BitVec 64 → Bool) : RefForbidden Pr w22F O_w22F :=
  refForbidden_of (sail_w22F Pr) w22F_eraseInv fun _ _ hE =>
    inScopeP_of_scope w22F_wf (pinsOf w22F) (by decide +kernel) hE

/-- **`ref_coWW`**: coWW is forbidden by the RVWMO spec over Sail streams (`sail_coWW`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coWW (Pr : BitVec 64 → Bool) : RefForbidden Pr coWW O_coWW :=
  refForbidden_of (sail_coWW Pr) (EraseInv.of_self fun T B => by simp [O_coWW]) fun _ _ hE =>
    inScopeP_of_scope coWW_wf (pinsOf coWW) (by decide +kernel) hE

/-- **`ref_coWR0`**: coWR0 is forbidden by the RVWMO spec over Sail streams (`sail_coWR0`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coWR0 (Pr : BitVec 64 → Bool) : RefForbidden Pr coWR0 O_coWR0 :=
  refForbidden_of (sail_coWR0 Pr) (EraseInv.of_self fun T B => by simp [O_coWR0]) fun _ _ hE =>
    inScopeP_of_scope coWR0_wf (pinsOf coWR0) (by decide +kernel) hE

/-- **`ref_coWR`**: coWR is forbidden by the RVWMO spec over Sail streams (`sail_coWR`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coWR (Pr : BitVec 64 → Bool) : RefForbidden Pr coWR O_coWR :=
  refForbidden_of (sail_coWR Pr) (EraseInv.of_self fun T B => by simp [O_coWR]) fun _ _ hE =>
    inScopeP_of_scope coWR_wf (pinsOf coWR) (by decide +kernel) hE

/-- **`ref_coRW1`**: coRW1 is forbidden by the RVWMO spec over Sail streams (`sail_coRW1`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coRW1 (Pr : BitVec 64 → Bool) : RefForbidden Pr coRW1 O_coRW1 :=
  refForbidden_of (sail_coRW1 Pr) (EraseInv.of_self fun T B => by simp [O_coRW1]) fun _ _ hE =>
    inScopeP_of_scope coRW1_wf (pinsOf coRW1) (by decide +kernel) hE

/-- **`ref_coRW2`**: coRW2 is forbidden by the RVWMO spec over Sail streams (`sail_coRW2`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coRW2 (Pr : BitVec 64 → Bool) : RefForbidden Pr coRW2 O_coRW2 :=
  refForbidden_of (sail_coRW2 Pr) (EraseInv.of_self fun T B => by simp [O_coRW2]) fun _ _ hE =>
    inScopeP_of_scope coRW2_wf (pinsOf coRW2) (by decide +kernel) hE

/-- **`ref_coRR`**: coRR is forbidden by the RVWMO spec over Sail streams (`sail_coRR`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coRR (Pr : BitVec 64 → Bool) : RefForbidden Pr coRR O_coRR :=
  refForbidden_of (sail_coRR Pr) (EraseInv.of_self fun T B => by simp [O_coRR]) fun _ _ hE =>
    inScopeP_of_scope coRR_wf (pinsOf coRR) (by decide +kernel) hE

/-- **`ref_coRR2`**: coRR2 is forbidden by the RVWMO spec over Sail streams (`sail_coRR2`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coRR2 (Pr : BitVec 64 → Bool) : RefForbidden Pr coRR2 O_coRR2 :=
  refForbidden_of (sail_coRR2 Pr) (EraseInv.of_self fun T B => by simp [O_coRR2]) fun _ _ hE =>
    inScopeP_of_scope coRR2_wf (pinsOf coRR2) (by decide +kernel) hE

/-- **`ref_lbDatas`**: lbDatas is forbidden by the RVWMO spec over Sail streams (`sail_lbDatas`, `refForbidden_of`;
scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbDatas (Pr : BitVec 64 → Bool) : RefForbidden Pr lbDatas O_lbDatas :=
  refForbidden_of (sail_lbDatas Pr) (EraseInv.of_self fun T B => by simp [O_lbDatas]) fun _ _ hE =>
    inScopeP_of_scope lbDatas_wf (pinsOf lbDatas) (by decide +kernel) hE

/-- **`ref_mpFAddr`**: mpFAddr is forbidden by the RVWMO spec over Sail streams (`sail_mpFAddr`, `refForbidden_of`;
scope: `inScopeP_of_scope` with `flowPins`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_mpFAddr (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFAddr O_mpFAddr :=
  refForbidden_of (sail_mpFAddr Pr) (EraseInv.of_self fun T B => by simp [O_mpFAddr]) fun _ _ hE =>
    inScopeP_of_scope mpFAddr_wf (flowPins mpFAddr) (by decide +kernel) hE

/-- **`ref_datarfi`**: datarfi is forbidden by the RVWMO spec over Sail streams (`sail_datarfi`, `refForbidden_of`;
scope: `inScopeP_of_scope` with `flowPins`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_datarfi (Pr : BitVec 64 → Bool) : RefForbidden Pr datarfi O_datarfi :=
  refForbidden_of (sail_datarfi Pr) (EraseInv.of_self fun T B => by simp [O_datarfi]) fun _ _ hE =>
    inScopeP_of_scope datarfi_wf (flowPins datarfi) (by decide +kernel) hE

/-- **`ref_mpAmoRlAq`**: mpAmoRlAq is forbidden by the RVWMO spec over Sail streams (`sail_mpAmoRlAq`,
`refForbidden_of`; scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExecP`. -/
theorem ref_mpAmoRlAq (Pr : BitVec 64 → Bool) : RefForbidden Pr mpAmoRlAq O_mpAmoRlAq :=
  refForbidden_of (sail_mpAmoRlAq Pr) mpAmoRlAq_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpAmoRlAq_wf (pinsOf mpAmoRlAq) (by decide +kernel) hE

/-- **`ref_mpFAmo`**: mpFAmo is forbidden by the RVWMO spec over Sail streams (`sail_mpFAmo`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_mpFAmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFAmo O_mpFAmo :=
  refForbidden_of (sail_mpFAmo Pr) mpFAmo_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpFAmo_wf (pinsOf mpFAmo) (by decide +kernel) hE

/-- **`ref_mpAmoCtrl`**: mpAmoCtrl is forbidden by the RVWMO spec over Sail streams (`sail_mpAmoCtrl`,
`refForbidden_of`; scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExecP`. -/
theorem ref_mpAmoCtrl (Pr : BitVec 64 → Bool) : RefForbidden Pr mpAmoCtrl O_mpAmoCtrl :=
  refForbidden_of (sail_mpAmoCtrl Pr) mpAmoCtrl_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpAmoCtrl_wf (pinsOf mpAmoCtrl) (by decide +kernel) hE

/-- **`ref_amoStorePart`**: amoStorePart is forbidden by the RVWMO spec over Sail streams (`sail_amoStorePart`,
`refForbidden_of`; scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExecP`. -/
theorem ref_amoStorePart (Pr : BitVec 64 → Bool) : RefForbidden Pr amoStorePart O_amoStorePart :=
  refForbidden_of (sail_amoStorePart Pr) amoStorePart_eraseInv fun _ _ hE =>
    inScopeP_of_scope amoStorePart_wf (pinsOf amoStorePart) (by decide +kernel) hE

/-- **`ref_mpAmoData`**: mpAmoData is forbidden by the RVWMO spec over Sail streams (`sail_mpAmoData`,
`refForbidden_of`; scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExecP`. -/
theorem ref_mpAmoData (Pr : BitVec 64 → Bool) : RefForbidden Pr mpAmoData O_mpAmoData :=
  refForbidden_of (sail_mpAmoData Pr) mpAmoData_eraseInv fun _ _ hE =>
    inScopeP_of_scope mpAmoData_wf (pinsOf mpAmoData) (by decide +kernel) hE

/-- **`ref_parInc`**: parInc is forbidden by the RVWMO spec over Sail streams (`sail_parInc`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_parInc (Pr : BitVec 64 → Bool) : RefForbidden Pr parInc O_parInc :=
  refForbidden_of (sail_parInc Pr) parInc_eraseInv fun _ _ hE =>
    inScopeP_of_scope parInc_wf (pinsOf parInc) (by decide +kernel) hE

/-- **`ref_lbLrsc`**: lbLrsc is forbidden by the RVWMO spec over Sail streams (`sail_lbLrsc`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbLrsc (Pr : BitVec 64 → Bool) : RefForbidden Pr lbLrsc O_lbLrsc :=
  refForbidden_of (sail_lbLrsc Pr) lbLrsc_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbLrsc_wf (pinsOf lbLrsc) (by decide +kernel) hE

/-- **`ref_lrScSc`**: lrScSc is forbidden by the RVWMO spec over Sail streams (`sail_lrScSc`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lrScSc (Pr : BitVec 64 → Bool) : RefForbidden Pr lrScSc O_lrScSc :=
  refForbidden_of (sail_lrScSc Pr) lrScSc_eraseInv fun _ _ hE =>
    inScopeP_of_scope lrScSc_wf (pinsOf lrScSc) (by decide +kernel) hE

/-- **`ref_lbCtrlsBeq`**: lbCtrlsBeq is forbidden by the RVWMO spec over Sail streams (`sail_lbCtrlsBeq`,
`refForbidden_of`; scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExecP`. -/
theorem ref_lbCtrlsBeq (Pr : BitVec 64 → Bool) : RefForbidden Pr lbCtrlsBeq O_lbCtrlsBeq :=
  refForbidden_of (sail_lbCtrlsBeq Pr) lbCtrlsBeq_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbCtrlsBeq_wf (pinsOf lbCtrlsBeq) (by decide +kernel) hE

/-- **`ref_wsub`**: wsub is forbidden by the RVWMO spec over Sail streams (`sail_wsub`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_wsub (Pr : BitVec 64 → Bool) : RefForbidden Pr wsub O_wsub :=
  refForbidden_of (sail_wsub Pr) wsub_eraseInv fun _ _ hE =>
    inScopeP_of_scope wsub_wf (pinsOf wsub) (by decide +kernel) hE

/-- **`ref_armWeak`**: armWeak is forbidden by the RVWMO spec over Sail streams (`sail_armWeak`, `refForbidden_of`;
scope: `inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_armWeak (Pr : BitVec 64 → Bool) : RefForbidden Pr armWeak O_armWeak :=
  refForbidden_of (sail_armWeak Pr) armWeak_eraseInv fun _ _ hE =>
    inScopeP_of_scope armWeak_wf (pinsOf armWeak) (by decide +kernel) hE

/-- **`ref_coh`**: coh is forbidden by the RVWMO spec over Sail streams (`sail_coh`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_coh (Pr : BitVec 64 → Bool) : RefForbidden Pr Lit.coh O_coh :=
  refForbidden_of (sail_coh Pr) coh_eraseInv fun _ _ hE =>
    inScopeP_of_scope Lit.coh_wf (pinsOf Lit.coh) (by decide +kernel) hE

/-- **`ref_seqT`**: seqT is forbidden by the RVWMO spec over Sail streams (`sail_seqT`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_seqT (Pr : BitVec 64 → Bool) : RefForbidden Pr seqT O_seqT :=
  refForbidden_of (sail_seqT Pr) seqT_eraseInv fun _ _ hE =>
    inScopeP_of_scope seqT_wf (pinsOf seqT) (by decide +kernel) hE

/-- **`ref_lbfd59`**: lbfd59 is forbidden by the RVWMO spec over Sail streams (`sail_lbfd59`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbfd59 (Pr : BitVec 64 → Bool) : RefForbidden Pr lbfd59 O_lbfd59 :=
  refForbidden_of (sail_lbfd59 Pr) lbfd59_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbfd59_wf (pinsOf lbfd59) (by decide +kernel) hE

/-- **`ref_rng`**: rng is forbidden by the RVWMO spec over Sail streams (`sail_rng`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_rng (Pr : BitVec 64 → Bool) : RefForbidden Pr rng O_rng :=
  refForbidden_of (sail_rng Pr) rng_eraseInv fun _ _ hE =>
    inScopeP_of_scope rng_wf (pinsOf rng) (by decide +kernel) hE

/-- **`ref_lbAcq`**: lbAcq is forbidden by the RVWMO spec over Sail streams (`sail_lbAcq`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbAcq (Pr : BitVec 64 → Bool) : RefForbidden Pr lbAcq O_lbAcq :=
  refForbidden_of (sail_lbAcq Pr) lbAcq_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbAcq_wf (pinsOf lbAcq) (by decide +kernel) hE

/-- **`ref_lbRel`**: lbRel is forbidden by the RVWMO spec over Sail streams (`sail_lbRel`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_lbRel (Pr : BitVec 64 → Bool) : RefForbidden Pr lbRel O_lbRel :=
  refForbidden_of (sail_lbRel Pr) lbRel_eraseInv fun _ _ hE =>
    inScopeP_of_scope lbRel_wf (pinsOf lbRel) (by decide +kernel) hE

/-- **`ref_ramAq`**: ramAq is forbidden by the RVWMO spec over Sail streams (`sail_ramAq`, `refForbidden_of`; scope:
`inScopeP_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScopeP_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExecP`. -/
theorem ref_ramAq (Pr : BitVec 64 → Bool) : RefForbidden Pr ramAq O_ramAq :=
  refForbidden_of (sail_ramAq Pr) ramAq_eraseInv fun _ _ hE =>
    inScopeP_of_scope ramAq_wf (pinsOf ramAq) (by decide +kernel) hE

/-- **`addrpo_inScope_O`** (follow-up 16): at every reservation policy `Pr`, every RVWMO execution of addrpo in which
`O_addrpo` holds is in scope.  There hart 1's first load-like label, its pointer load `lwu a1,0(s1)` (code index 1),
answered `&z`, so from index 2 on `a1` is pinned to `locZ` and every access is at a fixed aligned location
(`inScopeOP_of_scope`, its check `scopeO` decided by the kernel at the default pin table `pinsOf`). -/
theorem addrpo_inScope_O {Pr : BitVec 64 → Bool} : ∀ Ls g, RvwmoExecP Pr addrpo.img addrpo.start Ls g →
    O_addrpo (fun h => Ls.getD h []) (finalByte (execOf addrpo.img Ls g)) → InScope addrpo.img Ls g :=
  fun _ _ hE hO => inScopeOP_of_scope addrpo_wf (pinsOf addrpo) (h1 := 1) (k1 := 2) (r := 11#5)
    (v := 0x80003000#64) (by decide +kernel) hE (by simpa [Prog.locZ] using hO.2)

/-- **`ref_addrpo_valid`** (follow-up 16; the outcome half of `ref_addrpo`): at every reservation policy `Pr`, no
RVWMO execution of addrpo satisfies `O_addrpo` (`sail_addrpo_valid Pr`, `refForbiddenValid_of`) — no `InScope`
hypothesis: where `O_addrpo` holds the execution is in scope (`addrpo_inScope_O`).  `NoHavoc Pr addrpo` is not proved
(`sail_addrpo_valid`), so there is no `RefNoHavoc Pr addrpo` and no `ref_addrpo`.  Scope: `InScope` (no
FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED where the outcome holds; fetch-image-only is built into
`RvwmoExecP`. -/
theorem ref_addrpo_valid (Pr : BitVec 64 → Bool) : RefForbiddenValid Pr addrpo O_addrpo :=
  refForbiddenValid_of (sail_addrpo_valid Pr) (EraseInv.of_self fun T B => by simp [O_addrpo]) addrpo_inScope_O

/-! ## 2. Non-vacuity: every row's program has an in-scope RVWMO execution in which every hart ran to its end

Each witness is `exec_ranP` (CplExec.lean) at an SC execution (harts in order, every load reading the latest store;
`g` the memory events in that order) found off-line and checked by the kernel (`kernel_rfl` on the check `execB Pr …
&& ranB Pr …`: the walks' labels, `refCoreB`, the scope); `<row>_mach` feeds it to `rvwmo_completeP` (machine
non-vacuity, `mach_ranP`).  oota42 is over lbdd's program.  The SC-free rows are witnessed at EVERY reservation policy
`Pr` (item 2): their templates read `Pr` only at an SC's gate (CplStep.lean `tmI`), so the kernel evaluates the check
with `Pr` a free variable, as it did at the model's opaque `xv6_resv_matches`.  The LR/SC rows (lbLrsc, lrScSc) are
witnessed at ONE chosen policy each (`ExecRanP (fun _ => true)`, `ExecRanP (fun _ => false)`): the kernel runs an SC's
gate only at a concrete policy.  Their verdicts hold at every policy, these included. -/

theorem mpFF_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpFF :=
  exec_ranP mpFF_wf [[z, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpFF_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpFF := mach_ranP (mpFF_exec Pr)

theorem lbdd_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbdd :=
  exec_ranP lbdd_wf [[ans 0, z, z], [ans 0, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbdd_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbdd := mach_ranP (lbdd_exec Pr)

theorem lbCtrls_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbCtrls :=
  exec_ranP lbCtrls_wf [[ans 0, z, z, z], [ans 1, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbCtrls_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbCtrls := mach_ranP (lbCtrls_exec Pr)

theorem mpFFrr_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpFFrr :=
  exec_ranP mpFFrr_wf [[z, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpFFrr_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpFFrr := mach_ranP (mpFFrr_exec Pr)

theorem sbFF_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr sbFF :=
  exec_ranP sbFF_wf [[z, z, ans 0, z], [z, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem sbFF_mach (Pr : BitVec 64 → Bool) : MachRanP Pr sbFF := mach_ranP (sbFF_exec Pr)

theorem isa2F_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr isa2F :=
  exec_ranP isa2F_wf [[z, z, z, z], [ans 1, z, z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)] (by kernel_rfl)
theorem isa2F_mach (Pr : BitVec 64 → Bool) : MachRanP Pr isa2F := mach_ranP (isa2F_exec Pr)

theorem wrcF_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr wrcF :=
  exec_ranP wrcF_wf [[z, z], [ans 1, z, z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (1, 0), (1, 2), (2, 0), (2, 2)] (by kernel_rfl)
theorem wrcF_mach (Pr : BitVec 64 → Bool) : MachRanP Pr wrcF := mach_ranP (wrcF_exec Pr)

theorem iriwF_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr iriwF :=
  exec_ranP iriwF_wf [[z, z], [ans 1, z, ans 0, z], [z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (1, 0), (1, 2), (2, 0), (3, 0), (3, 2)] (by kernel_rfl)
theorem iriwF_mach (Pr : BitVec 64 → Bool) : MachRanP Pr iriwF := mach_ranP (iriwF_exec Pr)

theorem w22F_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr w22F :=
  exec_ranP w22F_wf [[z, z, z, z], [z, z, z, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem w22F_mach (Pr : BitVec 64 → Bool) : MachRanP Pr w22F := mach_ranP (w22F_exec Pr)

theorem coWW_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coWW :=
  exec_ranP coWW_wf [[z, z, z]] [(0, 0), (0, 1)] (by kernel_rfl)
theorem coWW_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coWW := mach_ranP (coWW_exec Pr)

theorem coWR0_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coWR0 :=
  exec_ranP coWR0_wf [[z, ans 1, z]] [(0, 0), (0, 1)] (by kernel_rfl)
theorem coWR0_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coWR0 := mach_ranP (coWR0_exec Pr)

theorem coWR_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coWR :=
  exec_ranP coWR_wf [[z, ans 1, z], [z, z]] [(0, 0), (0, 1), (1, 0)] (by kernel_rfl)
theorem coWR_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coWR := mach_ranP (coWR_exec Pr)

theorem coRW1_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coRW1 :=
  exec_ranP coRW1_wf [[ans 0, z, z]] [(0, 0), (0, 1)] (by kernel_rfl)
theorem coRW1_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coRW1 := mach_ranP (coRW1_exec Pr)

theorem coRW2_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coRW2 :=
  exec_ranP coRW2_wf [[z, z], [ans 1, z, z]] [(0, 0), (1, 0), (1, 1)] (by kernel_rfl)
theorem coRW2_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coRW2 := mach_ranP (coRW2_exec Pr)

theorem coRR_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coRR :=
  exec_ranP coRR_wf [[z, z], [ans 1, ans 1, z]] [(0, 0), (1, 0), (1, 1)] (by kernel_rfl)
theorem coRR_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coRR := mach_ranP (coRR_exec Pr)

theorem coRR2_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr coRR2 :=
  exec_ranP coRR2_wf [[z, z, z], [z, z, z], [ans 2, ans 2, z], [ans 2, ans 2, z]]
    [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)] (by kernel_rfl)
theorem coRR2_mach (Pr : BitVec 64 → Bool) : MachRanP Pr coRR2 := mach_ranP (coRR2_exec Pr)

theorem lbDatas_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbDatas :=
  exec_ranP lbDatas_wf [[ans 0, z, z, z, z], [ans 1, z, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbDatas_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbDatas := mach_ranP (lbDatas_exec Pr)

theorem mpFAddr_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpFAddr :=
  exec_ranP mpFAddr_wf [[z, z, z, z], [ans 1, z, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 1)] (by kernel_rfl)
theorem mpFAddr_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpFAddr := mach_ranP (mpFAddr_exec Pr)

theorem datarfi_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr datarfi :=
  exec_ranP datarfi_wf [[z, z, z, z, z], [ans 1, z, ans 1, z, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3)] (by kernel_rfl)
theorem datarfi_mach (Pr : BitVec 64 → Bool) : MachRanP Pr datarfi := mach_ranP (datarfi_exec Pr)

theorem addrpo_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr addrpo :=
  exec_ranP addrpo_wf [[ans 0, z, z, z], [z, ans 0x80003000, ans 0, z, z]]
    [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] (by kernel_rfl)
theorem addrpo_mach (Pr : BitVec 64 → Bool) : MachRanP Pr addrpo := mach_ranP (addrpo_exec Pr)

theorem mpAmoRlAq_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpAmoRlAq :=
  exec_ranP mpAmoRlAq_wf [[z, z, ans 0, z], [ans 1, ans 1, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem mpAmoRlAq_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpAmoRlAq := mach_ranP (mpAmoRlAq_exec Pr)

theorem mpFAmo_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpFAmo :=
  exec_ranP mpFAmo_wf [[z, z, z, ans 0, z], [z, ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpFAmo_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpFAmo := mach_ranP (mpFAmo_exec Pr)

theorem mpAmoCtrl_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpAmoCtrl :=
  exec_ranP mpAmoCtrl_wf [[z, ans 0, z, z, z, z], [ans 1, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpAmoCtrl_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpAmoCtrl := mach_ranP (mpAmoCtrl_exec Pr)

theorem amoStorePart_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr amoStorePart :=
  exec_ranP amoStorePart_wf [[z, ans 0, z, z, z, z], [ans 2, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem amoStorePart_mach (Pr : BitVec 64 → Bool) : MachRanP Pr amoStorePart := mach_ranP (amoStorePart_exec Pr)

theorem mpAmoData_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr mpAmoData :=
  exec_ranP mpAmoData_wf [[z, ans 0, z, z, z], [ans 5, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpAmoData_mach (Pr : BitVec 64 → Bool) : MachRanP Pr mpAmoData := mach_ranP (mpAmoData_exec Pr)

theorem parInc_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr parInc :=
  exec_ranP parInc_wf [[z, ans 0, z], [z, ans 1, z]] [(0, 0), (1, 0)] (by kernel_rfl)
theorem parInc_mach (Pr : BitVec 64 → Bool) : MachRanP Pr parInc := mach_ranP (parInc_exec Pr)

theorem lbCtrlsBeq_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbCtrlsBeq :=
  exec_ranP lbCtrlsBeq_wf [[ans 0, z, z, z], [ans 1, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbCtrlsBeq_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbCtrlsBeq := mach_ranP (lbCtrlsBeq_exec Pr)

theorem wsub_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr wsub :=
  exec_ranP wsub_wf [[z, z, z, z, z, z], [z, ans 1, z, z, z]] [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] (by kernel_rfl)
theorem wsub_mach (Pr : BitVec 64 → Bool) : MachRanP Pr wsub := mach_ranP (wsub_exec Pr)

theorem armWeak_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr armWeak :=
  exec_ranP armWeak_wf [[ans 0, z, z, z], [ans 1, z, z], [ans 1, z, z]]
    [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] (by kernel_rfl)
theorem armWeak_mach (Pr : BitVec 64 → Bool) : MachRanP Pr armWeak := mach_ranP (armWeak_exec Pr)

theorem coh_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr Lit.coh :=
  exec_ranP Lit.coh_wf [[z, z, ans 1, z], [z, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem coh_mach (Pr : BitVec 64 → Bool) : MachRanP Pr Lit.coh := mach_ranP (coh_exec Pr)

theorem seqT_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr seqT :=
  exec_ranP seqT_wf [[ans 0, z, z, z, ans 1, z, z], [ans 1, z, z]]
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)] (by kernel_rfl)
theorem seqT_mach (Pr : BitVec 64 → Bool) : MachRanP Pr seqT := mach_ranP (seqT_exec Pr)

theorem lbfd59_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbfd59 :=
  exec_ranP lbfd59_wf [[ans 0, z, z, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbfd59_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbfd59 := mach_ranP (lbfd59_exec Pr)

theorem rng_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr rng :=
  exec_ranP rng_wf [[ans 0, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem rng_mach (Pr : BitVec 64 → Bool) : MachRanP Pr rng := mach_ranP (rng_exec Pr)

theorem lbAcq_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbAcq :=
  exec_ranP lbAcq_wf [[ans 0, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbAcq_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbAcq := mach_ranP (lbAcq_exec Pr)

theorem lbRel_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr lbRel :=
  exec_ranP lbRel_wf [[ans 0, z, ans 0, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbRel_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbRel := mach_ranP (lbRel_exec Pr)

theorem ramAq_exec (Pr : BitVec 64 → Bool) : ExecRanP Pr ramAq :=
  exec_ranP ramAq_wf [[z, ans 0, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)
theorem ramAq_mach (Pr : BitVec 64 → Bool) : MachRanP Pr ramAq := mach_ranP (ramAq_exec Pr)

/-- **`lbLrsc_exec`** (LR/SC row) at the ONE policy `fun _ => true`: hart 0's `lr.d`/`sc.d` pair succeeds, as the
outcome `O_lbLrsc` needs (hart 1's `ld` of `z` can read 0 only from hart 0's `sd` of the SC's result; `z` starts at 1).
The verdicts `sail_lbLrsc Pr`/`ref_lbLrsc Pr` hold at every policy, this one included. -/
theorem lbLrsc_exec : ExecRanP (fun _ => true) lbLrsc := exec_ranP lbLrsc_wf [[ans 1, ans 0, z, z, z], [ans 0, z, z]]
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)] (by decide +kernel)
theorem lbLrsc_mach : MachRanP (fun _ => true) lbLrsc := mach_ranP lbLrsc_exec

/-- **`lrScSc_exec`** (LR/SC row) at the ONE policy `fun _ => false`: no reservation ever matches, both SCs fail
without a write and end with `LExFail`.  At this policy `O_lrScSc` (it needs an `LExStore`) cannot hold for a
Sail-level reason, so this witness shows that lrScSc's valid runs, and so `NoHavoc Pr lrScSc`, are non-vacuous; it
does NOT exhibit a run at a policy where the second SC reaches the memory.  `sail_lrScSc Pr`/`ref_lrScSc Pr` hold at
every policy, this one included.  Delta 2's `P := fun _ => true` for non-vacuity remains an exception for this row
(a witness there needs a per-SC outcome in the run builder: `instsI` fixes `sc := true`, CplExec.lean). -/
theorem lrScSc_exec : ExecRanP (fun _ => false) lrScSc := exec_ranP lrScSc_wf [[ans 0, z, z, z]] [(0, 0)]
  (by decide +kernel)
theorem lrScSc_mach : MachRanP (fun _ => false) lrScSc := mach_ranP lrScSc_exec

theorem oota42_mach (Pr : BitVec 64 → Bool) : MachRanP Pr lbdd := lbdd_mach Pr

/-- **`mpLoop_exec`** (at every reservation policy `Pr`): mpLoop's harts loop forever (`beq x0, x0, L`); its witness
is one pass of each loop body (each hart made both its memory accesses), not a run to the end. -/
theorem mpLoop_exec (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExecP Pr mpLoop.img mpLoop.start Ls g ∧ InScope mpLoop.img Ls g ∧
      ∀ h < mpLoop.harts.length, doneL 2 (Ls.getD h []) := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofP (Pr := Pr) mpLoop_wf [[z, z, z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, fun h hh => ?_⟩
  rw [← doneL_nsL, getD_nsL hm]
  have hb : ((List.range mpLoop.harts.length).all fun h =>
      decide (doneL 2 ((runsOf Pr mpLoop [[z, z, z, z], [ans 1, z, ans 1, z]]).getD h []))) = true := by kernel_rfl
  exact of_decide_eq_true (List.all_eq_true.1 hb h (List.mem_range.2 hh))

/-! ## 3. The allowed witnesses (plan §1.8 item 3, Q12), and the C0 sanity streams from the templates -/

/-- **`ref_mp_allowed`** (at every reservation policy `Pr`): MP without fences CAN read `y = 1` then `x = 0` (gmo:
hart 0's `y` store, hart 1's loads, hart 0's `x` store), in scope, over the program's own streams. -/
theorem ref_mp_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExecP Pr mp.img mp.start Ls g ∧ InScope mp.img Ls g ∧
      obsL (Ls.getD 1 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 1 = some 0 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofP (Pr := Pr) mp_wf [[z, z, z], [ans 1, ans 0, z]]
    [(0, 1), (1, 0), (1, 1), (0, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 1 []) 0, ← obsL_nsL (Ls.getD 1 []) 1, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- **`ref_lb_allowed`** (at every reservation policy `Pr`): LB without dependencies CAN read `1` on both harts (gmo:
both stores, then both loads). -/
theorem ref_lb_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExecP Pr lb.img lb.start Ls g ∧ InScope lb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 0 = some 1 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofP (Pr := Pr) lb_wf [[ans 1, z, z], [ans 1, z, z]]
    [(0, 1), (1, 1), (0, 0), (1, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 0 []) 0, ← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- **`ref_sb_allowed`** (at every reservation policy `Pr`): SB without fences CAN read `0` on both harts (gmo: both
loads, then both stores). -/
theorem ref_sb_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExecP Pr sb.img sb.start Ls g ∧ InScope sb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 0 ∧ obsL (Ls.getD 1 []) 0 = some 0 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_ofP (Pr := Pr) sb_wf [[z, ans 0, z], [z, ans 0, z]]
    [(0, 1), (1, 1), (0, 0), (1, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 0 []) 0, ← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- The machine run of an in-scope RVWMO execution at the reservation policy `Pr` (`mach_of_exec`, through
`rvwmo_completeP`) shows the execution's load values (`obsL` is erase-invariant, `obsL_congr`). -/
theorem mach_obsL {Pr : BitVec 64 → Bool} {P : SProg} {Ls : List (List PLabel)} {g : List EvId}
    (hE : RvwmoExecP Pr P.img P.start Ls g) (hin : InScope P.img Ls g) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PF.PFRun HState DevStates), PF.validRun (pstepV2P Pr) P.img d0 P.start M run ∧
      ∀ h k, obsL ((run.trace h).map (·.1)) k = obsL (Ls.getD h []) k := by
  obtain ⟨M, run, hv, hT⟩ := mach_of_exec hE hin d0
  refine ⟨M, run, hv, fun h k => obsL_congr ?_ k⟩
  rw [← hT h, List.map_map]
  rfl

/-- **`mp_allowed_mach`**: MACHINE-LEVEL allowed witness of MP without fences (`ref_mp_allowed` through
`mach_obsL`): at every reservation policy `Pr` and every initial fabric, a valid run of machine v2 over the Sail
emission of `Prog.Lit.mp` in which hart 1 reads `y = 1` then `x = 0`. -/
theorem mp_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PF.PFRun HState DevStates), PF.validRun (pstepV2P Pr) mp.img d0 mp.start M run ∧
      obsL ((run.trace 1).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 1 = some 0 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := ref_mp_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 1 0).trans h1, (hO 1 1).trans h2⟩

/-- **`lb_allowed_mach`**: MACHINE-LEVEL allowed witness of LB without dependencies (`ref_lb_allowed` through
`mach_obsL`): at every reservation policy `Pr`, a valid run of machine v2 over `Prog.Lit.lb` in which both harts'
loads read `1`. -/
theorem lb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PF.PFRun HState DevStates), PF.validRun (pstepV2P Pr) lb.img d0 lb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 1 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := ref_lb_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **`sb_allowed_mach`**: MACHINE-LEVEL allowed witness of SB without fences (`ref_sb_allowed` through
`mach_obsL`): at every reservation policy `Pr`, a valid run of machine v2 over `Prog.Lit.sb` in which both harts'
loads read `0`. -/
theorem sb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PF.PFRun HState DevStates), PF.validRun (pstepV2P Pr) sb.img d0 sb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 0 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 0 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := ref_sb_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **The C0 sanity stream `rs_mpFF_forbidden`, from the templates** (at every reservation policy `Pr`): the streams
of mpFF's program in which hart 1 reads `y = 1` then `x = 0` (the walks' labels, `runsOf Pr`) have no RVWMO order. -/
theorem tpl_mpFF_forbidden (Pr : BitVec 64 → Bool) :
    ∀ g, ¬ rvwmoRef (execOf mpFF.img (runsOf Pr mpFF [[z, z, z, z], [ans 1, z, ans 0, z]]) g) :=
  streamForbidB_sound (by kernel_rfl)

end Weak.Prom.Prog
