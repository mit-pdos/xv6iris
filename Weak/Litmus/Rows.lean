/-
Weak/Litmus: **THE ROWS AT THE SPEC LEVEL, AND THEIR NON-VACUITY**.

* `<row>_rvwmo (Pr) : Complete.RefForbidden Pr Program.Lit.<row> O_<row>` at every reservation policy `Pr` (both
  halves: `Complete.RefForbiddenValid`, no RVWMO execution satisfies `O_<row>`, and `Complete.RefNoHavoc`, none havocs) for every
  Sail-level row `<row>_forbidden` of the tree but mixSca (mixed sizes: NA-6), each by `Complete.refForbidden_of`
  (Complete/Corollaries.lean) from `<row>_forbidden Pr` (outcome and `NoHavoc`), the erase invariance of `O_<row>`, and `InScope` of
  EVERY RVWMO execution of the program, which the havoc half needs (`inScope_of_scope`, Complete/Scope.lean: one kernel
  check `scopeB` of the code against a pin table, `pinsOf` or the straight-line `flowPins`).
* NON-VACUITY: `<row>_exec (Pr) : ExecRan Pr Program.Lit.<row>` (Complete/Exec.lean: an in-scope RVWMO
  execution of the program, its streams the program half's own at `Pr`, in which every hart ran to its end `j .`),
  checked by the kernel, and `<row>_mach (Pr) : MachRan Pr Program.Lit.<row>` (fed to `Complete.rvwmo_complete_sail`: a valid run of
  the promise machine in which every hart ran to its end), at EVERY reservation policy `Pr` for every SC-free program above and
  addrpo; the LR/SC rows at ONE chosen policy each, inside the verdicts' range (`ExecRan`, `MachRan`:
  lbLrsc's SC succeeds at `fun _ => true`; lrScSc's SCs fail at `fun _ => false`, where its outcome cannot hold, so
  that witness shows only that its valid runs exist, §2); mpLoop's harts loop forever, so its witness is one pass of
  each loop (`doneL 2`).
* THE ALLOWED WITNESSES `mp_rvwmo_allowed`, `lb_rvwmo_allowed`, `sb_rvwmo_allowed` (spec level) and their machine-level
  forms `mp_allowed_mach`, `lb_allowed_mach`, `sb_allowed_mach` (through `mach_obsL`, `Complete.rvwmo_complete_sail`), and the
  sanity stream re-derived from the templates, `tpl_mpFF_forbidden`, all at every reservation policy `Pr`.
* FALLBACK NAME: `addrpo_rvwmo_valid (Pr) : Complete.RefForbiddenValid Pr addrpo O_addrpo`, the outcome half only —
  addrpo has only `addrpo_forbidden_valid` (`NoHavoc Pr addrpo` is not proved), and `InScope` of every execution is not known
  (the pointer).  Its scope needs the outcome (hart 1's pointer load answers `&z`), which the program check `scopeB`
  cannot see; `addrpo_inScope_O` proves it where `O_addrpo` holds (from the outcome-pinned check `scopeO`,
  Complete/Scope.lean §5), so `addrpo_rvwmo_valid` has no hypothesis.
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScope_of_scope`), for addrpo's outcome half for every execution in which `O_addrpo` holds
(`inScopeO_of_scope`); fetch-image-only is built into `RvwmoExec`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.LrSc
import Weak.Litmus.Proof.ValueCopy

namespace Weak.Litmus

open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach

open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

/-! ## 1. The forbidden rows at the spec level -/

/-- **`mpFF_rvwmo`**: mpFF is forbidden by the RVWMO spec over Sail streams (`mpFF_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem mpFF_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFF O_mpFF :=
  refForbidden_of (mpFF_forbidden Pr) mpFF_eraseInv fun _ _ hE =>
    inScope_of_scope mpFF_wf (pinsOf mpFF) (by decide +kernel) hE

/-- **`lbdd_rvwmo`**: lbdd is forbidden by the RVWMO spec over Sail streams (`lbdd_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbdd_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbdd O_lbdd :=
  refForbidden_of (lbdd_forbidden Pr) lbdd_eraseInv fun _ _ hE =>
    inScope_of_scope lbdd_wf (pinsOf lbdd) (by decide +kernel) hE

/-- **`oota42_rvwmo`**: oota42 is forbidden by the RVWMO spec over Sail streams (`oota42_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem oota42_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbdd O_oota42 :=
  refForbidden_of (oota42_forbidden Pr) oota42_eraseInv fun _ _ hE =>
    inScope_of_scope lbdd_wf (pinsOf lbdd) (by decide +kernel) hE

/-- **`lbCtrls_rvwmo`**: lbCtrls is forbidden by the RVWMO spec over Sail streams (`lbCtrls_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbCtrls_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbCtrls O_lbCtrls :=
  refForbidden_of (lbCtrls_forbidden Pr) lbCtrls_eraseInv fun _ _ hE =>
    inScope_of_scope lbCtrls_wf (pinsOf lbCtrls) (by decide +kernel) hE

/-- **`mpLoop_rvwmo`**: mpLoop is forbidden by the RVWMO spec over Sail streams (`mpLoop_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem mpLoop_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpLoop O_mpLoop :=
  refForbidden_of (mpLoop_forbidden Pr) mpLoop_eraseInv fun _ _ hE =>
    inScope_of_scope mpLoop_wf (pinsOf mpLoop) (by decide +kernel) hE

/-- **`mpFFrr_rvwmo`**: mpFFrr is forbidden by the RVWMO spec over Sail streams (`mpFFrr_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem mpFFrr_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFFrr O_mpFFrr :=
  refForbidden_of (mpFFrr_forbidden Pr) mpFFrr_eraseInv fun _ _ hE =>
    inScope_of_scope mpFFrr_wf (pinsOf mpFFrr) (by decide +kernel) hE

/-- **`sbFF_rvwmo`**: sbFF is forbidden by the RVWMO spec over Sail streams (`sbFF_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem sbFF_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.sbFF O_sbFF :=
  refForbidden_of (sbFF_forbidden Pr) sbFF_eraseInv fun _ _ hE =>
    inScope_of_scope sbFF_wf (pinsOf Program.Lit.sbFF) (by decide +kernel) hE

/-- **`isa2F_rvwmo`**: isa2F is forbidden by the RVWMO spec over Sail streams (`isa2F_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem isa2F_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr isa2F O_isa2F :=
  refForbidden_of (isa2F_forbidden Pr) isa2F_eraseInv fun _ _ hE =>
    inScope_of_scope isa2F_wf (pinsOf isa2F) (by decide +kernel) hE

/-- **`wrcF_rvwmo`**: wrcF is forbidden by the RVWMO spec over Sail streams (`wrcF_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem wrcF_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr wrcF O_wrcF :=
  refForbidden_of (wrcF_forbidden Pr) wrcF_eraseInv fun _ _ hE =>
    inScope_of_scope wrcF_wf (pinsOf wrcF) (by decide +kernel) hE

/-- **`iriwF_rvwmo`**: iriwF is forbidden by the RVWMO spec over Sail streams (`iriwF_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem iriwF_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr iriwF O_iriwF :=
  refForbidden_of (iriwF_forbidden Pr) iriwF_eraseInv fun _ _ hE =>
    inScope_of_scope iriwF_wf (pinsOf iriwF) (by decide +kernel) hE

/-- **`w22F_rvwmo`**: w22F is forbidden by the RVWMO spec over Sail streams (`w22F_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem w22F_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr w22F O_w22F :=
  refForbidden_of (w22F_forbidden Pr) w22F_eraseInv fun _ _ hE =>
    inScope_of_scope w22F_wf (pinsOf w22F) (by decide +kernel) hE

/-- **`coWW_rvwmo`**: coWW is forbidden by the RVWMO spec over Sail streams (`coWW_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coWW_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coWW O_coWW :=
  refForbidden_of (coWW_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coWW]) fun _ _ hE =>
    inScope_of_scope coWW_wf (pinsOf coWW) (by decide +kernel) hE

/-- **`coWR0_rvwmo`**: coWR0 is forbidden by the RVWMO spec over Sail streams (`coWR0_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coWR0_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coWR0 O_coWR0 :=
  refForbidden_of (coWR0_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coWR0]) fun _ _ hE =>
    inScope_of_scope coWR0_wf (pinsOf coWR0) (by decide +kernel) hE

/-- **`coWR_rvwmo`**: coWR is forbidden by the RVWMO spec over Sail streams (`coWR_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coWR_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coWR O_coWR :=
  refForbidden_of (coWR_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coWR]) fun _ _ hE =>
    inScope_of_scope coWR_wf (pinsOf coWR) (by decide +kernel) hE

/-- **`coRW1_rvwmo`**: coRW1 is forbidden by the RVWMO spec over Sail streams (`coRW1_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coRW1_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coRW1 O_coRW1 :=
  refForbidden_of (coRW1_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coRW1]) fun _ _ hE =>
    inScope_of_scope coRW1_wf (pinsOf coRW1) (by decide +kernel) hE

/-- **`coRW2_rvwmo`**: coRW2 is forbidden by the RVWMO spec over Sail streams (`coRW2_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coRW2_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coRW2 O_coRW2 :=
  refForbidden_of (coRW2_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coRW2]) fun _ _ hE =>
    inScope_of_scope coRW2_wf (pinsOf coRW2) (by decide +kernel) hE

/-- **`coRR_rvwmo`**: coRR is forbidden by the RVWMO spec over Sail streams (`coRR_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coRR_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coRR O_coRR :=
  refForbidden_of (coRR_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coRR]) fun _ _ hE =>
    inScope_of_scope coRR_wf (pinsOf coRR) (by decide +kernel) hE

/-- **`coRR2_rvwmo`**: coRR2 is forbidden by the RVWMO spec over Sail streams (`coRR2_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coRR2_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr coRR2 O_coRR2 :=
  refForbidden_of (coRR2_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_coRR2]) fun _ _ hE =>
    inScope_of_scope coRR2_wf (pinsOf coRR2) (by decide +kernel) hE

/-- **`lbDatas_rvwmo`**: lbDatas is forbidden by the RVWMO spec over Sail streams (`lbDatas_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbDatas_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.lbDatas O_lbDatas :=
  refForbidden_of (lbDatas_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_lbDatas]) fun _ _ hE =>
    inScope_of_scope lbDatas_wf (pinsOf Program.Lit.lbDatas) (by decide +kernel) hE

/-- **`mpFAddr_rvwmo`**: mpFAddr is forbidden by the RVWMO spec over Sail streams (`mpFAddr_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `flowPins`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem mpFAddr_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFAddr O_mpFAddr :=
  refForbidden_of (mpFAddr_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_mpFAddr]) fun _ _ hE =>
    inScope_of_scope mpFAddr_wf (flowPins mpFAddr) (by decide +kernel) hE

/-- **`datarfi_rvwmo`**: datarfi is forbidden by the RVWMO spec over Sail streams (`datarfi_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `flowPins`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem datarfi_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.datarfi O_datarfi :=
  refForbidden_of (datarfi_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_datarfi]) fun _ _ hE =>
    inScope_of_scope datarfi_wf (flowPins Program.Lit.datarfi) (by decide +kernel) hE

/-- **`mpAmoRlAq_rvwmo`**: mpAmoRlAq is forbidden by the RVWMO spec over Sail streams (`mpAmoRlAq_forbidden`,
`refForbidden_of`; scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExec`. -/
theorem mpAmoRlAq_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.mpAmoRlAq O_mpAmoRlAq :=
  refForbidden_of (mpAmoRlAq_forbidden Pr) mpAmoRlAq_eraseInv fun _ _ hE =>
    inScope_of_scope mpAmoRlAq_wf (pinsOf Program.Lit.mpAmoRlAq) (by decide +kernel) hE

/-- **`mpFAmo_rvwmo`**: mpFAmo is forbidden by the RVWMO spec over Sail streams (`mpFAmo_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem mpFAmo_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFAmo O_mpFAmo :=
  refForbidden_of (mpFAmo_forbidden Pr) mpFAmo_eraseInv fun _ _ hE =>
    inScope_of_scope mpFAmo_wf (pinsOf mpFAmo) (by decide +kernel) hE

/-- **`mpAmoCtrl_rvwmo`**: mpAmoCtrl is forbidden by the RVWMO spec over Sail streams (`mpAmoCtrl_forbidden`,
`refForbidden_of`; scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExec`. -/
theorem mpAmoCtrl_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpAmoCtrl O_mpAmoCtrl :=
  refForbidden_of (mpAmoCtrl_forbidden Pr) mpAmoCtrl_eraseInv fun _ _ hE =>
    inScope_of_scope mpAmoCtrl_wf (pinsOf mpAmoCtrl) (by decide +kernel) hE

/-- **`amoStorePart_rvwmo`**: amoStorePart is forbidden by the RVWMO spec over Sail streams (`amoStorePart_forbidden`,
`refForbidden_of`; scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExec`. -/
theorem amoStorePart_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr amoStorePart O_amoStorePart :=
  refForbidden_of (amoStorePart_forbidden Pr) amoStorePart_eraseInv fun _ _ hE =>
    inScope_of_scope amoStorePart_wf (pinsOf amoStorePart) (by decide +kernel) hE

/-- **`mpAmoData_rvwmo`**: mpAmoData is forbidden by the RVWMO spec over Sail streams (`mpAmoData_forbidden`,
`refForbidden_of`; scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExec`. -/
theorem mpAmoData_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.mpAmoData O_mpAmoData :=
  refForbidden_of (mpAmoData_forbidden Pr) mpAmoData_eraseInv fun _ _ hE =>
    inScope_of_scope mpAmoData_wf (pinsOf Program.Lit.mpAmoData) (by decide +kernel) hE

/-- **`parInc_rvwmo`**: parInc is forbidden by the RVWMO spec over Sail streams (`parInc_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem parInc_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.parInc O_parInc :=
  refForbidden_of (parInc_forbidden Pr) parInc_eraseInv fun _ _ hE =>
    inScope_of_scope parInc_wf (pinsOf Program.Lit.parInc) (by decide +kernel) hE

/-- **`lbLrsc_rvwmo`**: lbLrsc is forbidden by the RVWMO spec over Sail streams (`lbLrsc_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbLrsc_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.lbLrsc O_lbLrsc :=
  refForbidden_of (lbLrsc_forbidden Pr) lbLrsc_eraseInv fun _ _ hE =>
    inScope_of_scope lbLrsc_wf (pinsOf Program.Lit.lbLrsc) (by decide +kernel) hE

/-- **`lrScSc_rvwmo`**: lrScSc is forbidden by the RVWMO spec over Sail streams (`lrScSc_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lrScSc_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.lrScSc O_lrScSc :=
  refForbidden_of (lrScSc_forbidden Pr) lrScSc_eraseInv fun _ _ hE =>
    inScope_of_scope lrScSc_wf (pinsOf Program.Lit.lrScSc) (by decide +kernel) hE

/-- **`lbCtrlsBeq_rvwmo`**: lbCtrlsBeq is forbidden by the RVWMO spec over Sail streams (`lbCtrlsBeq_forbidden`,
`refForbidden_of`; scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExec`. -/
theorem lbCtrlsBeq_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbCtrlsBeq O_lbCtrlsBeq :=
  refForbidden_of (lbCtrlsBeq_forbidden Pr) lbCtrlsBeq_eraseInv fun _ _ hE =>
    inScope_of_scope lbCtrlsBeq_wf (pinsOf lbCtrlsBeq) (by decide +kernel) hE

/-- **`wsub_rvwmo`**: wsub is forbidden by the RVWMO spec over Sail streams (`wsub_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem wsub_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr wsub O_wsub :=
  refForbidden_of (wsub_forbidden Pr) wsub_eraseInv fun _ _ hE =>
    inScope_of_scope wsub_wf (pinsOf wsub) (by decide +kernel) hE

/-- **`armWeak_rvwmo`**: armWeak is forbidden by the RVWMO spec over Sail streams (`armWeak_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem armWeak_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr armWeak O_armWeak :=
  refForbidden_of (armWeak_forbidden Pr) armWeak_eraseInv fun _ _ hE =>
    inScope_of_scope armWeak_wf (pinsOf armWeak) (by decide +kernel) hE

/-- **`coh_rvwmo`**: coh is forbidden by the RVWMO spec over Sail streams (`coh_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coh_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.coh O_coh :=
  refForbidden_of (coh_forbidden Pr) coh_eraseInv fun _ _ hE =>
    inScope_of_scope Lit.coh_wf (pinsOf Program.Lit.coh) (by decide +kernel) hE

/-- **`seqT_rvwmo`**: seqT is forbidden by the RVWMO spec over Sail streams (`seqT_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem seqT_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr seqT O_seqT :=
  refForbidden_of (seqT_forbidden Pr) seqT_eraseInv fun _ _ hE =>
    inScope_of_scope seqT_wf (pinsOf seqT) (by decide +kernel) hE

/-- **`lbfd59_rvwmo`**: lbfd59 is forbidden by the RVWMO spec over Sail streams (`lbfd59_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbfd59_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbfd59 O_lbfd59 :=
  refForbidden_of (lbfd59_forbidden Pr) lbfd59_eraseInv fun _ _ hE =>
    inScope_of_scope lbfd59_wf (pinsOf lbfd59) (by decide +kernel) hE

/-- **`rng_rvwmo`**: rng is forbidden by the RVWMO spec over Sail streams (`rng_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem rng_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr rng O_rng :=
  refForbidden_of (rng_forbidden Pr) rng_eraseInv fun _ _ hE =>
    inScope_of_scope rng_wf (pinsOf rng) (by decide +kernel) hE

/-- **`lbAcq_rvwmo`**: lbAcq is forbidden by the RVWMO spec over Sail streams (`lbAcq_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbAcq_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbAcq O_lbAcq :=
  refForbidden_of (lbAcq_forbidden Pr) lbAcq_eraseInv fun _ _ hE =>
    inScope_of_scope lbAcq_wf (pinsOf lbAcq) (by decide +kernel) hE

/-- **`lbRel_rvwmo`**: lbRel is forbidden by the RVWMO spec over Sail streams (`lbRel_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbRel_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.lbRel O_lbRel :=
  refForbidden_of (lbRel_forbidden Pr) lbRel_eraseInv fun _ _ hE =>
    inScope_of_scope lbRel_wf (pinsOf Program.Lit.lbRel) (by decide +kernel) hE

/-- **`ramAq_rvwmo`**: ramAq is forbidden by the RVWMO spec over Sail streams (`ramAq_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem ramAq_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr ramAq O_ramAq :=
  refForbidden_of (ramAq_forbidden Pr) ramAq_eraseInv fun _ _ hE =>
    inScope_of_scope ramAq_wf (pinsOf ramAq) (by decide +kernel) hE

/-- **`addrpo_inScope_O`**: at every reservation policy `Pr`, every RVWMO execution of addrpo in which
`O_addrpo` holds is in scope.  There hart 1's first load-like label, its pointer load `lwu a1,0(s1)` (code index 1),
answered `&z`, so from index 2 on `a1` is pinned to `locZ` and every access is at a fixed aligned location
(`inScopeO_of_scope`, its check `scopeO` decided by the kernel at the default pin table `pinsOf`). -/
theorem addrpo_inScope_O {Pr : BitVec 64 → Bool} : ∀ Ls g, RvwmoExec Pr addrpo.img addrpo.start Ls g →
    O_addrpo (fun h => Ls.getD h []) (finalByte (execOf addrpo.img Ls g)) → InScope addrpo.img Ls g :=
  fun _ _ hE hO => inScopeO_of_scope addrpo_wf (pinsOf addrpo) (h1 := 1) (k1 := 2) (r := 11#5)
    (v := 0x80003000#64) (by decide +kernel) hE (by simpa [Program.locZ] using hO.2)

/-- **`addrpo_rvwmo_valid`** (the outcome half of `ref_addrpo`): at every reservation policy `Pr`, no
RVWMO execution of addrpo satisfies `O_addrpo` (`addrpo_forbidden_valid Pr`, `refForbiddenValid_of`) — no `InScope`
hypothesis: where `O_addrpo` holds the execution is in scope (`addrpo_inScope_O`).  `NoHavoc Pr addrpo` is not proved
(`addrpo_forbidden_valid`), so there is no `RefNoHavoc Pr addrpo` and no `ref_addrpo`.  Scope: `InScope` (no
FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED where the outcome holds; fetch-image-only is built into
`RvwmoExec`. -/
theorem addrpo_rvwmo_valid (Pr : BitVec 64 → Bool) : RefForbiddenValid Pr addrpo O_addrpo :=
  refForbiddenValid_of (addrpo_forbidden_valid Pr) (EraseInv.of_self fun T B => by simp [O_addrpo]) addrpo_inScope_O

/-! ## 2. Non-vacuity: every row's program has an in-scope RVWMO execution in which every hart ran to its end

Each witness is `exec_ran` (Complete/Exec.lean) at an SC execution (harts in order, every load reading the latest store;
`g` the memory events in that order) found off-line and checked by the kernel (`kernel_rfl` on the check `execB Pr …
&& ranB Pr …`: the walks' labels, `refCoreB`, the scope); `<row>_mach` feeds it to `rvwmo_complete_sail` (machine
non-vacuity, `mach_ran`).  oota42 is over lbdd's program.  The SC-free rows are witnessed at EVERY reservation policy
`Pr`: their templates read `Pr` only at an SC's gate (Instr/Dispatch.lean `tmI`), so the kernel evaluates the check
with `Pr` a free variable.  The LR/SC rows (lbLrsc, lrScSc) are
witnessed at ONE chosen policy each (`ExecRan (fun _ => true)`, `ExecRan (fun _ => false)`): the kernel runs an SC's
gate only at a concrete policy.  Their verdicts hold at every policy, these included. -/

theorem mpFF_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFF :=
  exec_ran mpFF_wf [[z, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpFF_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFF := mach_ran (mpFF_exec Pr)

theorem lbdd_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbdd :=
  exec_ran lbdd_wf [[ans 0, z, z], [ans 0, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbdd_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbdd := mach_ran (lbdd_exec Pr)

theorem lbCtrls_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbCtrls :=
  exec_ran lbCtrls_wf [[ans 0, z, z, z], [ans 1, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbCtrls_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbCtrls := mach_ran (lbCtrls_exec Pr)

theorem mpFFrr_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFFrr :=
  exec_ran mpFFrr_wf [[z, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpFFrr_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFFrr := mach_ran (mpFFrr_exec Pr)

theorem sbFF_exec (Pr : BitVec 64 → Bool) : ExecRan Pr sbFF :=
  exec_ran sbFF_wf [[z, z, ans 0, z], [z, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem sbFF_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.sbFF := mach_ran (sbFF_exec Pr)

theorem isa2F_exec (Pr : BitVec 64 → Bool) : ExecRan Pr isa2F :=
  exec_ran isa2F_wf [[z, z, z, z], [ans 1, z, z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)] (by kernel_rfl)
theorem isa2F_mach (Pr : BitVec 64 → Bool) : MachRan Pr isa2F := mach_ran (isa2F_exec Pr)

theorem wrcF_exec (Pr : BitVec 64 → Bool) : ExecRan Pr wrcF :=
  exec_ran wrcF_wf [[z, z], [ans 1, z, z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (1, 0), (1, 2), (2, 0), (2, 2)] (by kernel_rfl)
theorem wrcF_mach (Pr : BitVec 64 → Bool) : MachRan Pr wrcF := mach_ran (wrcF_exec Pr)

theorem iriwF_exec (Pr : BitVec 64 → Bool) : ExecRan Pr iriwF :=
  exec_ran iriwF_wf [[z, z], [ans 1, z, ans 0, z], [z, z], [ans 1, z, ans 1, z]]
    [(0, 0), (1, 0), (1, 2), (2, 0), (3, 0), (3, 2)] (by kernel_rfl)
theorem iriwF_mach (Pr : BitVec 64 → Bool) : MachRan Pr iriwF := mach_ran (iriwF_exec Pr)

theorem w22F_exec (Pr : BitVec 64 → Bool) : ExecRan Pr w22F :=
  exec_ran w22F_wf [[z, z, z, z], [z, z, z, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem w22F_mach (Pr : BitVec 64 → Bool) : MachRan Pr w22F := mach_ran (w22F_exec Pr)

theorem coWW_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coWW :=
  exec_ran coWW_wf [[z, z, z]] [(0, 0), (0, 1)] (by kernel_rfl)
theorem coWW_mach (Pr : BitVec 64 → Bool) : MachRan Pr coWW := mach_ran (coWW_exec Pr)

theorem coWR0_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coWR0 :=
  exec_ran coWR0_wf [[z, ans 1, z]] [(0, 0), (0, 1)] (by kernel_rfl)
theorem coWR0_mach (Pr : BitVec 64 → Bool) : MachRan Pr coWR0 := mach_ran (coWR0_exec Pr)

theorem coWR_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coWR :=
  exec_ran coWR_wf [[z, ans 1, z], [z, z]] [(0, 0), (0, 1), (1, 0)] (by kernel_rfl)
theorem coWR_mach (Pr : BitVec 64 → Bool) : MachRan Pr coWR := mach_ran (coWR_exec Pr)

theorem coRW1_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coRW1 :=
  exec_ran coRW1_wf [[ans 0, z, z]] [(0, 0), (0, 1)] (by kernel_rfl)
theorem coRW1_mach (Pr : BitVec 64 → Bool) : MachRan Pr coRW1 := mach_ran (coRW1_exec Pr)

theorem coRW2_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coRW2 :=
  exec_ran coRW2_wf [[z, z], [ans 1, z, z]] [(0, 0), (1, 0), (1, 1)] (by kernel_rfl)
theorem coRW2_mach (Pr : BitVec 64 → Bool) : MachRan Pr coRW2 := mach_ran (coRW2_exec Pr)

theorem coRR_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coRR :=
  exec_ran coRR_wf [[z, z], [ans 1, ans 1, z]] [(0, 0), (1, 0), (1, 1)] (by kernel_rfl)
theorem coRR_mach (Pr : BitVec 64 → Bool) : MachRan Pr coRR := mach_ran (coRR_exec Pr)

theorem coRR2_exec (Pr : BitVec 64 → Bool) : ExecRan Pr coRR2 :=
  exec_ran coRR2_wf [[z, z, z], [z, z, z], [ans 2, ans 2, z], [ans 2, ans 2, z]]
    [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)] (by kernel_rfl)
theorem coRR2_mach (Pr : BitVec 64 → Bool) : MachRan Pr coRR2 := mach_ran (coRR2_exec Pr)

theorem lbDatas_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbDatas :=
  exec_ran lbDatas_wf [[ans 0, z, z, z, z], [ans 1, z, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbDatas_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.lbDatas := mach_ran (lbDatas_exec Pr)

theorem mpFAddr_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFAddr :=
  exec_ran mpFAddr_wf [[z, z, z, z], [ans 1, z, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 1)] (by kernel_rfl)
theorem mpFAddr_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFAddr := mach_ran (mpFAddr_exec Pr)

theorem datarfi_exec (Pr : BitVec 64 → Bool) : ExecRan Pr datarfi :=
  exec_ran datarfi_wf [[z, z, z, z, z], [ans 1, z, ans 1, z, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3)] (by kernel_rfl)
theorem datarfi_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.datarfi := mach_ran (datarfi_exec Pr)

theorem addrpo_exec (Pr : BitVec 64 → Bool) : ExecRan Pr addrpo :=
  exec_ran addrpo_wf [[ans 0, z, z, z], [z, ans 0x80003000, ans 0, z, z]]
    [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] (by kernel_rfl)
theorem addrpo_mach (Pr : BitVec 64 → Bool) : MachRan Pr addrpo := mach_ran (addrpo_exec Pr)

theorem mpAmoRlAq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpAmoRlAq :=
  exec_ran mpAmoRlAq_wf [[z, z, ans 0, z], [ans 1, ans 1, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem mpAmoRlAq_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.mpAmoRlAq := mach_ran (mpAmoRlAq_exec Pr)

theorem mpFAmo_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFAmo :=
  exec_ran mpFAmo_wf [[z, z, z, ans 0, z], [z, ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpFAmo_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFAmo := mach_ran (mpFAmo_exec Pr)

theorem mpAmoCtrl_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpAmoCtrl :=
  exec_ran mpAmoCtrl_wf [[z, ans 0, z, z, z, z], [ans 1, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpAmoCtrl_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpAmoCtrl := mach_ran (mpAmoCtrl_exec Pr)

theorem amoStorePart_exec (Pr : BitVec 64 → Bool) : ExecRan Pr amoStorePart :=
  exec_ran amoStorePart_wf [[z, ans 0, z, z, z, z], [ans 2, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
theorem amoStorePart_mach (Pr : BitVec 64 → Bool) : MachRan Pr amoStorePart := mach_ran (amoStorePart_exec Pr)

theorem mpAmoData_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpAmoData :=
  exec_ran mpAmoData_wf [[z, ans 0, z, z, z], [ans 5, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)
theorem mpAmoData_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.mpAmoData := mach_ran (mpAmoData_exec Pr)

theorem parInc_exec (Pr : BitVec 64 → Bool) : ExecRan Pr parInc :=
  exec_ran parInc_wf [[z, ans 0, z], [z, ans 1, z]] [(0, 0), (1, 0)] (by kernel_rfl)
theorem parInc_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.parInc := mach_ran (parInc_exec Pr)

theorem lbCtrlsBeq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbCtrlsBeq :=
  exec_ran lbCtrlsBeq_wf [[ans 0, z, z, z], [ans 1, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbCtrlsBeq_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbCtrlsBeq := mach_ran (lbCtrlsBeq_exec Pr)

theorem wsub_exec (Pr : BitVec 64 → Bool) : ExecRan Pr wsub :=
  exec_ran wsub_wf [[z, z, z, z, z, z], [z, ans 1, z, z, z]] [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] (by kernel_rfl)
theorem wsub_mach (Pr : BitVec 64 → Bool) : MachRan Pr wsub := mach_ran (wsub_exec Pr)

theorem armWeak_exec (Pr : BitVec 64 → Bool) : ExecRan Pr armWeak :=
  exec_ran armWeak_wf [[ans 0, z, z, z], [ans 1, z, z], [ans 1, z, z]]
    [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] (by kernel_rfl)
theorem armWeak_mach (Pr : BitVec 64 → Bool) : MachRan Pr armWeak := mach_ran (armWeak_exec Pr)

theorem coh_exec (Pr : BitVec 64 → Bool) : ExecRan Pr Lit.coh :=
  exec_ran Lit.coh_wf [[z, z, ans 1, z], [z, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem coh_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.coh := mach_ran (coh_exec Pr)

theorem seqT_exec (Pr : BitVec 64 → Bool) : ExecRan Pr seqT :=
  exec_ran seqT_wf [[ans 0, z, z, z, ans 1, z, z], [ans 1, z, z]]
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)] (by kernel_rfl)
theorem seqT_mach (Pr : BitVec 64 → Bool) : MachRan Pr seqT := mach_ran (seqT_exec Pr)

theorem lbfd59_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbfd59 :=
  exec_ran lbfd59_wf [[ans 0, z, z, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbfd59_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbfd59 := mach_ran (lbfd59_exec Pr)

theorem rng_exec (Pr : BitVec 64 → Bool) : ExecRan Pr rng :=
  exec_ran rng_wf [[ans 0, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem rng_mach (Pr : BitVec 64 → Bool) : MachRan Pr rng := mach_ran (rng_exec Pr)

theorem lbAcq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbAcq :=
  exec_ran lbAcq_wf [[ans 0, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbAcq_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbAcq := mach_ran (lbAcq_exec Pr)

theorem lbRel_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbRel :=
  exec_ran lbRel_wf [[ans 0, z, ans 0, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)
theorem lbRel_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.lbRel := mach_ran (lbRel_exec Pr)

theorem ramAq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr ramAq :=
  exec_ran ramAq_wf [[z, ans 0, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)
theorem ramAq_mach (Pr : BitVec 64 → Bool) : MachRan Pr ramAq := mach_ran (ramAq_exec Pr)

/-- **`lbLrsc_exec`** (LR/SC row) at the ONE policy `fun _ => true`: hart 0's `lr.d`/`sc.d` pair succeeds, as the
outcome `O_lbLrsc` needs (hart 1's `ld` of `z` can read 0 only from hart 0's `sd` of the SC's result; `z` starts at 1).
The verdicts `lbLrsc_forbidden Pr`/`lbLrsc_rvwmo Pr` hold at every policy, this one included. -/
theorem lbLrsc_exec : ExecRan (fun _ => true) lbLrsc := exec_ran lbLrsc_wf [[ans 1, ans 0, z, z, z], [ans 0, z, z]]
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)] (by decide +kernel)
theorem lbLrsc_mach : MachRan (fun _ => true) Program.Lit.lbLrsc := mach_ran lbLrsc_exec

/-- **`lrScSc_exec`** (LR/SC row) at the ONE policy `fun _ => false`: no reservation ever matches, both SCs fail
without a write and end with `LExFail`.  At this policy `O_lrScSc` (it needs an `LExStore`) cannot hold for a
Sail-level reason, so this witness shows that lrScSc's valid runs, and so `NoHavoc Pr lrScSc`, are non-vacuous; it
does NOT exhibit a run at a policy where the second SC reaches the memory.  `lrScSc_forbidden Pr`/`lrScSc_rvwmo Pr` hold at
every policy, this one included.  Delta 2's `P := fun _ => true` for non-vacuity remains an exception for this row
(a witness there needs a per-SC outcome in the run builder: `instsI` fixes `sc := true`, Complete/Exec.lean). -/
theorem lrScSc_exec : ExecRan (fun _ => false) lrScSc := exec_ran lrScSc_wf [[ans 0, z, z, z]] [(0, 0)]
  (by decide +kernel)
theorem lrScSc_mach : MachRan (fun _ => false) Program.Lit.lrScSc := mach_ran lrScSc_exec

theorem oota42_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbdd := lbdd_mach Pr

/-- **`mpLoop_exec`** (at every reservation policy `Pr`): mpLoop's harts loop forever (`beq x0, x0, L`); its witness
is one pass of each loop body (each hart made both its memory accesses), not a run to the end. -/
theorem mpLoop_exec (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr mpLoop.img mpLoop.start Ls g ∧ InScope mpLoop.img Ls g ∧
      ∀ h < mpLoop.harts.length, doneL 2 (Ls.getD h []) := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) mpLoop_wf [[Complete.z, Complete.z, Complete.z, Complete.z], [ans 1, Complete.z, ans 1, Complete.z]]
    [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, fun h hh => ?_⟩
  rw [← doneL_nsL, getD_nsL hm]
  have hb : ((List.range mpLoop.harts.length).all fun h =>
      decide (doneL 2 ((runsOf Pr mpLoop [[Complete.z, Complete.z, Complete.z, Complete.z], [ans 1, Complete.z, ans 1, Complete.z]]).getD h []))) = true := by kernel_rfl
  exact of_decide_eq_true (List.all_eq_true.1 hb h (List.mem_range.2 hh))

/-! ## 3. The allowed witnesses, and the sanity streams from the templates -/

/-- **`mp_rvwmo_allowed`** (at every reservation policy `Pr`): MP without fences CAN read `y = 1` then `x = 0` (gmo:
hart 0's `y` store, hart 1's loads, hart 0's `x` store), in scope, over the program's own streams. -/
theorem mp_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr Program.Lit.mp.img Program.Lit.mp.start Ls g ∧ InScope Program.Lit.mp.img Ls g ∧
      obsL (Ls.getD 1 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 1 = some 0 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) mp_wf [[Complete.z, Complete.z, Complete.z], [ans 1, ans 0, Complete.z]]
    [(0, 1), (1, 0), (1, 1), (0, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 1 []) 0, ← obsL_nsL (Ls.getD 1 []) 1, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- **`lb_rvwmo_allowed`** (at every reservation policy `Pr`): LB without dependencies CAN read `1` on both harts (gmo:
both stores, then both loads). -/
theorem lb_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr Program.Lit.lb.img Program.Lit.lb.start Ls g ∧ InScope Program.Lit.lb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 0 = some 1 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) lb_wf [[ans 1, Complete.z, Complete.z], [ans 1, Complete.z, Complete.z]]
    [(0, 1), (1, 1), (0, 0), (1, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 0 []) 0, ← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- **`sb_rvwmo_allowed`** (at every reservation policy `Pr`): SB without fences CAN read `0` on both harts (gmo: both
loads, then both stores). -/
theorem sb_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr Program.Lit.sb.img Program.Lit.sb.start Ls g ∧ InScope Program.Lit.sb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 0 ∧ obsL (Ls.getD 1 []) 0 = some 0 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) sb_wf [[Complete.z, ans 0, Complete.z], [Complete.z, ans 0, Complete.z]]
    [(0, 1), (1, 1), (0, 0), (1, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 0 []) 0, ← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- The machine run of an in-scope RVWMO execution at the reservation policy `Pr` (`mach_of_exec`, through
`rvwmo_complete_sail`) shows the execution's load values (`obsL` is erase-invariant, `obsL_congr`). -/
theorem mach_obsL {Pr : BitVec 64 → Bool} {P : Program} {Ls : List (List PLabel)} {g : List EvId}
    (hE : RvwmoExec Pr P.img P.start Ls g) (hin : InScope P.img Ls g) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (step Pr) P.img d0 P.start M run ∧
      ∀ h k, obsL ((run.trace h).map (·.1)) k = obsL (Ls.getD h []) k := by
  obtain ⟨M, run, hv, hT⟩ := mach_of_exec hE hin d0
  refine ⟨M, run, hv, fun h k => obsL_congr ?_ k⟩
  rw [← hT h, List.map_map]
  rfl

/-- **`mp_allowed_mach`**: MACHINE-LEVEL allowed witness of MP without fences (`mp_rvwmo_allowed` through
`mach_obsL`): at every reservation policy `Pr` and every initial fabric, a valid run of the promise machine over the Sail
emission of `Program.Lit.mp` in which hart 1 reads `y = 1` then `x = 0`. -/
theorem mp_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (Emit.step Pr) Program.Lit.mp.img d0 Program.Lit.mp.start M run ∧
      obsL ((run.trace 1).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 1 = some 0 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := mp_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 1 0).trans h1, (hO 1 1).trans h2⟩

/-- **`lb_allowed_mach`**: MACHINE-LEVEL allowed witness of LB without dependencies (`lb_rvwmo_allowed` through
`mach_obsL`): at every reservation policy `Pr`, a valid run of the promise machine over `Program.Lit.lb` in which both harts'
loads read `1`. -/
theorem lb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (Emit.step Pr) Program.Lit.lb.img d0 Program.Lit.lb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 1 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := lb_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **`sb_allowed_mach`**: MACHINE-LEVEL allowed witness of SB without fences (`sb_rvwmo_allowed` through
`mach_obsL`): at every reservation policy `Pr`, a valid run of the promise machine over `Program.Lit.sb` in which both harts'
loads read `0`. -/
theorem sb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (Emit.step Pr) Program.Lit.sb.img d0 Program.Lit.sb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 0 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 0 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := sb_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **The sanity stream `rs_mpFF_forbidden`, from the templates** (at every reservation policy `Pr`): the streams
of mpFF's program in which hart 1 reads `y = 1` then `x = 0` (the walks' labels, `runsOf Pr`) have no RVWMO order. -/
theorem tpl_mpFF_forbidden (Pr : BitVec 64 → Bool) :
    ∀ g, ¬ rvwmoRef (execOf mpFF.img (runsOf Pr mpFF [[z, z, z, z], [ans 1, z, ans 0, z]]) g) :=
  streamForbidB_sound (by kernel_rfl)

end Weak.Litmus
