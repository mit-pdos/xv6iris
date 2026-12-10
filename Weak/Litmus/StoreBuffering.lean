/-
Weak/Litmus: **STORE BUFFERING: THE VERDICTS OF sbFF**, by phenomenon (their proofs are in Litmus/Proof/).

The store buffering rows: the row whose test has the SB shape (each hart stores one location, then loads the other),
with fences.  Per row `<row>`:
* `<row>_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.<row> O_<row>` (Logic/Verdict.lean): at every reservation
  policy `Pr`, over every valid run of the promise machine over the Sail emission of the program, the outcome does not
  hold of the label streams; and no hart of a valid run is at a Sail error node (`NoHavoc`);
* `<row>_rvwmo (Pr) : Complete.RefForbidden Pr Program.Lit.<row> O_<row>` (both halves: `Complete.RefForbiddenValid`,
  no RVWMO execution satisfies `O_<row>`, and `Complete.RefNoHavoc`, none havocs), by `Complete.refForbidden_of`
  (Complete/Corollaries.lean) from `<row>_forbidden Pr`, the erase invariance of `O_<row>`, and `InScope` of EVERY
  RVWMO execution of the program, which the havoc half needs (`inScope_of_scope`, Complete/Scope.lean: one kernel
  check `scopeB` of the code against a pin table, `pinsOf` or the straight-line `flowPins`);
* NON-VACUITY: `<row>_exec (Pr) : ExecRan Pr Program.Lit.<row>` (Complete/Exec.lean: an in-scope RVWMO execution of
  the program, its streams the program half's own at `Pr`, in which every hart ran to its end `j .`), checked by the
  kernel, and `<row>_mach (Pr) : MachRan Pr Program.Lit.<row>` (fed to `Complete.rvwmo_complete_sail`: a valid run of
  the promise machine in which every hart ran to its end).  Each witness is `exec_ran` (Complete/Exec.lean) at an SC
  execution (harts in order, every load reading the latest store; `g` the memory events in that order) found off-line
  and checked by the kernel (`kernel_rfl` on the check `execB Pr … && ranB Pr …`: the walks' labels, `refCoreB`, the
  scope); `<row>_mach` feeds it to `rvwmo_complete_sail` (machine non-vacuity, `mach_ran`).  The SC-free rows are
  witnessed at EVERY reservation policy `Pr`: their templates read `Pr` only at an SC's gate (Instr/Dispatch.lean
  `tmI`), so the kernel evaluates the check with `Pr` a free variable.
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `sbFF`
  (Litmus/Proof/Fenced.lean).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScope_of_scope`); fetch-image-only is built into `RvwmoExec`.  The Sail-level statements are
about M-mode programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.Fenced
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.LrSc
import Weak.Litmus.Proof.ValueCopy

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Emit (paZ)
open Weak.Litmus.Hart
open Weak.PromiseMach (Trace PEv q2 q2_cases isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW qRR
    qWW_writer qRR_nots src_of_val byteAt_none_of byteAt_some_of validRun_img lastByte)
open Weak.Logic (q2_full qWR qLW qS q0 qWR_writer qLW_writer qS_writer qWW_first lw_st lastByte_lt last_order)
open Weak.Instr (stBytes)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL doneL memVal memVal_b0 doneL_trace SailForbidden EraseInv)
open Weak.Program.Lit (mpFFrr mpFFrr_wf sbFF sbFF_wf isa2F isa2F_wf wrcF wrcF_wf iriwF iriwF_wf w22F w22F_wf)
open Weak.PromiseMach.PLabel
open Weak.Litmus.Loc
open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **ROW 13, `sbFF_forbidden`: SB+fence.rw.rws is FORBIDDEN END TO END ON SAIL** (`O_sbFF`), through the one base
logic: at every reservation policy `Pr`, over every valid run of the promise machine over the Sail emission of `Program.Lit.sbFF`,
not both loads return 0; and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode
programs (the boot pins). -/
theorem sbFF_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.sbFF O_sbFF := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RSB M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => lowSt_qWR (by decide) ev hR
      | 1, hR => lowSt_qWR (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWR sbFF_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 8) _ _ (pr := true) (sw := true)
          (xa := 0x80001000#64) (va := 1#64) (xb := 0x80002000#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartWR sbFF_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 8) _ _ (pr := true) (sw := true)
          (xa := 0x80002000#64) (va := 1#64) (xb := 0x80001000#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_sbFF, ← Logic.obsLoad_obsL] at hO
  obtain ⟨ho0, ho1⟩ := hO
  obtain ⟨s0, b0, t0, hr0, hv0, ht0, hin0, hord0⟩ := qWR_out hwf (by decide) (hQ 0) ho0
  obtain ⟨s1, b1, t1, hr1, hv1, ht1, hin1, hord1⟩ := qWR_out hwf (by decide) (hQ 1) ho1
  rw [validRun_img hv.1] at hr0 hr1
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQ (k + 2)
  have hno : ∀ (a : Int), (a = lX ∨ a = lY) → ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.byteAt a ≠ some 0 := by
    intro a ha k m hm hb
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
    match h, hh with
    | 0, _ =>
      rw [qWR_writer (hQ 0) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw
      rcases ha with rfl | rfl
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 1, _ =>
      rw [qWR_writer (hQ 1) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw
      rcases ha with rfl | rfl
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
  have hs0 := src_img0 hr0 (bv_of_toNat hv0 (by decide)) (hno _ (.inr rfl))
  have hs1 := src_img0 hr1 (bv_of_toNat hv1 (by decide)) (hno _ (.inl rfl))
  subst hs0 hs1
  rcases Nat.lt_or_ge t0 t1 with h01 | h01
  · exact hord1 hnc (st_writes hwf hin0 ht0 (by decide) ht0 (by omega))
  · exact hord0 hnc (st_writes hwf hin1 ht1 (by decide) ht1 h01)

/-- **`sbFF_rvwmo`**: sbFF is forbidden by the RVWMO spec over Sail streams (`sbFF_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem sbFF_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.sbFF O_sbFF :=
  refForbidden_of (sbFF_forbidden Pr) sbFF_eraseInv fun _ _ hE =>
    inScope_of_scope sbFF_wf (pinsOf Program.Lit.sbFF) (by decide +kernel) hE

theorem sbFF_exec (Pr : BitVec 64 → Bool) : ExecRan Pr sbFF :=
  exec_ran sbFF_wf [[z, z, ans 0, z], [z, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)

theorem sbFF_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.sbFF := mach_ran (sbFF_exec Pr)

end Weak.Litmus
