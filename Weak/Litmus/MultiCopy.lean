/-
Weak/Litmus: **MULTI-COPY ATOMICITY: THE VERDICTS OF iriwF, wrcF, isa2F**, by phenomenon (their proofs are in
Litmus/Proof/).

The multi-copy atomicity rows: the rows whose test asks whether two harts can see two writes in different orders
(IRIW, WRC, ISA2), each with fences.  Per row `<row>`:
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
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `iriwF`, `wrcF`,
  `isa2F` (Litmus/Proof/Fenced.lean).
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

/-- **ROW 24, `isa2F_forbidden`: ISA2+fence.rw.rws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(multi-copy atomicity), through the one base logic; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
theorem isa2F_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr isa2F O_isa2F := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RISA M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => lowSt_qWW (by decide) (by decide) ev hR
      | 1, hR => lowSt_qLW (by decide) ev hR
      | 2, hR => lowSt_qRR ev hR
      | _ + 3, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWW isa2F_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 5) _ _ (pr := true) (sr := true)
          (xa := 0x80001000#64) (va := 1#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartLW isa2F_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sr := true)
          (xa := 0x80002000#64) (xb := 0x80003000#64) (vb := 1#64) rfl (by decide) (by decide) (by decide)
          (by decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          kaY kaZ
      | 2, _, hc =>
        exact hartRR isa2F_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sw := true)
          (xa := 0x80003000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaZ kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_isa2F, ← Logic.obsLoad_obsL] at hO
  obtain ⟨ho1, ho2, ho3⟩ := hO
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩; exact hQ (k + 3)
  obtain ⟨sy, by0, hry, hvy, hsy⟩ := qLW_out hwf (by decide) (hQ 1) ho1
  obtain ⟨sz, sx, bz, bx, hrz, hvz, hrx, hvx, hord⟩ := qRR_outS hwf (by decide) (hQ 2) ho2 ho3
  rw [validRun_img hv.1] at hry hrz hrx
  -- `sz`: H1's `st z` (the only write of 1 to z), above `sy`
  obtain ⟨kz, mz, rfl, hmz, hbz⟩ := src_of_val hrz (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvz (by decide)]; decide)
  obtain ⟨hz, hhz, ez, hez, hetz, hlwz⟩ := writer_cases hpart hwf 3 hout hmz
  have hyz : sy < kz + 1 := by
    match hz, hhz with
    | 0, _ =>
      rcases qWW_writer (hQ 0) hez hetz with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlwz <;>
        rw [byteAt_none_of hpa hd (by decide)] at hbz <;> cases hbz
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hez hetz
      exact hsy _ hez hnc
    | 2, _ => rw [qRR_nots (hQ 2) hez] at hetz; cases hetz
  -- `sy`: H0's `st y`, above H0's `st x`
  obtain ⟨ky, my, rfl, hmy, hby⟩ := src_of_val hry (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvy (by decide)]; decide)
  obtain ⟨hy, hhy, ey, hey, hety, hlwy⟩ := writer_cases hpart hwf 3 hout hmy
  obtain ⟨tx, htx, hinx, hxy⟩ : ∃ tx, 0 < tx ∧
      (LStore false false lX (stBytes 4 1) (ds 6) (ds 5), some tx) ∈ memEvS (run.trace 0) ∧ tx < ky + 1 := by
    match hy, hhy with
    | 0, _ =>
      rcases qWW_writer (hQ 0) hey hety with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
      · obtain ⟨hpa, hd⟩ := lw_st hlwy; rw [byteAt_none_of hpa hd (by decide)] at hby; cases hby
      · exact ⟨t0, ht0, hin, hlt⟩
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hey hety
      obtain ⟨hpa, hd⟩ := lw_st hlwy; rw [byteAt_none_of hpa hd (by decide)] at hby; cases hby
    | 2, _ => rw [qRR_nots (hQ 2) hey] at hety; cases hety
  -- `sx = 0`: no message holds 0 at x
  have hsx : sx = 0 := src_img0 hrx (bv_of_toNat hvx (by decide)) (fun k m hm hb => by
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hm
    match h, hh with
    | 0, _ =>
      rcases qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) he het
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 2, _ => rw [qRR_nots (hQ 2) he] at het; cases het)
  subst hsx
  exact hord hnc (st_writes hwf hinx htx (by decide) htx (by omega))

/-- **ROW 24, `wrcF_forbidden`: WRC+fence.rw.rws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(multi-copy atomicity), through the one base logic; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
theorem wrcF_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr wrcF O_wrcF := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RWRC M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => lowSt_qS (by decide) ev hR
      | 1, hR => lowSt_qLW (by decide) ev hR
      | 2, hR => lowSt_qRR ev hR
      | _ + 3, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartS wrcF_wf M c hc (by decide) (r5 6) (r5 5) (n := 4) (xa := 0x80001000#64) (va := 1#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX
      | 1, _, hc =>
        exact hartLW wrcF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sr := true)
          (xa := 0x80001000#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide) (by decide)
          (by decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          kaX kaY
      | 2, _, hc =>
        exact hartRR wrcF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sw := true)
          (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_wrcF, ← Logic.obsLoad_obsL] at hO
  obtain ⟨ho1, ho2, ho3⟩ := hO
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩; exact hQ (k + 3)
  obtain ⟨sx1, bx1, hrx1, hvx1, hsx1⟩ := qLW_out hwf (by decide) (hQ 1) ho1
  obtain ⟨sy, sx, by0, bx, hry, hvy, hrx, hvx, hord⟩ := qRR_outS hwf (by decide) (hQ 2) ho2 ho3
  rw [validRun_img hv.1] at hrx1 hry hrx
  -- `sy`: H1's `st y`, above `sx1`
  obtain ⟨ky, my, rfl, hmy, hby⟩ := src_of_val hry (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvy (by decide)]; decide)
  obtain ⟨hy, hhy, ey, hey, hety, hlwy⟩ := writer_cases hpart hwf 3 hout hmy
  have hxy : sx1 < ky + 1 := by
    match hy, hhy with
    | 0, _ =>
      rw [qS_writer (hQ 0) hey hety] at hlwy
      obtain ⟨hpa, hd⟩ := lw_st hlwy; rw [byteAt_none_of hpa hd (by decide)] at hby; cases hby
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hey hety
      exact hsx1 _ hey hnc
    | 2, _ => rw [qRR_nots (hQ 2) hey] at hety; cases hety
  -- `sx1`: H0's `st x`
  obtain ⟨kx, mx, rfl, hmx, hbx⟩ := src_of_val hrx1 (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvx1 (by decide)]; decide)
  obtain ⟨hx, hhx, ex, hex, hetx, hlwx⟩ := writer_cases hpart hwf 3 hout hmx
  have hinx : (LStore false false lX (stBytes 4 1) (ds 6) (ds 5), some (kx + 1)) ∈ memEvS (run.trace 0) := by
    match hx, hhx with
    | 0, _ => rw [← qS_writer (hQ 0) hex hetx]; exact hex
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hex hetx
      obtain ⟨hpa, hd⟩ := lw_st hlwx; rw [byteAt_none_of hpa hd (by decide)] at hbx; cases hbx
    | 2, _ => rw [qRR_nots (hQ 2) hex] at hetx; cases hetx
  have hsx : sx = 0 := src_img0 hrx (bv_of_toNat hvx (by decide)) (fun k m hm hb => by
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hm
    match h, hh with
    | 0, _ =>
      rw [qS_writer (hQ 0) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) he het
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 2, _ => rw [qRR_nots (hQ 2) he] at het; cases het)
  subst hsx
  exact hord hnc (st_writes hwf hinx (by omega) (by decide) (by omega) (by omega))

/-- **ROW 25, `iriwF_forbidden`: IRIW+fence.r.rws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(multi-copy atomicity): the two readers cannot disagree on the order of the two independent stores; and no hart of
a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem iriwF_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr iriwF O_iriwF := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RIRIW M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | 3 => trivial | _ + 4 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => lowSt_qS (by decide) ev hR
      | 1, hR => lowSt_qRR ev hR
      | 2, hR => lowSt_qS (by decide) ev hR
      | 3, hR => lowSt_qRR ev hR
      | _ + 4, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartS iriwF_wf M c hc (by decide) (r5 6) (r5 5) (n := 4) (xa := 0x80001000#64) (va := 1#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX
      | 1, _, hc =>
        exact hartRR iriwF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := false) (sw := true)
          (xa := 0x80001000#64) (xb := 0x80002000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 2, _, hc =>
        exact hartS iriwF_wf M c hc (by decide) (r5 6) (r5 5) (n := 4) (xa := 0x80002000#64) (va := 1#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY
      | 3, _, hc =>
        exact hartRR iriwF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := false) (sw := true)
          (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 4, hlt, _ => exact absurd hlt (by show ¬ n + 4 < 4; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_iriwF, ← Logic.obsLoad_obsL] at hO
  obtain ⟨ho1, ho2, ho3, ho4⟩ := hO
  have hout : ∀ h, 4 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩; exact hQ (k + 4)
  obtain ⟨sx, sy, bx, by0, hrx, hvx, hry, hvy, hord1⟩ := qRR_outS hwf (by decide) (hQ 1) ho1 ho2
  obtain ⟨sy', sx', by', bx', hry', hvy', hrx', hvx', hord3⟩ := qRR_outS hwf (by decide) (hQ 3) ho3 ho4
  rw [validRun_img hv.1] at hrx hry hry' hrx'
  -- a message holding a byte at `x` (`y`) is the one-store hart's store, holding 1
  have hsrc : ∀ (k : Nat) (m : PMsg), M[k]? = some m → ∀ (b : BitVec 8),
      (m.byteAt lX = some b → b = 1 ∧
        (LStore false false lX (stBytes 4 1) (ds 6) (ds 5), some (k + 1)) ∈ memEvS (run.trace 0)) ∧
      (m.byteAt lY = some b → b = 1 ∧
        (LStore false false lY (stBytes 4 1) (ds 6) (ds 5), some (k + 1)) ∈ memEvS (run.trace 2)) := by
    intro k m hm b
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 4 hout hm
    match h, hh with
    | 0, _ =>
      have hee := qS_writer (hQ 0) he het
      rw [hee] at hlw he
      obtain ⟨hpa, hd⟩ := lw_st hlw
      refine ⟨fun hb => ⟨?_, he⟩, fun hb => ?_⟩
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb; rfl
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 1, _ => rw [qRR_nots (hQ 1) he] at het; cases het
    | 2, _ =>
      have hee := qS_writer (hQ 2) he het
      rw [hee] at hlw he
      obtain ⟨hpa, hd⟩ := lw_st hlw
      refine ⟨fun hb => ?_, fun hb => ⟨?_, he⟩⟩
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb; rfl
    | 3, _ => rw [qRR_nots (hQ 3) he] at het; cases het
  obtain ⟨kx, mx, rfl, hmx, hbx⟩ := src_of_val hrx (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvx (by decide)]; decide)
  obtain ⟨ky, my, rfl, hmy, hby⟩ := src_of_val hry' (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvy' (by decide)]; decide)
  have hinx := ((hsrc kx mx hmx bx).1 hbx).2
  have hiny := ((hsrc ky my hmy by').2 hby).2
  have hsy : sy = 0 := src_img0 hry (bv_of_toNat hvy (by decide)) (fun k m hm hb => by
    have := ((hsrc k m hm 0).2 hb).1; cases this)
  have hsx : sx' = 0 := src_img0 hrx' (bv_of_toNat hvx' (by decide)) (fun k m hm hb => by
    have := ((hsrc k m hm 0).1 hb).1; cases this)
  subst hsy hsx
  rcases Nat.lt_or_ge kx ky with hlt | hge
  · exact hord3 hnc (st_writes hwf hinx (by omega) (by decide) (by omega) (by omega))
  · exact hord1 hnc (st_writes hwf hiny (by omega) (by decide) (by omega) (by omega))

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

end Weak.Litmus
