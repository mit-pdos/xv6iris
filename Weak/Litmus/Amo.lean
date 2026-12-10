/-
Weak/Litmus: **AMO: THE VERDICTS OF mpAmoRlAq, mpFAmo, mpAmoCtrl, mpAmoData, amoStorePart, parInc, lbAcq, lbRel and
ramAq**, by phenomenon (their proofs are in Litmus/Proof/).

The AMO rows: the rows whose subject is an atomic memory operation: its annotations (`.aq`/`.rl`, also `lbAcq`,
`lbRel` and `ramAq`, LB and MP shapes whose point is the AMO's annotation), its fences, its dependencies and its
atomicity (`parInc`).  Per row `<row>`:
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
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `mpAmoRlAq`,
  `mpFAmo`, `mpAmoCtrl`, `mpAmoData`, `amoStorePart`, `parInc` (Litmus/Proof/Amo.lean); `lbAcq`, `lbRel`, `ramAq`
  (Litmus/Proof/ValueCopy.lean).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScope_of_scope`); fetch-image-only is built into `RvwmoExec`.  The Sail-level statements are
about M-mode programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.ValueCopy
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.LrSc

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv PFRun PFRun.trace PFRun.traceWf PFRun.fulfils exU tidAt noCmo byteAt_none_of
    byteAt_some_of validRun_img)
open Weak.Emit (bndClean bndClean_none)
open Weak.Walk (agree LAns Tm)
open Weak.Walk (mPin wrX)
open Weak.Instr (ixL)
open Weak.Instr (stBytes)
open Weak.Instr.LineCov (pcAt pcAt_succ uxaXget_wrX_ne)
open Weak.Program (Program enc codeBase file_pc file_gpr file_agree start_get text_data)
open Weak.Logic (obsL doneL memVal EraseInv SailForbidden)
open Weak.Litmus.Loc (lX lY lZ ds)
open Weak.Program.Lit (mpAmoRlAq mpAmoRlAq_wf mpFAmo mpFAmo_wf mpAmoCtrl mpAmoCtrl_wf amoStorePart amoStorePart_wf
    mpAmoData mpAmoData_wf parInc parInc_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.PromiseMach.PLabel
open Weak.Litmus.Hart (LowL LowW lowW_nil lowW_of)
open Weak.Logic Weak.PromiseMach
open Weak.PromiseMach (Dsrc)
open Weak.Litmus.ValueCopy
open Weak.Litmus.Loc (lX lY ds kaX kaY)
open Weak.PromiseMach (Trace PFRun PFRun.trace PFRun.obsLoad isLd tvsOf loadsOf loadLikeTvs kit_read0 lastByte)
open Weak.Logic (isAmoLd)
open Weak.PromiseMach (readsOf)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL doneL memVal SailForbidden EraseInv)
open Weak.Litmus.Hart (LowL LowW lowL_st lowW_of)
open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **ROW 10, `mpAmoRlAq_forbidden`: MP+amo.rl+amo.aq is FORBIDDEN END TO END ON SAIL** (`O_mpAmoRlAq`),
through the one base logic: at every reservation policy `Pr`, over every valid run of the promise machine over
the Sail emission of `Program.Lit.mpAmoRlAq`, not (hart 1's acquire swap read 1 and its data load read 0); and no hart of a
valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpAmoRlAq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.mpAmoRlAq Litmus.O_mpAmoRlAq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (Amo.RAR M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Amo.lowW_qSA (by decide) (fun d hd => by rw [hd]; decide) ev hR
      | 1, hR => Amo.lowW_qAR (fun d hd => by rw [hd]; decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact Amo.mpAR_h0 M c hc
      | 1, _, hc => exact Amo.mpAR_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_mpAmoRlAq, ← Logic.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  exact amoRel_glue hpart hwf hnc (w := 0) (r := 1) (cy := 1#8) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by decide)
    (fun m hpa hd => ⟨by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; decide, byteAt_none_of hpa hd (by decide)⟩)
    (fun d m hd hpa hda => byteAt_none_of hpa (hda.trans hd) (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 0#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-- **ROW 11, `mpFAmo_forbidden`: MP+fence.rw.w-amo+amo-fence.r.rw is FORBIDDEN END TO END ON SAIL** (`O_mpFAmo`),
through the one base logic: at every reservation policy `Pr`, over every valid run of the promise machine
over the Sail emission of `Program.Lit.mpFAmo`, not (hart 1's swap read 1 and its data load read 0); and no hart of a valid
run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpFAmo_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr mpFAmo Litmus.O_mpFAmo := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (Amo.RFA M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Amo.lowW_qSA (by decide) (fun d hd => by rw [hd]; decide) ev hR
      | 1, hR => Amo.lowW_qAR (fun d hd => by rw [hd]; decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact Amo.mpFA_h0 M c hc
      | 1, _, hc => exact Amo.mpFA_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_mpFAmo, ← Logic.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  exact amoRel_glue hpart hwf hnc (w := 0) (r := 1) (cy := 1#8) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by decide)
    (fun m hpa hd => ⟨by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; decide, byteAt_none_of hpa hd (by decide)⟩)
    (fun d m hd hpa hda => byteAt_none_of hpa (hda.trans hd) (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-- **ROW 11b, `amoStorePart_forbidden`: AMO-store-part+fence.r.rw is FORBIDDEN END TO END ON SAIL**
(`O_amoStorePart`), through the one base logic: at every reservation policy `Pr`, over every
valid run of the promise machine over the Sail emission of `Program.Lit.amoStorePart`, not (hart 1's load of `z` read 2 and its load
of `y` read 0); and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs
(the boot pins). -/
theorem amoStorePart_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr amoStorePart Litmus.O_amoStorePart := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (Amo.RAS M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Amo.lowW_qAW (fun d hd => by rw [hd]; decide) (by decide) ev hR
      | 1, hR => lowW_of (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact Amo.amoSP_h0 M c hc
      | 1, _, hc =>
        exact Hart.hartRR amoStorePart_wf M c hc (by decide) (r5 10) (r5 18) (r5 11) (r5 9) _ _ (pw := false)
          (sw := false) (xa := 0x80003000#64) (xb := 0x80002000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) Loc.kaZ Loc.kaY
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_amoStorePart, ← Logic.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (vf := 2) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by rw [himg]; exact Hart.img_low _ rfl (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 1#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa (hda.trans hd) (v := 1#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-- **ROW 28, `mpAmoData_forbidden`: MP+amo-data+fence.r.r is FORBIDDEN END TO END ON SAIL** (`O_mpAmoData`),
through the one base logic: at every reservation policy `Pr`, over every valid run of the promise
machine over the Sail emission of `Program.Lit.mpAmoData`, not (hart 1's load of `y` read 5 and its load of `x` read 0); and no
hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpAmoData_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.mpAmoData Litmus.O_mpAmoData := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (Amo.RAD M)
    (fun h => match h with | 0 => ⟨stBytes 4 0, rfl, trivial⟩ | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, ⟨db, hdl, hR⟩ => Amo.lowW_qAW (fun d hd => by rw [hd]; decide) (by rw [hdl]; decide) ev hR
      | 1, hR => lowW_of (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact Amo.mpAD_h0 M c hc
      | 1, _, hc =>
        exact Hart.hartRR mpAmoData_wf M c hc (by decide) (r5 11) (r5 9) (r5 12) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) Loc.kaY Loc.kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_mpAmoData, ← Logic.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  obtain ⟨db, -, h0⟩ := hQ 0
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (vf := 5) (db := db) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by rw [himg]; exact Hart.img_low _ rfl (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (fun m hpa _ => Logic.byteAt_off hpa (.inl (by decide)))
    h0 (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-- **ROW 28c, `mpAmoCtrl_forbidden`: MP+amo-ctrl+fence.r.r is FORBIDDEN END TO END ON SAIL** (`O_mpAmoCtrl`),
through the one base logic: at every reservation policy `Pr`, over every valid run of the promise
machine over the Sail emission of `Program.Lit.mpAmoCtrl`, not (hart 1's load of `y` read 1 and its load of `x` read 0); and no
hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpAmoCtrl_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr mpAmoCtrl Litmus.O_mpAmoCtrl := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (Amo.RAC M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Amo.lowW_qAW (fun d hd => by rw [hd]; decide) (by decide) ev hR
      | 1, hR => lowW_of (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact Amo.mpAC_h0 M c hc
      | 1, _, hc =>
        exact Hart.hartRR mpAmoCtrl_wf M c hc (by decide) (r5 11) (r5 9) (r5 12) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) Loc.kaY Loc.kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_mpAmoCtrl, ← Logic.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (vf := 1) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by rw [himg]; exact Hart.img_low _ rfl (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-- **ROW 23, `parInc_forbidden`: Par-Inc is FORBIDDEN END TO END ON SAIL** (`O_parInc`, atomicity `exclOk`),
through the one base logic: at every reservation policy `Pr`, over every valid run of the promise
machine over the Sail emission of `Program.Lit.parInc` in which both harts made their two memory entries (the AMO's read and
write halves), the final 4-byte value of `x` is not 1; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
theorem parInc_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.parInc Litmus.O_parInc := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, -, hN⟩ := Hart.adeq_row hv (Amo.RPI M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Amo.lowW_qPI ev hR
      | 1, hR => Amo.lowW_qPI ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact Amo.parInc_h M c hc (by decide)
      | 1, _, hc => exact Amo.parInc_h M c hc (by decide)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  obtain ⟨hd0, hd1, hfin⟩ := hO
  have hd0' := (Logic.doneL_trace 2 (run.trace 0)).1 hd0
  have hd1' := (Logic.doneL_trace 2 (run.trace 1)).1 hd1
  have hQ' : ∀ h, h < 2 → qPI M h lX 4 Amo.DaPI (ds 6) (ds 5) (memEvS (run.trace h)) := fun h hh => by
    match h, hh with
    | 0, _ => exact hQ 0
    | 1, _ => exact hQ 1
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    exact hQ (k + 2)
  -- each done hart's AMO write is a message by it
  have hmsg : ∀ i, i < 2 → 2 ≤ (memEvS (run.trace i)).length →
      ∃ (k : Nat) (m : PMsg), M[k]? = some m ∧ m.tid = some i := by
    intro i hi hl
    obtain ⟨e0, e1, hev, -, ⟨⟨d, ⟨t, -, rfl⟩, -⟩, -⟩⟩ := Logic.q2_full (hQ' i hi) hl
    obtain ⟨m, hm, -, -, htid⟩ := Amo.write_msgT hwf
      (mem_of_memEvS (τ := run.trace i) (e := (LAmoSt false lX d (ds 6) (ds 5), some t)) (by rw [hev]; simp))
      rfl rfl
    exact ⟨_, m, hm, htid⟩
  obtain ⟨ka, ma, hma, hta⟩ := hmsg 0 (by decide) hd0'
  obtain ⟨kb, mb, hmb, htb⟩ := hmsg 1 (by decide) hd1'
  have hb0 : PromiseMach.lastByte Program.Lit.parInc.img M lX = 1 := by
    have := Logic.memVal_b0 (B := fun x => PromiseMach.lastByte Program.Lit.parInc.img M x) (a := Program.locX) (n := 4) (by decide)
      (Logic.lastByte_lt _ _ _)
    rw [hfin] at this
    exact this.symm
  have hx : Program.Lit.parInc.img lX = some 0 := Hart.img_low _ rfl (by decide)
  have himg := validRun_img hv.1
  rcases Nat.lt_trichotomy ka kb with h | h | h
  · exact Amo.parInc_case himg hx hpart hwf hQ' hout (by decide : (0 : Nat) ≠ 1) hma hmb hta htb h hb0
  · subst h; rw [hma] at hmb; cases hmb; rw [hta] at htb; cases htb
  · exact Amo.parInc_case himg hx hpart hwf hQ' hout (by decide : (1 : Nat) ≠ 0) hmb hma htb hta h hb0

/-- **ROW 54, `lbAcq_forbidden`: LBa is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbAcq`,
Promising'17; herd `exists (0:x10=1)`): H0 `amoor.w.aq a0,x0,(x); li t,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the AMO's
write is above its read, and its acquire orders it before the store (rule 5), so the 1 the AMO reads comes from hart 1's
copy of a later store (`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope
of the statement: M-mode programs (the boot pins). -/
theorem lbAcq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbAcq Litmus.O_lbAcq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbAcq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartAcq Program.Lit.lbAcq_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide) (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.lbAcq_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbAcq, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbAcq) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_amo (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => by simp))

/-- **ROW 55, `lbRel_forbidden`: LBr is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbRel`,
Promising'17; herd `exists (0:x10=1)`): H0 `lw a0,(x); li t,1; amoswap.w.rl x0,t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the
release AMO's write is above the load (rule 7), so the 1 the load reads comes from hart 1's copy of a later write
(`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
theorem lbRel_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbRel Litmus.O_lbRel := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbRel M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRel Program.Lit.lbRel_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.lbRel_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbRel, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbRel) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => by simp))

/-- **RAM-AQ, `ramAq_forbidden`: FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefLitmus2 `ramAq`, the
same-class contrast of IO-AQ; herd `exists (1:x10=1 /\ 1:x11=0)`): H0 `li t,1; amoswap.w.aq a0,t,(x); li t2,1; sw
t2,(y)` ‖ H1 `lw b0,(y); fence r,r; lw b1,(x)`: the AMO's acquire orders its write before the store to `y` (rule 5), so
a reader that sees the store and fences sees the AMO's write (`amoW_glue`); and no hart of a valid run is at a Sail
error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins). -/
theorem ramAq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.ramAq Litmus.O_ramAq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RRamAq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => fun e he t ht => by
        rcases Logic.qAW_writer hR he ht with ⟨d, rfl, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨lX, stBytes 4 1#64, by decide, .inr ⟨_, _, _, rfl⟩⟩
        · exact lowL_st (by decide)
      | 1, hR => lowW_of (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRamAq Program.Lit.ramAq_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl) (fun _ => rfl)
      | 1, _, hc =>
        exact Hart.hartRR Program.Lit.ramAq_wf M c hc (by decide) (r5 10) (r5 9) (r5 11) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_ramAq, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.ramAq) rfl hv
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (by decide)
    (by simpa using h0 lX (.inl rfl) 0 (by decide)) (by simpa using h0 lY (.inr rfl) 0 (by decide))
    (fun d m hd hpa hda => by
      subst hd
      exact ⟨by rw [PromiseMach.byteAt_some_of hpa hda (v := 1#8) (by decide)]; rfl,
        by rw [PromiseMach.byteAt_some_of hpa hda (v := 1#8) (by decide)]; decide, PromiseMach.byteAt_none_of hpa hda (by decide)⟩)
    (fun m hpa hd => PromiseMach.byteAt_none_of hpa hd (by decide)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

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

theorem lbAcq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbAcq :=
  exec_ran lbAcq_wf [[ans 0, z, z, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem lbAcq_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbAcq := mach_ran (lbAcq_exec Pr)

theorem lbRel_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbRel :=
  exec_ran lbRel_wf [[ans 0, z, ans 0, z], [ans 1, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem lbRel_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.lbRel := mach_ran (lbRel_exec Pr)

theorem ramAq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr ramAq :=
  exec_ran ramAq_wf [[z, ans 0, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 1), (1, 0), (1, 2)] (by kernel_rfl)

theorem ramAq_mach (Pr : BitVec 64 → Bool) : MachRan Pr ramAq := mach_ran (ramAq_exec Pr)

end Weak.Litmus
