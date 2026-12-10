/-
Weak/Litmus: **MESSAGE PASSING: THE VERDICTS OF mpFF, mpFFrr, mpLoop, mpFAddr, datarfi, mpCheck**, by phenomenon (their
proofs are in Litmus/Proof/).

The message passing rows: the rows whose test has the MP shape (a writer stores the data, then the flag; a reader
loads the flag, then the data): `mpFAddr`'s address dependency and `datarfi`'s data dependency through a forwarded
store (rule 12) are their mechanism, MP their shape.  Per row `<row>`:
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
* mpLoop's harts loop forever (`beq x0, x0, L`), so its witness `mpLoop_exec (Pr)` is one pass of each loop body
  (`doneL 2`: each hart made both its memory accesses), not a run to the end; it has no `_mach` form.
* THE SANITY STREAM `tpl_mpFF_forbidden (Pr)`, re-derived from the templates: the streams of mpFF's program in which
  hart 1 reads `y = 1` then `x = 0` (the walks' labels, `runsOf Pr`) have no RVWMO order.
* mpCheck (the owner's addition; Program/LitmusCheck.lean): mpFF whose reader CHECKS what it read, running `ILLEGAL 0`
  at `Lit.mpCheckBad` when the flag is set and the data differs from it.  `mpCheck_forbidden (Pr) :
  Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck`: NO HART (hart 0 or hart 1) fetches the illegal instruction
  or enters a trap (`O_mpCheck` is about both harts; so hart 1's check never fails), and `NoHavoc`.  It has NO
  `_rvwmo`: the bad branch's trap path is outside the scope cover (`sideB (.ILLEGAL _) = false`, Complete/Scope.lean),
  so `InScope` of every execution is not available; the litmus runner's hand rows `mpCheck(true)` and its fence-free
  positive control `mpCheckNoF(true)` are the spec-side evidence (Litmus/Runner.lean, not a theorem).  `mpCheck_exec`/`mpCheck_mach` witness the path that
  passes the check (flag and data both 1).
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `mpFF`
  (Litmus/Proof/MpFF.lean); `mpFFrr` (Litmus/Proof/Fenced.lean); `mpLoop` (Litmus/Proof/MpLoop.lean); `mpFAddr`,
  `datarfi` (Litmus/Proof/Dependency.lean); `mpCheck` (Litmus/Proof/MpCheck.lean).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here but mpCheck, which has no spec-level verdict (`inScope_of_scope`); fetch-image-only is built into
`RvwmoExec`.  The Sail-level statements are
about M-mode programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.MpLoop
import Weak.Complete.Exec
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.LrSc
import Weak.Litmus.Proof.ValueCopy
import Weak.Program.LitmusCheck
import Weak.Litmus.Proof.MpCheck

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv q2 q2_cases qWW qRR qWW_writer qRR_nots isSt isLd isLd_cons tsOf src0 tvsOf PFRun
    PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf obsOf_b0
    kit_read0 src_msg validRun_img byteAt_none_of byteAt_some_of)
open Weak.Logic (qLD qLW qLD_writer byteAt_off)
open Weak.Emit (bndClean bndClean_none)
open Weak.Walk (imgWord agree)
open Weak.Instr (ixL)
open Weak.Walk (wrX mPin)
open Weak.Instr (memA stBytes fenceLs)
open Weak.Program (Program enc enc_storeU enc_loadU enc_fenceU enc_itypeU enc_rtypeU codeBase file_pc file_gpr
    file_agree start_get text_data img_mem)
open Weak.Logic (obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.PromiseMach.PLabel
open Weak.Program.Lit (mpFAddr mpFAddr_wf)
open Weak.Litmus.Hart (LowSt lowSt_nil lowSt_qLD lowSt_qWW lowSt_qRR lowW_of lowW_off noCmo_lowW)
open Weak.PromiseMach (Trace PEv q2 qWW qRR qWW_writer isSt isLd isLd_cons tsOf src0 PFRun PFRun.trace PFRun.traceWf
    PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf obsOf_b0 kit_read0 validRun_img
    byteAt_none_of byteAt_some_of mp_core write_msg)
open Weak.Logic (q4 q4_cases byteAt_off lw_st)
open Weak.Program.Lit (datarfi datarfi_wf)
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Litmus.Hart
open Weak.PromiseMach (Trace PEv q2 q2_cases isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW qRR
    qWW_writer qRR_nots src_msg byteAt_none_of byteAt_some_of validRun_img lastByte)
open Weak.Logic (q2_full qWR qLW qS q0 qWR_writer qLW_writer qS_writer qWW_first lw_st lastByte_lt last_order)
open Weak.Instr (stBytes)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL doneL memVal memVal_b0 doneL_trace SailForbidden EraseInv)
open Weak.Program.Lit (mpFFrr mpFFrr_wf sbFF sbFF_wf isa2F isa2F_wf wrcF wrcF_wf iriwF iriwF_wf w22F w22F_wf)
open Weak.Litmus.Loc
open Weak.PromiseMach (Trace PEv qWW qRR q2 isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW_writer
    qRR_nots mp_core byteAt_none_of byteAt_some_of write_msg validRun_img writesIn_mono)
open Weak.Program (Program enc enc_storeU enc_loadU enc_fenceU codeBase file_pc file_gpr file_agree start_get
    text_data img_mem)
open Weak.Logic (obsL SailForbidden EraseInv)
open Weak.Program.Lit (mpFF mpFF_wf)
open Weak.PromiseMach (Trace PEv isSt isLd tsOf src0 PFRun PFRun.trace PFRun.traceWf PFRun.fulfils exU tidAt noCmo
    obsOf obsOf_b0 kit_read kit_read0 src_msg validRun_img write_msg byteAt_pd byteAt_none_of tvs_cons writesIn_of
    memByte_succ)
open Weak.Walk (agree)
open Weak.Walk (mPin)
open Weak.Instr (memA stBytes bTgt fenceLs beq_class)
open Weak.Program (Program enc enc_storeU enc_loadU enc_fenceU enc_btypeU codeBase file_pc file_gpr file_agree
    start_get text_data img_mem)
open Weak.Logic (memL memL_trace memL_erase SailForbidden EraseInv)
open Weak.Program.Lit (mpLoop mpLoop_wf)
open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **`mpFAddr_forbidden`** (row 9, `SAFE/MP+fence.w.w+addr`): MP with the writer's `fence w,w` and the reader's
fake address dependency `xor t,a,a; add q,p,t` is FORBIDDEN on Sail at every reservation policy `Pr`, through the logic
(`mpFAddr_h0`, `mpFAddr_h1`, `mp_glue`), and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same
adequacy call). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpFAddr_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr mpFAddr Litmus.O_mpFAddr := by
  refine .intro fun d0 M run hv => ?_
  have hlow : ∀ h τ, QsMpA M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => lowSt_qWW (by decide) (by decide) _ hq
    | 1, hq => lowSt_qRR _ hq
    | n + 2, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv mpFAddr.text
    (QsMpA M) (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mpFAddr_h0 M c hc
      | 1, _, hc => exact mpFAddr_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun ho => ?_, hN fun _ _ hs => Program.text_start hs⟩
  have hQf : ∀ h, QsMpA M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnc : noCmo M := noCmo_low hv (fun h => hlow h _ (hQf h))
  have himg := validRun_img hv.1
  have hz : ∀ a : Int, a < codeBase 0 → run.cfg.pcImg a = some 0 := fun a ha => by
    rw [himg, img_mem _ (text_data _ ha)]; rfl
  refine mp_glue hpart hwf hnc (w := 0) (r := 1) (n := 4) (vf := 1) (by decide)
    (hz _ (by simp only [codeBase, xD]; omega)) (hz _ (by simp only [codeBase, yD]; omega))
    (fun m hpa hd => ⟨1, byteAt_some_of hpa hd (by decide), by decide⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQf 0) (hQf 1) (fun h h0 h1 => ?_) (by decide)
    ⟨by rw [obsLoad_obsL]; exact ho.1, by rw [obsLoad_obsL]; exact ho.2⟩
  match h, h0, h1 with
  | n + 2, _, _ => exact hQf (n + 2)

/-- **`datarfi_forbidden`** (row 16, manual `litmus_datarfi`): MP whose reader reads its own store `sw a0,(z); lw
a1,(z)` and makes the data load address-dependent on that read is FORBIDDEN on Sail at every reservation policy `Pr`
(rule 12), through the logic (`datarfi_h0`, `datarfi_h1`, `rfi_ldv`, `mp_core`), and no hart of a valid run is at a Sail
error node (`NoHavoc`, from the same adequacy call). Scope of the statement: M-mode programs (the boot pins). -/
theorem datarfi_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.datarfi Litmus.O_datarfi := by
  refine .intro fun d0 M run hv => ?_
  have hlow : ∀ h τ, QsDR M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => lowSt_qWW (by decide) (by decide) _ hq
    | 1, hq => qDR1_low hq
    | n + 2, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Program.Lit.datarfi.text
    (QsDR M) (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact datarfi_h0 M c hc
      | 1, _, hc => exact datarfi_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun ho => ?_, hN fun _ _ hs => Program.text_start hs⟩
  have hQf : ∀ h, QsDR M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnc : noCmo M := noCmo_low hv (fun h => hlow h _ (hQf h))
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQf (k + 2)
  have ho0 : run.obsLoad 1 0 = some 1 := by rw [obsLoad_obsL]; exact ho.1
  have ho2 : run.obsLoad 1 2 = some 0 := by rw [obsLoad_obsL]; exact ho.2
  rw [obsLoad_memEvS] at ho0 ho2
  have h1 : qDR1 M (memEvS (run.trace 1)) := hQf 1
  rcases q4_cases h1 with hev | ⟨e0, hev, hP0⟩ | ⟨e0, e1, hev, hP0, hP1⟩ | ⟨e0, e1, e2, hev, hP0, hP1, hP2⟩ |
      ⟨e0, e1, e2, e3, hev, hP0, hP1, hP2, hP3, hord⟩
  · rw [hev] at ho0; simp [loadsOf] at ho0
  · obtain ⟨_, rfl, _⟩ := hP0; rw [hev] at ho2; simp [loadsOf, loadLikeTvs] at ho2
  · obtain ⟨_, rfl, _⟩ := hP0; obtain ⟨_, _, _, _, rfl⟩ := hP1; rw [hev] at ho2; simp [loadsOf, loadLikeTvs] at ho2
  · obtain ⟨_, rfl, _⟩ := hP0; obtain ⟨_, _, _, _, rfl⟩ := hP1; obtain ⟨_, rfl, _⟩ := hP2
    rw [hev] at ho2; simp [loadsOf, loadLikeTvs] at ho2
  obtain ⟨t0, b0, r0, rfl, _⟩ := isLd_cons hP0 (by decide)
  obtain ⟨d, hdl, tz, _, rfl⟩ := hP1
  obtain ⟨tvs2, rfl, _⟩ := hP2
  obtain ⟨t3, b3, r3, rfl, _⟩ := isLd_cons hP3 (by decide)
  have hm0 : (LLoad false false yD ((t0, b0) :: r0) [.DReg 9], (none : Option Nat)) ∈ run.trace 1 :=
    mem_of_memEvS (by rw [hev]; simp)
  have hm3 : (LLoad false false xD ((t3, b3) :: r3) [.DReg 8], (none : Option Nat)) ∈ run.trace 1 :=
    mem_of_memEvS (by rw [hev]; simp)
  rw [hev] at ho0 ho2
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.map_some, Option.some.injEq] at ho0 ho2
  have hr0 := kit_read0 hwf hm0 rfl
  have hr3 := kit_read0 hwf hm3 rfl
  rw [validRun_img hv.1] at hr0 hr3
  have hv0 := obsOf_b0 ho0
  have hv3 := obsOf_b0 ho2
  -- the writers: hart 0's two stores, hart 1's store to `z`
  have hW : ∀ (k : Nat) (m : PMsg), M[k]? = some m →
      (∃ e ∈ memEvS (run.trace 0), e.2 = some (k + 1) ∧ labelWrite e.1 = some (m.pa, m.data)) ∨ m.pa = zD := by
    intro k m hm
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
    match h, hh with
    | 0, _ => exact .inl ⟨e, he, het, hlw⟩
    | 1, _ =>
      right
      obtain ⟨d', _, rfl⟩ := qDR1_writer h1 he het
      exact (lw_st hlw).1
  have hx0 : Program.Lit.datarfi.img xD = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, xD]; omega))]; rfl
  have hy0 : Program.Lit.datarfi.img yD = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, yD]; omega))]; rfl
  refine mp_core hnc hx0 hy0 hr0 ?_ hr3 ?_ hord ?_ ?_
  · intro h; rw [h] at hv0; cases hv0
  · apply BitVec.eq_of_toNat_eq; rw [hv3]; rfl
  · intro k m hm hb
    rcases hW k m hm with ⟨e, he, het, hlw⟩ | hpa
    · rcases qWW_writer (hQf 0) he het with rfl | ⟨rfl, t0', ht0, hin, hlt⟩
      · obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
      · obtain ⟨m', hm', hpa', hd'⟩ := write_msg hwf (mem_of_memEvS hin) rfl rfl
        exact ⟨t0' - 1, m', hm', by rw [byteAt_some_of hpa' hd' (v := 1) (by decide)]; rfl, by omega⟩
    · rw [byteAt_off hpa (.inl (by decide))] at hb; cases hb
  · intro k m hm hb
    rcases hW k m hm with ⟨e, he, het, hlw⟩ | hpa
    · rcases qWW_writer (hQf 0) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    · rw [byteAt_off hpa (.inl (by decide))] at hb; cases hb

/-- **ROW 8′, `mpFFrr_forbidden`: MP+fence.w.w+fence.r.r is FORBIDDEN END TO END ON SAIL** at every reservation policy
`Pr`, through the one base logic; and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the
statement: M-mode programs (the boot pins). -/
theorem mpFFrr_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr mpFFrr O_mpFFrr := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RMPrr M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => lowSt_qWW (by decide) (by decide) ev hR
      | 1, hR => lowSt_qRR ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWW mpFFrr_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 5) _ _ (pr := false) (sr := false)
          (xa := 0x80001000#64) (va := 1#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartRR mpFFrr_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := false) (sw := false)
          (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_mpFFrr, ← Logic.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  exact mp_glue hpart hwf hnc (w := 0) (r := 1) (by decide)
    (by rw [himg]; exact img_low _ rfl (by decide)) (by rw [himg]; exact img_low _ rfl (by decide))
    (fun m hpa hd => ⟨1, byteAt_some_of hpa hd (by decide), by decide⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide)) (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-- **ROW 8, `mpFF_forbidden`** (VETTED, plan P4/P5; `O_mpFF`):
MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL, proved through the
one base logic. Over every initial device fabric, every final memory and every valid run of the promise machine over the real
Sail emission `step Pr` of `Program.Lit.mpFF` (its image and its harts at their boundaries, Program/Program.lean), at every
reservation policy `Pr`: not (hart 1's flag load returned 1 and its data load returned 0); and no hart of a
valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpFF_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr mpFF O_mpFF := by
  refine .intro fun d0 M run hv => ?_
  have hQT : ∀ h τ, QsMPS M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff mpFF.text e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact wrOff_of (R := R0) (fun ev hR e he hs => by
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
        rcases qWW_writer hR he ht with rfl | ⟨rfl, _⟩
        · exact stX_off.1
        · exact stX_off.2) hq
    | 1, hq => exact wrOff_of (R := R1 M) (fun ev hR e he hs => by rw [qRR_nots hR he] at hs; cases hs) hq
    | n + 2, hq => exact wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv mpFF.text (QsMPS M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mp_h0 M c hc
      | 1, _, hc => exact mp_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  simp only [O_mpFF, ← Logic.obsLoad_obsL] at hO
  obtain ⟨ho0, ho1⟩ := hO
  have hQf : ∀ h, QsMPS M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have h0 : R0 (memEvS (run.trace 0)) := hQf 0
  have h1 : R1 M (memEvS (run.trace 1)) := hQf 1
  have hW : ∀ (k : Nat) (m : PMsg), M[k]? = some m → ∃ e, e ∈ memEvS (run.trace 0) ∧ e.2 = some (k + 1) ∧
      labelWrite e.1 = some (m.pa, m.data) := by
    intro k m hm
    obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
    match h, he with
    | 0, he => exact ⟨e, he, het, hlw⟩
    | 1, he => rw [qRR_nots h1 he] at het; cases het
    | n + 2, he => rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)] at he; cases he
  have hnc : noCmo M := noCmo_of hv (fun hh e he hs k b len a hcm => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
    match hh, hm with
    | 0, hm => rcases qWW_writer h0 hm ht with h | ⟨h, _⟩ <;> rw [h] at hcm <;> cases hcm
    | 1, hm => rw [qRR_nots h1 hm] at ht; cases ht
    | n + 2, hm => rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)] at hm; cases hm)
  obtain ⟨s0, s1, b0, b1, hr0, hv0, hr1, hv1, hord⟩ := qRR_outS hwf (by decide) h1 ho0 ho1
  rw [validRun_img hv.1] at hr0 hr1
  have hx0 : mpFF.img xM = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, xM]; omega))]; rfl
  have hy0 : mpFF.img yM = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, yM]; omega))]; rfl
  refine mp_core hnc hx0 hy0 hr0 ?_ hr1 ?_ hord ?_ ?_
  · intro h; rw [h] at hv0; cases hv0
  · apply BitVec.eq_of_toNat_eq; rw [hv1]; rfl
  · intro k m hm hb
    obtain ⟨e, he, het, hlw⟩ := hW k m hm
    rcases qWW_writer h0 he het with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
    · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      rw [byteAt_none_of hlw.1.symm hlw.2.symm (by decide)] at hb; cases hb
    · obtain ⟨m', hm', hpa', hd'⟩ := write_msg hwf (mem_of_memEvS hin) rfl rfl
      exact ⟨t0 - 1, m', hm', by rw [byteAt_some_of hpa' hd' (v := 1) (by decide)]; rfl, by omega⟩
  · intro k m hm hb
    obtain ⟨e, he, het, hlw⟩ := hW k m hm
    rcases qWW_writer h0 he het with rfl | ⟨rfl, _⟩
    · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      rw [byteAt_some_of hlw.1.symm hlw.2.symm (v := 1) (by decide)] at hb; cases hb
    · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      rw [byteAt_none_of hlw.1.symm hlw.2.symm (by decide)] at hb; cases hb

/-- **`mpCheck_forbidden`** (mpFF with the reader's check; the owner's request): at every reservation policy `Pr`,
over every initial device fabric, every final memory and every valid run of the promise machine over the Sail emission
`Emit.step Pr` of `Program.Lit.mpCheck` (its image and its harts at their boundaries), NO HART (hart 0, the writer,
or hart 1, the checking reader) reaches (fetches) the illegal instruction at `Lit.mpCheckBad` or enters a trap
(`O_mpCheck`); in particular HART 1's CHECK NEVER FAILS.  (That the reader never sees the flag set with different
data is `mpFF_forbidden`'s statement for the same reader prefix; this theorem is about the check and the traps.)
And no hart of a valid run is at a Sail error node (`NoHavoc`).  Scope: M-mode programs (the boot pins). -/
theorem mpCheck_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hii, hpart, -, hwf, hne⟩ := Logic.sail_adequacy (hlc := HasLC.hasLC) (GF := Logic.sailGF) hv
    (fun h => Logic.guarded Program.Lit.mpCheck.txt (fun τ => MpCheck.EsC h τ ∨ MpCheck.QsC h τ))
    (fun h _ => .inr (MpCheck.QsC_nil h))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := Program.start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact Logic.wp_iff (MpCheck.mpc_h0 M c hc) fun τ =>
          ⟨fun hg hf => .inr (hg hf), fun hg hf => (hg hf).resolve_left fun e => absurd e.1 (by decide)⟩
      | 1, _, hc =>
        exact Logic.wp_iff (MpCheck.mpc_h1 M c hc) fun τ =>
          ⟨fun hg hf => (hg hf).imp (⟨rfl, ·⟩) id, fun hg hf => (hg hf).imp (·.2) id⟩
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  by_cases hE : ∃ h, MpCheck.EsC h (run.trace h)
  · -- hart 1 escaped: refuted at the run level (rule 11 at its taken `bne`)
    obtain ⟨_, rfl, hE1⟩ := hE
    exact absurd hE1 (MpCheck.mpc_noEsc hv
      (fun k hf => ((hii 0 k hf).resolve_left (fun e => absurd e.1 (by decide))).1) hpart hwf)
  · -- no escape: both harts' invariants hold unguarded
    obtain ⟨hQ, hF⟩ := Logic.unguard_of hv Program.Lit.mpCheck.text MpCheck.QsC MpCheck.QsC_off fun h k hf =>
      (hii h k hf).resolve_left fun hk => hE ⟨h, by
        have := Logic.escape_append (MpCheck.EsC_append h) ((run.trace h).drop k) _ hk
        rwa [List.take_append_drop] at this⟩
    refine ⟨fun hO => ?_, Logic.noHavocRun_ofS hne (fun _ _ hs => Program.text_start hs) MpCheck.QsC_off
      (fun h τ a hs => MpCheck.EsC_store hs) hF hE⟩
    obtain ⟨h, hh, hO⟩ := hO
    have hq := hQ h (run.trace h).length
    rw [List.take_of_length_le (Nat.le_refl _)] at hq
    match h, hh, hq with
    | 0, _, hq => exact MpCheck.QC_noBad hq.2 hO
    | 1, _, hq => exact MpCheck.QC_noBad hq.2 hO

/-- **`mpLoop_forbidden`** (VETTED, plan P4/P5):
MP FOREVER END TO END ON SAIL, proved through the one base logic by Löb induction at the loop heads. At
every reservation policy `Pr`, over every initial device fabric, every final memory and every valid run of the promise machine
over the real Sail emission of `Program.Lit.mpLoop` (its image and its harts at their boundaries, Program/Program.lean) — no hart
ever finishes, and no done premise is needed — every hart's label stream satisfies `qLoopL`: among its memory labels,
every data load immediately after a flag load that returned 1 returned 1 (`O_mpLoop` never holds); and no hart of a
valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem mpLoop_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr mpLoop O_mpLoop := by
  refine .intro fun d0 M run hv => ?_
  have hQT : ∀ h τ, QsLP M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff mpLoop.text e.1 := by
    have hoff : ∀ (a : Int) (asrc vsrc : List Dsrc), (a = xP ∨ a = yP) →
        wrOff mpLoop.text (LStore false false a dP asrc vsrc) := by
      intro a asrc vsrc ha b d hlw j hj
      simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      obtain ⟨rfl, rfl⟩ := hlw
      have h4 : dP.length = 4 := rfl
      rw [h4] at hj
      exact text_data _ (by rcases ha with rfl | rfl <;> simp only [codeBase, xP, yP] <;> omega)
    intro h τ hq
    match h, hq with
    | 0, hq => exact wrOff_of (R := Q0P) (fun ev hR e he hs => by
        rcases hR e he with ⟨t, _, rfl⟩ | ⟨⟨t, _, rfl⟩, _⟩
        · exact hoff _ _ _ (.inl rfl)
        · exact hoff _ _ _ (.inr rfl)) hq
    | 1, hq => exact wrOff_of (R := Q1P M) (fun ev hR e he hs => by
        rcases hR.1 e he with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases hs) hq
    | n + 2, hq => exact wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv mpLoop.text (QsLP M)
    (fun h => match h with
      | 0 => fun _ he => by cases he
      | 1 => ⟨fun _ he => (by cases he), fun _ _ _ h => (by simp [memEvS] at h)⟩
      | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        change ⊢ Logic.wp Pr mpLoop.img M 0 (ΨR txLP Q0P) (hartInit c (mpLoop.file c))
        unfold Logic.wp hartInit
        iintro %γ Hst
        iapply (lp_h0 M γ c) $$ %false %(mpLoop.file c) %ixNone %psInit %([] : PromiseMach.Trace)
        · ipureintro
          exact ⟨file_agree _ _, by rw [file_pc, hc]; rfl, bndClean_none, by rw [file_gpr, hc]; decide,
            by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide⟩
        · iexact Hst
      | 1, _, hc =>
        change ⊢ Logic.wp Pr mpLoop.img M 1 (ΨR txLP (Q1P M)) (hartInit c (mpLoop.file c))
        unfold Logic.wp hartInit
        iintro %γ Hst
        iapply (lp_h1 M γ c) $$ %false %(mpLoop.file c) %ixNone %psInit %([] : PromiseMach.Trace)
        · ipureintro
          exact ⟨file_agree _ _, by rw [file_pc, hc]; rfl, bndClean_none, by rw [file_gpr, hc]; decide,
            by rw [file_gpr, hc]; decide, rfl⟩
        · iexact Hst
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨?_, hN fun _ _ hs => Program.text_start hs⟩
  suffices hall : ∀ h, qLoopP (run.trace h) by
    rintro ⟨h, hn⟩
    exact hn ((qLoopL_trace _).2 (hall h))
  have hQf : ∀ h, QsLP M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnc : noCmo M := noCmo_of hv (fun hh e he hs k b len a hcm => by
    have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
    match hh with
    | 0 => rcases (hQf 0 : Q0P _) e hm with ⟨_, _, h⟩ | ⟨⟨_, _, h⟩, _⟩ <;> rw [h] at hcm <;> cases hcm
    | 1 => rcases (hQf 1 : Q1P M _).1 e hm with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h] at hs <;> cases hs
    | n + 2 => rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)] at hm; cases hm)
  have himg := validRun_img hv.1
  intro h
  match h with
  | 0 =>
    intro i e0 e1 h0 _ hr0 _ _
    rcases (hQf 0 : Q0P _) e0 (List.mem_of_getElem? h0) with ⟨_, _, rfl⟩ | ⟨⟨_, _, rfl⟩, _⟩ <;>
      simp [ldRetP] at hr0
  | 1 =>
    exact reader_okP (fun j hj => by
        rw [himg, img_mem _ (text_data _ (by simp only [codeBase, xP]; omega))]
        match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
      (by rw [himg, img_mem _ (text_data _ (by simp only [codeBase, yP]; omega))]; rfl) hQf hnc hpart hwf
  | n + 2 =>
    intro i e0 e1 h0
    rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)] at h0; simp at h0

/-- **`mpFF_rvwmo`**: mpFF is forbidden by the RVWMO spec over Sail streams (`mpFF_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem mpFF_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr mpFF O_mpFF :=
  refForbidden_of (mpFF_forbidden Pr) mpFF_eraseInv fun _ _ hE =>
    inScope_of_scope mpFF_wf (pinsOf mpFF) (by decide +kernel) hE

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

theorem mpFF_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFF :=
  exec_ran mpFF_wf [[z, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)

theorem mpFF_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFF := mach_ran (mpFF_exec Pr)

/-- **`mpCheck_exec`** (at every reservation policy `Pr`; SC-free): an in-scope RVWMO execution of mpCheck in which
every hart ran to its end.  Hart 1 reads the flag `y = 1` and the data `x = 1`, so it passes the check: `beq` and
`bne` fall through and `j done` reaches the end idiom.  gmo: hart 0's stores, then hart 1's loads. -/
theorem mpCheck_exec (Pr : BitVec 64 → Bool) : Complete.ExecRan Pr Program.Lit.mpCheck :=
  Complete.exec_ran Program.Lit.mpCheck_wf
    [[Complete.z, Complete.z, Complete.z, Complete.z],
     [Complete.ans 1, Complete.z, Complete.ans 1, Complete.z, Complete.z, Complete.z, Complete.z]]
    [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)

/-- **`mpCheck_mach`**: machine non-vacuity (`mpCheck_exec` through `Complete.mach_ran`): at every reservation policy
`Pr` and every initial fabric, a valid run of the promise machine over mpCheck (`Emit.step Pr`) in which every hart ran
to its end. -/
theorem mpCheck_mach (Pr : BitVec 64 → Bool) : Complete.MachRan Pr Program.Lit.mpCheck :=
  Complete.mach_ran (mpCheck_exec Pr)

theorem mpFFrr_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFFrr :=
  exec_ran mpFFrr_wf [[z, z, z, z], [ans 1, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 2)] (by kernel_rfl)

theorem mpFFrr_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFFrr := mach_ran (mpFFrr_exec Pr)

theorem mpFAddr_exec (Pr : BitVec 64 → Bool) : ExecRan Pr mpFAddr :=
  exec_ran mpFAddr_wf [[z, z, z, z], [ans 1, z, z, ans 1, z]] [(0, 0), (0, 2), (1, 0), (1, 1)] (by kernel_rfl)

theorem mpFAddr_mach (Pr : BitVec 64 → Bool) : MachRan Pr mpFAddr := mach_ran (mpFAddr_exec Pr)

theorem datarfi_exec (Pr : BitVec 64 → Bool) : ExecRan Pr datarfi :=
  exec_ran datarfi_wf [[z, z, z, z, z], [ans 1, z, ans 1, z, z, ans 1, z]]
    [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3)] (by kernel_rfl)

theorem datarfi_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.datarfi := mach_ran (datarfi_exec Pr)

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

/-- **The sanity stream `rs_mpFF_forbidden`, from the templates** (at every reservation policy `Pr`): the streams
of mpFF's program in which hart 1 reads `y = 1` then `x = 0` (the walks' labels, `runsOf Pr`) have no RVWMO order. -/
theorem tpl_mpFF_forbidden (Pr : BitVec 64 → Bool) :
    ∀ g, ¬ rvwmoRef (execOf mpFF.img (runsOf Pr mpFF [[z, z, z, z], [ans 1, z, ans 0, z]]) g) :=
  streamForbidB_sound (by kernel_rfl)

end Weak.Litmus
