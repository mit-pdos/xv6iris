/-
Weak/Litmus: **LOAD BUFFERING: THE VERDICTS OF lbdd, oota42, lbCtrls, lbCtrlsBeq, lbDatas, lbfd59, rng, seqT, armWeak
and addrpo**, by phenomenon (their proofs are in Litmus/Proof/).

The load buffering rows: the rows whose test has the LB shape (each hart loads one location, then stores the other),
and `oota42` (no value out of thin air, over lbdd's program); `addrpo` (rule 13) has the LB shape.  Per row `<row>`:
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
* oota42 is over lbdd's program: `oota42_forbidden`, `oota42_rvwmo` and `oota42_mach` (lbdd's witness).
* FALLBACK NAMES (addrpo): `addrpo_forbidden_valid (Pr)`, the outcome half only (`NoHavoc Pr addrpo` is not proved),
  and `addrpo_rvwmo_valid (Pr) : Complete.RefForbiddenValid Pr addrpo O_addrpo`, the outcome half only, since
  `InScope` of every execution is not known (the pointer).  Its scope needs the outcome (hart 1's pointer load answers
  `&z`), which the program check `scopeB` cannot see; `addrpo_inScope_O` proves it where `O_addrpo` holds (from the
  outcome-pinned check `scopeO`, Complete/Scope.lean §5), so `addrpo_rvwmo_valid` has no hypothesis.  addrpo has
  `addrpo_exec` and `addrpo_mach`.
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `lbdd`,
  `oota42`, `lbCtrls` (Litmus/Proof/Lb.lean); `lbCtrlsBeq`, `lbfd59`, `rng`, `seqT`, `armWeak`
  (Litmus/Proof/ValueCopy.lean); `lbDatas`, `addrpo` (Litmus/Proof/Dependency.lean).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScope_of_scope`), for addrpo's outcome half for every execution in which `O_addrpo` holds
(`inScopeO_of_scope`); fetch-image-only is built into `RvwmoExec`.  The Sail-level statements are about M-mode
programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.ValueCopy
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.LrSc

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv q2 q2_cases qWW qRR qWW_writer qRR_nots isSt isLd isLd_cons tsOf src0 tvsOf PFRun
    PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf obsOf_b0
    kit_read0 src_of_val validRun_img)
open Weak.Logic (qLD qLW qLD_writer byteAt_off)
open Weak.Emit (bndClean bndClean_none)
open Weak.Walk (imgWord agree)
open Weak.Instr (ixL)
open Weak.Walk (wrX mPin)
open Weak.Instr (KAddr memA)
open Weak.Program (Program enc enc_storeU enc_loadU enc_fenceU enc_itypeU enc_rtypeU codeBase file_pc file_gpr
    file_agree start_get text_data img_mem)
open Weak.Logic (obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.PromiseMach.PLabel
open Weak.Program.Lit (lbDatas lbDatas_wf)
open Weak.Litmus.Hart (LowSt lowSt_nil lowSt_qLD lowSt_qWW lowSt_qRR lowW_of lowW_off noCmo_lowW)
open Weak.PromiseMach (Trace PEv q2 isSt isLd isLd_cons tsOf tvsOf src0 PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad
    PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf validRun_img src_of_val)
open Weak.Logic (q3 q3_cases qLW qLW_writer byteAt_off lw_st)
open Weak.Walk (agree)
open Weak.Instr (KAddr memA stBytes fenceLs)
open Weak.Program (Program enc enc_storeU enc_loadU enc_fenceU enc_itypeU codeBase file_pc file_gpr file_agree
    start_get text_data img_mem)
open Weak.Program.Lit (addrpo addrpo_wf)
open Weak.PromiseMach (Dsrc)
open Weak.Litmus.Hart (hartLD hartLC adeq_row lowSt_qLD lowSt_nil lowW_of img_low)
open Weak.Litmus.Loc (lX lY ds kaX kaY)
open Weak.PromiseMach (Trace PFRun PFRun.trace PFRun.obsLoad validRun_img)
open Weak.Logic (qLD q0 byteAt_off)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL SailForbidden EraseInv)
open Weak.Program.Lit (lbdd lbdd_wf lbCtrls lbCtrls_wf)
open Weak.Logic Weak.PromiseMach
open Weak.Litmus.ValueCopy
open Weak.PromiseMach (Trace PFRun PFRun.trace PFRun.obsLoad isLd tvsOf loadsOf loadLikeTvs kit_read0 lastByte)
open Weak.Logic (isAmoLd)
open Weak.PromiseMach (readsOf)
open Weak.Instr (stBytes)
open Weak.Logic (obsL doneL memVal SailForbidden EraseInv)
open Weak.Litmus.Hart (LowL LowW lowL_st lowW_of)
open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **`lbDatas_forbidden`** (row 3, `BASIC_2_THREAD/LB+datas`): LB with the fake data dependency `xor t,a,a; ori
t,t,1` is FORBIDDEN on Sail at every reservation policy `Pr`, through the logic (`lbDatas_hart`, `lb_core`), and no hart
of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call). Scope of the statement: M-mode programs
(the boot pins). -/
theorem lbDatas_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.lbDatas Litmus.O_lbDatas := by
  refine .intro fun d0 M run hv => ?_
  have hQT : ∀ h τ, QsLbD M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff Program.Lit.lbDatas.text e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact lowSt_off (lowSt_qLD (by decide) _ hq)
    | 1, hq => exact lowSt_off (lowSt_qLD (by decide) _ hq)
    | n + 2, hq => exact lowSt_off (by rw [show memEvS τ = [] from hq]; exact lowSt_nil)
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Program.Lit.lbDatas.text
    (QsLbD M) (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact lbDatas_hart M c (by decide) hc (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (ax := 0x80001000#64) (ay := 0x80002000#64) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      | 1, _, hc =>
        exact lbDatas_hart M c (by decide) hc (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (ax := 0x80002000#64) (ay := 0x80001000#64) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun ho => ?_, hN fun _ _ hs => Program.text_start hs⟩
  have ho0 : run.obsLoad 0 0 = some 1 := by rw [obsLoad_obsL]; exact ho.1
  have ho1 : run.obsLoad 1 0 = some 1 := by rw [obsLoad_obsL]; exact ho.2
  have hQf : ∀ h, QsLbD M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnot : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with
    | n + 2, _, _ => exact hQf (n + 2)
  have hnc : noCmo M := noCmo_low hv (fun h => match h with
    | 0 => lowSt_qLD (by decide) _ (hQf 0)
    | 1 => lowSt_qLD (by decide) _ (hQf 1)
    | n + 2 => by rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)]; exact lowSt_nil)
  have himg := validRun_img hv.1
  have hz : ∀ a : Int, a < codeBase 0 → run.cfg.pcImg a = some 0 := fun a ha => by
    rw [himg, img_mem _ (text_data _ ha)]; rfl
  exact lb_core hpart hwf hnc (a := 0) (b := 1) (x := 0x80001000) (y := 0x80002000)
    (fun j hj => hz _ (by simp only [codeBase]; omega)) (fun j hj => hz _ (by simp only [codeBase]; omega))
    (fun m hpa hl j hj => byteAt_disj hpa hl (.inl (by omega)) hj)
    (fun m hpa hl j hj => byteAt_disj hpa hl (.inr (by omega)) hj)
    (hQf 0) (hQf 1) hnot (by decide) (by decide) ⟨ho0, ho1⟩

/-- **`addrpo_forbidden_valid`** (row 18, manual `litmus:addrdatarfi_no`; the fallback `<row>_forbidden_valid`,
`SailForbidden`'s first component): at every reservation policy `Pr`, over every valid run of the promise machine over the Sail
emission of `Program.Lit.addrpo`, not (hart 0's `x` load returns 1 and hart 1's pointer load returns `&z`), through the
logic and `sail_adequacy_g` with the escape `EAd` (hart 1's pointer is not `&z`), which refutes the outcome directly;
outside it, rule 13 (`addrpo_h1`) and the fence (`addrpo_h0`) give `ts_x > s_y1 = ts_y > s_x = ts_x`. `NoHavoc addrpo`
is NOT PROVED (not known false): valid runs dereference `y`'s initial value 0, a PMA fault whose trap path the KIT
cannot follow (no class lemma for a faulting access or a CSR write, and the M-mode trap breaks the pins; the
walker itself walks a trap cycle: the closed runs of Complete/Closed.lean). (`y` holds the image's 0 byte, `Program.img`;
address 0 is outside `bootPMA`; the trap goes to `mtvec = 0`, `Program.file_mtvec_eq`. A trap is not an error node, and
no error node is known to be reachable.) Scope of the statement: M-mode programs (the boot pins). -/
theorem addrpo_forbidden_valid (Pr : BitVec 64 → Bool) :
    ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PromiseMach.validRun (Emit.step Pr) addrpo.img d0 addrpo.start M run →
    ¬ Litmus.O_addrpo (fun h => (run.trace h).map (·.1)) (fun x => PromiseMach.lastByte addrpo.img M x) := by
  intro d0 M run hv ho
  have ho0 : run.obsLoad 0 0 = some 1 := by rw [obsLoad_obsL]; exact ho.1
  have ho1 : run.obsLoad 1 0 = some 0x80003000 := by rw [obsLoad_obsL]; exact ho.2
  have hlow : ∀ h τ, QsAd M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => fun e he t ht => by
        obtain ⟨rfl, -⟩ := qLW_writer hq he ht
        exact ⟨_, _, _, _, rfl, by decide⟩
    | 1, hq => qAd1_low hq
    | n + 2, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hEQ, hpart, _, hwf⟩ := sail_adequacy_g (hlc := HasLC.hasLC) (GF := sailGF) hv addrpo.text EsAd (QsAd M)
    (fun h τ e hE => ⟨hE.1, by rw [memEvS_append]; exact eAd_append hE.2 _⟩)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact wp_iff (addrpo_h0 M c hc) (fun τ => ⟨fun hg hf => .inr (hg hf),
          fun hg hf => (hg hf).resolve_left (fun h => absurd h.1 (by decide))⟩)
      | 1, _, hc =>
        exact wp_iff (addrpo_h1 M c hc) (fun τ => ⟨fun hg hf => (hg hf).imp (fun h => ⟨rfl, h⟩) id,
          fun hg hf => (hg hf).imp (fun h => h.2) id⟩)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  rcases hEQ with ⟨h, hh1, tvs, h0, hne⟩ | ⟨hQ, _⟩
  · -- the escape refutes the outcome: hart 1's first answer is `&z`
    subst hh1
    unfold PFRun.obsLoad at ho1
    rw [← loadsOf_memEvS, h0] at ho1
    exact hne (Option.some.inj ho1)
  have hQf : ∀ h, QsAd M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnc : noCmo M := noCmo_low hv (fun h => hlow h _ (hQf h))
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQf (k + 2)
  have himg := validRun_img hv.1
  have hz : ∀ a : Int, a < codeBase 0 → run.cfg.pcImg a = some 0 := fun a ha => by
    rw [himg, img_mem _ (text_data _ ha)]; rfl
  -- hart 0 read 1 at `x`: its source is hart 1's store to `x`
  obtain ⟨s0, b0, hr0, hv0, hlt0⟩ := qLW_out hwf (by decide) (hQf 0) ho0
  obtain ⟨k, m, rfl, hm, hbm⟩ := src_of_val hr0 (hz xD (by simp only [codeBase, xD]; omega))
    (fun h => by rw [h] at hv0; cases hv0)
  obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
  have hst1 : ∃ e0 e1 e2, memEvS (run.trace 1) = [e0, e1, e2] ∧ isLd yD 4 [.DReg 9] e0 ∧
      ∀ p ∈ tvsOf e0, p.1 < k + 1 := by
    match h, hh, he with
    | 0, _, he =>
      obtain ⟨rfl, -⟩ := qLW_writer (hQf 0) he het
      obtain ⟨hpa, hd⟩ := lw_st hlw
      rw [byteAt_off hpa (.inl (by decide))] at hbm; cases hbm
    | 1, _, he =>
      obtain ⟨rfl, e0, e1, hev, h0, hlt⟩ := qAd1_writer (hQf 1) he het
      exact ⟨e0, e1, _, hev, h0, hlt⟩
  obtain ⟨e0, e1, e2, hev, ⟨tvs0, rfl, hl0⟩, hlt1⟩ := hst1
  -- hart 1 read `&z` at `y`: byte 1 (`0x30`) is hart 0's store's
  rw [obsLoad_memEvS, hev] at ho1
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq] at ho1
  obtain ⟨hj, hb1⟩ := obsOf_b1 hl0 ho1
  obtain ⟨h', e', he', m', het', hlw', hbm'⟩ := src_writer hpart hwf (e := (LLoad false false yD tvs0 [.DReg 9], none))
    (by rw [hev]; exact List.mem_cons_self ..) rfl hj (hz _ (by simp only [codeBase, yD]; omega))
    (by rw [hb1]; decide)
  have hlt := hlt1 _ (List.getElem_mem hj)
  match h', he' with
  | 0, he' =>
    obtain ⟨rfl, -⟩ := qLW_writer (hQf 0) he' het'
    have := hlt0 _ he' hnc
    omega
  | 1, he' =>
    obtain ⟨rfl, -⟩ := qAd1_writer (hQf 1) he' het'
    obtain ⟨hpa, hd⟩ := lw_st hlw'
    rw [byteAt_off hpa (.inr (by rw [hd]; decide))] at hbm'; cases hbm'
  | n + 2, he' => rw [hout (n + 2) (by omega)] at he'; cases he'

/-- **ROW 2, `lbdd_forbidden`** (VETTED; `O_lbdd`): LB+data+data is
FORBIDDEN END TO END ON SAIL, through the one base logic: at every reservation policy `Pr`, over every initial device
fabric, every final memory and every valid run of the promise machine over the real Sail emission of `Program.Lit.lbdd`, not both
harts' first loads return 1; and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement:
M-mode programs (the boot pins). -/
theorem lbdd_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr lbdd O_lbdd :=
  .intro fun _ _ _ hv => (lbdd_nz (va := 1) (vb := 1) (by decide) (by decide) hv).imp_left fun hn hO =>
    hn (by simpa only [O_lbdd, ← Logic.obsLoad_obsL] using hO)

/-- **ROW 2′, `oota42_forbidden`** (`O_oota42`, over `Program.Lit.lbdd`: a corollary of the generalised `lb_core`): no
value comes out of thin air: at every reservation policy `Pr`, over every valid run of the promise machine over the Sail emission
of `Program.Lit.lbdd`, not both first loads return 42; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
theorem oota42_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr lbdd O_oota42 :=
  .intro fun _ _ _ hv => (lbdd_nz (va := 42) (vb := 42) (by decide) (by decide) hv).imp_left fun hn hO =>
    hn (by simpa only [O_oota42, ← Logic.obsLoad_obsL] using hO)

/-- **ROW 4, `lbCtrls_forbidden`: LB+ctrls is FORBIDDEN END TO END ON SAIL** (`O_lbCtrls`), through the one base
logic: each hart's store is control dependent on its load (`bne x5,x0,+4` to the next instruction either way: the
branch's `LCtrl` raises the capture view, rule 11), so at every reservation policy `Pr`, over every valid run of the promise
machine over the Sail emission of `Program.Lit.lbCtrls` not both first loads return 1; and no hart of a valid run is at a Sail
error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem lbCtrls_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr lbCtrls O_lbCtrls := by
  refine .intro fun d0 M run hv => ?_
  refine (lb_verdict (vs := ds 7) (va := 1) (vb := 1) rfl hv (fun h s hs _ => ?_) (by decide) (by decide)).imp_left
    fun hn hO => hn (by simpa only [O_lbCtrls, ← Logic.obsLoad_obsL] using hO)
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hartLC lbCtrls_wf M c hc (by decide) .BNE (r5 5) (r5 6) (r5 7) (r5 8) (xa := 0x80001000#64)
      (xb := 0x80002000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide) (by rw [file_gpr, hc]; decide)
      (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
  | 1, _, hc =>
    exact hartLC lbCtrls_wf M c hc (by decide) .BNE (r5 5) (r5 6) (r5 7) (r5 8) (xa := 0x80002000#64)
      (xb := 0x80001000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide) (by rw [file_gpr, hc]; decide)
      (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

/-- **ROW 4′, `lbCtrlsBeq_forbidden`: LB+ctrls with `beq` is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(RefTests `lbCtrlsBeq`, the `beq` variant of row 4; herd `exists (0:x5=1 /\ 1:x5=1)`), through the one base logic: each
hart's store is control dependent on its load (`beq x5,x0,+4`: the branch's `LCtrl` raises the capture view, rule 11),
so `lb_core`; and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
theorem lbCtrlsBeq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbCtrlsBeq Litmus.O_lbCtrlsBeq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbB M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => Hart.lowSt_qLD (by decide) ev hR
      | 1, hR => Hart.lowSt_qLD (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact Hart.lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact Hart.hartLC Program.Lit.lbCtrlsBeq_wf M c hc (by decide) .BEQ (r5 5) (r5 6) (r5 7) (r5 8)
          (xa := 0x80001000#64) (xb := 0x80002000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact Hart.hartLC Program.Lit.lbCtrlsBeq_wf M c hc (by decide) .BEQ (r5 5) (r5 6) (r5 7) (r5 8)
          (xa := 0x80002000#64) (xb := 0x80001000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbCtrlsBeq, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbCtrlsBeq) rfl hv
  exact lb_core hpart hwf hnc (a := 0) (b := 1) (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inl ⟨rfl, rfl⟩))
    (offXY _ _ (.inr ⟨rfl, rfl⟩)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (va := 1) (vb := 1) (by decide) (by decide) hO

/-- **ROW 60, `rng_forbidden`: RNG is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `rng`, SLR;
herd `exists (not (0:x10=0))`): H0 `lw a,(x); addi t,a,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: hart 0's load cannot
return a non-zero value — a non-zero byte comes from hart 1's store, which copied it from hart 0's store, which is above
the byte's source (`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of
the statement: M-mode programs (the boot pins). -/
theorem rng_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.rng Litmus.O_rng := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RRng M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRng Program.Lit.rng_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.rng_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  obtain ⟨v, hO, hv0⟩ := hO
  rw [← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.rng) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO (selNZ hv0)

/-- **ROW 59, `lbfd59_forbidden`: LBfd is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbfd`,
XMM/Promising'17; herd `exists (0:x10=1 /\ 1:x11=1)`): H0 `lw a,(x); bnez a,L1; li t,1; sw t,(y); j L2; L1: li t,1; sw
t,(y); L2:` ‖ H1 `lw b,(y); sw b,(x)`: both paths store 1 to `y`, but the store is control dependent on the load (rule
11's syntactic dependency), so hart 0's load cannot see hart 1's copy of its own store (`lbv_row`); and no hart of a
valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins).
-/
theorem lbfd59_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbfd59 Litmus.O_lbfd59 := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbfd M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartLbfd Program.Lit.lbfd59_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.lbfd59_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbfd59, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbfd59) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO.1
    (sel1 (fun tv r => List.mem_cons_self ..))

/-- **ROW 58, `seqT_forbidden`: SEQ is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `seqT`, XMM;
herd `exists (0:x10=1)`): H0 `lw a,(x); li t,1; beq a,t,L; sw t,(x); L: lw u,(x); sw u,(y)` ‖ H1 `lw v,(y); sw v,(x)`:
every store of hart 0 follows the branch on `a` (rule 11), so the 1 hart 0's first load reads is no store of its own and
comes from hart 1's copy of a store of hart 0 above it (`lbv_row`); and no hart of a valid run is at a Sail error node
(`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins). -/
theorem seqT_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.seqT Litmus.O_seqT := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RSeq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartSeq Program.Lit.seqT_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide) (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.seqT_wf M c hc (by decide) (r5 12) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_seqT, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.seqT) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => List.mem_cons_self ..))

/-- **ROW 53, `armWeak_forbidden`: ARM-weak is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests
`armWeak`, Promising'17; herd `exists (0:x10=1)`): H0 `lw a0,(x); li t,1; sw t,(x)` ‖ H1 `lw a1,(x); sw a1,(y)` ‖ H2 `lw
a2,(y); sw a2,(x)`: the 1 hart 0 reads is not its own later store (COH), so it is hart 2's copy of hart 1's copy of a
write to `x` below it — which is neither hart 0's store (above the read) nor hart 2's (above the copies); and no hart of
a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot
pins). -/
theorem armWeak_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.armWeak Litmus.O_armWeak := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RArm M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | 2, hR => lowW_qLDv (by decide) ev hR
      | _ + 3, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartArm0 Program.Lit.armWeak_wf M c hc (by decide) (ax := 0x80001000#64) rfl
          (by rw [file_gpr, hc]; decide) kaX (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.armWeak_wf M c hc (by decide) (r5 11) (r5 8) (r5 9) (xa := 0x80001000#64)
          (xb := 0x80002000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 2, _, hc =>
        exact hartLDv Program.Lit.armWeak_wf M c hc (by decide) (r5 12) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_armWeak, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.armWeak) rfl hv
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 3 := ⟨h - 3, by omega⟩; exact hQ (n + 3)
  obtain ⟨tvs, hv1, hl, hrd, hA⟩ := qLA_obs hwf p0_ld (hQ 0) hO
  obtain ⟨j, hj, hjB, hj0⟩ := sel1 (B := (·.take 1)) (fun tv r => by simp) tvs hv1 hl
  have hj4 : j < 4 := hl ▸ hj
  have hA' : ∀ e ∈ memEvS (run.trace 0), ∀ t, e.2 = some t → (tvs[j]).1 < t :=
    fun e he t ht => hA e he t ht hnc _ hjB
  -- hart 1 writes only `y`, hart 2 only `x`
  have hw1 : ∀ e ∈ memEvS (run.trace 1), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt (lX + j) = none := by
    intro e he t ht m hlw
    obtain ⟨d, hd, rfl, _⟩ := qLDv_writer (hQ 1) he ht
    obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
    exact offXY _ _ (.inl ⟨rfl, rfl⟩) m hpa (by rw [hda, hd]) j hj4
  have hw2 : ∀ e ∈ memEvS (run.trace 2), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt (lY + j) = none := by
    intro e he t ht m hlw
    obtain ⟨d, hd, rfl, _⟩ := qLDv_writer (hQ 2) he ht
    obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
    exact offXY _ _ (.inr ⟨rfl, rfl⟩) m hpa (by rw [hda, hd]) j hj4
  -- the copy chain: `x` ← hart 2 ← `y` ← hart 1 ← `x`
  obtain ⟨h1, e1, he1, het1, m1, hlw1, hbm1⟩ := writer_of hpart hwf (hrd j hj) (h0 _ (.inl rfl) j hj4) hj0
  rcases (show h1 = 0 ∨ h1 = 1 ∨ h1 = 2 ∨ 3 ≤ h1 by omega) with rfl | rfl | rfl | h3
  · exact absurd (hA' e1 he1 _ het1) (Nat.lt_irrefl _)
  · rw [hw1 e1 he1 _ het1 m1 hlw1] at hbm1; cases hbm1
  · obtain ⟨s', hs', hr'⟩ := copy_back hwf hnc (hQ 2) he1 het1 hlw1 hbm1
    obtain ⟨h2, e2, he2, het2, m2, hlw2, hbm2⟩ := writer_of hpart hwf hr' (h0 _ (.inr rfl) j hj4) hj0
    rcases (show h2 = 0 ∨ h2 = 1 ∨ h2 = 2 ∨ 3 ≤ h2 by omega) with rfl | rfl | rfl | h3
    · have := hA' e2 he2 _ het2; omega
    · obtain ⟨s'', hs'', hr''⟩ := copy_back hwf hnc (hQ 1) he2 het2 hlw2 hbm2
      obtain ⟨h3, e3, he3, het3, m3, hlw3, hbm3⟩ := writer_of hpart hwf hr'' (h0 _ (.inl rfl) j hj4) hj0
      rcases (show h3 = 0 ∨ h3 = 1 ∨ h3 = 2 ∨ 3 ≤ h3 by omega) with rfl | rfl | rfl | h3'
      · have := hA' e3 he3 _ het3; omega
      · rw [hw1 e3 he3 _ het3 m3 hlw3] at hbm3; cases hbm3
      · obtain ⟨_, _, _, huniq⟩ := qLDv_writer (hQ 2) he3 het3
        have := huniq e1 he1 _ het1; omega
      · rw [hout _ h3'] at he3; cases he3
    · rw [hw2 e2 he2 _ het2 m2 hlw2] at hbm2; cases hbm2
    · rw [hout _ h3] at he2; cases he2
  · rw [hout _ h3] at he1; cases he1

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

/-- **`lbDatas_rvwmo`**: lbDatas is forbidden by the RVWMO spec over Sail streams (`lbDatas_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem lbDatas_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.lbDatas O_lbDatas :=
  refForbidden_of (lbDatas_forbidden Pr) (EraseInv.of_self fun T B => by simp [O_lbDatas]) fun _ _ hE =>
    inScope_of_scope lbDatas_wf (pinsOf Program.Lit.lbDatas) (by decide +kernel) hE

/-- **`lbCtrlsBeq_rvwmo`**: lbCtrlsBeq is forbidden by the RVWMO spec over Sail streams (`lbCtrlsBeq_forbidden`,
`refForbidden_of`; scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6,
`amoSrcOk`) is PROVED for every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction,
fetch-image-only, is built into `RvwmoExec`. -/
theorem lbCtrlsBeq_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr lbCtrlsBeq O_lbCtrlsBeq :=
  refForbidden_of (lbCtrlsBeq_forbidden Pr) lbCtrlsBeq_eraseInv fun _ _ hE =>
    inScope_of_scope lbCtrlsBeq_wf (pinsOf lbCtrlsBeq) (by decide +kernel) hE

/-- **`armWeak_rvwmo`**: armWeak is forbidden by the RVWMO spec over Sail streams (`armWeak_forbidden`, `refForbidden_of`;
scope: `inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for
every RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem armWeak_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr armWeak O_armWeak :=
  refForbidden_of (armWeak_forbidden Pr) armWeak_eraseInv fun _ _ hE =>
    inScope_of_scope armWeak_wf (pinsOf armWeak) (by decide +kernel) hE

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

theorem lbdd_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbdd :=
  exec_ran lbdd_wf [[ans 0, z, z], [ans 0, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem lbdd_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbdd := mach_ran (lbdd_exec Pr)

theorem lbCtrls_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbCtrls :=
  exec_ran lbCtrls_wf [[ans 0, z, z, z], [ans 1, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem lbCtrls_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbCtrls := mach_ran (lbCtrls_exec Pr)

theorem lbDatas_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbDatas :=
  exec_ran lbDatas_wf [[ans 0, z, z, z, z], [ans 1, z, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem lbDatas_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.lbDatas := mach_ran (lbDatas_exec Pr)

theorem addrpo_exec (Pr : BitVec 64 → Bool) : ExecRan Pr addrpo :=
  exec_ran addrpo_wf [[ans 0, z, z, z], [z, ans 0x80003000, ans 0, z, z]]
    [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] (by kernel_rfl)

theorem addrpo_mach (Pr : BitVec 64 → Bool) : MachRan Pr addrpo := mach_ran (addrpo_exec Pr)

theorem lbCtrlsBeq_exec (Pr : BitVec 64 → Bool) : ExecRan Pr lbCtrlsBeq :=
  exec_ran lbCtrlsBeq_wf [[ans 0, z, z, z], [ans 1, z, z, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem lbCtrlsBeq_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbCtrlsBeq := mach_ran (lbCtrlsBeq_exec Pr)

theorem armWeak_exec (Pr : BitVec 64 → Bool) : ExecRan Pr armWeak :=
  exec_ran armWeak_wf [[ans 0, z, z, z], [ans 1, z, z], [ans 1, z, z]]
    [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] (by kernel_rfl)

theorem armWeak_mach (Pr : BitVec 64 → Bool) : MachRan Pr armWeak := mach_ran (armWeak_exec Pr)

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

theorem oota42_mach (Pr : BitVec 64 → Bool) : MachRan Pr lbdd := lbdd_mach Pr

end Weak.Litmus
