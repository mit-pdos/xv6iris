/-
Weak/Litmus: **LR/SC: THE VERDICTS OF lbLrsc, lrScSc**, by phenomenon (their proofs are in Litmus/Proof/).

The LR/SC rows: the rows whose subject is a load-reserved/store-conditional pair.  Per row `<row>`:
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
  scope); `<row>_mach` feeds it to `rvwmo_complete_sail` (machine non-vacuity, `mach_ran`).
* The LR/SC rows (lbLrsc, lrScSc) are witnessed at ONE chosen policy each, inside the verdicts' range
  (`ExecRan (fun _ => true)`, `ExecRan (fun _ => false)`): the kernel runs an SC's gate only at a concrete policy.
  lbLrsc's SC succeeds at `fun _ => true`; lrScSc's SCs fail at `fun _ => false`, where its outcome cannot hold, so
  that witness shows only that its valid runs exist.  Their verdicts hold at every policy, these included.
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `lbLrsc`,
  `lrScSc` (Litmus/Proof/LrSc.lean).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScope_of_scope`); fetch-image-only is built into `RvwmoExec`.  The Sail-level statements are
about M-mode programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.LrSc
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.ValueCopy

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv q2 q2_cases isSt isLd tsOf src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad
    noCmo loadsOf loadLikeTvs validRun_img)
open Weak.Logic (qLD byteAt_off byteAt_dat)
open Weak.Emit (bndClean bndClean_none)
open Weak.Walk (imgWord)
open Weak.Walk (wrX)
open Weak.Instr (memA KAddr stBytes scVal scSrcs)
open Weak.Program (Program enc enc_storeU enc_loadU enc_lrU enc_scU codeBase file_pc file_gpr file_agree start_get
    text_data img_mem)
open Weak.Logic (obsL memL memL_trace SailForbidden EraseInv)
open Weak.Program.Lit (lbLrsc lbLrsc_wf lrScSc lrScSc_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.PromiseMach.PLabel
open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **ROW 37, `lrScSc_forbidden`: LR;SC-fail;SC is FORBIDDEN END TO END ON SAIL** (`O_lrScSc`; zalrsc.adoc
"Regardless of success or failure, executing an SC.W instruction invalidates any reservation held by this hart"),
through the one base logic: over every valid run of the promise machine over the Sail emission of `Program.Lit.lrScSc`, hart 0's
memory labels are never the LR, `LExFail`, then a later `LExStore`; and no hart of a valid run is at a Sail error node
(`NoHavoc`, from the same adequacy call's `NoHavocRun`). The first SC's every branch ends with the end-of-SC `LExFail`
(`wp_bndSC`: the reservation cleared), so the second SC's success needs a reservation the state does not hold. Both
halves hold at every reservation policy `Pr`: the proof never inspects it (each SC's gate is a free Boolean).
Scope of the statement: M-mode programs (the boot pins); the havoc half is about valid runs (HAVOC-PROM open). -/
theorem lrScSc_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lrScSc O_lrScSc := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, -, -, -, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Program.Lit.lrScSc.text
    (fun _ τ => RX (memEvS τ)) (fun _ => RX_nil) (fun _ _ hq => wrOff_of RX_off hq)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      have h0 : h = 0 := by have : h < 1 := hlt; omega
      subst h0
      exact lrScSc_hart M c hc)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  have hf := hQ 0 (run.trace 0).length
  rw [List.take_of_length_le (Nat.le_refl _)] at hf
  obtain ⟨l, rest, hm, -, l', hl', hst⟩ := hO
  rw [memL_trace] at hm
  rw [hf.2 l rest hm l' hl'] at hst
  cases hst

/-- **ROW 5, `lbLrsc_forbidden`: LB+lrsc (the manual's `litmus_lb_lrsc`, mm-explanatory.adoc) is FORBIDDEN END TO END ON
SAIL** (`O_lbLrsc`), through the one base logic: over every valid run of the promise machine over the Sail emission of
`Program.Lit.lbLrsc` (init `x = z = 1`), not both first loads return 0; and no hart of a valid run is at a Sail error
node (`NoHavoc`, from the same adequacy call's `NoHavocRun`). The dependency is through the SUCCESSFUL SC's result
register (M4): hart 0 proves `qLS`, hart 1 `qLD`, and `lrsc_contra` (Logic.Excl) closes the cycle
`t₁ = s₀ < t_z = s₁ < t₁`. Both halves hold at every reservation policy `Pr`: the proof never inspects it
(the SC's gate is a free Boolean). Scope of the statement: M-mode programs (the boot pins); the
havoc half is about valid runs (HAVOC-PROM open). -/
theorem lbLrsc_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbLrsc O_lbLrsc := by
  refine .intro fun d0 M run hv => ?_
  have hQT : ∀ h τ, QLS M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff Program.Lit.lbLrsc.text e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact wrOff_of (RLS_off M) hq
    | 1, hq => exact wrOff_of (RLD_off M) hq
    | n + 2, hq => exact wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq
  obtain ⟨hQ, hpart, -, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Program.Lit.lbLrsc.text (QLS M)
    (fun h => match h with | 0 => qLS_nil | 1 => trivial | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact lbLrsc_hart0 M c hc
      | 1, _, hc => exact lbLrsc_hart1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  simp only [O_lbLrsc, ← Logic.obsLoad_obsL] at hO
  have hQf : ∀ h, QLS M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnot : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with
    | n + 2, _, _ => exact hQf (n + 2)
  have himg := validRun_img hv.1
  have hnc : noCmo M := noCmo_of hv (fun hh e he hs k b len a hcm => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
    match hh with
    | 0 =>
      rcases (hQf 0).1 e hm t ht with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ <;> rw [hcm] at h1 <;> cases h1
    | 1 =>
      rcases q2_cases (hQf 1) with h | ⟨e0, h, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, h, ⟨_, rfl, _⟩, ⟨d, _, ⟨t1, _, rfl⟩, _⟩⟩ <;>
        rw [h] at hm <;> simp at hm
      · rw [hm] at ht; cases ht
      · rcases hm with rfl | rfl
        · cases ht
        · cases hcm
    | n + 2 => rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)] at hm; cases hm)
  have hix : Program.Lit.lbLrsc.img 0x80001000 = some 1#8 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase]; omega))]; rfl
  have hiz : Program.Lit.lbLrsc.img 0x80003000 = some 1#8 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase]; omega))]; rfl
  exact lrsc_contra (i := 0) (j := 1) (y := 0x80002000) hpart hwf hnc (by decide : 0 < 8)
    (by rw [himg]; exact hix) (by decide) (by rw [himg]; exact hiz) (by decide)
    (fun m hpa _ => byteAt_off hpa (.inl (by decide)))
    (fun m hpa _ => byteAt_off hpa (.inl (by decide)))
    (fun m hpa hd => byteAt_off hpa (.inr (by rw [hd]; decide)))
    (fun m hpa hd => byteAt_off hpa (.inr (by rw [hd]; decide)))
    (fun m hpa => by simpa using byteAt_dat hpa 0)
    (hQf 0) (hQf 1) hnot hO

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

end Weak.Litmus
