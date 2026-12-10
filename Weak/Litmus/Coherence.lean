/-
Weak/Litmus: **COHERENCE: THE VERDICTS OF coWW, coWR0, coWR, coRW1, coRW2, coRR, coRR2, coh, wsub and w22F**, by
phenomenon (their proofs are in Litmus/Proof/).

The coherence rows: the single-location rows (coherence order: CoWW, CoWR, CoRW, CoRR, COH, write subsumption), and
`w22F` (2+2W: a cycle of coherence order and fenced program order).  Per row `<row>`:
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
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `coWW`, `coWR0`,
  `coWR`, `coRW1`, `coRW2`, `coRR`, `coRR2` (Litmus/Proof/Coherence.lean); `coh`, `wsub`
  (Litmus/Proof/ValueCopy.lean); `w22F` (Litmus/Proof/Fenced.lean).
Scope of every verdict: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every RVWMO execution of
every program here (`inScope_of_scope`); fetch-image-only is built into `RvwmoExec`.  The Sail-level statements are
about M-mode programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.ValueCopy
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.LrSc

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv PFRun PFRun.trace qWW qRR isSt isLd src0 tsOf noCmo lastByte)
open Weak.Logic (q2_full qWR qLW qS)
open Weak.Instr (stBytes)
open Weak.Program (Program locX start_get)
open Weak.Logic (SailForbidden obsL doneL memVal doneL_trace)
open Weak.Program.Asm (sw sd lw ld addi)
open Weak.Litmus.Coherence
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.PromiseMach.PLabel
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Litmus.Hart
open Weak.PromiseMach (Trace PEv q2 q2_cases isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW qRR
    qWW_writer qRR_nots src_of_val byteAt_none_of byteAt_some_of validRun_img lastByte)
open Weak.Logic (q2_full qWR qLW qS q0 qWR_writer qLW_writer qS_writer qWW_first lw_st lastByte_lt last_order)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL doneL memVal memVal_b0 doneL_trace SailForbidden EraseInv)
open Weak.Program.Lit (mpFFrr mpFFrr_wf sbFF sbFF_wf isa2F isa2F_wf wrcF wrcF_wf iriwF iriwF_wf w22F w22F_wf)
open Weak.Litmus.Loc
open Weak.Logic Weak.PromiseMach
open Weak.PromiseMach (Dsrc)
open Weak.Litmus.ValueCopy
open Weak.Litmus.Loc (lX lY ds kaX kaY)
open Weak.PromiseMach (Trace PFRun PFRun.trace PFRun.obsLoad isLd tvsOf loadsOf loadLikeTvs kit_read0 lastByte)
open Weak.Logic (isAmoLd)
open Weak.PromiseMach (readsOf)
open Weak.Logic (obsL doneL memVal SailForbidden EraseInv)
open Weak.Litmus.Hart (LowL LowW lowL_st lowW_of)
open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **ROW 22, CoWW: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoWW`, `exists (not (x=2))`): at
every reservation policy `Pr`, over every valid run of the promise machine over the Sail emission of `Program.Lit.coWW`, once hart 0
made both its stores, `x` is 2 finally (COH: the second store is above the coherence floor the first raised, so it is
the last write); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call's
`NoHavocRun`). Scope of the statement: M-mode programs (the boot pins); the havoc half is about valid runs (HAVOC-PROM
open). -/
theorem coWW_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coWW O_coWW := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Program.Lit.coWW.text
    (fun h τ => RCoWW h (memEvS τ)) (fun h => match h with | 0 => trivial | _ + 1 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coWW_wrV h _ hq)) (fun h s hs _ => coWW_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨hd, hne⟩ := hO
  have hQf := qfull (R := RCoWW) hQ
  have hout : ∀ h, 1 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩; exact hQf (k + 1)
  obtain ⟨e0, e1, hev, -, ⟨⟨t1, -, rfl⟩, -⟩⟩ := q2_full (hQf 0) ((doneL_trace 2 _).1 hd)
  have hin1 : (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 7), some t1) ∈
      memEvS (run.trace 0) := by rw [hev]; simp
  obtain ⟨m, hm, hpa, hdat⟩ := st_msg hwf hin1
  apply hne
  have hval := memVal_last (img := Program.Lit.coWW.img) (a := locX) hm hpa (fun k m' hk hm' i _ => by
    exfalso
    obtain ⟨h, hh, e, he, het, _⟩ := writer_cases hpart hwf 1 hout hm'
    match h, hh with
    | 0, _ =>
      have := Logic.qWW_ts_le (hQf 0) (by decide) hin1 he het
      omega)
  rw [hdat, stBytes_length] at hval
  rw [hval]
  decide

/-- **ROW 22, CoWR0: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoWR0`, `exists (not (0:x7=1 /\
x=1))`): at every reservation policy `Pr`, over every valid run of the promise machine over the Sail emission of
`Program.Lit.coWR0`, once hart 0 made both its accesses, its load returned 1 (the value domain of `x` is {0, 1}, and 0
would be the image's, co-before the hart's own po-earlier store: the coherence floor after the store) and `x` is 1
finally (the store is the only write); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same
adequacy call's `NoHavocRun`). Scope of the statement: M-mode programs (the boot pins); the havoc half is about valid
runs (HAVOC-PROM open). -/
theorem coWR0_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coWR0 O_coWR0 := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Program.Lit.coWR0.text (fun h τ => RCoWR0 M h (memEvS τ)) (fun h => match h with | 0 => trivial | _ + 1 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coWR0_wrV M h _ hq)) (fun h s hs _ => coWR0_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨hd, hno⟩ := hO
  have hQf := qfull (R := RCoWR0 M) hQ
  have hW : ∀ h, WrV 4 (· = 1) (memEvS (run.trace h)) := fun h => coWR0_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have hout : ∀ h, 1 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩; exact hQf (k + 1)
  obtain ⟨e0, e1, hev, ⟨t0, ht0, rfl⟩, ⟨ltvs, rfl, hl⟩, hord⟩ := q2_full (hQf 0) ((doneL_trace 2 _).1 hd)
  have hin0 : (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5), some t0) ∈
      memEvS (run.trace 0) := by rw [hev]; simp
  have hin1 : (LLoad false false Litmus.Coherence.xI ltvs dX, none) ∈ memEvS (run.trace 0) := by rw [hev]; simp
  obtain ⟨m, hm, hpa, hdat⟩ := st_msg hwf hin0
  -- the load read 1: the domain is {0, 1}, and 0 is the image's, which the store's write hides
  have hob : PromiseMach.obsOf ltvs = 1 := by
    rcases ld_dom hwf hin1 hl (by decide) (locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)) with h0 | h1
    · exfalso
      obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
      have hs := src_zero hpart hwf hW (fun v hv => by omega) (by decide)
        (PromiseMach.kit_read0 hwf (mem_of_memEvS hin1) rfl) (by have := PromiseMach.obsOf_b0 h0; simpa using this)
      subst hs
      exact hord hnc (show writesIn M Litmus.Coherence.xI 0 t0 from
        PromiseMach.writesIn_of (k := t0 - 1) hm (msg_cov hpa hdat (by decide) (by decide)) (by omega) (by omega))
    · exact h1
  apply hno
  refine ⟨by rw [obsL_mem, hev]; simp [PromiseMach.loadsOf, PromiseMach.loadLikeTvs, hob], ?_⟩
  -- `x` is 1 finally: the store is the only write
  have hval := memVal_last (img := Program.Lit.coWR0.img) (a := locX) hm hpa (fun k m' hk hm' i _ => by
    exfalso
    obtain ⟨h, hh, e, he, het, _⟩ := writer_cases hpart hwf 1 hout hm'
    match h, hh with
    | 0, _ =>
      have := Logic.qWR_st_uniq (hQf 0) he het hin0 rfl
      omega)
  rw [hdat, stBytes_length] at hval
  rw [hval]
  decide

/-- **ROW 22, CoRW1: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoRW1`, `exists (not (0:x5=0 /\
x=1))`): at every reservation policy `Pr`, over every valid run of the promise machine over the Sail emission of
`Program.Lit.coRW1`, once hart 0 made both its accesses, its load returned 0 (the value domain of `x` is {0, 1}, and 1
would be its own po-later store, which COH puts above the load's source) and `x` is 1 finally (the store is the only
write); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call's `NoHavocRun`).
Scope of the statement: M-mode programs (the boot pins); the havoc half is about valid runs (HAVOC-PROM open). -/
theorem coRW1_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coRW1 O_coRW1 := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Program.Lit.coRW1.text (fun h τ => RCoRW1 M h (memEvS τ)) (fun h => match h with | 0 => trivial | _ + 1 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRW1_wrV M h _ hq)) (fun h s hs _ => coRW1_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨hd, hno⟩ := hO
  have hQf := qfull (R := RCoRW1 M) hQ
  have hW : ∀ h, WrV 4 (· = 1) (memEvS (run.trace h)) := fun h => coRW1_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg Litmus.Coherence.xI = some 0 := by rw [PromiseMach.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 1 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩; exact hQf (k + 1)
  obtain ⟨e0, e1, hev, ⟨ltvs, rfl, hl⟩, ⟨t, ht, rfl⟩, hord⟩ := q2_full (hQf 0) ((doneL_trace 2 _).1 hd)
  have hin0 : (LLoad false false Litmus.Coherence.xI ltvs dX, none) ∈ memEvS (run.trace 0) := by rw [hev]; simp
  have hin1 : (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 7), some t) ∈
      memEvS (run.trace 0) := by rw [hev]; simp
  obtain ⟨m, hm, hpa, hdat⟩ := st_msg hwf hin1
  -- the load read 0: the domain is {0, 1}, and 1 is the hart's own store, above the load's source (COH)
  have hob : PromiseMach.obsOf ltvs = 0 := by
    rcases ld_dom hwf hin0 hl (by decide) (locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)) with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
      have hb : b.toNat = 1 := by have := PromiseMach.obsOf_b0 h1; simpa using this
      obtain ⟨k, -, rfl, -, -, h, e, he, het, -⟩ := src_entry hpart hwf hW (by decide) himg
        (PromiseMach.kit_read0 hwf (mem_of_memEvS hin0) rfl) (fun h0 => by rw [h0] at hb; cases hb)
      match h with
      | 0 =>
        rw [hev] at he
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl
        · cases het
        · cases het
          exact Nat.lt_irrefl _ (hord hnc)
      | n + 1 => rw [hout (n + 1) (by omega)] at he; cases he
  apply hno
  refine ⟨by rw [obsL_mem, hev]; simp [PromiseMach.loadsOf, PromiseMach.loadLikeTvs, hob], ?_⟩
  -- `x` is 1 finally: the store is the only write
  have hval := memVal_last (img := Program.Lit.coRW1.img) (a := locX) hm hpa (fun k m' hk hm' i _ => by
    exfalso
    obtain ⟨h, hh, e, he, het, _⟩ := writer_cases hpart hwf 1 hout hm'
    match h, hh with
    | 0, _ =>
      rw [hev] at he
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
      rcases he with rfl | rfl
      · cases het
      · cases het; omega)
  rw [hdat, stBytes_length] at hval
  rw [hval]
  decide

/-- **ROW 22, CoWR: FORBIDDEN END TO END ON SAIL** (repo `HAND/CoWR`, `~exists (x=1 /\ 0:x7=2)`, doublewords): at every
reservation policy `Pr`, over every valid run of the promise machine over the Sail emission of `Program.Lit.coWR`, not (`x` is 1
finally and hart 0's load returned hart 1's 2): the load reads above its own po-earlier store (the coherence floor after
the store), so hart 1's store is co-after hart 0's, and the last write is 2; and no hart of a valid run is at a Sail
error node (`NoHavoc`, from the same adequacy call's `NoHavocRun`). Scope of the statement: M-mode programs (the boot
pins); the havoc half is about valid runs (HAVOC-PROM open). -/
theorem coWR_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coWR O_coWR := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Program.Lit.coWR.text (fun h τ => RCoWR M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coWR_wrV M h _ hq)) (fun h s hs _ => coWR_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨hfin, ho⟩ := hO
  have hQf := qfull (R := RCoWR M) hQ
  have hW : ∀ h, WrV 8 (fun v => v = 1 ∨ v = 2) (memEvS (run.trace h)) := fun h => coWR_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg Litmus.Coherence.xI = some 0 := by rw [PromiseMach.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQf (k + 2)
  -- hart 0's store at `t0`, its load's source `s1` (a 2), and no write to `x` in `(s1, t0]`
  obtain ⟨s1, b1, t0, hr1, hb1, ht0, hin0, hord⟩ := qWR_out hwf (by decide) (hQf 0)
    (show run.obsLoad 0 0 = some 2 by rw [Logic.obsLoad_obsL]; exact ho)
  have hb2 : b1.toNat = 2 := by omega
  obtain ⟨k1, msg1, rfl, hm1, -, h1, a1, w1, hin1⟩ := src_st hpart hwf hW (by decide) himg hr1
    (fun h0 => by subst h0; simp at hb2)
  rw [hb2] at hin1
  have hk1 : k1 + 1 ≠ t0 := ts_ne hwf (by decide) (by decide) (by decide) (by decide) hin1 hin0
  -- the final value 1 is the top store's: hart 0's, so `t0 = |M|`
  obtain ⟨m0, hm0, hpa0, hd0⟩ := st_msg hwf hin0
  have hM : 0 < M.length := by have := (List.getElem?_eq_some_iff.1 hm0).1; omega
  obtain ⟨v, -, hv8, hval, hf, af, wf, hinf⟩ := final_x rfl hv hpart hwf hW (by decide) (by decide) hM
  have hv1 : v = 1 := hval.symm.trans hfin
  subst hv1
  have htop : M.length = t0 := by
    match hf, hinf with
    | 0, hinf => exact Logic.qWR_st_uniq (hQf 0) hinf rfl hin0 rfl
    | 1, hinf =>
      exact absurd (st_val (by decide) (by decide) (by decide) (Prod.mk.inj (Logic.qS_writer (hQf 1) hinf rfl)).1)
        (by decide)
    | k + 2, hinf => rw [hout (k + 2) (by omega)] at hinf; cases hinf
  have hk1M := (List.getElem?_eq_some_iff.1 hm1).1
  exact hord hnc (PromiseMach.writesIn_of (k := t0 - 1) hm0 (msg_cov hpa0 hd0 (by decide) (by decide)) (by omega)
    (by omega))

/-- **ROW 22, CoRW2: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoRW2`): at every reservation
policy `Pr`, over every valid run of the promise machine over the Sail emission of `Program.Lit.coRW2`, once both harts made all
their accesses, hart 1's load returned 0 (and `x` is 1 or 2 finally: some store is last) or 1 (and then `x` is 2: hart
1's store is above the source it read, hart 0's store, by COH) — never 2 (its own po-later store, above its source); and
no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call's `NoHavocRun`). Scope of the
statement: M-mode programs (the boot pins); the havoc half is about valid runs (HAVOC-PROM open). -/
theorem coRW2_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coRW2 O_coRW2 := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Program.Lit.coRW2.text (fun h τ => RCoRW2 M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRW2_wrV M h _ hq)) (fun h s hs _ => coRW2_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨hd0, hd1, hno⟩ := hO
  have hQf := qfull (R := RCoRW2 M) hQ
  have hW : ∀ h, WrV 4 (fun v => v = 1 ∨ v = 2) (memEvS (run.trace h)) := fun h => coRW2_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg Litmus.Coherence.xI = some 0 := by rw [PromiseMach.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQf (k + 2)
  obtain ⟨e0, hev0, ⟨ta, hta, rfl⟩⟩ := Logic.q1_full (hQf 0) ((doneL_trace 1 _).1 hd0)
  obtain ⟨e1, e2, hev1, ⟨ltvs, rfl, hl⟩, ⟨tb, htb, rfl⟩, hord⟩ := q2_full (hQf 1) ((doneL_trace 2 _).1 hd1)
  have hinA : (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5), some ta) ∈
      memEvS (run.trace 0) := by rw [hev0]; simp
  have hinL : (LLoad false false Litmus.Coherence.xI ltvs dX, none) ∈ memEvS (run.trace 1) := by rw [hev1]; simp
  have hinB : (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 7), some tb) ∈
      memEvS (run.trace 1) := by rw [hev1]; simp
  -- a fulfilled entry of hart 1 is its store
  have h1st : ∀ {v t : Nat} {a s : List Dsrc}, v < 256 →
      (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 v)) a s, some t) ∈ memEvS (run.trace 1) → v = 2 ∧ t = tb := by
    intro v t a s hv8 hin
    rw [hev1] at hin
    rcases List.mem_cons.1 hin with h' | h'
    · cases h'
    · rw [List.mem_singleton] at h'
      obtain ⟨hl', ht'⟩ := Prod.mk.inj h'
      exact ⟨st_val (by decide) hv8 (by decide) hl', Option.some.inj ht'⟩
  have hobs : obsL ((run.trace 1).map (·.1)) 0 = some (PromiseMach.obsOf ltvs) := by
    rw [obsL_mem, hev1]; simp [PromiseMach.loadsOf, PromiseMach.loadLikeTvs]
  -- the final value is the top store's, one of the two
  obtain ⟨m0, hm0, -⟩ := st_msg hwf hinA
  have hM : 0 < M.length := by have := (List.getElem?_eq_some_iff.1 hm0).1; omega
  obtain ⟨v, hV, hv8, hval, hf, af, wf, hinf⟩ := final_x rfl hv hpart hwf hW (by decide) (by decide) hM
  apply hno
  rcases ld_dom hwf hinL hl (by decide) (locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)) with h0 | h1 | h2
  · -- the load read the image's 0: `x` is the last store's 1 or 2
    refine .inl ⟨hobs.trans (congrArg some h0), ?_⟩
    rcases hV with rfl | rfl
    · exact .inr hval
    · exact .inl hval
  · -- the load read hart 0's 1, below hart 1's store (COH), which is therefore the last
    obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
    have hb : b.toNat = 1 := by have := PromiseMach.obsOf_b0 h1; simpa using this
    obtain ⟨k, -, rfl, -, -, h, a', w', hins⟩ := src_st hpart hwf hW (by decide) himg
      (PromiseMach.kit_read0 hwf (mem_of_memEvS hinL) rfl) (fun h0 => by subst h0; simp at hb)
    rw [hb] at hins
    have hka : k + 1 = ta := by
      match h, hins with
      | 0, hins => exact Logic.qS_uniq (hQf 0) hins rfl hinA rfl
      | 1, hins => exact absurd (h1st (by decide) hins).1 (by decide)
      | j + 2, hins => rw [hout (j + 2) (by omega)] at hins; cases hins
    have hlt : k + 1 < tb := hord hnc
    obtain ⟨mb, hmb, -⟩ := st_msg hwf hinB
    have hbM := (List.getElem?_eq_some_iff.1 hmb).1
    refine .inr ⟨hobs.trans (congrArg some h1), ?_⟩
    rw [hval]
    match hf, hinf with
    | 0, hinf => have := Logic.qS_uniq (hQf 0) hinf rfl hinA rfl; omega
    | 1, hinf => exact (h1st hv8 hinf).1
    | j + 2, hinf => rw [hout (j + 2) (by omega)] at hinf; cases hinf
  · -- the load cannot read its own po-later store's 2 (COH)
    exfalso
    obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
    have hb : b.toNat = 2 := by have := PromiseMach.obsOf_b0 h2; simpa using this
    obtain ⟨k, -, rfl, -, -, h, a', w', hins⟩ := src_st hpart hwf hW (by decide) himg
      (PromiseMach.kit_read0 hwf (mem_of_memEvS hinL) rfl) (fun h0 => by subst h0; simp at hb)
    rw [hb] at hins
    match h, hins with
    | 0, hins =>
      exact absurd (st_val (by decide) (by decide) (by decide) (Prod.mk.inj (Logic.qS_writer (hQf 0) hins rfl)).1)
        (by decide)
    | 1, hins =>
      have := (h1st (by decide) hins).2
      subst this
      exact Nat.lt_irrefl _ (hord hnc)
    | j + 2, hins => rw [hout (j + 2) (by omega)] at hins; cases hins

/-- **ROW 22, CoRR: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoRR`): at every reservation
policy `Pr`, over every valid run of the promise machine over the Sail emission of `Program.Lit.coRR`, once both harts made all
their accesses, `x` is 1 finally (the only store) and hart 1's two loads returned (0, 0), (0, 1) or (1, 1) (the value
domain of `x` is {0, 1}, and (1, 0) would read the image's 0 after hart 0's store: the coherence floor the first load
raised); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call's `NoHavocRun`).
Scope of the statement: M-mode programs (the boot pins); the havoc half is about valid runs (HAVOC-PROM open). -/
theorem coRR_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coRR O_coRR := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Program.Lit.coRR.text (fun h τ => RCoRR M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRR_wrV M h _ hq)) (fun h s hs _ => coRR_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨hd0, hd1, hno⟩ := hO
  have hQf := qfull (R := RCoRR M) hQ
  have hW : ∀ h, WrV 4 (· = 1) (memEvS (run.trace h)) := fun h => coRR_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg Litmus.Coherence.xI = some 0 := by rw [PromiseMach.validRun_img hv.1]; exact img_x0 rfl
  obtain ⟨e0, hev0, ⟨ta, hta, rfl⟩⟩ := Logic.q1_full (hQf 0) ((doneL_trace 1 _).1 hd0)
  obtain ⟨e1, e2, hev1, ⟨l0, rfl, hl0⟩, ⟨l1, rfl, hl1⟩, hord⟩ := q2_full (hQf 1) ((doneL_trace 2 _).1 hd1)
  have hinA : (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5), some ta) ∈
      memEvS (run.trace 0) := by rw [hev0]; simp
  have hin0 : (LLoad false false Litmus.Coherence.xI l0 dX, none) ∈ memEvS (run.trace 1) := by rw [hev1]; simp
  have hin1 : (LLoad false false Litmus.Coherence.xI l1 dX, none) ∈ memEvS (run.trace 1) := by rw [hev1]; simp
  have hob0 : obsL ((run.trace 1).map (·.1)) 0 = some (PromiseMach.obsOf l0) := by
    rw [obsL_mem, hev1]; simp [PromiseMach.loadsOf, PromiseMach.loadLikeTvs]
  have hob1 : obsL ((run.trace 1).map (·.1)) 1 = some (PromiseMach.obsOf l1) := by
    rw [obsL_mem, hev1]; simp [PromiseMach.loadsOf, PromiseMach.loadLikeTvs]
  -- `x` is 1 finally (the only store)
  obtain ⟨m0, hm0, -⟩ := st_msg hwf hinA
  have hM : 0 < M.length := by have := (List.getElem?_eq_some_iff.1 hm0).1; omega
  obtain ⟨v, hV, -, hval, -⟩ := final_x rfl hv hpart hwf hW (by decide) (by decide) hM
  apply hno
  refine ⟨hval.trans hV, ?_⟩
  have hD := locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)
  rcases ld_dom hwf hin0 hl0 (by decide) hD with a0 | a1 <;>
    rcases ld_dom hwf hin1 hl1 (by decide) hD with b0 | b1
  · exact .inl ⟨hob0.trans (congrArg some a0), .inl (hob1.trans (congrArg some b0))⟩
  · exact .inl ⟨hob0.trans (congrArg some a0), .inr (hob1.trans (congrArg some b1))⟩
  · -- (1, 0): the second load read the image's 0, below the first's source (hart 0's store)
    exfalso
    obtain ⟨⟨s0, c0⟩, r0, rfl⟩ := tvs_cons' hl0 (.inl rfl)
    obtain ⟨⟨s1, c1⟩, r1, rfl⟩ := tvs_cons' hl1 (.inl rfl)
    have hc0 : c0.toNat = 1 := by have := PromiseMach.obsOf_b0 a1; simpa using this
    have hc1 : c1.toNat = 0 := by have := PromiseMach.obsOf_b0 b0; simpa using this
    obtain ⟨k, msg, rfl, hm, hcov, -⟩ := src_st hpart hwf hW (by decide) himg
      (PromiseMach.kit_read0 hwf (mem_of_memEvS hin0) rfl) (fun h0 => by subst h0; simp at hc0)
    have hs1 := src_zero hpart hwf hW (fun v hv => by omega) (by decide)
      (PromiseMach.kit_read0 hwf (mem_of_memEvS hin1) rfl) hc1
    subst hs1
    exact hord hnc (show writesIn M Litmus.Coherence.xI 0 (k + 1) from PromiseMach.writesIn_of hm hcov (by omega) (by omega))
  · exact .inr ⟨hob0.trans (congrArg some a1), hob1.trans (congrArg some b1)⟩

/-- **ROW 22, CoRR2: FORBIDDEN END TO END ON SAIL** (SLR §2.3, four harts; RefTests `coRR2`): at every reservation
policy `Pr`, over every valid run of the promise machine over the Sail emission of `Program.Lit.coRR2`, the two readers cannot see
the two stores in opposite orders (each reader's second source is at or above its first: the coherence floor the first
load raised; the stores have one timestamp each); and no hart of a valid run is at a Sail error node (`NoHavoc`, from
the same adequacy call's `NoHavocRun`). Scope of the statement: M-mode programs (the boot pins); the havoc half is about
valid runs (HAVOC-PROM open). -/
theorem coRR2_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coRR2 O_coRR2 := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Program.Lit.coRR2.text (fun h τ => RCoRR2 M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | 3 => trivial | _ + 4 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRR2_wrV M h _ hq)) (fun h s hs _ => coRR2_wp M h s hs)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Program.text_start hs⟩
  obtain ⟨ha, hb, hc, hd⟩ := hO
  have hQf := qfull (R := RCoRR2 M) hQ
  have hW : ∀ h, WrV 4 (fun v => v = 1 ∨ v = 2) (memEvS (run.trace h)) := fun h => coRR2_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg Litmus.Coherence.xI = some 0 := by rw [PromiseMach.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 4 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩; exact hQf (k + 4)
  -- the store of the value `v ∈ {1, 2}` is hart `v - 1`'s
  have hwho : ∀ {h v t : Nat} {a s : List Dsrc}, (v = 1 ∨ v = 2) →
      (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 v)) a s, some t) ∈ memEvS (run.trace h) → h + 1 = v := by
    intro h v t a s hv12 hin
    have hv8 : v < 256 := by omega
    match h, hin with
    | 0, hin =>
      have := st_val (by decide) hv8 (by decide) (Prod.mk.inj (Logic.qS_writer (hQf 0) hin rfl)).1; omega
    | 1, hin =>
      have := st_val (by decide) hv8 (by decide) (Prod.mk.inj (Logic.qS_writer (hQf 1) hin rfl)).1; omega
    | 2, hin => exact absurd (PromiseMach.qRR_nots (hQf 2) hin) (by simp)
    | 3, hin => exact absurd (PromiseMach.qRR_nots (hQf 3) hin) (by simp)
    | k + 4, hin => rw [hout (k + 4) (by omega)] at hin; cases hin
  -- the source of a read `v ∈ {1, 2}`: a message writing `x`, the store of hart `v - 1`
  have hsrc : ∀ {s : Nat} {b : BitVec 8} {v : Nat}, PromiseMach.memByte run.cfg.pcImg M s Litmus.Coherence.xI = some b → b.toNat = v % 256 →
      (v = 1 ∨ v = 2) → ∃ msg, 0 < s ∧ M[s - 1]? = some msg ∧ (msg.byteAt Litmus.Coherence.xI).isSome = true ∧
        ∃ a w, (LStore false false Litmus.Coherence.xI (stBytes 4 (BitVec.ofNat 64 v)) a w, some s) ∈ memEvS (run.trace (v - 1)) := by
    intro s b v hr hbv hv12
    have hbv' : b.toNat = v := by omega
    obtain ⟨k, msg, rfl, hm, hcov, h, a, w, hin⟩ := src_st hpart hwf hW (by decide) himg hr
      (fun h0 => by subst h0; rcases hv12 with rfl | rfl <;> simp at hbv')
    rw [hbv'] at hin
    have hh := hwho hv12 hin
    obtain rfl : h = v - 1 := by omega
    exact ⟨msg, by omega, by simpa using hm, hcov, a, w, hin⟩
  obtain ⟨s0, s1, b0, b1, hr0, hv0, hr1, hv1, hord2⟩ := qRR_outS hwf (by decide) (hQf 2)
    (show run.obsLoad 2 0 = some 1 by rw [Logic.obsLoad_obsL]; exact ha)
    (show run.obsLoad 2 1 = some 2 by rw [Logic.obsLoad_obsL]; exact hb)
  obtain ⟨s2, s3, b2, b3, hr2, hv2, hr3, hv3, hord3⟩ := qRR_outS hwf (by decide) (hQf 3)
    (show run.obsLoad 3 0 = some 2 by rw [Logic.obsLoad_obsL]; exact hc)
    (show run.obsLoad 3 1 = some 1 by rw [Logic.obsLoad_obsL]; exact hd)
  obtain ⟨m0, hs0, hm0, hc0, a0, w0, hin0⟩ := hsrc hr0 hv0 (.inl rfl)
  obtain ⟨m1, hs1, hm1, hc1, a1, w1, hin1⟩ := hsrc hr1 hv1 (.inr rfl)
  obtain ⟨m2, hs2, hm2, hc2, a2, w2, hin2⟩ := hsrc hr2 hv2 (.inr rfl)
  obtain ⟨m3, hs3, hm3, hc3, a3, w3, hin3⟩ := hsrc hr3 hv3 (.inl rfl)
  have e03 : s0 = s3 := Logic.qS_uniq (hQf 0) hin0 rfl hin3 rfl
  have e12 : s1 = s2 := Logic.qS_uniq (hQf 1) hin1 rfl hin2 rfl
  have n01 : s0 ≠ s1 := ts_ne hwf (by decide) (by decide) (by decide) (by decide) hin0 hin1
  -- each reader's second source is at or above its first (no write to `x` in between)
  have l01 : s0 ≤ s1 := by
    refine Nat.le_of_not_lt fun hlt => hord2 hnc ?_
    exact PromiseMach.writesIn_of (k := s0 - 1) hm0 hc0 (by omega) (by omega)
  have l23 : s2 ≤ s3 := by
    refine Nat.le_of_not_lt fun hlt => hord3 hnc ?_
    exact PromiseMach.writesIn_of (k := s2 - 1) hm2 hc2 (by omega) (by omega)
  omega

/-- **ROW 21′, `w22F_forbidden`: 2+2W+fence.w.ws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`:
in every valid run in which both harts made their two memory entries, not both final values are 2; and no hart of
a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
theorem w22F_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr w22F O_w22F := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv RW22
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => lowSt_qWW (by decide) (by decide) ev hR
      | 1, hR => lowSt_qWW (by decide) (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWW w22F_wf M c hc (by decide) (r5 6) (r5 5) (r5 8) (r5 7) _ _ (pr := false) (sr := false)
          (xa := 0x80001000#64) (va := 2#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartWW w22F_wf M c hc (by decide) (r5 6) (r5 5) (r5 8) (r5 7) _ _ (pr := false) (sr := false)
          (xa := 0x80002000#64) (va := 2#64) (xb := 0x80001000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_w22F, doneL_trace] at hO
  obtain ⟨hd0, hd1, hfx, hfy⟩ := hO
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQ (k + 2)
  obtain ⟨t0x, t0y, h0x, h0xy, hin0x, ⟨m0x, hm0x, hpa0x, hd0x⟩, m0y, hm0y, hpa0y, hd0y⟩ :=
    w22_done hwf (hQ 0) hd0
  obtain ⟨t1y, t1x, h1y, h1yx, hin1y, ⟨m1y, hm1y, hpa1y, hd1y⟩, m1x, hm1x, hpa1x, hd1x⟩ :=
    w22_done hwf (hQ 1) hd1
  -- the final bytes at `x` and `y` are 2
  have hlx : lastByte w22F.img M lX = 2 := by
    have h := memVal_b0 (B := fun x : Nat => lastByte w22F.img M x) (a := 0x80001000) (n := 4) (by decide)
      (lastByte_lt _ _ _)
    rw [hfx] at h; exact h.symm
  have hly : lastByte w22F.img M lY = 2 := by
    have h := memVal_b0 (B := fun x : Nat => lastByte w22F.img M x) (a := 0x80002000) (n := 4) (by decide)
      (lastByte_lt _ _ _)
    rw [hfy] at h; exact h.symm
  -- the only message holding 2 at `x` is H0's first store, at `y` H1's first store
  have huniq : ∀ (a : Int) (h : Nat), (h = 0 ∧ a = lX ∨ h = 1 ∧ a = lY) → ∀ (t : Nat),
      (LStore false false a (stBytes 4 2) (ds 6) (ds 5), some t) ∈ memEvS (run.trace h) →
      ∀ (k : Nat) (m : PMsg), M[k]? = some m → (m.byteAt a).isSome = true →
        ((m.byteAt a).map BitVec.toNat).getD 0 = 2 → k = t - 1 := by
    intro a h ha t hin k m hm hc hv2
    obtain ⟨h', hh', e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
    match h', hh' with
    | 0, _ =>
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩
        · have := qWW_first (hQ 0) (by decide) he hin
          omega
        · obtain ⟨hpa, hd⟩ := lw_st hlw
          rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
      · rcases qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
        · rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
        · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hv2; cases hv2
    | 1, _ =>
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases qWW_writer (hQ 1) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
        · rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
        · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hv2; cases hv2
      · rcases qWW_writer (hQ 1) he het with rfl | ⟨rfl, _⟩
        · have := qWW_first (hQ 1) (by decide) he hin
          omega
        · obtain ⟨hpa, hd⟩ := lw_st hlw
          rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
  have hx := last_order hlx (by rw [img_low _ rfl (by decide)]; decide) hm1x
    (by rw [PromiseMach.byteAt_pd hpa1x hd1x]; decide) (by rw [PromiseMach.byteAt_pd hpa1x hd1x]; decide)
    (huniq lX 0 (.inl ⟨rfl, rfl⟩) t0x hin0x)
  have hy := last_order hly (by rw [img_low _ rfl (by decide)]; decide) hm0y
    (by rw [PromiseMach.byteAt_pd hpa0y hd0y]; decide) (by rw [PromiseMach.byteAt_pd hpa0y hd0y]; decide)
    (huniq lY 1 (.inr ⟨rfl, rfl⟩) t1y hin1y)
  omega

/-- **ROW 57, `coh_forbidden`: COH is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `coh`,
Promising'17; herd `exists (0:x10=2 /\ 1:x10=1)`): `sw 1,(x); lw a,(x)` ‖ `sw 2,(x); lw b,(x)`: each load sees no write
between its source and its own store (COH), so hart 0 reading 2 puts hart 1's store above hart 0's and hart 1 reading 1
the converse (`coh_side` twice); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope
of the statement: M-mode programs (the boot pins). -/
theorem coh_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coh Litmus.O_coh := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RCoh M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => Hart.lowSt_qWR (by decide) ev hR
      | 1, hR => Hart.lowSt_qWR (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact Hart.lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartCoh Program.Lit.coh_wf M c hc (by decide) (ax := 0x80001000#64) (imm := 1) rfl
          (by rw [file_gpr, hc]; decide) kaX (fun _ => rfl)
      | 1, _, hc =>
        exact hartCoh Program.Lit.coh_wf M c hc (by decide) (ax := 0x80001000#64) (imm := 2) rfl
          (by rw [file_gpr, hc]; decide) kaX (fun _ => rfl)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_coh, ← Logic.obsLoad_obsL] at hO
  have hx0 : run.cfg.pcImg lX = some 0 := by
    have := img0 (Pg := Program.Lit.coh) rfl hv lX (.inl rfl) 0 (by decide); simpa using this
  have hnot01 : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2)
  obtain ⟨t0, t1, hin0, hin1, h01⟩ := coh_side hpart hwf hnc (hQ 0) (hQ 1) hnot01 hx0 (by decide) hO.1
    (by decide) (fun c hc => by simp [stBytes, Weak.Emit.wbytes] at hc; subst hc; decide)
  obtain ⟨t1', t0', hin1', hin0', h10⟩ := coh_side hpart hwf hnc (hQ 1) (hQ 0)
    (fun h h1 h0 => hnot01 h h0 h1) hx0 (by decide) hO.2
    (by decide) (fun c hc => by simp [stBytes, Weak.Emit.wbytes] at hc; subst hc; decide)
  have e0 := Logic.qWR_st_uniq (hQ 0) hin0 rfl hin0' rfl
  have e1 := Logic.qWR_st_uniq (hQ 1) hin1 rfl hin1' rfl
  omega

/-- **ROW 52, `wsub_forbidden`: write subsumption is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(RefTests `wsub`, mm-explanatory.adoc:1724–1755; herd `exists (1:x10=1 /\ x=3)`): H0 `li t1,3; li t2,1; sw t1,(x); fence
w,w; sw t2,(y)` ‖ H1 `li t3,2; lw a0,(y); sw a0,(x); sw t3,(x)`: hart 1 reading 1 from `y` puts hart 0's store of 3
below the fence's store of 1, below hart 1's copy to `x` (its data dependency), so the 3 is not the last write to `x`
(`last_order`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
theorem wsub_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.wsub Litmus.O_wsub := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RWsub M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_of (Hart.lowSt_qWW (by decide) (by decide) ev hR)
      | 1, hR => lowW_qWsub1 ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWsub0 Program.Lit.wsub_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl) (fun _ => rfl)
      | 1, _, hc =>
        exact hartWsub1 Program.Lit.wsub_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  obtain ⟨ho1, hd1, hmv⟩ := hO
  have h0 := img0 (Pg := Program.Lit.wsub) rfl hv
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩; exact hQ (n + 2)
  -- hart 1's three entries; its load read 1 at `y`
  obtain ⟨e0, e1, e2, hev, ⟨tvs, rfl, hl⟩, ⟨⟨t1, ht1, rfl⟩, hord1⟩, ⟨t2, ht2, rfl⟩⟩ :=
    Logic.q3_full (hQ 1) ((Logic.doneL_trace 3 _).1 hd1)
  obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs4 hl
  rw [← Logic.obsLoad_obsL, obsLoad_memEvS, hev] at ho1
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq] at ho1
  have hb1 : b.toNat = 1 := by have := PromiseMach.obsOf_b0 ho1; simpa using this
  have hr : PromiseMach.memByte run.cfg.pcImg M s lY = some b := kit_read0 hwf
    (mem_of_memEvS (e := (LLoad false false lY ((s, b) :: r) (ds 9), none)) (by rw [hev]; simp)) rfl
  -- hart 1's writes hold no byte of `y`, and their byte at `x` is `b` (= 1) or 2, not 3
  have h1w : ∀ e ∈ memEvS (run.trace 1), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt lY = none ∧ ∃ c : BitVec 8, m.byteAt lX = some c ∧ c.toNat ≠ 3 := by
    intro e he t ht m hlw
    rw [hev] at he
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
      refine ⟨PromiseMach.byteAt_none_of hpa hda ?_, b, PromiseMach.byteAt_some_of hpa hda (by simp [tvsOf, readsOf, labelReads]),
        by omega⟩
      rw [if_pos (by decide)]
      exact List.getElem?_eq_none (by simp only [List.length_map, tvsOf, readsOf, labelReads]; rw [hl]; decide)
    · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
      exact ⟨PromiseMach.byteAt_none_of hpa hda (by decide), 2#8, PromiseMach.byteAt_some_of hpa hda (by decide), by decide⟩
  -- the writer of `s` is hart 0's store to `y`, above hart 0's store of 3 to `x`
  obtain ⟨tx, htx, hinx, hlt⟩ : ∃ tx, 0 < tx ∧
      (LStore false false lX (stBytes 4 3#64) (ds 8) (ds 6), some tx) ∈ memEvS (run.trace 0) ∧ tx < s := by
    obtain ⟨h', e, he, het, m, hlw, hbm⟩ := writer_of hpart hwf hr (by simpa using h0 lY (.inr rfl) 0 (by decide))
      (fun e => by rw [e] at hb1; cases hb1)
    rcases (show h' = 0 ∨ h' = 1 ∨ 2 ≤ h' by omega) with rfl | rfl | h2
    · rcases PromiseMach.qWW_writer (hQ 0) he het with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
      · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
        rw [PromiseMach.byteAt_none_of hpa hda (by decide)] at hbm; cases hbm
      · exact ⟨t0, ht0, hin, hlt⟩
    · rw [(h1w e he _ het m hlw).1] at hbm; cases hbm
    · rw [hout _ h2] at he; cases he
  have hst1 : s < t1 := hord1 hnc (s, b) (by simp [tvsOf, readsOf, labelReads])
  -- the final byte of `x` is 3: the last writer is hart 0's store of 3, above hart 1's copy
  have hlast : lastByte Program.Lit.wsub.img M lX = 3 := by
    have := Logic.memVal_b0 (B := fun x => lastByte Program.Lit.wsub.img M x) (a := Program.locX) (n := 4) (by decide)
      (Logic.lastByte_lt _ _ _)
    rw [hmv] at this
    exact this.symm
  have himg : Program.Lit.wsub.img lX = some 0 := by
    rw [← PromiseMach.validRun_img hv.1]; simpa using h0 lX (.inl rfl) 0 (by decide)
  have hin1 : (LStore false false lX (((s, b) :: r).map Prod.snd) (ds 8) (ds 10), some t1) ∈
      memEvS (run.trace 1) := by rw [hev]; simp [tvsOf, readsOf, labelReads]
  obtain ⟨m1, hm1, hpa1, hd1'⟩ := st_msg hwf hin1
  obtain ⟨c1, hc1, hc13⟩ := (h1w _ hin1 _ rfl m1 (by rw [hpa1, hd1']; rfl)).2
  have := Logic.last_order hlast (by rw [himg]; decide) hm1 (by rw [hc1]; rfl)
    (by rw [hc1]; exact hc13) (j := tx - 1) (fun k m hm hs hv3 => by
      obtain ⟨h', hh', e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
      rcases (show h' = 0 ∨ h' = 1 by omega) with rfl | rfl
      · rcases PromiseMach.qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩
        · have := Logic.qWW_first (hQ 0) (by decide) he hinx; omega
        · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
          rw [PromiseMach.byteAt_none_of hpa hda (by decide)] at hs; cases hs
      · obtain ⟨c, hc, hc3⟩ := (h1w e he _ het m hlw).2
        rw [hc] at hv3; exact absurd hv3 hc3)
  omega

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

/-- **`wsub_rvwmo`**: wsub is forbidden by the RVWMO spec over Sail streams (`wsub_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem wsub_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr wsub O_wsub :=
  refForbidden_of (wsub_forbidden Pr) wsub_eraseInv fun _ _ hE =>
    inScope_of_scope wsub_wf (pinsOf wsub) (by decide +kernel) hE

/-- **`coh_rvwmo`**: coh is forbidden by the RVWMO spec over Sail streams (`coh_forbidden`, `refForbidden_of`; scope:
`inScope_of_scope` with `pinsOf`). Scope: `InScope` (no FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) is PROVED for every
RVWMO execution of the program (`inScope_of_scope`); the remaining restriction, fetch-image-only, is built into
`RvwmoExec`. -/
theorem coh_rvwmo (Pr : BitVec 64 → Bool) : RefForbidden Pr Program.Lit.coh O_coh :=
  refForbidden_of (coh_forbidden Pr) coh_eraseInv fun _ _ hE =>
    inScope_of_scope Lit.coh_wf (pinsOf Program.Lit.coh) (by decide +kernel) hE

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

theorem wsub_exec (Pr : BitVec 64 → Bool) : ExecRan Pr wsub :=
  exec_ran wsub_wf [[z, z, z, z, z, z], [z, ans 1, z, z, z]] [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)] (by kernel_rfl)

theorem wsub_mach (Pr : BitVec 64 → Bool) : MachRan Pr wsub := mach_ran (wsub_exec Pr)

theorem coh_exec (Pr : BitVec 64 → Bool) : ExecRan Pr Lit.coh :=
  exec_ran Lit.coh_wf [[z, z, ans 1, z], [z, z, ans 2, z]] [(0, 0), (0, 1), (1, 0), (1, 1)] (by kernel_rfl)

theorem coh_mach (Pr : BitVec 64 → Bool) : MachRan Pr Program.Lit.coh := mach_ran (coh_exec Pr)

end Weak.Litmus
