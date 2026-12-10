/-
Weak/Litmus: **`mpFF_forbidden` — MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL, through the one base logic**.

The program is `Program.Lit.mpFF` (Program/Litmus.lean: the model's own instructions, encoded by `enc`,
at physical RAM addresses, `x = locX`, `y = locY`): hart 0 `sw x5,0(x6); fence w,w; sw x5,0(x7); j .`, hart 1
`lw x5,0(x6); fence r,rw; lw x7,0(x8); j .`.  Each instruction's class lemma is applied at its encoding (Program/Encode.lean's
`enc_<class>U`), its `KPre` from the program (`kpreT`, Program/Program.lean `kpreP`).
* Hart 0 proves `qWW` of its memory entries (PromiseMach/TraceKit.lean): a prefix of `st x 1 @tx; st y 1 @ty` with `tx < ty`
  (store post `vwOld ≥ tx`, `fence w,w` `vwNew ≥ vwOld`, EXT of the second store).
* Hart 1 proves `qRR` (PromiseMach/TraceKit.lean): a prefix of `ld y @s0; ld x @s1` with (no CMO ⇒) no write to `x` in
  `(s1, s0]` (load post `vrOld ≥ s0`, `fence r,rw` `vrNew ≥ vrOld`, the second load's `loadOk` at `ldPre ≥ vrNew`).
* The verdict: `sail_adequacy_textF` (both harts' writes are outside the text), then the full stack's
  program-agnostic `mp_core` (PromiseMach/TraceKit.lean) on the exports.
* Its form: `mpFF_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.mpFF O_mpFF`
  at every reservation policy `Pr`; the `NoHavoc` half from the logic, through the same `sail_adequacy_textF`
  call (its `NoHavocRun` export, given a text byte, `Program.text_start`) and `SailForbidden.intro`: the hart wp is false
  at an error node unless the hart's invariant is already vacuous there, and in a valid run of a row's program no
  started hart is doomed.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavoc` half is about VALID
runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question; Logic/Verdict.lean); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Spec.InScope`), proved for every `<row>_rvwmo`
program in Litmus/<Phenomenon>.lean.
The verdict theorem `mpFF_forbidden` is in Litmus/MessagePassing.lean (the rows by phenomenon); this module holds its
outcome and the lemmas its proof uses.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Logic.View
import Weak.Instr.Cover

namespace Weak.Litmus

open Weak.Emit Weak.Logic Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv qWW qRR q2 isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW_writer
    qRR_nots mp_core byteAt_none_of byteAt_some_of write_msg validRun_img writesIn_mono)
open Weak.Emit (bndClean bndClean_none)
open Weak.Instr (memA stBytes fenceLs)
open Weak.Program (Program enc enc_storeU enc_loadU enc_fenceU codeBase file_pc file_gpr file_agree start_get
    text_data img_mem)
open Weak.Logic (obsL SailForbidden EraseInv)
open Weak.Program.Lit (mpFF mpFF_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The binary and the invariants -/

/-- The data (`x = locX`) and flag (`y = locY`). -/
abbrev xM : Int := 0x80001000
abbrev yM : Int := 0x80002000

/-- Hart 0's invariant: `st x 1; st y 1` with increasing timestamps. -/
abbrev R0 : Trace → Prop := qWW xM yM (stBytes 4 1) (stBytes 4 1) [.DReg 6] [.DReg 5] [.DReg 7] [.DReg 5]

/-- Hart 1's invariant: `ld y; ld x`, no write to `x` between. -/
abbrev R1 (M : List PMsg) : Trace → Prop := qRR M yM xM 4 [.DReg 6] [.DReg 8]

/-! ## 2. Hart 0 -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

theorem f00_pc {c : CPU} (hc : c.val = 0) : mpFF.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
theorem f00_x5 {c : CPU} (hc : c.val = 0) : uxaXget (mpFF.file c) (r5 5) = 1#64 := by rw [file_gpr, hc]; decide
theorem f00_x6 {c : CPU} (hc : c.val = 0) : uxaXget (mpFF.file c) (r5 6) = 0x80001000#64 := by
  rw [file_gpr, hc]; decide
theorem f00_x7 {c : CPU} (hc : c.val = 0) : uxaXget (mpFF.file c) (r5 7) = 0x80002000#64 := by
  rw [file_gpr, hc]; decide

/-- **The writer in the logic**: `sw x5,0(x6); fence w,w; sw x5,0(x7); j .` proves `qWW x y`. -/
theorem mp_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} Logic.wp Pr mpFF.img M 0 (ΨR mpFF.txt R0) (hartInit c (mpFF.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have he0 := enc_storeU (r5 6) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 1#4 1#4
  have he2 := enc_storeU (r5 7) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  -- `sw x5,0(x6)`
  have hlab0 : stLab (mpFF.file c) 4 (BitVec.ofInt 12 0) (r5 5) (r5 6) =
      LStore false false xM (stBytes 4 1) [.DReg 6] [.DReg 5] := by
    simp only [stLab, memA, f00_x6 hc, f00_x5 hc]; decide
  iapply (wp_sw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mpFF_wf (h := 0) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [f00_pc hc]; decide))
    (by unfold Instr.KAddr; rw [memA, f00_x6 hc]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0] at hev1
  have hpc1' : g1 .PC = 0x80400004#64 := by rw [hpc1, f00_pc hc]; rfl
  -- `fence w,w`
  iapply (wp_fence (pred := 1#4) (succ := 1#4) hcl1 he1 (by decide)
    (kpreT mpFF_wf (h := 0) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80400008#64 := by rw [hpc2, hpc1']; rfl
  have h5 : uxaXget g2 (r5 5) = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, f00_x5 hc]
  have h7 : uxaXget g2 (r5 7) = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, f00_x7 hc]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) (r5 5) (r5 7) =
      LStore false false yM (stBytes 4 1) [.DReg 7] [.DReg 5] := by
    simp only [stLab, memA, h7, h5]; decide
  -- the order fact: `tx` is below the store floor after the fence
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, show fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw x5,0(x7)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT mpFF_wf (h := 0) (k := 2) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold Instr.KAddr; rw [memA, h7]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab1, hev2, hev1]
      have hext := hst.2.2
      have h1 := Nat.lt_of_le_of_lt (PromiseMach.stPreA_ge _ false false _ _).2.2.2.1 hext
      rw [(fr_v ..).2.2.2.2.1] at h1
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ts, by omega, rfl⟩, by simp only [tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  -- `j .` forever
  iapply (wp_spin (pc := 0x8040000c#64) (by decide) (by decide) (by decide)
    (txt_word mpFF_wf (h := 0) (k := 3) (by decide) rfl Program.enc_jSelf'))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

/-! ## 3. Hart 1 -/

theorem f01_pc {c : CPU} (hc : c.val = 1) : mpFF.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
theorem f01_x6 {c : CPU} (hc : c.val = 1) : uxaXget (mpFF.file c) (r5 6) = 0x80002000#64 := by
  rw [file_gpr, hc]; decide
theorem f01_x8 {c : CPU} (hc : c.val = 1) : uxaXget (mpFF.file c) (r5 8) = 0x80001000#64 := by
  rw [file_gpr, hc]; decide

/-- **The reader in the logic**: `lw x5,0(x6); fence r,rw; lw x7,0(x8); j .` proves `qRR M y x`. -/
theorem mp_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} Logic.wp Pr mpFF.img M 1 (ΨR mpFF.txt (R1 M)) (hartInit c (mpFF.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have he0 := enc_loadU (r5 6) (r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 2#4 3#4
  have he2 := enc_loadU (r5 8) (r5 7) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have ha0 : paZ (uxaXget (mpFF.file c) (r5 6) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = yM := by
    rw [f01_x6 hc]; rfl
  -- `lw x5,0(x6)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mpFF_wf (h := 1) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [f01_pc hc]; decide))
    (by unfold Instr.KAddr; rw [f01_x6 hc]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = 0x80410004#64 := by rw [hpc1, f01_pc hc]; rfl
  -- `fence r,rw`
  iapply (wp_fence (pred := 2#4) (succ := 3#4) hcl1 he1 (by decide)
    (kpreT mpFF_wf (h := 1) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80410008#64 := by rw [hpc2, hpc1']; rfl
  have h8 : uxaXget g2 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (Walk.wrX f (r5 5) v) (r5 8) = uxaXget f (r5 8) from fun f v => rfl, f01_x8 hc]
  have ha1 : paZ (uxaXget g2 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xM := by rw [h8]; rfl
  -- the order fact: byte 0 of the first answer is below the load floor after the fence
  have hfw : ∀ {s b r}, ltvs0 = (s, b) :: r → noCmo M → s ≤ ws2.wVrNew := by
    intro s b r e hnc
    rw [hws2, show fenceLs 2#4 3#4 = [LFence true false true true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceR _ [LCtrl []] (tickL tick2) false true)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    subst e
    exact ld_b0 (w := ⟨Pr, mpFF.img, M, 1⟩) hnc hld0 rfl
  -- `lw x7,0(x8)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT mpFF_wf (h := 1) (k := 2) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold Instr.KAddr; rw [h8]; decide)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, ha1, hev2, hev1]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨ltvs, rfl, hl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s0, b0⟩, r0, e0⟩ : ∃ tv r, ltvs0 = tv :: r := by
        cases ltvs0 with
        | nil => have := hans0.1; simp at this
        | cons tv r => exact ⟨tv, r, rfl⟩
      obtain ⟨⟨s1, b1⟩, r1, rfl⟩ : ∃ tv r, ltvs = tv :: r := by
        cases ltvs with
        | nil => simp at hl
        | cons tv r => exact ⟨tv, r, rfl⟩
      rw [e0]
      have := (ld_win (w := ⟨Pr, mpFF.img, M, 1⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hfw e0 hnc)).2
      rw [ha1] at this
      exact this))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs1 %vi1 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  -- `j .` forever
  iapply (wp_spin (pc := 0x8041000c#64) (by decide) (by decide) (by decide)
    (txt_word mpFF_wf (h := 1) (k := 3) (by decide) rfl Program.enc_jSelf'))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

end harts

/-! ## 4. The verdict -/

/-- Ψ of mpFF (unguarded): the writer, the reader, nothing for other indices. -/
def QsMPS (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => R0 (memEvS τ)
  | 1 => fun τ => R1 M (memEvS τ)
  | _ => fun τ => memEvS τ = []

theorem stX_off : wrOff mpFF.text (LStore false false xM (stBytes 4 1) [.DReg 6] [.DReg 5]) ∧
    wrOff mpFF.text (LStore false false yM (stBytes 4 1) [.DReg 7] [.DReg 5]) := by
  refine ⟨fun b d hlw j hj => ?_, fun b d hlw j hj => ?_⟩ <;>
  · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl⟩ := hlw
    have h4 : (stBytes 4 1).length = 4 := rfl
    rw [h4] at hj
    exact text_data _ (by simp only [codeBase, xM, yM]; omega)

/-- **`O_mpFF`**: hart 1's flag load returns 1 and its data load 0. -/
def O_mpFF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem mpFF_eraseInv : EraseInv O_mpFF := EraseInv.of_self fun T B => by simp [O_mpFF]

end Weak.Litmus
