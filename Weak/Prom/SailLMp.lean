/-
Weak/Prom: **S-2 P4, `sail_mpFF` — MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL, through the one base
logic** (plan `S2_plan.md` rev 3, P4: "`sail_mpFF` (through the logic — replacing the spike's direct proof)"; Mini's
template: Weak/Mini/LitMpFF.lean `mini_lit_mpFF`).

The program is Mini's `mpFFP` (LitMpFF.lean:31) as a Sail binary (P1, SailLProg.lean: `imgF`, `psF`, locations
`0x1000`, `0x2000` relocated to RAM): hart 0 `sw x5,0(x6); fence w,w; sw x5,0(x7); j .`, hart 1 `lw x5,0(x6);
fence r,rw; lw x7,0(x8); j .`.
* Hart 0 proves `qWW` of its memory entries (CoreLitH.lean:36): a prefix of `st x 1 @tx; st y 1 @ty` with `tx < ty`
  (store post `vwOld ≥ tx`, `fence w,w` `vwNew ≥ vwOld`, EXT of the second store).
* Hart 1 proves `qRR` (CoreLitH.lean:40): a prefix of `ld y @s0; ld x @s1` with (no CMO ⇒) no write to `x` in
  `(s1, s0]` (load post `vrOld ≥ s0`, `fence r,rw` `vrNew ≥ vrOld`, the second load's `loadOk` at `ldPre ≥ vrNew`).
* The verdict: `sail_adequacy_text` (both harts' writes are outside the text), then the full stack's
  program-agnostic `mp_core` (CoreLitMP.lean:39) on the exports.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLView

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv qWW qRR q2 isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW_writer
  qRR_nots mp_core byteAt_none_of byteAt_some_of write_msg validRun_img writesIn_mono)
open Weak.Prom.Mach (toBytes)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailK (memA fence_ww fence_r_rw)
open Weak.Prom.SailS0b (lwEnc)
open Weak.Mini.Logic (mpFFP)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The binary and the invariants -/

/-- The test's locations. -/
def locsMP : List Nat := [0x1000, 0x2000]

/-- The relocated data (`x`) and flag (`y`). -/
abbrev xM : Int := 0x80001000
abbrev yM : Int := 0x80002000

/-- Hart 0's invariant: `st x 1; st y 1` with increasing timestamps. -/
abbrev R0 : Trace → Prop := qWW xM yM (toBytes 1 4) (toBytes 1 4) [.DReg 6] [.DReg 5] [.DReg 7] [.DReg 5]

/-- Hart 1's invariant: `ld y; ld x`, no write to `x` between. -/
abbrev R1 (M : List PMsg) : Trace → Prop := qRR M yM xM 4 [.DReg 6] [.DReg 8]

/-! ## 2. Hart 0 -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

theorem f00_pc : regsF mpFFP locsMP 0 .PC = 0x80400000#64 := by rw [regsF_pc]; rfl
theorem f00_x5 : uxaXget (regsF mpFFP locsMP 0) 5 = 1#64 := by rw [regsF_gpr]; rfl
theorem f00_x6 : uxaXget (regsF mpFFP locsMP 0) 6 = 0x80001000#64 := by rw [regsF_gpr]; rfl
theorem f00_x7 : uxaXget (regsF mpFFP locsMP 0) 7 = 0x80002000#64 := by rw [regsF_gpr]; rfl

/-- **The writer in the logic**: `sw x5,0(x6); fence w,w; sw x5,0(x7); j .` proves `qWW x y`. -/
theorem mp_h0 (M : List PMsg) (cpu : CPU) :
    ⊢@{IProp GF} wp (imgF mpFFP locsMP) M 0 (ΨR (txF mpFFP locsMP) R0) (hartInit cpu (regsF mpFFP locsMP 0)) := by
  unfold wp hartInit
  iintro %γ Hst
  -- `sw x5,0(x6)`
  have hlab0 : stLab (regsF mpFFP locsMP 0) 4 0 5 6 = LStore false false xM (toBytes 1 4) [.DReg 6] [.DReg 5] := by
    simp only [stLab, memA, f00_x6, f00_x5]; decide
  iapply (wp_sw (imm := 0) (rs2 := 5) (rs1 := 6) (ws := psInit) (τ := []) bndClean_none
    (kpre (regsF_agree _ _ _) f00_pc (by decide)) (by unfold SailK.KAddr; rw [memA, f00_x6]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0] at hev1
  have hpc1' : g1 .PC = 0x80400004#64 := by rw [hpc1, f00_pc]; rfl
  -- `fence w,w`
  iapply (wp_fence (pr := false) (pw := true) (sr := false) (sw := true) hcl1
    (fun tick' la => fence_ww _ _ tick' la g1 0 0 0 0 (kpre hag1 hpc1' (by decide))))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80400008#64 := by rw [hpc2, hpc1']; rfl
  have h5 : uxaXget g2 5 = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, f00_x5]
  have h7 : uxaXget g2 7 = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, f00_x7]
  have hlab1 : stLab g2 4 0 5 7 = LStore false false yM (toBytes 1 4) [.DReg 7] [.DReg 5] := by
    simp only [stLab, memA, h7, h5]; decide
  -- the order fact: `tx` is below the store floor after the fence
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw x5,0(x7)`
  iapply (wp_sw (imm := 0) (rs2 := 5) (rs1 := 7) (ws := ws2) (τ := tr2) hcl2 (kpre hag2 hpc2' (by decide))
    (by unfold SailK.KAddr; rw [memA, h7]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab1, hev2, hev1]
      have hext := hst.2.2
      have h1 := Nat.lt_of_le_of_lt (PF.stPreA_ge _ false false _ _).2.2.2.1 hext
      rw [(fr_v ..).2.2.2.2.1] at h1
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ts, by omega, rfl⟩, by simp only [tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  -- `j .` forever
  iapply (wp_spin (pc := 0x8040000c#64) (by decide) (by decide) (by decide) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

/-! ## 3. Hart 1 -/

theorem f01_pc : regsF mpFFP locsMP 1 .PC = 0x80410000#64 := by rw [regsF_pc]; rfl
theorem f01_x6 : uxaXget (regsF mpFFP locsMP 1) 6 = 0x80002000#64 := by rw [regsF_gpr]; rfl
theorem f01_x8 : uxaXget (regsF mpFFP locsMP 1) 8 = 0x80001000#64 := by rw [regsF_gpr]; rfl

/-- **The reader in the logic**: `lw x5,0(x6); fence r,rw; lw x7,0(x8); j .` proves `qRR M y x`. -/
theorem mp_h1 (M : List PMsg) (cpu : CPU) :
    ⊢@{IProp GF} wp (imgF mpFFP locsMP) M 1 (ΨR (txF mpFFP locsMP) (R1 M)) (hartInit cpu (regsF mpFFP locsMP 1)) := by
  unfold wp hartInit
  iintro %γ Hst
  have ha0 : paZ (uxaXget (regsF mpFFP locsMP 1) 6 + BitVec.signExtend 64 (0 : BitVec 12)) = yM := by
    rw [f01_x6]; rfl
  -- `lw x5,0(x6)`
  iapply (wp_lw (imm := 0) (rs1 := 6) (rd := 5) (ws := psInit) (τ := []) bndClean_none
    (kpre (regsF_agree _ _ _) f01_pc (by decide)) (by unfold SailK.KAddr; rw [f01_x6]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = 0x80410004#64 := by rw [hpc1, f01_pc]; rfl
  -- `fence r,rw`
  iapply (wp_fence (pr := true) (pw := false) (sr := true) (sw := true) hcl1
    (fun tick' la => fence_r_rw _ _ tick' la g1 0 0 0 0 (kpre hag1 hpc1' (by decide))))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80410008#64 := by rw [hpc2, hpc1']; rfl
  have h8 : uxaXget g2 8 = 0x80001000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (SailS0b.wrX f 5 v) 8 =
      uxaXget f 8 from fun f v => rfl, f01_x8]
  have ha1 : paZ (uxaXget g2 8 + BitVec.signExtend 64 (0 : BitVec 12)) = xM := by rw [h8]; rfl
  -- the order fact: byte 0 of the first answer is below the load floor after the fence
  have hfw : ∀ {s b r}, ltvs0 = (s, b) :: r → noCmo M → s ≤ ws2.wVrNew := by
    intro s b r e hnc
    rw [hws2]
    refine Nat.le_trans ?_ (qWs_fenceR _ [LCtrl []] (tickL tick2) false true)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    subst e
    exact ld_b0 (w := ⟨imgF mpFFP locsMP, M, 1⟩) hnc hld0 rfl
  -- `lw x7,0(x8)`
  iapply (wp_lw (imm := 0) (rs1 := 8) (rd := 7) (ws := ws2) (τ := tr2) hcl2 (kpre hag2 hpc2' (by decide))
    (by unfold SailK.KAddr; rw [h8]; decide)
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
      have := (ld_win (w := ⟨imgF mpFFP locsMP, M, 1⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hfw e0 hnc)).2
      rw [ha1] at this
      exact this))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs1 %vi1 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  -- `j .` forever
  iapply (wp_spin (pc := 0x8041000c#64) (by decide) (by decide) (by decide) (by decide))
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

theorem stX_off : wrOff (textT mpFFP) (LStore false false xM (toBytes 1 4) [.DReg 6] [.DReg 5]) ∧
    wrOff (textT mpFFP) (LStore false false yM (toBytes 1 4) [.DReg 7] [.DReg 5]) := by
  refine ⟨fun b d hlw j hj => ?_, fun b d hlw j hj => ?_⟩ <;>
  · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl⟩ := hlw
    have h4 : (toBytes 1 4).length = 4 := rfl
    rw [h4] at hj
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide

/-- **`sail_mpFF`** (VETTED, plan P4/P5): MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL, proved through the
one base logic.  Over every initial device fabric, every final memory and every valid run of machine v2 over the
real Sail emission `pstepV2` of Mini's `mpFFP` as a binary (`imgF`, `psF`, P1): not (hart 1's flag load returned 1
and its data load returned 0).  No premise. -/
theorem sail_mpFF : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 (imgF mpFFP locsMP) d0 (psF mpFFP locsMP) M run →
    ¬ (run.obsLoad 1 0 = some 1 ∧ run.obsLoad 1 1 = some 0) := by
  rintro d0 M run hv ⟨ho0, ho1⟩
  have hQT : ∀ h τ, QsMPS M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff (textT mpFFP) e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact wrOff_of (R := R0) (fun ev hR e he hs => by
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
        rcases qWW_writer hR he ht with rfl | ⟨rfl, _⟩
        · exact stX_off.1
        · exact stX_off.2) hq
    | 1, hq => exact wrOff_of (R := R1 M) (fun ev hR e he hs => by rw [qRR_nots hR he] at hs; cases hs) hq
    | n + 2, hq => exact wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq
  obtain ⟨hQ, hpart, _, hwf⟩ := sail_adequacy_text (hlc := HasLC.hasLC) (GF := sailGF) hv (textT mpFFP) (QsMPS M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := psF_get hs
      match h, hlt, hc with
      | 0, _, _ => exact mp_h0 M c
      | 1, _, _ => exact mp_h1 M c
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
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
  refine mp_core hnc (by decide) (by decide) hr0 ?_ hr1 ?_ hord ?_ ?_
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

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_mpFF
