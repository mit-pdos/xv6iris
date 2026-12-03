/-
Weak/Prom: **S-2 P4, `sail_lbdd` — LB+data+data is FORBIDDEN END TO END ON SAIL, through the one base logic**
(plan `S2_plan.md` rev 3, P4; the template was Mini's `mini_lit_lbdd`, on the jj bookmark `weak-archive`).

The program is `Prog.Lit.lbdd` (SLitmus.lean; the model's own instructions, encoded by `enc`): hart 0
`lw x5,0(x6); sw x5,0(x8); j .` with `x6 = x`, `x8 = y`; hart 1 the same with the addresses swapped (`x`, `y` =
`locX`, `locY`, physical RAM).  Each instruction's class lemma is applied at its encoding (SEnc.lean's
`enc_<class>U`), its `KPre` from the program (`kpreT`, SProg.lean `kpreP`).
* Each hart proves `qLB M x y` of its memory entries: a prefix of `ld x @t; st y @ts` with (no CMO ⇒) `t < ts` (the
  load's register write `x5 := [DLdRes]` carries the load's view `≥ t` (X4, rule 10's data dependency), the store's
  data source is `x5`, EXT puts `ts` above it).
* The contradiction from the exports only: a load of 1 reads the OTHER hart's store (the image is 0 and the hart's own
  store is to the other word), so `t₀ = ts₁ > t₁ = ts₀ > t₀`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLView

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q2_cases isSt isLd isLd_cons tsOf src0 PFRun PFRun.trace PFRun.traceWf
  PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf_b0 kit_read0 src_of_val validRun_img)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (imgWord)
open Weak.Prom.SailK (memA)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU codeBase file_pc file_gpr file_agree start_get text_data img_mem)
open Weak.Prom.Prog.Lit (lbdd lbdd_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-- The LB hart's memory entries: a prefix of `ld x @t; st y @ts` with (no CMO ⇒) `t < ts`. -/
def qLB (M : List PMsg) (x y : Int) : Trace → Prop :=
  q2 (isLd x 4 [.DReg 6]) (fun e0 e1 => ∃ d, d.length = 4 ∧ isSt y d [.DReg 8] [.DReg 5] e1 ∧
    (noCmo M → src0 e0 < tsOf e1))

section hart

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- The facts at a PC: aligned, in RAM, the word of the text. -/
abbrev AtPC (pc : BitVec 64) (wd : BitVec 32) : Prop :=
  pc.toNat % 4 = 0 ∧ 0x80000000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0x88000000 ∧ imgWord lbdd.txt (paZ pc) 4 = some wd

/-- Both harts' code. -/
theorem lbdd_code {h : Nat} (hh : h < 2) : lbdd.code h = [Prog.Asm.lw 5 6, Prog.Asm.sw 5 8, SProg.jSelf] := by
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl

/-- **The LB+data+data hart in the logic**: `lw x5,0(x6); sw x5,0(x8); j .` proves `qLB M x y` at every step. -/
theorem lb_hart (M : List PMsg) (c : CPU) (h : Nat) (hh : h < 2) (pc ax ay : BitVec 64)
    (hpc : lbdd.file c .PC = pc) (hp0 : pc = BitVec.ofNat 64 (codeBase h + 4 * 0))
    (hp1 : pc + 4 = BitVec.ofNat 64 (codeBase h + 4 * 1)) (hk2 : AtPC (pc + 4 + 4) 0x6f#32)
    (hx : uxaXget (lbdd.file c) (r5 6) = ax) (hy : uxaXget (lbdd.file c) (r5 8) = ay) (hax : SailK.KAddr ax 4)
    (hay : SailK.KAddr ay 4) :
    ⊢@{IProp GF} wp lbdd.img M h (ΨR lbdd.txt (qLB M (paZ ax) (paZ ay))) (hartInit c (lbdd.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hhl : h < lbdd.harts.length := hh
  have he0 := enc_loadU (r5 6) (r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_storeU (r5 8) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have ha0 : paZ (uxaXget (lbdd.file c) (r5 6) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [hx]; simp
  -- `lw x5,0(x6)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT lbdd_wf (k := 0) hhl (by rw [lbdd_code hh]; rfl) he0 (file_agree _ _) (by rw [hpc, hp0]))
    (by rw [hx]; simpa using hax)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLB, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have h8 : uxaXget g1 (r5 8) = ay := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (SailS0b.wrX f (r5 5) v) (r5 8) =
      uxaXget f (r5 8) from fun f v => rfl, hy]
  have ha1 : paZ (memA g1 (BitVec.ofInt 12 0) (r5 8)) = paZ ay := by rw [memA, h8]; simp
  -- the data dependency: byte 0 of the answer is below the view of `x5`
  have hdd : ∀ {s b r}, ltvs0 = (s, b) :: r → noCmo M → s ≤ regv ws1 5 := by
    intro s b r e hnc
    rw [hws1, qWs_append, tick_regv _ _ _ (by decide) (by decide)]
    show s ≤ regv (qpost _ (LRegW 5 [.DLdRes])) 5
    rw [qpost_regv, if_pos rfl]
    subst e
    have := ld_ldv (w := ⟨lbdd.img, M, h⟩) hnc hld0 rfl
    simp only [srcsView, List.foldr, dsrcView]; omega
  -- `sw x5,0(x8)`
  iapply (wp_sw (ws := ws1) (τ := tr1) hcl1 he1
    (kpreT lbdd_wf (k := 1) hhl (by rw [lbdd_code hh]; rfl) he1 hag1 (by rw [hpc1, hpc, hp1]))
    (by rw [memA, h8]; simpa using hay)
    (fun tvs vf ts hst _ => by
      rw [stLab, ha1, hev1]
      dsimp only [qLB, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 4 _, ⟨ts, by have := hst.2.2; omega, rfl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s0, b0⟩, r0, e0⟩ : ∃ tv r, ltvs0 = tv :: r := by
        cases ltvs0 with
        | nil => have := hans0.1; simp at this
        | cons tv r => exact ⟨tv, r, rfl⟩
      have h1 := Nat.lt_of_le_of_lt (PF.stPreA_ge _ false false _ _).2.1 hst.2.2
      have h2 := hdd e0 hnc
      rw [e0]
      simp only [src0, tsOf, Option.getD_some]
      rw [show Weak.dsrcOfNum ((r5 5).toNat : Int) = [.DReg 5] by decide] at h1
      have e : ∀ pc' tvs' vf', regv (fr ws1 pc' tvs' vf') 5 = regv ws1 5 := fun _ _ _ => rfl
      have h1' : regv ws1 5 < ts := by simpa [srcsView, dsrcView, e] using h1
      show s0 < ts
      omega))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %ts %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  -- `j .` forever
  iapply (wp_spin (pc := pc + 4 + 4) hk2.1 hk2.2.1 hk2.2.2.1 hk2.2.2.2)
  · ipureintro
    exact ⟨hag2, by rw [hpc2, hpc1, hpc], hcl2⟩
  · iexact Hst

end hart

/-! ## The verdict -/

/-- A load of a nonzero value at `x` (image 0) by hart `a` reads hart `b`'s store to `x` (hart `a`'s own store is to
`y`, which holds no byte of `x`); hart `a`'s own store is above that load's source. -/
theorem lbS_side {run : PFRun HState DevStates} {M : List PMsg} {a b : Nat} {x y : Int}
    (hx0 : run.cfg.pcImg x = some 0) (hQa : qLB M x y (memEvS (run.trace a)))
    (hQb : qLB M y x (memEvS (run.trace b))) (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = [])
    (hyx : ∀ m : PMsg, m.pa = y → m.data.length = 4 → m.byteAt x = none)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) (hobs : run.obsLoad a 0 = some 1) :
    ∃ s, (∀ d asrc vsrc ts, (LStore false false y d asrc vsrc, some ts) ∈ memEvS (run.trace a) → noCmo M → s < ts) ∧
      ∃ d asrc vsrc, (LStore false false x d asrc vsrc, some s) ∈ memEvS (run.trace b) := by
  rw [obsLoad_memEvS] at hobs
  -- the store entries of a `qLB` trace
  have hst : ∀ {u v : Int} {ev : Trace}, qLB M u v ev → ∀ e ∈ ev, ∀ t, e.2 = some t →
      ∃ d, d.length = 4 ∧ e = (LStore false false v d [.DReg 8] [.DReg 5], some t) := by
    intro u v ev hQ e he t ht
    rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨d, hd, ⟨t1, _, rfl⟩, _⟩⟩
    · cases he
    · rw [List.mem_singleton] at he; subst he; cases ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · cases ht
      · cases ht; exact ⟨d, hd, rfl⟩
  have core : ∀ (t : Nat) (v : BitVec 8) (r : List (Nat × BitVec 8)) (rest : Trace),
      memEvS (run.trace a) = (LLoad false false x ((t, v) :: r) [.DReg 6], none) :: rest →
      ∃ d asrc vsrc, (LStore false false x d asrc vsrc, some t) ∈ memEvS (run.trace b) := by
    intro t v r rest hev
    rw [hev] at hobs
    simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq] at hobs
    have hv := obsOf_b0 hobs
    have hb := kit_read0 hwf (mem_of_memEvS (τ := run.trace a)
      (e := (LLoad false false x ((t, v) :: r) [.DReg 6], none)) (by rw [hev]; simp)) rfl
    obtain ⟨k, m, rfl, hm, hbm⟩ := src_of_val hb hx0 (fun e => by rw [e] at hv; cases hv)
    obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
    by_cases ha : h = a
    · subst ha
      obtain ⟨d, hd, rfl⟩ := hst hQa e he _ het
      simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      rw [hyx m hlw.1.symm (by rw [← hlw.2, hd])] at hbm; cases hbm
    by_cases hb' : h = b
    · subst hb'
      obtain ⟨d, _, rfl⟩ := hst hQb e he _ het
      exact ⟨d, _, _, he⟩
    · rw [hnot h ha hb'] at he; cases he
  rcases q2_cases hQa with hev | ⟨e0, hev, hP0⟩ | ⟨e0, e1, hev, hP0, hP1⟩
  · rw [hev] at hobs; simp [loadsOf] at hobs
  · obtain ⟨t, v, r, rfl, _⟩ := isLd_cons hP0 (by decide)
    refine ⟨t, fun d asrc vsrc ts he => ?_, core t v r [] hev⟩
    rw [hev] at he; simp at he
  · obtain ⟨t, v, r, rfl, _⟩ := isLd_cons hP0 (by decide)
    obtain ⟨d1, _, ⟨t1, _, rfl⟩, hord⟩ := hP1
    refine ⟨t, fun d asrc vsrc ts he hnc => ?_, core t v r _ hev⟩
    rw [hev] at he
    rcases List.mem_cons.1 he with h | h
    · cases h
    · rw [List.mem_singleton] at h; cases h; exact hord hnc

/-- Ψ of lbdd (unguarded): `qLB` at `x`/`y` for hart 0, swapped for hart 1, nothing for other indices. -/
def QsLBS (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => qLB M 0x80001000 0x80002000 (memEvS τ)
  | 1 => fun τ => qLB M 0x80002000 0x80001000 (memEvS τ)
  | _ => fun τ => memEvS τ = []

theorem qLB_off {M : List PMsg} {u v : Int} (hv : ∀ j : Nat, j < 4 → lbdd.text (v + j) = false) :
    ∀ ev, qLB M u v ev → ∀ e ∈ ev, e.2.isSome = true → wrOff lbdd.text e.1 := by
  intro ev hQ e he hs b d hlw j hj
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨d', hd, ⟨t1, _, rfl⟩, _⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases hs
    · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      obtain ⟨rfl, rfl⟩ := hlw
      exact hv j (by omega)

/-- **`sail_lbdd`** (VETTED, plan P4/P5; retargeted, plan of record rev 2 §2 lane A1a): LB+data+data is FORBIDDEN
END TO END ON SAIL, proved through the one base logic.  Over every initial device fabric, every final memory and
every valid run of machine v2 over the real Sail emission of `Prog.Lit.lbdd` (its image and its harts at their
boundaries, SProg.lean): not both harts' first loads return 1.  No premise. -/
theorem sail_lbdd : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 lbdd.img d0 lbdd.start M run →
    ¬ (run.obsLoad 0 0 = some 1 ∧ run.obsLoad 1 0 = some 1) := by
  rintro d0 M run hv ⟨ho0, ho1⟩
  have hoff : ∀ v : Int, v < 0x80400000 - 4 → ∀ j : Nat, j < 4 → lbdd.text (v + j) = false :=
    fun v hv j hj => text_data _ (by simp only [codeBase]; omega)
  have hQT : ∀ h τ, QsLBS M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff lbdd.text e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact wrOff_of (qLB_off (hoff _ (by decide))) hq
    | 1, hq => exact wrOff_of (qLB_off (hoff _ (by decide))) hq
    | n + 2, hq => exact wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq
  obtain ⟨hQ, hpart, _, hwf⟩ := sail_adequacy_text (hlc := HasLC.hasLC) (GF := sailGF) hv lbdd.text (QsLBS M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact lb_hart M c 0 (by decide) 0x80400000#64 0x80001000#64 0x80002000#64 (by rw [file_pc, hc]; rfl)
          (by decide) (by decide)
          ⟨by decide, by decide, by decide, txt_word lbdd_wf (h := 0) (k := 2) (by decide) rfl Prog.enc_jSelf'⟩
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      | 1, _, hc =>
        exact lb_hart M c 1 (by decide) 0x80410000#64 0x80002000#64 0x80001000#64 (by rw [file_pc, hc]; rfl)
          (by decide) (by decide)
          ⟨by decide, by decide, by decide, txt_word lbdd_wf (h := 1) (k := 2) (by decide) rfl Prog.enc_jSelf'⟩
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have hQf : ∀ h, QsLBS M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnot : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with
    | n + 2, _, _ => exact hQf (n + 2)
  have himg := validRun_img hv.1
  have hpa : ∀ (u v : Int), u + 4 ≤ v ∨ v + 4 ≤ u → ∀ m : PMsg, m.pa = v → m.data.length = 4 → m.byteAt u = none := by
    intro u v huv m hpa hd
    unfold PMsg.byteAt
    split
    · exact List.getElem?_eq_none (by rw [hd]; omega)
    · rfl
  have hx0 : lbdd.img 0x80001000 = some 0 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase]; omega))]; rfl
  have hy0 : lbdd.img 0x80002000 = some 0 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase]; omega))]; rfl
  obtain ⟨s0, hs0, d1, a1, v1, h1⟩ := lbS_side (a := 0) (b := 1) (by rw [himg]; exact hx0) (hQf 0) (hQf 1) hnot
    (hpa _ _ (by decide)) hpart hwf ho0
  obtain ⟨s1, hs1, d0', a0, v0, h0⟩ := lbS_side (a := 1) (b := 0) (by rw [himg]; exact hy0) (hQf 1) (hQf 0)
    (fun h a b => hnot h b a) (hpa _ _ (by decide)) hpart hwf ho1
  have hnc : noCmo M := noCmo_of hv (fun hh e he hs k b len a hcm => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
    have side : ∀ {u v : Int}, qLB M u v (memEvS (run.trace hh)) → False := fun hQ => by
      rcases q2_cases hQ with h | ⟨e0, h, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, h, ⟨_, rfl, _⟩, ⟨d, _, ⟨t1, _, rfl⟩, _⟩⟩ <;>
        rw [h] at hm <;> simp at hm
      · rw [hm] at ht; cases ht
      · rcases hm with rfl | rfl
        · cases ht
        · cases hcm
    match hh with
    | 0 => exact side (hQf 0)
    | 1 => exact side (hQf 1)
    | n + 2 => rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)] at hm; cases hm)
  have := hs0 _ _ _ s1 h0 hnc
  have := hs1 _ _ _ s0 h1 hnc
  omega

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_lbdd
