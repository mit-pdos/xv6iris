/-
Weak/Prom: **THE GENERIC LITMUS HARTS over Sail, in the one base logic** (plan of record rev 2 §1.6, §1.7, §2 row
lanes; lane D1a).  The deleted CoreLitH.lean's generic harts (`hW_hart`, `hWW_hart`, `hRR_hart`, `hWR_hart`,
`hRW_hart`, `lbdd_hart`, `lbctrl_hart`, U-base `uvsxwtovlovs`) re-proved as SailL wps over ANY program `Pg : SProg`
whose hart `h` is the shape's straight-line code of the MODEL'S OWN instructions (`Pg.prog h = […]`, the encoder's
`enc_<class>U`, `kpreT`), the registers symbolic, the addresses and data the start file's:
* `hartS`   `s{b,h,w,d} d,0(a)`                  → `qS`  (one store, any width; `Co.hart_S` is an instance);
* `hartWW`  `sw; fence ·w,·w; sw`                → `qWW` (EXT through the fence: `tx < ty`);
* `hartRR`  `lw; fence r·,r·; lw`                → `qRR` (no write to the second's byte in `(s1, s0]`);
* `hartWR`  `sw; fence ·w,r·; lw`                → `qWR` (no write to the load's byte in `(s, ts]`);
* `hartLW`  `lw; fence r·,·w; sw`                → `qLW` (the store above the load's byte-0 source);
* `hartLD`  `lw r; sw r` (data dependency)       → `qLD` (the store above EVERY byte's source, `ld_ldvj`);
* `hartLC` `lw r; b<op> r,x0,+4; sw` (control, any branch op) → `qLD` (through the branch's `LCtrl`: rule 11's
  capture view). Every hart ends in `j .` (`wp_spinP`). The glue (§3) is THE ROW TOOLKIT (item 4: one for every row
  file): `LowSt` (every timestamped memory entry is a plain store below the code) with one lemma per pattern; the
  write predicate `LowL`/`LowW` (a plain store or an AMO write below the code), `lowW_of` (`LowSt` is its store-only
  case), its two halves `lowW_off` (off the text) and `noCmo_lowW` (no cache-block operation); ONE `adeq_row` —
  `sail_adequacy_textF` + `noCmo` + the exports (item 1: no started hart ends at a Sail error node, `NoHavocRun`) for a
  row whose harts prove `ΨR Pg.txt (R h)` with `LowW` patterns; `src_img0`, `st_writes`, `bv_of_toNat` (CoreLitF). §4:
  the litmus locations `RowF.lX`/`lY`/`lZ`, their alignment facts, `RowF.ds`.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavocRun` export is
about VALID runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question;
SRow.lean); no FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for
every `ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLRowTk
import Weak.Prom.SailKCoverL

namespace Weak.Prom.SailL.Hart

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum dsrcsOfNums)
open Weak.Prom
open Weak.Prom.SailL
open Weak.Prom.PF (Trace PEv q2 q2_cases isSt isLd tsOf src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.fulfils
  exU tidAt noCmo qWW qRR qWR qLW qLD qS q1 q1_cases qWW_writer qRR_nots qWR_writer qLW_writer qLD_writer qS_writer
  writesIn_of memByte_succ)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree)
open Weak.Prom.SailS0b (mPin wrX)
open Weak.Prom.SailK (memA stBytes fenceLs KAddr bTgt)
open Weak.Prom.SailK.LineCov (pcAt pcAt_succ uxaXget_wrX_ne)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_btypeU codeBase file_pc file_gpr file_agree
  start_get text_data)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Small facts -/

/-- A zero offset. -/
theorem se0 : BitVec.signExtend 64 (BitVec.ofInt 12 0) = 0#64 := by decide

theorem memA0 (f : RegFile) (r : BitVec 5) : memA f (BitVec.ofInt 12 0) r = uxaXget f r := by
  simp only [memA, se0, BitVec.add_zero]

/-- The register source list of register `r ≠ x0`. -/
theorem dsrc_reg {r : BitVec 5} (h : r ≠ 0) : dsrcOfNum (r.toNat : Int) = [.DReg r.toNat] := by
  have : (r.toNat : Int) ≠ 0 := by
    intro e; apply h; apply BitVec.eq_of_toNat_eq; show r.toNat = 0; omega
  simp only [dsrcOfNum, Weak.wregOfNum, if_neg this, Int.toNat_natCast]

/-- The start PC of hart `h` is its instruction 0's. -/
theorem pc0 {Pg : SProg} {c : CPU} {h : Nat} (hc : c.val = h) : Pg.file c .PC = pcAt h 0 := by
  rw [file_pc, hc]; rfl

theorem endPC_eq {Pg : SProg} {h : Nat} {l : List instruction} (hp : Pg.prog h = l) :
    BitVec.ofNat 64 (Pg.endPC h) = pcAt h l.length := by
  rw [SProg.endPC, hp]

theorem code_eq {Pg : SProg} {h : Nat} {l : List instruction} (hp : Pg.prog h = l) :
    Pg.code h = l ++ [SProg.jSelf] := by
  rw [SProg.code, hp]

/-- `fence ·w, r·` raises the load floor to the store view. -/
theorem qWs_fenceWR (ws : PState) (L1 L2 : List PLabel) (pr sw : Bool) :
    ws.wVwOld ≤ (qWs ws (L1 ++ LFence pr true true sw :: L2)).wVrNew := by
  rw [qWs_append]
  have h1 := qWs_v ws L1
  have h2 := (qWs_v (qpost (qWs ws L1) (LFence pr true true sw)) L2).2.2.2.1
  refine Nat.le_trans ?_ h2
  simp only [qpost, fencePost, if_true]
  rw [← h1.2.1]; omega

/-- The quiet posts keep the register views. -/
theorem regv_LInstr (ws : PState) (r : Nat) : regv (qpost ws LInstr) r = regv ws r := rfl

theorem regv_fpost (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf r : Nat) :
    regv (fpost ws pc tvs vf) r = regv ws r := rfl

/-! ## 2. The harts -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- The plain word store `sw d, 0(a)`. -/
abbrev swI (d a : BitVec 5) : instruction := .STORE (BitVec.ofInt 12 0, .Regidx d, .Regidx a, 4)
/-- The plain word load `lw r, 0(a)`. -/
abbrev lwI (r a : BitVec 5) : instruction := .LOAD (BitVec.ofInt 12 0, .Regidx a, .Regidx r, false, 4)
/-- `fence pred, succ`. -/
abbrev fenceI (pred succ : BitVec 4) : instruction := .FENCE (0#4, pred, succ, .Regidx 0#5, .Regidx 0#5)

theorem enc_sw (d a : BitVec 5) : enc (swI d a) = some ((BitVec.ofInt 12 0).extractLsb' 5 7 ++ d ++ a ++ 2#3 ++
    (BitVec.ofInt 12 0).extractLsb' 0 5 ++ 35#7) :=
  enc_storeU (rs1 := a) (rs2 := d) (BitVec.ofInt 12 0) 4 2#3 rfl
theorem enc_lw (r a : BitVec 5) : enc (lwI r a) = some (BitVec.ofInt 12 0 ++ a ++ 2#3 ++ r ++ 3#7) :=
  enc_loadU (rs1 := a) (rd := r) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
theorem enc_fence (pred succ : BitVec 4) :
    enc (fenceI pred succ) = some (0#4 ++ pred ++ succ ++ 0#5 ++ 0#3 ++ 0#5 ++ 15#7) :=
  enc_fenceU (rs1 := 0#5) (rd := 0#5) 0#4 pred succ

/-- **ONE STORE** `s{b,h,w,d} d,0(a); j .` proves `qS` (item 4: width-generic; `Co.hart_S` is an instance). -/
theorem hartS {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (a d : BitVec 5) {n : Nat} {xa va : BitVec 64}
    (hprog : Pg.prog h = [.STORE (BitVec.ofInt 12 0, .Regidx d, .Regidx a, (n : Int))])
    (hra : uxaXget (Pg.file c) a = xa) (hda : uxaXget (Pg.file c) d = va) (hka : KAddr xa n)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by decide) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qS (paZ xa) (stBytes n va) (dsrcOfNum a.toNat) (dsrcOfNum d.toNat)))
      (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  have hlab : stLab (Pg.file c) n (BitVec.ofInt 12 0) d a =
      LStore false false (paZ xa) (stBytes n va) (dsrcOfNum a.toNat) (dsrcOfNum d.toNat) := by
    simp only [stLab, memA0, hra, hda]
  iapply (wp_store (ws := psInit) (τ := []) hn bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (by rw [memA0, hra]; exact hka)
    (fun tvs vf ts hst _ => by
      rw [hlab]
      dsimp only [qS, PF.q1, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %ts %g1 %tr1 %ws1 %_ %hend1 %_ %_ Hst
  obtain ⟨hpc1, hag1, _, hcl1⟩ := hend1
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag1, by rw [hpc1, pc0 hc, pcAt_succ, endPC_eq hprog]; rfl, hcl1⟩
  · iexact Hst

/-- **TWO STORES ORDERED BY A FENCE** `sw da,0(ra); fence ·w,·w; sw db,0(rb); j .` proves `qWW` (store post
`vwOld ≥ tx`, the fence `vwNew ≥ vwOld`, EXT of the second store). -/
theorem hartWW {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (ra da rb db : BitVec 5) (pred succ : BitVec 4) {pr sr : Bool}
    {xa va xb vb : BitVec 64} (hprog : Pg.prog h = [swI da ra, fenceI pred succ, swI db rb])
    (hfl : fenceLs pred succ = [LFence pr true sr true]) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4)
    (hra : uxaXget (Pg.file c) ra = xa) (hda : uxaXget (Pg.file c) da = va)
    (hrb : uxaXget (Pg.file c) rb = xb) (hdb : uxaXget (Pg.file c) db = vb) (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qWW (paZ xa) (paZ xb) (stBytes 4 va) (stBytes 4 vb)
      (dsrcOfNum ra.toNat) (dsrcOfNum da.toNat) (dsrcOfNum rb.toNat) (dsrcOfNum db.toNat)))
      (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have hlab0 : stLab (Pg.file c) 4 (BitVec.ofInt 12 0) da ra =
      LStore false false (paZ xa) (stBytes 4 va) (dsrcOfNum ra.toNat) (dsrcOfNum da.toNat) := by
    simp only [stLab, memA0, hra, hda]
  -- `sw da,0(ra)`
  iapply (wp_sw (ws := psInit) (τ := []) bndClean_none (enc_sw da ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (enc_sw da ra) (file_agree _ _) (pc0 hc))
    (by rw [memA0, hra]; exact hka)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  -- the fence
  iapply (wp_fence (pred := pred) (succ := succ) hcl1 (enc_fence pred succ) hnp
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (enc_fence pred succ) hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hb : uxaXget g2 rb = xb := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, hrb]
  have hdb' : uxaXget g2 db = vb := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, hdb]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) db rb =
      LStore false false (paZ xb) (stBytes 4 vb) (dsrcOfNum rb.toNat) (dsrcOfNum db.toNat) := by
    simp only [stLab, memA0, hb, hdb']
  -- the order fact: `tx` is below the store floor after the fence
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, hfl]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) pr sr)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw db,0(rb)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 (enc_sw db rb)
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (enc_sw db rb) hag2 hpc2')
    (by rw [memA0, hb]; exact hkb)
    (fun tvs vf ts hst _ => by
      rw [hlab1, hev2, hev1]
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ts, by omega, rfl⟩, by simp only [tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **TWO LOADS ORDERED BY A FENCE** `lw r0,0(ra); fence r·,r·; lw r1,0(rb); j .` proves `qRR` (load post
`vrOld ≥ s0`, the fence `vrNew ≥ vrOld`, the second load's `loadOk` at `ldPre ≥ vrNew`). -/
theorem hartRR {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (r0 ra r1 rb : BitVec 5) (pred succ : BitVec 4) {pw sw : Bool}
    {xa xb : BitVec 64} (hprog : Pg.prog h = [lwI r0 ra, fenceI pred succ, lwI r1 rb])
    (hfl : fenceLs pred succ = [LFence true pw true sw]) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4) (hne : r0 ≠ rb)
    (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb) (hka : KAddr xa 4)
    (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qRR M (paZ xa) (paZ xb) 4 (dsrcOfNum ra.toNat) (dsrcOfNum rb.toNat)))
      (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have ha0 : paZ (uxaXget (Pg.file c) ra + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xa := by
    rw [se0, BitVec.add_zero, hra]
  -- `lw r0,0(ra)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none (enc_lw r0 ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (enc_lw r0 ra) (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hra]; exact hka)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  -- the fence
  iapply (wp_fence (pred := pred) (succ := succ) hcl1 (enc_fence pred succ) hnp
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (enc_fence pred succ) hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hb : uxaXget g2 rb = xb := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne, hrb]
  have ha1 : paZ (uxaXget g2 rb + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xb := by
    rw [se0, BitVec.add_zero, hb]
  -- the order fact: byte 0 of the first answer is below the load floor after the fence
  have hfw : ∀ {s b r}, ltvs0 = (s, b) :: r → noCmo M → s ≤ ws2.wVrNew := by
    intro s b r e hnc
    rw [hws2, hfl]
    refine Nat.le_trans ?_ (qWs_fenceR _ [LCtrl []] (tickL tick2) pw sw)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    subst e
    exact ld_b0 (w := ⟨Pr, Pg.img, M, h⟩) hnc hld0 rfl
  -- `lw r1,0(rb)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 (enc_lw r1 rb)
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (enc_lw r1 rb) hag2 hpc2')
    (by rw [se0, BitVec.add_zero, hb]; exact hkb)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, ha1, hev2, hev1]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨ltvs, rfl, hl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s0, b0⟩, r0', e0⟩ : ∃ tv r, ltvs0 = tv :: r := by
        cases ltvs0 with
        | nil => have := hans0.1; simp at this
        | cons tv r => exact ⟨tv, r, rfl⟩
      obtain ⟨⟨s1, b1⟩, r1', rfl⟩ : ∃ tv r, ltvs = tv :: r := by
        cases ltvs with
        | nil => simp at hl
        | cons tv r => exact ⟨tv, r, rfl⟩
      rw [e0]
      have := (ld_win (w := ⟨Pr, Pg.img, M, h⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hfw e0 hnc)).2
      rw [ha1] at this
      exact this))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs1 %vi1 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **A STORE THEN A LOAD ORDERED BY A FENCE** `sw da,0(ra); fence ·w,r·; lw r,0(rb); j .` proves `qWR` (store
post `vwOld ≥ ts`, the fence `vrNew ≥ vwOld`, the load's `loadOk` at `ldPre ≥ vrNew`). -/
theorem hartWR {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (ra da r rb : BitVec 5) (pred succ : BitVec 4) {pr sw : Bool}
    {xa va xb : BitVec 64} (hprog : Pg.prog h = [swI da ra, fenceI pred succ, lwI r rb])
    (hfl : fenceLs pred succ = [LFence pr true true sw]) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4)
    (hra : uxaXget (Pg.file c) ra = xa) (hda : uxaXget (Pg.file c) da = va) (hrb : uxaXget (Pg.file c) rb = xb)
    (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qWR M (paZ xa) (paZ xb) 4 (stBytes 4 va) (dsrcOfNum ra.toNat)
      (dsrcOfNum da.toNat) (dsrcOfNum rb.toNat))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have hlab0 : stLab (Pg.file c) 4 (BitVec.ofInt 12 0) da ra =
      LStore false false (paZ xa) (stBytes 4 va) (dsrcOfNum ra.toNat) (dsrcOfNum da.toNat) := by
    simp only [stLab, memA0, hra, hda]
  -- `sw da,0(ra)`
  iapply (wp_sw (ws := psInit) (τ := []) bndClean_none (enc_sw da ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (enc_sw da ra) (file_agree _ _) (pc0 hc))
    (by rw [memA0, hra]; exact hka)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qWR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  -- the fence
  iapply (wp_fence (pred := pred) (succ := succ) hcl1 (enc_fence pred succ) hnp
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (enc_fence pred succ) hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hb : uxaXget g2 rb = xb := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, hrb]
  have ha1 : paZ (uxaXget g2 rb + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xb := by
    rw [se0, BitVec.add_zero, hb]
  -- the order fact: `tx` is below the load floor after the fence
  have hvr : tx ≤ ws2.wVrNew := by
    rw [hws2, hfl]
    refine Nat.le_trans ?_ (qWs_fenceWR _ [LCtrl []] (tickL tick2) pr sw)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `lw r,0(rb)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 (enc_lw r rb)
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (enc_lw r rb) hag2 hpc2')
    (by rw [se0, BitVec.add_zero, hb]; exact hkb)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, ha1, hev2, hev1]
      dsimp only [qWR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s1, b1⟩, r1', rfl⟩ : ∃ tv r, ltvs = tv :: r := by
        cases ltvs with
        | nil => simp at hl
        | cons tv r => exact ⟨tv, r, rfl⟩
      have := (ld_win (w := ⟨Pr, Pg.img, M, h⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hvr)).2
      rw [ha1] at this
      exact this))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs1 %vi1 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **A LOAD THEN A STORE ORDERED BY A FENCE** `lw r,0(ra); fence r·,·w; sw db,0(rb); j .` proves `qLW` (load
post `vrOld ≥ s`, the fence `vwNew ≥ vrOld`, EXT of the store). -/
theorem hartLW {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (r ra db rb : BitVec 5) (pred succ : BitVec 4) {pw sr : Bool}
    {xa xb vb : BitVec 64} (hprog : Pg.prog h = [lwI r ra, fenceI pred succ, swI db rb])
    (hfl : fenceLs pred succ = [LFence true pw sr true]) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4) (hne1 : r ≠ rb)
    (hne2 : r ≠ db) (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb)
    (hdb : uxaXget (Pg.file c) db = vb) (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qLW M (paZ xa) (paZ xb) 4 (stBytes 4 vb) (dsrcOfNum ra.toNat)
      (dsrcOfNum rb.toNat) (dsrcOfNum db.toNat))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have ha0 : paZ (uxaXget (Pg.file c) ra + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xa := by
    rw [se0, BitVec.add_zero, hra]
  -- `lw r,0(ra)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none (enc_lw r ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (enc_lw r ra) (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hra]; exact hka)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  -- the fence
  iapply (wp_fence (pred := pred) (succ := succ) hcl1 (enc_fence pred succ) hnp
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (enc_fence pred succ) hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hb : uxaXget g2 rb = xb := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne1, hrb]
  have hdb' : uxaXget g2 db = vb := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne2, hdb]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) db rb =
      LStore false false (paZ xb) (stBytes 4 vb) (dsrcOfNum rb.toNat) (dsrcOfNum db.toNat) := by
    simp only [stLab, memA0, hb, hdb']
  -- the order fact: byte 0 of the answer is below the store floor after the fence
  have hfw : ∀ {s b r'}, ltvs0 = (s, b) :: r' → noCmo M → s ≤ ws2.wVwNew := by
    intro s b r' e hnc
    rw [hws2, hfl]
    refine Nat.le_trans ?_ (qWs_fenceRW _ [LCtrl []] (tickL tick2) pw sr)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    subst e
    exact ld_b0 (w := ⟨Pr, Pg.img, M, h⟩) hnc hld0 rfl
  -- `sw db,0(rb)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 (enc_sw db rb)
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (enc_sw db rb) hag2 hpc2')
    (by rw [memA0, hb]; exact hkb)
    (fun tvs vf ts hst _ => by
      rw [hlab1, hev2, hev1]
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      dsimp only [qLW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨ts, by omega, rfl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s0, b0⟩, r0', e0⟩ : ∃ tv r, ltvs0 = tv :: r := by
        cases ltvs0 with
        | nil => have := hans0.1; simp at this
        | cons tv r => exact ⟨tv, r, rfl⟩
      have := hfw e0 hnc
      rw [e0]
      show s0 < ts
      omega))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **LB+DATA** `lw r,0(ra); sw r,0(rb); j .` proves `qLD` (the load's register write carries the load-result view
`≥` every byte's source, the store's data source is `r`, EXT puts the store above it). -/
theorem hartLD {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (r ra rb : BitVec 5) {xa xb : BitVec 64} (hprog : Pg.prog h = [lwI r ra, swI r rb])
    (hr0 : r ≠ 0) (hne : r ≠ rb) (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb)
    (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qLD M (paZ xa) (paZ xb) 4 (dsrcOfNum ra.toNat) (dsrcOfNum rb.toNat)
      (dsrcOfNum r.toNat))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have ha0 : paZ (uxaXget (Pg.file c) ra + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xa := by
    rw [se0, BitVec.add_zero, hra]
  -- `lw r,0(ra)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none (enc_lw r ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (enc_lw r ra) (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hra]; exact hka)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLD, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hb : uxaXget g1 rb = xb := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne, hrb]
  -- the data dependency, EVERY byte: below the view of `r`
  have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 r.toNat := by
    intro p hp
    rw [hws1, ldW_regv _ hr0 tick]
    exact ld_ldvj rfl p hp
  -- `sw r,0(rb)`
  iapply (wp_sw (ws := ws1) (τ := tr1) hcl1 (enc_sw r rb)
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (enc_sw r rb) hag1 hpc1')
    (by rw [memA0, hb]; exact hkb)
    (fun tvs vf ts hst _ => by
      have hlab : stLab g1 4 (BitVec.ofInt 12 0) r rb = LStore false false (paZ xb) (stBytes 4 (uxaXget g1 r))
          (dsrcOfNum rb.toNat) (dsrcOfNum r.toNat) := by simp only [stLab, memA0, hb]
      rw [hlab, hev1]
      dsimp only [qLD, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 4 _, ⟨ts, by have := hst.2.2; omega, rfl⟩,
        fun _ p hp => ?_⟩
      have h1 := (stOk_lt hst).2.1
      rw [dsrc_reg hr0] at h1
      have e : regv (fr ws1 (paZ (g1 .PC)) tvs vf) r.toNat = regv ws1 r.toNat := rfl
      have h1' : regv ws1 r.toNat < ts := by simpa [srcsView, dsrcView, e] using h1
      exact Nat.lt_of_le_of_lt (hdd p hp) h1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %ts %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag2, by rw [hpc2, hpc1', pcAt_succ, endPC_eq hprog]; rfl, hcl2⟩
  · iexact Hst

/-- The branch `b<op> r, x0, +4` (to the next instruction either way). -/
abbrev brNextI (op : bop) (r : BitVec 5) : instruction := .BTYPE (BitVec.ofInt 13 4, .Regidx 0#5, .Regidx r, op)

theorem off4 : (BitVec.ofInt 13 4 : BitVec 13) = 2#12 ++ 0#1 := by decide

theorem bTgt4 (pc : BitVec 64) : bTgt pc 2#12 = pc + 4 := by
  simp only [bTgt, show BitVec.signExtend 64 (2#12 ++ 0#1) = (4 : BitVec 64) by decide]

/-- **LB+CTRL, any branch op** `lw r,0(ra); b<op> r,x0,+4; sw d,0(rb); j .` (`bne` for lbCtrls, `beq` for
lbCtrlsBeq) proves `qLD` (the branch's `LCtrl [r]` raises the capture view to the view of `r`, the load-result view
`≥` every byte's source; EXT puts the store above the capture view, rule 11). -/
theorem hartLC {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (op : bop) (r ra d rb : BitVec 5) {xa xb vd : BitVec 64}
    (hprog : Pg.prog h = [lwI r ra, brNextI op r, swI d rb]) (hr0 : r ≠ 0) (hne1 : r ≠ rb) (hne2 : r ≠ d)
    (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb) (hd : uxaXget (Pg.file c) d = vd)
    (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pr Pg.img M h (ΨR Pg.txt (qLD M (paZ xa) (paZ xb) 4 (dsrcOfNum ra.toNat) (dsrcOfNum rb.toNat)
      (dsrcOfNum d.toNat))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have ha0 : paZ (uxaXget (Pg.file c) ra + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xa := by
    rw [se0, BitVec.add_zero, hra]
  have heb : enc (.BTYPE (2#12 ++ 0#1, .Regidx 0#5, .Regidx r, op)) = some _ :=
    enc_btypeU (rs2 := 0#5) (rs1 := r) 2#12 op _ rfl
  -- `lw r,0(ra)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none (enc_lw r ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (enc_lw r ra) (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hra]; exact hka)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLD, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  -- every byte's source is below the view of `r`
  have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 r.toNat := by
    intro p hp
    rw [hws1, ldW_regv _ hr0 tick]
    exact ld_ldvj rfl p hp
  -- `b<op> r,x0,+4`
  iapply (wp_btype (off := 2#12) (rs2 := 0#5) (rs1 := r) (op := op) hcl1 heb
    (kpreT hP (k := 1) hh (by rw [hcode, ← off4]; rfl) heb hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by
    rw [hpc2, bTgt4, ite_self, hpc1', pcAt_succ]
  have hb : uxaXget g2 rb = xb := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne1, hrb]
  have hd' : uxaXget g2 d = vd := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne2, hd]
  have hlab : stLab g2 4 (BitVec.ofInt 12 0) d rb =
      LStore false false (paZ xb) (stBytes 4 vd) (dsrcOfNum rb.toNat) (dsrcOfNum d.toNat) := by
    simp only [stLab, memA0, hb, hd']
  -- the control dependency: the capture view after the branch holds the view of `r`
  have hcap : regv ws1 r.toNat ≤ ws2.wVcap := by
    rw [hws2]
    unfold brL
    rw [List.cons_append, show ∀ (ws : PState) (l : PLabel) (ls : List PLabel), qWs ws (l :: ls) =
      qWs (qpost ws l) ls from fun _ _ _ => rfl]
    refine Nat.le_trans ?_ (qWs_vcap _ _)
    show regv ws1 r.toNat ≤ max (srcsView _ (dsrcsOfNums [(r.toNat : Int), ((0#5 : BitVec 5).toNat : Int)])) _
    simp only [dsrcsOfNums, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, dsrc_reg hr0,
      show dsrcOfNum (((0#5 : BitVec 5).toNat : Nat) : Int) = [] by decide, List.append_nil, srcsView,
      List.foldr_cons, List.foldr_nil, dsrcView, regv_fpost, regv_LInstr]
    omega
  -- `sw d,0(rb)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 (enc_sw d rb)
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (enc_sw d rb) hag2 hpc2')
    (by rw [memA0, hb]; exact hkb)
    (fun tvs vf ts hst _ => by
      rw [hlab, hev2, hev1]
      dsimp only [qLD, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 4 _, ⟨ts, by have := hst.2.2; omega, rfl⟩,
        fun _ p hp => ?_⟩
      have h1 := (stOk_lt hst).2.2.1
      rw [fr_vcap] at h1
      exact Nat.lt_of_le_of_lt (Nat.le_trans (hdd p hp) hcap) h1))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

end harts

/-! ## 3. The glue -/

/-- Every timestamped memory entry of `ev` is a plain store wholly below the code (so: no CMO, off the text). -/
def LowSt (ev : Trace) : Prop :=
  ∀ e ∈ ev, ∀ t, e.2 = some t → ∃ a d as1 vs1, e.1 = LStore false false a d as1 vs1 ∧ a + d.length ≤ codeBase 0

theorem lowSt_nil : LowSt [] := fun _ he => by cases he

theorem lowSt_qS {a : Int} {d : List (BitVec 8)} {as1 vs1 : List Dsrc} (hb : a + d.length ≤ codeBase 0) :
    ∀ ev, qS a d as1 vs1 ev → LowSt ev := fun _ hQ e he t ht => by
  obtain rfl := qS_writer hQ he ht; exact ⟨_, _, _, _, rfl, hb⟩

theorem lowSt_qWW {a0 a1 : Int} {d0 d1 : List (BitVec 8)} {as0 vs0 as1 vs1 : List Dsrc}
    (hb0 : a0 + d0.length ≤ codeBase 0) (hb1 : a1 + d1.length ≤ codeBase 0) :
    ∀ ev, qWW a0 a1 d0 d1 as0 vs0 as1 vs1 ev → LowSt ev := fun _ hQ e he t ht => by
  rcases qWW_writer hQ he ht with rfl | ⟨rfl, _⟩
  · exact ⟨_, _, _, _, rfl, hb0⟩
  · exact ⟨_, _, _, _, rfl, hb1⟩

theorem lowSt_qRR {M : List PMsg} {a0 a1 : Int} {n : Nat} {as0 as1 : List Dsrc} :
    ∀ ev, qRR M a0 a1 n as0 as1 ev → LowSt ev := fun _ hQ e he t ht => by
  rw [qRR_nots hQ he] at ht; cases ht

theorem lowSt_qWR {M : List PMsg} {a0 a1 : Int} {n : Nat} {d0 : List (BitVec 8)} {as0 vs0 as1 : List Dsrc}
    (hb : a0 + d0.length ≤ codeBase 0) : ∀ ev, qWR M a0 a1 n d0 as0 vs0 as1 ev → LowSt ev := fun _ hQ e he t ht => by
  obtain rfl := qWR_writer hQ he ht; exact ⟨_, _, _, _, rfl, hb⟩

theorem lowSt_qLW {M : List PMsg} {a0 a1 : Int} {n : Nat} {d1 : List (BitVec 8)} {as0 as1 vs1 : List Dsrc}
    (hb : a1 + d1.length ≤ codeBase 0) : ∀ ev, qLW M a0 a1 n d1 as0 as1 vs1 ev → LowSt ev := fun _ hQ e he t ht => by
  obtain ⟨rfl, -⟩ := qLW_writer hQ he ht; exact ⟨_, _, _, _, rfl, hb⟩

theorem lowSt_qLD {M : List PMsg} {a0 a1 : Int} {n : Nat} {as0 as1 vs1 : List Dsrc} (hb : a1 + n ≤ codeBase 0) :
    ∀ ev, qLD M a0 a1 n as0 as1 vs1 ev → LowSt ev := fun _ hQ e he t ht => by
  obtain ⟨d, hd, rfl⟩ := qLD_writer hQ he ht
  exact ⟨_, _, _, _, rfl, by rw [hd]; exact hb⟩

/-- A plain store or an AMO write wholly below the code (so: no CMO, off the text). -/
def LowL (l : PLabel) : Prop :=
  ∃ (a : Int) (d : List (BitVec 8)), a + d.length ≤ (codeBase 0 : Int) ∧
    ((∃ as1 vs1, l = LStore false false a d as1 vs1) ∨ ∃ rl as1 vs1, l = LAmoSt rl a d as1 vs1)

/-- **THE WRITE PREDICATE OF A ROW** (item 4: one for every row file): every timestamped memory entry is low
(`LowSt` with AMO writes). -/
def LowW (ev : Trace) : Prop := ∀ e ∈ ev, ∀ t, e.2 = some t → LowL e.1

theorem lowW_nil : LowW [] := fun _ he => by cases he

theorem lowL_st {a : Int} {n : Nat} {v : BitVec 64} {as1 vs1 : List Dsrc} (h : a + n ≤ (codeBase 0 : Int)) :
    LowL (LStore false false a (stBytes n v) as1 vs1) :=
  ⟨a, _, by rw [show (stBytes n v).length = n from Weak.wbytesLength n v]; exact h, .inl ⟨_, _, rfl⟩⟩

/-- A store-only pattern is a row pattern. -/
theorem lowW_of {ev : Trace} (h : LowSt ev) : LowW ev := fun e he t ht => by
  obtain ⟨a, d, as1, vs1, he1, hb⟩ := h e he t ht
  exact ⟨a, d, hb, .inl ⟨as1, vs1, he1⟩⟩

/-- The adequacy's text-range obligation (`hQT`) from `LowW`. -/
theorem lowW_off {P : SProg} {τ : Trace} (h : LowW (memEvS τ)) : ∀ e ∈ τ, e.2.isSome = true → wrOff P.text e.1 :=
  wrOff_of (R := LowW) (fun ev hR e he hs b d hlw j hj => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, d', hb, ⟨as1, vs1, he1⟩ | ⟨rl, as1, vs1, he1⟩⟩ := hR e he t ht <;>
    · rw [he1] at hlw
      simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      obtain ⟨rfl, rfl⟩ := hlw
      exact text_data _ (by omega)) h

/-- No cache-block operation in a valid run whose every hart's memory entries are `LowW`. -/
theorem noCmo_lowW {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run)
    (hL : ∀ h, LowW (memEvS (run.trace h))) : noCmo M :=
  noCmo_of hv (fun hh e he hs k b len a hcm => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨_, _, _, ⟨_, _, he1⟩ | ⟨_, _, _, he1⟩⟩ := hL hh e (List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩) t ht <;>
    · rw [he1] at hcm; cases hcm)

/-- **THE ADEQUACY OF A ROW** (`sail_adequacy_textF` at the text range of `Pg`; item 4: the one wrapper of every row
file): harts proving `ΨR Pg.txt (R h)` with patterns whose writes are plain stores or AMO writes below the code
(`LowW`; a store-only pattern through `lowW_of`) give `R h` of every hart's final memory entries, A0's exports
(iii), (v), no cache-block operation, and (item 1) no started hart ends at a Sail error node (`NoHavocRun`; its text
byte is `Prog.text_start`). -/
theorem adeq_row {Pr : BitVec 64 → Bool} {Pg : SProg} {d0 : DevStates} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) Pg.img d0 Pg.start M run) (R : Nat → Trace → Prop)
    (hR0 : ∀ h, R h [])
    (hlow : ∀ h ev, R h ev → LowW ev)
    (hwp : ∀ (h : Nat) (s : HState), Pg.start[h]? = some s → ∀ [InvGS_gen HasLC.hasLC sailGF],
      ⊢@{IProp sailGF} wp Pr Pg.img M h (ΨR Pg.txt (R h)) s) :
    (∀ h, R h (memEvS (run.trace h))) ∧
    (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh)) ∧
    run.traceWf M ∧ noCmo M ∧ SailL.NoHavocRun Pg.start run := by
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Pg.text
    (fun h τ => R h (memEvS τ)) (fun h => hR0 h) (fun h τ hq => lowW_off (hlow h _ hq))
    (fun h s hs _ => hwp h s hs)
  have hQf : ∀ h, R h (memEvS (run.trace h)) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  exact ⟨hQf, hpart, hwf, noCmo_lowW hv fun h => hlow h _ (hQf h), hN fun _ _ hs => Prog.text_start hs⟩

/-- A program with no initial bytes holds 0 below its code. -/
theorem img_low (Pg : SProg) (hm : Pg.mem = []) {a : Int} (ha : a < codeBase 0) : Pg.img a = some 0 := by
  rw [Prog.img_mem _ (text_data _ ha)]; simp [SProg.memByte, hm]

/-- A load byte read as 0 at `a` comes from the image, when no message holds 0 there (CoreLitF `src_img0`). -/
theorem src_img0 {img : Image} {M : List PMsg} {s : Nat} {a : Int} {b : BitVec 8} (hr : memByte img M s a = some b)
    (hb : b = 0) (hno : ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.byteAt a ≠ some 0) : s = 0 := by
  cases s with
  | zero => rfl
  | succ k =>
    obtain ⟨m, hm, hmb⟩ := memByte_succ hr
    exact absurd (by rw [hmb, hb]) (hno k m hm)

/-- `b.toNat = n % 256` for a literal `n < 256` gives the byte (CoreLitF `bv_of_toNat`). -/
theorem bv_of_toNat {b : BitVec 8} {n : Nat} (h : b.toNat = n % 256) (hn : n < 256) : b = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, Nat.mod_eq_of_lt hn]; simp [Nat.mod_eq_of_lt hn]

/-- A store entry's message at `t` writes byte `a`: a write in `(lo, hi]` (CoreLitF `st_writes`, over `memEvS`). -/
theorem st_writes {P D : Type} {run : PFRun P D} {M : List PMsg} (hwf : run.traceWf M) {h : Nat} {a0 : Int}
    {d : List (BitVec 8)} {as0 vs0 : List Dsrc} {t lo hi : Nat} {a : Int}
    (he : (LStore false false a0 d as0 vs0, some t) ∈ memEvS (run.trace h)) (ht : 0 < t)
    (hb : ((if a0 ≤ a then d[(a - a0).toNat]? else none)).isSome = true) (h1 : lo < t) (h2 : t ≤ hi) :
    writesIn M a lo hi := by
  obtain ⟨m, hm, hpa, hd⟩ := st_msg hwf he
  refine writesIn_of (k := t - 1) hm ?_ (by omega) (by omega)
  rw [PF.byteAt_pd hpa hd]; exact hb

end Weak.Prom.SailL.Hart

/-! ## 4. The litmus locations (shared by the row files) -/

namespace Weak.Prom.SailL.RowF

open Weak (Dsrc dsrcOfNum)

/-- The locations (SAsm `locX`, `locY`, `locZ`). -/
abbrev lX : Int := 0x80001000
abbrev lY : Int := 0x80002000
abbrev lZ : Int := 0x80003000

/-- The register source list of `x n`. -/
abbrev ds (n : Nat) : List Dsrc := dsrcOfNum ((r5 n).toNat : Int)

/-- An aligned word in the data area. -/
theorem kaX : SailK.KAddr 0x80001000#64 4 := ⟨by decide, by decide, by decide⟩
theorem kaY : SailK.KAddr 0x80002000#64 4 := ⟨by decide, by decide, by decide⟩
theorem kaZ : SailK.KAddr 0x80003000#64 4 := ⟨by decide, by decide, by decide⟩

end Weak.Prom.SailL.RowF
