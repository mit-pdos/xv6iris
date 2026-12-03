/-
Weak/Prom: **THE DEPENDENCY ROWS** (plan of record rev 2, series U, §1.7 rows lbDatas, mpFAddr, datarfi, addrpo,
mixSca; §1.6 "Pointer rows"; §2 lane D2; decisions Q5, Q13/Q14, Rev 3 delta 3).

Every row is `sail_<row> : Prog.SailForbidden Prog.Lit.<row> O_<row>` (SRow.lean), with `O_<row>` (defined next to
the row, as `Weak.Prom.Prog.O_<row>`) exactly plan §1.7's outcome, proved THROUGH THE SAIL LOGIC: each hart's wp over
the row's Sail program (the leaves of SailLLeaf.lean at the instructions' encodings, `kpreT`), the verdict from
`sail_adequacy_textF` / `sail_adequacy_g` (the escape of addrpo) and the row kit (SailLRowKit.lean: `lb_core`,
`mp_glue`, `src_writer`, `writer_cases`, `last_order`, `qLW_out`; TraceKit's `mp_core`), and the `NoErrF` half from a
PROGRAM COVER per hart (`cover_line` below, SailKCover.lean `noErrF_of_cover`, the class lemmas through
`kstepI_sound`).  The machine-level arguments are those of the deleted U-base proofs (CoreLit.lean,
CoreLitMP.lean `lit_mpFAddr`, CoreLitDR.lean `lit_datarfi`, CoreLitAd.lean `lit_addrpo`, CoreLitM.lean
`lit_mixSca`), re-derived over machine v2's views in the logic.
* §1 the toolkit: `covLine`/`LineStep`/`cover_line` (THE COVER OF A STRAIGHT-LINE HART: one `LineStep` per
  instruction, the `j .` end idiom generically), the view facts the dependencies need (`alu_regv` — an ALU
  instruction's syntactic dependency —, `ld_winA` — the address view in a load's pre-view, rule 9 —, `loadOk_sp2` —
  M9's single read point —, `fwdView_ge_of` — the forwarded-or-later read, rule 12 / M2), and the written-label
  facts (`LowSt`, `lowSt_off`, `noCmo_low`).
* §2 lbDatas (LB+datas: `xor; ori` fake data dependency; `lb_core`).
* §3 mpFAddr (MP+fence.w.w+addr: `xor; add` fake address dependency; `mp_glue`).
* §4 datarfi (rule 12: `rfi_ldv`, a load reading its hart's own store carries the store's data view; `mp_core`).
* §5 addrpo (rule 13 through the capture view `vcap`; the escape `EAd`, `wp_doom`): **`sail_addrpo_valid` only**.
* §6 mixSca (mixed sizes, M9's single read point and `last_order`; no `ref_`, decisions Q5).
**addrpo's `NoErrF` is NOT proved** (decisions Q13): hart 1's second load dereferences the pointer it loaded, and
`NoErrF` quantifies over EVERY answer stream, so the pointer is arbitrary; no class lemma covers a load from an
arbitrary (misaligned or non-RAM) address (the walker has no device-read or trap arms; lane A1c), so the cover does
not close.  The row ships as `sail_addrpo_valid` (`SailForbidden`'s first component, plan §1.7's fallback name),
through `sail_adequacy_g` with the escape "hart 1's first load answer is not `locZ`", which refutes the outcome
directly.
Scope of every verdict here (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6; mixSca states its
mixed-size outcome over the machine's byte-wise memory only, and has no `ref_`), no devices/CMOs.
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates).
-/
import Weak.Prom.SailLRowKit
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q2_cases qLD qLW qWW qRR qLD_writer qWW_writer qRR_nots isSt isLd isLd_cons tsOf
  src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf
  obsOf_b0 kit_read0 src_of_val validRun_img byteAt_off)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (imgWord agree)
open Weak.Prom.SailS0b (ixL wrX mPin)
open Weak.Prom.SailK (KPre KAddr KStepP memA stBytes cycW ProgCover Cover WalkC walkC_of_KStepP kstepI_sound
  jSelf_classP KSide noErrF_of_cover)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_itypeU enc_rtypeU codeBase file_pc file_gpr
  file_agree start_get text_data img_mem obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The toolkit -/

/-! ### 1a. The cover of a straight-line hart -/

/-- The boundary states of a STRAIGHT-LINE hart `h`: instruction `k ≤ |prog h|` (the last is the end idiom `j .`),
the PC there, the pins, `Inv k` of the GPRs. -/
def covLine (Pg : SProg) (h : Nat) (Inv : Nat → (BitVec 5 → BitVec 64) → Prop) (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = h ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndClean ix ∧ k ≤ (Pg.prog h).length ∧ f .PC = BitVec.ofNat 64 (codeBase h + 4 * k) ∧ agree (mPin mt) f ∧
    Inv k (uxaXget f)

/-- THE STEP of instruction `k` of a straight-line hart at platform `P`: its encoding, and from `Inv k` and the kit's
premise, for every `tick` and stream, a class conclusion to the next PC whose frame meets `Inv (k + 1)`. -/
def LineStep (P : BitVec 64 → Bool) (Pg : SProg) (h : Nat) (Inv : Nat → (BitVec 5 → BitVec 64) → Prop) (k : Nat) :
    Prop :=
  ∃ i w, (Pg.code h)[k]? = some i ∧ enc i = some w ∧ ∀ (mt : Bool) (f : RegFile), Inv k (uxaXget f) →
    KPre Pg.txt mt f w → ∀ tick la, ∃ tm fC, KStepP P Pg.txt mt tick la f w tm (f .PC + 4) fC ∧
      Inv (k + 1) (uxaXget fC)

theorem pc_next {pc : BitVec 64} {b k : Nat} (h : pc = BitVec.ofNat 64 (b + 4 * k)) :
    pc + 4 = BitVec.ofNat 64 (b + 4 * (k + 1)) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, h4]
  omega

theorem jTgt_zero (pc : BitVec 64) : SailK.jTgt pc 0 = pc := by
  simp [SailK.jTgt]

/-- **THE COVER OF A STRAIGHT-LINE HART** at platform `P`: from `Inv 0` at the start file and one `LineStep` per
instruction, `covLine` is a program cover of hart `h` (the end idiom `j .` is covered generically). -/
theorem cover_line {P : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    (Inv : Nat → (BitVec 5 → BitVec 64) → Prop) (h0 : ∀ c : CPU, c.val = h → Inv 0 (uxaXget (Pg.file c)))
    (hs : ∀ k, k < (Pg.prog h).length → LineStep P Pg h Inv k) : ProgCover P Pg h (covLine Pg h Inv) := by
  refine ⟨fun s hs0 => ?_, ⟨fun s hc => ?_, fun s hc => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs0
    exact ⟨c, 0, _, _, false, hc, rfl, bndClean_none, Nat.zero_le _, by rw [file_pc, hc]; rfl, file_agree _ _,
      h0 c hc⟩
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hc
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hI⟩ := hc
    rcases Nat.lt_or_ge k (Pg.prog h).length with hlt | hge
    · obtain ⟨i, w, hci, he, hK⟩ := hs k hlt
      have hp := kpreT hP hh hci he hag hpc
      intro tick
      refine ⟨fun sc la => ?_, fun sc la res e => ?_⟩
      · obtain ⟨tm, fC, hKS, -⟩ := hK mt f hI hp tick la
        obtain ⟨g, W, wd, la', e, -⟩ := hKS.1 sc
        exact ⟨_, e⟩
      · obtain ⟨tm, fC, hKS, hI'⟩ := hK mt f hI hp tick la
        obtain ⟨g, W, wd, la', e', hpc', hag', hfr⟩ := hKS.1 sc
        rw [e'] at e
        cases e
        refine ⟨c, k + 1, g, ixL w, mt || tick, hc, rfl, hKS.2, hlt, by rw [hpc']; exact pc_next hpc, hag', ?_⟩
        rwa [show uxaXget g = uxaXget fC from funext (uxaXget_frame hfr)]
    · have hkeq : k = (Pg.prog h).length := Nat.le_antisymm hk hge
      subst hkeq
      have hci : (Pg.code h)[(Pg.prog h).length]? = some SProg.jSelf := by simp [SProg.code]
      have hp := kpreT hP hh hci Prog.enc_jSelf' hag hpc
      exact walkC_of_KStepP (fun tick la => jSelf_classP P Pg.txt mt tick la f hp)
        (fun tick la g hcl' hpc' hag' hfr => ⟨c, _, g, _, _, hc, rfl, hcl', Nat.le_refl _,
          by rw [hpc', jTgt_zero, hpc], hag', by rwa [show uxaXget g = uxaXget f from funext (uxaXget_frame hfr)]⟩)

/-! ### 1b. Views -/

/-- An ALU instruction's post (`wp_alu`): `rd` gets the view of the sources, every other GPR keeps its view. -/
theorem alu_regv (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) {rd : BitVec 5} (hrd : rd ≠ 0)
    (srcs : List Dsrc) (tick : Bool) (r : Nat) (hr1 : r ≠ 49) (hr2 : r ≠ 41) :
    regv (qWs (fpost (qpost ws LInstr) pc tvs vf) (aluL rd srcs ++ tickL tick)) r =
      if r = rd.toNat then srcsView (qpost (fpost (qpost ws LInstr) pc tvs vf) (LCtrl [])) srcs else regv ws r := by
  rw [qWs_append, tick_regv _ _ _ hr1 hr2]
  unfold aluL
  rw [if_neg hrd]
  show regv (qpost (qpost (fpost (qpost ws LInstr) pc tvs vf) (LCtrl [])) (LRegW rd.toNat srcs)) r = _
  rw [qpost_regv]
  rfl

/-- The view of `x[r]` through the fetch and the instruction's control label (`fr`). -/
theorem regv_fr (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) (r : Nat) :
    regv (fr ws pc tvs vf) r = regv ws r := rfl

theorem srcsView_reg1 (ws : PState) (r : Nat) : srcsView ws [.DReg r] = regv ws r := by
  simp [srcsView, dsrcView]

theorem srcsView_reg2 (ws : PState) (r r' : Nat) : srcsView ws [.DReg r, .DReg r'] = max (regv ws r) (regv ws r') := by
  simp [srcsView, dsrcView]

/-- **A plain load, no CMO, its ADDRESS VIEW** (rule 9): byte 0 is the memory's at its source, with no write to it
between its source and any view below the address view. -/
theorem ld_winA {w : HW} {ws : PState} {a : Int} {s : Nat} {b : BitVec 8} {r : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {vi v : Nat} (hnc : noCmo w.M) (hld : LdOk w ws a ((s, b) :: r) asrc vi)
    (hv : v ≤ srcsView ws asrc) : memByte w.img w.M s a = some b ∧ ¬ writesIn w.M a s v := by
  obtain ⟨hb, hw⟩ := PF.loadOk_b0nc hnc hld.1
  refine ⟨hb, fun hwi => hw (PF.writesIn_mono hwi ?_)⟩
  have := (PF.ldPre_ge ws false false (srcsView ws asrc)).1
  omega

/-- **THE SINGLE READ POINT (M9) of a 2-byte load whose bytes are not forwarded** (CoreKitV `loadOk_sp2`): no write
to byte 0 lies between its source and byte 1's. -/
theorem loadOk_sp2 {img : Image} {log : List PMsg} {ws : PState} {vpre : Nat} {base : Int} {t0 t1 : Nat}
    {v0 v1 : BitVec 8} (hnc : noCmo log) (h : loadOk img log ws vpre base [(t0, v0), (t1, v1)])
    (hf : ws.wFwd = ∅) : ¬ writesIn log base t0 t1 := by
  obtain ⟨⟨_, hw⟩, _⟩ := h
  have hw := hw.resolve_right (PF.noInval hnc)
  intro hc
  apply hw
  refine PF.writesIn_mono hc ?_
  have hf0 : ∀ a t, fwdHit ws a t = false := fun a t => by unfold fwdHit; rw [hf, lookupEmpty]
  simp only [hf0, Bool.false_eq_true, if_false, nonFwdMax, bytesMax]
  omega

/-- **A FORWARDED-OR-LATER READ** (rule 12's view, M2; CoreKitV `fwdView_ge_of`): after an own store `tf` with
forward view `vf` to `base` (its bank entry, its coherence floor, its message), a load's byte 0 either forwards (view
`vf`) or reads above `tf`, so its view is at least `min vf tf`. -/
theorem fwdView_ge_of {img : Image} {M : List PMsg} {ws : PState} {vpre : Nat} {base : Int} {t : Nat} {v : BitVec 8}
    {r : List (Nat × BitVec 8)} {tf vf : Nat} {m : PMsg} (hnc : noCmo M) (hlo : loadOk img M ws vpre base ((t, v) :: r))
    (hfwd : get? ws.wFwd base = some (tf, vf)) (hcoh : tf ≤ coh ws base) (hm : M[tf - 1]? = some m)
    (hcov : (m.byteAt base).isSome = true) (htf : 0 < tf) : min vf tf ≤ fwdView ws false base t := by
  unfold fwdView
  rw [hfwd]
  show min vf tf ≤ (if t = tf then vf else t)
  split
  · omega
  · have hw := (PF.loadOk_b0nc hnc hlo).2
    rcases Nat.lt_or_ge t tf with h | h
    · exact absurd (PF.writesIn_of (k := tf - 1) hm hcov (by omega) (by omega)) hw
    · omega

/-! ### 1c. Written labels -/

/-- Every write of a trace whose timestamped entries are plain stores below the code (`< codeBase 0`) is off the
text, and no message is a cache-block operation. -/
def LowSt (ev : Trace) : Prop :=
  ∀ e ∈ ev, e.2.isSome = true → ∃ a d asr vsr, e.1 = LStore false false a d asr vsr ∧ a + d.length ≤ codeBase 0

theorem lowSt_off {P : SProg} {τ : Trace} (h : LowSt (memEvS τ)) : ∀ e ∈ τ, e.2.isSome = true → wrOff P.text e.1 :=
  wrOff_of (R := LowSt) (fun ev hR e he hs b d hlw j hj => by
    obtain ⟨a, d', asr, vsr, hl, hlt⟩ := hR e he hs
    rw [hl] at hlw
    obtain ⟨rfl, rfl⟩ := PF.lw_st hlw
    exact text_data _ (by omega)) h

theorem noCmo_low {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (hL : ∀ h, LowSt (memEvS (run.trace h))) : noCmo M :=
  noCmo_of hv (fun hh e he hs k b len a hcm => by
    obtain ⟨_, _, _, _, hl, _⟩ := hL hh e (List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩) hs
    rw [hl] at hcm; cases hcm)

theorem lowSt_nil : LowSt [] := fun _ he => by cases he

/-- A message at `y` of `n` bytes holds no byte of `[x, x + m)` when the ranges are disjoint. -/
theorem byteAt_disj {m : PMsg} {x y : Int} {n k : Nat} (hpa : m.pa = y) (hl : m.data.length = n)
    (h : x + k ≤ y ∨ y + n ≤ x) {j : Nat} (hj : j < k) : m.byteAt (x + j) = none :=
  byteAt_off hpa (by omega)

end Weak.Prom.SailL

/-! ## 2. lbDatas (row 3, `BASIC_2_THREAD/LB+datas`) -/

namespace Weak.Prom.Prog

/-- **`O_lbDatas`** (plan §1.7): both harts' first loads return 1. -/
def O_lbDatas (T : Nat → List PLabel) (_ : Nat → Nat) : Prop := obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

end Weak.Prom.Prog

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q2_cases qLD qLW qWW qRR qLD_writer qWW_writer qRR_nots isSt isLd isLd_cons tsOf
  src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf
  obsOf_b0 kit_read0 src_of_val validRun_img byteAt_off)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (imgWord agree)
open Weak.Prom.SailS0b (ixL wrX mPin)
open Weak.Prom.SailK (KPre KAddr KStepP memA stBytes cycW ProgCover Cover WalkC walkC_of_KStepP kstepI_sound
  jSelf_classP KSide noErrF_of_cover)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_itypeU enc_rtypeU codeBase file_pc file_gpr
  file_agree start_get text_data img_mem obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel
open Weak.Prom.Prog.Lit (lbDatas lbDatas_wf)

theorem lbDatas_code {h : Nat} (hh : h < 2) :
    lbDatas.code h = [Prog.Asm.lw 5 6, Prog.Asm.xor 7 5 5, Prog.Asm.ori 7 7 1, Prog.Asm.sw 7 8, SProg.jSelf] := by
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl

theorem lbDatas_end {h : Nat} (hh : h < 2) : lbDatas.endPC h = codeBase h + 4 * 4 := by
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl

section lbDatasH

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **The LB+datas hart in the logic**: `lw x5,0(x6); xor x7,x5,x5; ori x7,x7,1; sw x7,0(x8); j .` proves `qLD`
(every byte's source of the load below the store): the load puts its answers' sources below the view of `x5`
(`ld_ldvj`, `ldW_regv`), `xor` and `ori` carry it to `x7` (a syntactic dependency, `alu_regv`), the store's data
source is `x7` (EXT). -/
theorem lbDatas_hart (M : List PMsg) (c : CPU) {h : Nat} (hh : h < 2) (hc : c.val = h) {ax ay : BitVec 64}
    (hx : uxaXget (lbDatas.file c) (r5 6) = ax) (hy : uxaXget (lbDatas.file c) (r5 8) = ay)
    (hax : KAddr ax 4) (hay : KAddr ay 4) :
    ⊢@{IProp GF} wp lbDatas.img M h (ΨR lbDatas.txt (qLD M (paZ ax) (paZ ay) 4 [.DReg 6] [.DReg 8] [.DReg 7]))
      (hartInit c (lbDatas.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hhl : h < lbDatas.harts.length := hh
  have he0 := enc_loadU (r5 6) (r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_rtypeU (r5 5) (r5 5) (r5 7) .XOR _ _ rfl rfl
  have he2 := enc_itypeU (r5 7) (r5 7) (BitVec.ofInt 12 1) .ORI _ rfl
  have he3 := enc_storeU (r5 8) (r5 7) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hp0 : lbDatas.file c .PC = BitVec.ofNat 64 (codeBase h + 4 * 0) := by rw [file_pc, hc, Nat.mul_zero, Nat.add_zero]
  have ha0 : paZ (uxaXget (lbDatas.file c) (r5 6) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [hx]; simp
  -- `lw x5,0(x6)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT lbDatas_wf (k := 0) hhl (by rw [lbDatas_code hh]; rfl) he0 (file_agree _ _) hp0)
    (by rw [hx]; simpa using hax)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLD, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hp1 : g1 .PC = BitVec.ofNat 64 (codeBase h + 4 * 1) := by rw [hpc1]; exact pc_next hp0
  have hg1 := funext (uxaXget_frame hfr1)
  -- the data dependency: every byte's source is below the view of `x5`
  have hv5 : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 5 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 5).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj rfl p hp
  -- `xor x7,x5,x5`
  iapply (wp_alu (AluC.rtype .XOR) hcl1 he1
    (kpreT lbDatas_wf (k := 1) hhl (by rw [lbDatas_code hh]; rfl) he1 hag1 hp1))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hp2 : g2 .PC = BitVec.ofNat 64 (codeBase h + 4 * 2) := by rw [hpc2]; exact pc_next hp1
  have hg2 := funext (uxaXget_frame hfr2)
  have hv7 : ∀ p ∈ ltvs0, p.1 ≤ regv ws2 7 := by
    intro p hp
    rw [hws2]
    show p.1 ≤ regv _ (r5 7).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 5, .DReg 5]
    rw [srcsView_reg2]
    exact Nat.le_trans (hv5 p hp) (Nat.le_max_left _ _)
  -- `ori x7,x7,1`
  iapply (wp_alu (AluC.itype .ORI) hcl2 he2
    (kpreT lbDatas_wf (k := 2) hhl (by rw [lbDatas_code hh]; rfl) he2 hag2 hp2))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  have hp3 : g3 .PC = BitVec.ofNat 64 (codeBase h + 4 * 3) := by rw [hpc3]; exact pc_next hp2
  have hg3 := funext (uxaXget_frame hfr3)
  have hv7' : ∀ p ∈ ltvs0, p.1 ≤ regv ws3 7 := by
    intro p hp
    rw [hws3]
    show p.1 ≤ regv _ (r5 7).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 7]
    rw [srcsView_reg1]
    exact hv7 p hp
  have e7 : ∀ (f : RegFile) v, uxaXget (wrX f (r5 7) v) (r5 8) = uxaXget f (r5 8) := fun _ _ => rfl
  have e5 : ∀ (f : RegFile) v, uxaXget (wrX f (r5 5) v) (r5 8) = uxaXget f (r5 8) := fun _ _ => rfl
  have h8 : uxaXget g3 (r5 8) = ay := by rw [hg3, e7, hg2, e7, hg1, e5, hy]
  have ha3 : paZ (memA g3 (BitVec.ofInt 12 0) (r5 8)) = paZ ay := by rw [memA, h8]; simp
  -- `sw x7,0(x8)`
  iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he3
    (kpreT lbDatas_wf (k := 3) hhl (by rw [lbDatas_code hh]; rfl) he3 hag3 hp3)
    (by rw [memA, h8]; simpa using hay)
    (fun tvs vf ts hst _ => by
      rw [stLab, ha3, hev3, hev2, hev1]
      dsimp only [qLD, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 4 _, ⟨ts, by have := hst.2.2; omega, rfl⟩,
        fun _ p hp => ?_⟩
      have h1 := (stOk_lt hst).2.1
      rw [show Weak.dsrcOfNum ((r5 7).toNat : Int) = [.DReg 7] by decide, srcsView_reg1, regv_fr] at h1
      exact Nat.lt_of_le_of_lt (hv7' p hp) h1))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %ts %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
  -- `j .` forever
  iapply (wp_spinP lbDatas_wf hhl)
  · ipureintro
    exact ⟨hag4, by rw [hpc4, lbDatas_end hh]; exact pc_next hp3, hcl4⟩
  · iexact Hst

end lbDatasH

/-! ### lbDatas: the verdict -/

/-- Ψ of lbDatas (unguarded): `qLD` at `x`/`y` for hart 0, swapped for hart 1, nothing for other indices. -/
def QsLbD (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => qLD M 0x80001000 0x80002000 4 [.DReg 6] [.DReg 8] [.DReg 7] (memEvS τ)
  | 1 => fun τ => qLD M 0x80002000 0x80001000 4 [.DReg 6] [.DReg 8] [.DReg 7] (memEvS τ)
  | _ => fun τ => memEvS τ = []

theorem qLD_low {M : List PMsg} {a b : Int} {as0 as1 vs1 : List Dsrc} {ev : Trace}
    (hb : b + 4 ≤ (codeBase 0 : Int)) (h : qLD M a b 4 as0 as1 vs1 ev) : LowSt ev := by
  intro e he hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨d, hd, rfl⟩ := qLD_writer h he ht
  exact ⟨b, d, as1, vs1, rfl, by rw [hd]; exact hb⟩

/-- lbDatas's cover invariant: `x6` and `x8` hold the hart's addresses. -/
def invLbD (ax ay : BitVec 64) (_ : Nat) (X : BitVec 5 → BitVec 64) : Prop := X (r5 6) = ax ∧ X (r5 8) = ay

theorem cover_lbDatas (P : BitVec 64 → Bool) {h : Nat} (hh : h < 2) {ax ay : BitVec 64}
    (h0 : ∀ c : CPU, c.val = h → uxaXget (lbDatas.file c) (r5 6) = ax ∧ uxaXget (lbDatas.file c) (r5 8) = ay)
    (hax : KAddr ax 4) (hay : KAddr ay 4) : ProgCover P lbDatas h (covLine lbDatas h (invLbD ax ay)) := by
  have he0 := enc_loadU (r5 6) (r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_rtypeU (r5 5) (r5 5) (r5 7) .XOR _ _ rfl rfl
  have he2 := enc_itypeU (r5 7) (r5 7) (BitVec.ofInt 12 1) .ORI _ rfl
  have he3 := enc_storeU (r5 8) (r5 7) (BitVec.ofInt 12 0) 4 2#3 rfl
  refine cover_line lbDatas_wf hh _ h0 (fun k hk => ?_)
  rw [show (lbDatas.prog h).length = 4 by rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl] at hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨_, _, by rw [lbDatas_code hh]; rfl, he0, fun mt f hI hp tick la =>
      ⟨_, _, kstepI_sound P _ mt tick la f he0 hp ⟨by decide, by rw [hI.1]; simpa using hax⟩, hI⟩⟩
  · exact ⟨_, _, by rw [lbDatas_code hh]; rfl, he1, fun mt f hI hp tick la =>
      ⟨_, _, kstepI_sound P _ mt tick la f he1 hp trivial, hI⟩⟩
  · exact ⟨_, _, by rw [lbDatas_code hh]; rfl, he2, fun mt f hI hp tick la =>
      ⟨_, _, kstepI_sound P _ mt tick la f he2 hp trivial, hI⟩⟩
  · exact ⟨_, _, by rw [lbDatas_code hh]; rfl, he3, fun mt f hI hp tick la =>
      ⟨_, _, kstepI_sound P _ mt tick la f he3 hp ⟨by decide, by rw [memA, hI.2]; simpa using hay⟩, hI⟩⟩

/-- **`Prog.NoErrF lbDatas`**: one straight-line cover per hart. -/
theorem lbDatas_noErrF : Prog.NoErrF lbDatas :=
  noErrF_of_cover fun h hh => by
    have h2 : h < 2 := hh
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · exact ⟨_, cover_lbDatas _ (by decide) (fun c hc => ⟨by rw [file_gpr, hc], by rw [file_gpr, hc]⟩)
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩⟩
    · exact ⟨_, cover_lbDatas _ (by decide) (fun c hc => ⟨by rw [file_gpr, hc], by rw [file_gpr, hc]⟩)
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩⟩

/-- **`sail_lbDatas`** (plan §1.7 row 3, `BASIC_2_THREAD/LB+datas`): LB with the fake data dependency
`xor t,a,a; ori t,t,1` is FORBIDDEN on Sail, through the logic (`lbDatas_hart`, `lb_core`), and no hart havocs
(`lbDatas_noErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_lbDatas : Prog.SailForbidden lbDatas Prog.O_lbDatas := by
  refine ⟨fun d0 M run hv ho => ?_, lbDatas_noErrF⟩
  have ho0 : run.obsLoad 0 0 = some 1 := by rw [obsLoad_obsL]; exact ho.1
  have ho1 : run.obsLoad 1 0 = some 1 := by rw [obsLoad_obsL]; exact ho.2
  have hQT : ∀ h τ, QsLbD M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff lbDatas.text e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact lowSt_off (qLD_low (by decide) hq)
    | 1, hq => exact lowSt_off (qLD_low (by decide) hq)
    | n + 2, hq => exact lowSt_off (by rw [show memEvS τ = [] from hq]; exact lowSt_nil)
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv lbDatas.text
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
  have hQf : ∀ h, QsLbD M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnot : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with
    | n + 2, _, _ => exact hQf (n + 2)
  have hnc : noCmo M := noCmo_low hv (fun h => match h with
    | 0 => qLD_low (by decide) (hQf 0)
    | 1 => qLD_low (by decide) (hQf 1)
    | n + 2 => by rw [show memEvS (run.trace (n + 2)) = [] from hQf (n + 2)]; exact lowSt_nil)
  have himg := validRun_img hv.1
  have hz : ∀ a : Int, a < codeBase 0 → run.cfg.pcImg a = some 0 := fun a ha => by
    rw [himg, img_mem _ (text_data _ ha)]; rfl
  exact lb_core hpart hwf hnc (a := 0) (b := 1) (x := 0x80001000) (y := 0x80002000)
    (fun j hj => hz _ (by simp only [codeBase]; omega)) (fun j hj => hz _ (by simp only [codeBase]; omega))
    (fun m hpa hl j hj => byteAt_disj hpa hl (.inl (by omega)) hj)
    (fun m hpa hl j hj => byteAt_disj hpa hl (.inr (by omega)) hj)
    (hQf 0) (hQf 1) hnot (by decide) (by decide) ⟨ho0, ho1⟩

end Weak.Prom.SailL

/-! ## 3. mpFAddr (row 9, `SAFE/MP+fence.w.w+addr`) -/

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q2_cases qLD qLW qWW qRR qLD_writer qWW_writer qRR_nots isSt isLd isLd_cons tsOf
  src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf
  obsOf_b0 kit_read0 src_of_val validRun_img byteAt_off byteAt_none_of byteAt_some_of)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (imgWord agree)
open Weak.Prom.SailS0b (ixL wrX mPin)
open Weak.Prom.SailK (KPre KAddr KStepP memA stBytes cycW ProgCover Cover WalkC walkC_of_KStepP kstepI_sound
  jSelf_classP KSide noErrF_of_cover fenceLs)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_itypeU enc_rtypeU codeBase file_pc file_gpr
  file_agree start_get text_data img_mem obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel
open Weak.Prom.Prog.Lit (mpFAddr mpFAddr_wf)

/-- **`O_mpFAddr`** (plan §1.7, "as mpFF"): hart 1's flag load returns 1 and its data load 0. -/
def _root_.Weak.Prom.Prog.O_mpFAddr (T : Nat → List PLabel) (_ : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

/-- The data `x = locX` and the flag `y = locY`. -/
abbrev xD : Int := 0x80001000
abbrev yD : Int := 0x80002000

/-- A writer's `qWW` and a reader's `qRR` constrain their writes to plain stores below the code. -/
theorem qWW_low {a0 a1 : Int} {d0 d1 : List (BitVec 8)} {as0 vs0 as1 vs1 : List Dsrc} {ev : Trace}
    (h0 : a0 + d0.length ≤ (codeBase 0 : Int)) (h1 : a1 + d1.length ≤ (codeBase 0 : Int))
    (h : qWW a0 a1 d0 d1 as0 vs0 as1 vs1 ev) : LowSt ev := by
  intro e he hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  rcases qWW_writer h he ht with rfl | ⟨rfl, _⟩
  · exact ⟨_, _, _, _, rfl, h0⟩
  · exact ⟨_, _, _, _, rfl, h1⟩

theorem qRR_low {M : List PMsg} {a0 a1 : Int} {n : Nat} {as0 as1 : List Dsrc} {ev : Trace}
    (h : qRR M a0 a1 n as0 as1 ev) : LowSt ev := by
  intro e he hs
  rw [qRR_nots h he] at hs; cases hs

theorem wrX_7 (f : RegFile) (v : BitVec 64) : uxaXget (wrX f (r5 7) v) (r5 7) = v := rfl
theorem wrX_10 (f : RegFile) (v : BitVec 64) : uxaXget (wrX f (r5 10) v) (r5 10) = v := rfl

section mpFAddrH

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **The writer in the logic** (mpFF's hart 0): `sw x5,0(x6); fence w,w; sw x5,0(x7); j .` proves `qWW x y`. -/
theorem mpFAddr_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp mpFAddr.img M 0
      (ΨR mpFAddr.txt (qWW xD yD (stBytes 4 1) (stBytes 4 1) [.DReg 6] [.DReg 5] [.DReg 7] [.DReg 5]))
      (hartInit c (mpFAddr.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_storeU (r5 6) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 1#4 1#4
  have he2 := enc_storeU (r5 7) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : mpFAddr.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h5 : uxaXget (mpFAddr.file c) (r5 5) = 1#64 := by rw [file_gpr, hc]; decide
  have h6 : uxaXget (mpFAddr.file c) (r5 6) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h7 : uxaXget (mpFAddr.file c) (r5 7) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have hlab0 : stLab (mpFAddr.file c) 4 (BitVec.ofInt 12 0) (r5 5) (r5 6) =
      LStore false false xD (stBytes 4 1) [.DReg 6] [.DReg 5] := by
    simp only [stLab, memA, h6, h5]; decide
  -- `sw x5,0(x6)`
  iapply (wp_sw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mpFAddr_wf (h := 0) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [memA, h6]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0] at hev1
  have hpc1' : g1 .PC = 0x80400004#64 := by rw [hpc1, hpc0]; rfl
  -- `fence w,w`
  iapply (wp_fence (pred := 1#4) (succ := 1#4) hcl1 he1 (by decide)
    (kpreT mpFAddr_wf (h := 0) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80400008#64 := by rw [hpc2, hpc1']; rfl
  have h5' : uxaXget g2 (r5 5) = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, h5]
  have h7' : uxaXget g2 (r5 7) = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, h7]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) (r5 5) (r5 7) =
      LStore false false yD (stBytes 4 1) [.DReg 7] [.DReg 5] := by
    simp only [stLab, memA, h7', h5']; decide
  -- the order fact: `tx` is below the store floor after the fence
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, show fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw x5,0(x7)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT mpFAddr_wf (h := 0) (k := 2) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [memA, h7']; decide)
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
  iapply (wp_spinP mpFAddr_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

/-- **The address-dependent reader in the logic**: `lw x5,0(x6); xor x7,x5,x5; add x10,x9,x7; lw x8,0(x10); j .`
proves `qRR M y x` (rule 9): `xor` gives `x7` the view of `x5` although `x7 = 0` (a syntactic dependency), `add`
passes it to the address register `x10 = x`, and the second load's pre-view contains its address view, which is
above the first load's byte-0 source (`ld_ldvj`, `ldW_regv`, `alu_regv`, `ld_winA`). -/
theorem mpFAddr_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp mpFAddr.img M 1 (ΨR mpFAddr.txt (qRR M yD xD 4 [.DReg 6] [.DReg 10]))
      (hartInit c (mpFAddr.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_loadU (r5 6) (r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_rtypeU (rs1 := r5 5) (rs2 := r5 5) (rd := r5 7) .XOR _ _ rfl rfl
  have he2 := enc_rtypeU (rs1 := r5 9) (rs2 := r5 7) (rd := r5 10) .ADD _ _ rfl rfl
  have he3 := enc_loadU (r5 10) (r5 8) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have hpc0 : mpFAddr.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
  have h6 : uxaXget (mpFAddr.file c) (r5 6) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpFAddr.file c) (r5 9) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have ha0 : paZ (uxaXget (mpFAddr.file c) (r5 6) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = yD := by
    rw [h6]; rfl
  -- `lw x5,0(x6)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mpFAddr_wf (h := 1) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [h6]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = 0x80410004#64 := by rw [hpc1, hpc0]; rfl
  have hv5 : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 5 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 5).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj rfl p hp
  -- `xor x7,x5,x5`
  iapply (wp_alu (AluC.rtype .XOR) hcl1 he1
    (kpreT mpFAddr_wf (h := 1) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80410008#64 := by rw [hpc2, hpc1']; rfl
  have hv7 : ∀ p ∈ ltvs0, p.1 ≤ regv ws2 7 := by
    intro p hp
    rw [hws2]
    show p.1 ≤ regv _ (r5 7).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 5, .DReg 5]
    rw [srcsView_reg2]
    exact Nat.le_trans (hv5 p hp) (Nat.le_max_left _ _)
  have h7 : uxaXget g2 (r5 7) = 0#64 := by
    rw [uxaXget_frame hfr2, wrX_7]
    exact BitVec.xor_self
  have h9' : uxaXget g2 (r5 9) = 0x80001000#64 := by
    rw [uxaXget_frame hfr2, show ∀ (f : RegFile) v, uxaXget (wrX f (r5 7) v) (r5 9) = uxaXget f (r5 9) from
      fun _ _ => rfl, uxaXget_frame hfr1, show ∀ (f : RegFile) v, uxaXget (wrX f (r5 5) v) (r5 9) = uxaXget f (r5 9)
      from fun _ _ => rfl, h9]
  -- `add x10,x9,x7`
  iapply (wp_alu (AluC.rtype .ADD) hcl2 he2
    (kpreT mpFAddr_wf (h := 1) (k := 2) (by decide) rfl he2 hag2 (by rw [hpc2']; decide)))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  have hpc3' : g3 .PC = 0x8041000c#64 := by rw [hpc3, hpc2']; rfl
  have hv10 : ∀ p ∈ ltvs0, p.1 ≤ regv ws3 10 := by
    intro p hp
    rw [hws3]
    show p.1 ≤ regv _ (r5 10).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 9, .DReg 7]
    rw [srcsView_reg2]
    exact Nat.le_trans (hv7 p hp) (Nat.le_max_right _ _)
  have h10 : uxaXget g3 (r5 10) = 0x80001000#64 := by
    rw [uxaXget_frame hfr3, wrX_10]
    show uxaXget g2 (r5 9) + uxaXget g2 (r5 7) = _
    rw [h9', h7]; rfl
  have ha3 : paZ (uxaXget g3 (r5 10) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xD := by rw [h10]; rfl
  -- `lw x8,0(x10)`
  iapply (wp_lw (ws := ws3) (τ := tr3) hcl3 he3
    (kpreT mpFAddr_wf (h := 1) (k := 3) (by decide) rfl he3 hag3 (by rw [hpc3']; decide))
    (by unfold SailK.KAddr; rw [h10]; decide)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, ha3, hev3, hev2, hev1]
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
      have hs0 := hv10 (s0, b0) (by rw [e0]; exact List.mem_cons_self ..)
      rw [e0]
      have := (ld_winA (w := ⟨mpFAddr.img, M, 1⟩) hnc hld (v := s0) (by
        rw [show Weak.dsrcOfNum ((r5 10).toNat : Int) = [.DReg 10] by decide, srcsView_reg1, regv_fr]
        exact hs0)).2
      rw [ha3] at this
      exact this))
  iframe Hst
  inext
  iintro %tick4 %la4 %tvs4 %vf4 %ltvs1 %vi1 %g4 %tr4 %ws4 %_ %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
  -- `j .` forever
  iapply (wp_spinP mpFAddr_wf (h := 1) (by decide))
  · ipureintro
    exact ⟨hag4, by rw [hpc4, hpc3']; rfl, hcl4⟩
  · iexact Hst

end mpFAddrH

/-! ### mpFAddr: no error -/

/-- Hart 0's cover invariant: `x5 = 1`, `x6 = x`, `x7 = y`. -/
def invMpA0 (_ : Nat) (X : BitVec 5 → BitVec 64) : Prop :=
  X (r5 5) = 1#64 ∧ X (r5 6) = 0x80001000#64 ∧ X (r5 7) = 0x80002000#64

/-- Hart 1's cover invariant: `x6 = y`, `x9 = x`; `x7 = 0` after the `xor`, `x10 = x` after the `add`. -/
def invMpA1 (k : Nat) (X : BitVec 5 → BitVec 64) : Prop :=
  X (r5 6) = 0x80002000#64 ∧ X (r5 9) = 0x80001000#64 ∧ (2 ≤ k → X (r5 7) = 0#64) ∧
    (3 ≤ k → X (r5 10) = 0x80001000#64)

theorem mpFAddr_noErrF : Prog.NoErrF mpFAddr :=
  noErrF_of_cover fun h hh => by
    have h2 : h < 2 := hh
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · have he0 := enc_storeU (r5 6) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
      have he1 := enc_fenceU (r5 0) (r5 0) 0#4 1#4 1#4
      have he2 := enc_storeU (r5 7) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
      refine ⟨_, cover_line mpFAddr_wf (h := 0) (by decide) invMpA0
        (fun c hc => ⟨by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide⟩)
        (fun k hk => ?_)⟩
      rw [show (mpFAddr.prog 0).length = 3 from rfl] at hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
          ⟨by decide, by unfold KAddr; rw [memA, hI.2.1]; decide⟩, hI⟩⟩
      · exact ⟨_, _, rfl, he1, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he1 hp
          ⟨rfl, rfl, rfl, by decide⟩, hI⟩⟩
      · exact ⟨_, _, rfl, he2, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he2 hp
          ⟨by decide, by unfold KAddr; rw [memA, hI.2.2]; decide⟩, hI⟩⟩
    · have he0 := enc_loadU (r5 6) (r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
      have he1 := enc_rtypeU (rs1 := r5 5) (rs2 := r5 5) (rd := r5 7) .XOR _ _ rfl rfl
      have he2 := enc_rtypeU (rs1 := r5 9) (rs2 := r5 7) (rd := r5 10) .ADD _ _ rfl rfl
      have he3 := enc_loadU (r5 10) (r5 8) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
      refine ⟨_, cover_line mpFAddr_wf (h := 1) (by decide) invMpA1
        (fun c hc => ⟨by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩)
        (fun k hk => ?_)⟩
      rw [show (mpFAddr.prog 1).length = 4 from rfl] at hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
          ⟨by decide, by unfold KAddr; rw [hI.1]; decide⟩, ⟨hI.1, hI.2.1, fun h => absurd h (by decide),
            fun h => absurd h (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he1, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he1 hp trivial,
          ⟨hI.1, hI.2.1, fun _ => by rw [wrX_7]; exact BitVec.xor_self,
            fun h => absurd h (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he2, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he2 hp trivial,
          ⟨hI.1, hI.2.1, fun _ => hI.2.2.1 (by decide), fun _ => by
            rw [wrX_10]
            show uxaXget f (r5 9) + uxaXget f (r5 7) = _
            rw [hI.2.1, hI.2.2.1 (by decide)]; rfl⟩⟩⟩
      · exact ⟨_, _, rfl, he3, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he3 hp
          ⟨by decide, by unfold KAddr; rw [hI.2.2.2 (by decide)]; decide⟩,
          ⟨hI.1, hI.2.1, fun _ => hI.2.2.1 (by decide), fun _ => hI.2.2.2 (by decide)⟩⟩⟩

/-! ### mpFAddr: the verdict -/

/-- Ψ of mpFAddr (unguarded): the writer, the address-dependent reader, nothing for other indices. -/
def QsMpA (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => qWW xD yD (stBytes 4 1) (stBytes 4 1) [.DReg 6] [.DReg 5] [.DReg 7] [.DReg 5] (memEvS τ)
  | 1 => fun τ => qRR M yD xD 4 [.DReg 6] [.DReg 10] (memEvS τ)
  | _ => fun τ => memEvS τ = []

/-- **`sail_mpFAddr`** (plan §1.7 row 9, `SAFE/MP+fence.w.w+addr`): MP with the writer's `fence w,w` and the
reader's fake address dependency `xor t,a,a; add q,p,t` is FORBIDDEN on Sail, through the logic (`mpFAddr_h0`,
`mpFAddr_h1`, `mp_glue`), and no hart havocs (`mpFAddr_noErrF`).  Scope (decisions Q2): no FENCE.I,
fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_mpFAddr : Prog.SailForbidden mpFAddr Prog.O_mpFAddr := by
  refine ⟨fun d0 M run hv ho => ?_, mpFAddr_noErrF⟩
  have hlow : ∀ h τ, QsMpA M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => qWW_low (by decide) (by decide) hq
    | 1, hq => qRR_low hq
    | n + 2, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv mpFAddr.text
    (QsMpA M) (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mpFAddr_h0 M c hc
      | 1, _, hc => exact mpFAddr_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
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

end Weak.Prom.SailL

/-! ## 4. datarfi (row 16, manual `litmus_datarfi`; rule 12) -/

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q4 q4_cases qWW qRR qWW_writer isSt isLd isLd_cons tsOf src0 PFRun PFRun.trace
  PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf obsOf_b0 kit_read0
  validRun_img byteAt_off byteAt_none_of byteAt_some_of mp_core write_msg lw_st)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (imgWord agree)
open Weak.Prom.SailS0b (ixL wrX mPin)
open Weak.Prom.SailK (KPre KAddr KStepP memA stBytes cycW ProgCover kstepI_sound noErrF_of_cover fenceLs)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_itypeU enc_rtypeU codeBase file_pc file_gpr
  file_agree start_get text_data img_mem obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel
open Weak.Prom.Prog.Lit (datarfi datarfi_wf)

/-- **`O_datarfi`** (plan §1.7): hart 1's first load (`y`) returns 1 and its third (`x`, address-dependent on the
read of its own store) returns 0. -/
def _root_.Weak.Prom.Prog.O_datarfi (T : Nat → List PLabel) (_ : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 2 = some 0

/-- The location `z = locZ`. -/
abbrev zD : Int := 0x80003000

/-- **RULE 12 (M2): A LOAD READING ITS HART'S OWN STORE CARRIES THE STORE'S DATA VIEW** (CoreLitDR's argument).  A
plain store of `dat` at `a` (its `StOk` at `ws`), its tick, then a plain load at `a` at the next instruction's front
`fr`: with no CMO, every view below the store's data view is below the load-result view — byte 0 either forwards
(view `fv ≥ vd`) or reads at or above the store's timestamp `ts > vd` (`fwdView_ge_of`). -/
theorem rfi_ldv {w : HW} {ws : PState} {a : Int} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {ts : Nat}
    (hnc : noCmo w.M) (hst : StOk w ws a dat asrc vsrc ts) (hn : 0 < dat.length) (tick : Bool) (pc : Int)
    (tvs : List (Nat × BitVec 8)) (vf : Nat) {ltvs : List (Nat × BitVec 8)} {asrc' : List Dsrc} {vi : Nat}
    (hld : LdOk w (fr (qWs (stPost ws a dat.length asrc vsrc ts) (tickL tick)) pc tvs vf) a ltvs asrc' vi)
    (hl : ltvs ≠ []) {v : Nat} (hv : v ≤ srcsView ws vsrc) :
    v ≤ (ldPost (fr (qWs (stPost ws a dat.length asrc vsrc ts) (tickL tick)) pc tvs vf) a ltvs asrc' vi).wLdv := by
  obtain ⟨⟨t, b⟩, r, rfl⟩ : ∃ p r, ltvs = p :: r := by
    cases ltvs with
    | nil => exact absurd rfl hl
    | cons p r => exact ⟨p, r, rfl⟩
  have hvi := invalCite_vi0 (noInvalS hnc) hld.2
  subst hvi
  unfold ldPost; rw [loadRunV_zero]
  have hlr := (PF.loadRun_b0 (fr (qWs (stPost ws a dat.length asrc vsrc ts) (tickL tick)) pc tvs vf) false false
    (srcsView (fr (qWs (stPost ws a dat.length asrc vsrc ts) (tickL tick)) pc tvs vf) asrc') a t b r).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hco, hfw⟩ :=
    PF.storeRun_mono ws false (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) a dat.length ts
  have ef : (fr (qWs (stPost ws a dat.length asrc vsrc ts) (tickL tick)) pc tvs vf).wFwd =
      (storeRun ws false (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) a dat.length ts).wFwd := by
    cases tick <;> rfl
  have ec : coh (fr (qWs (stPost ws a dat.length asrc vsrc ts) (tickL tick)) pc tvs vf) a =
      coh (storeRun ws false (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) a dat.length ts) a := by
    cases tick <;> rfl
  have hc0 := hco 0 hn
  rw [show a + ((0 : Nat) : Int) = a by omega] at hc0
  have hts := stOk_lt hst
  have hfv := fwdView_ge_of hnc hld.1 (by rw [ef, hfw a, if_pos ⟨Int.le_refl a, by omega⟩]) (by rw [ec]; exact hc0)
    hst.1 (by rw [PF.byteAt_eq]; simp [hn]) (by omega)
  omega

/-- Hart 1's pattern: `ld y`, `st z` (its data from `x10`), `ld z`, `ld x` with no write to `x` in `(s3, s0]`. -/
def qDR1 (M : List PMsg) : Trace → Prop :=
  q4 (isLd yD 4 [.DReg 9]) (fun _ e1 => ∃ d, d.length = 4 ∧ isSt zD d [.DReg 18] [.DReg 10] e1)
    (fun _ _ e2 => isLd zD 4 [.DReg 18] e2)
    (fun e0 _ _ e3 => isLd xD 4 [.DReg 8] e3 ∧ (noCmo M → ¬ writesIn M xD (src0 e3) (src0 e0)))

/-- Hart 1's timestamped entry is its store to `z`. -/
theorem qDR1_writer {M : List PMsg} {ev : Trace} {e : PEv} {t : Nat} (hQ : qDR1 M ev) (he : e ∈ ev)
    (ht : e.2 = some t) : ∃ d, d.length = 4 ∧ e = (LStore false false zD d [.DReg 18] [.DReg 10], some t) := by
  have hst : ∀ e1, (∃ d, d.length = 4 ∧ isSt zD d [.DReg 18] [.DReg 10] e1) → e = e1 →
      ∃ d, d.length = 4 ∧ e = (LStore false false zD d [.DReg 18] [.DReg 10], some t) := by
    rintro e1 ⟨d, hd, t1, _, rfl⟩ rfl
    cases ht; exact ⟨d, hd, rfl⟩
  have hld : ∀ {a n asrc} e', isLd a n asrc e' → e = e' → False := by
    rintro a n asrc e' ⟨_, rfl, _⟩ rfl; cases ht
  rcases q4_cases hQ with rfl | ⟨e0, rfl, h0⟩ | ⟨e0, e1, rfl, h0, h1⟩ | ⟨e0, e1, e2, rfl, h0, h1, h2⟩ |
      ⟨e0, e1, e2, e3, rfl, h0, h1, h2, h3, -⟩
  · cases he
  · exact (hld _ h0 (List.mem_singleton.1 he)).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · exact (hld _ h0 he).elim
    · exact hst _ h1 he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he
    · exact (hld _ h0 he).elim
    · exact hst _ h1 he
    · exact (hld _ h2 he).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he
    · exact (hld _ h0 he).elim
    · exact hst _ h1 he
    · exact (hld _ h2 he).elim
    · exact (hld _ h3 he).elim

theorem qDR1_low {M : List PMsg} {ev : Trace} (h : qDR1 M ev) : LowSt ev := by
  intro e he hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨d, hd, rfl⟩ := qDR1_writer h he ht
  exact ⟨_, _, _, _, rfl, by rw [hd]; decide⟩

theorem wrX_6 (f : RegFile) (v : BitVec 64) : uxaXget (wrX f (r5 6) v) (r5 6) = v := rfl
theorem wrX_8 (f : RegFile) (v : BitVec 64) : uxaXget (wrX f (r5 8) v) (r5 8) = v := rfl
theorem wrX_12 (f : RegFile) (v : BitVec 64) : uxaXget (wrX f (r5 12) v) (r5 12) = v := rfl

section datarfiH

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **The writer in the logic**: `li x6,1; sw x6,0(x8); fence w,w; sw x6,0(x9); j .` proves `qWW x y`. -/
theorem datarfi_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp datarfi.img M 0
      (ΨR datarfi.txt (qWW xD yD (stBytes 4 1) (stBytes 4 1) [.DReg 8] [.DReg 6] [.DReg 9] [.DReg 6]))
      (hartInit c (datarfi.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := enc_itypeU (r5 0) (r5 6) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he0 := enc_storeU (r5 8) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 1#4 1#4
  have he2 := enc_storeU (r5 9) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : datarfi.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (datarfi.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (datarfi.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x6,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT datarfi_wf (h := 0) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80400004#64 := by rw [hpcA0, hpc0]; rfl
  have g6 : uxaXget g0 (r5 6) = 1#64 := by rw [uxaXget_frame hfr0, wrX_6]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 6) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 6) v) (r5 9) = uxaXget f (r5 9) from fun _ _ => rfl, h9]
  have hlab0 : stLab g0 4 (BitVec.ofInt 12 0) (r5 6) (r5 8) =
      LStore false false xD (stBytes 4 1) [.DReg 8] [.DReg 6] := by
    simp only [stLab, memA, g8, g6]; decide
  -- `sw x6,0(x8)`
  iapply (wp_sw (ws := ws0) (τ := tr0) hcl0 he0
    (kpreT datarfi_wf (h := 0) (k := 1) (by decide) rfl he0 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [memA, g8]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0, hev0]
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0, hev0] at hev1
  have hpc1' : g1 .PC = 0x80400008#64 := by rw [hpc1, hpcA]; rfl
  -- `fence w,w`
  iapply (wp_fence (pred := 1#4) (succ := 1#4) hcl1 he1 (by decide)
    (kpreT datarfi_wf (h := 0) (k := 2) (by decide) rfl he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x8040000c#64 := by rw [hpc2, hpc1']; rfl
  have g6b : uxaXget g2 (r5 6) = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, g6]
  have g9b : uxaXget g2 (r5 9) = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, g9]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) (r5 6) (r5 9) =
      LStore false false yD (stBytes 4 1) [.DReg 9] [.DReg 6] := by
    simp only [stLab, memA, g9b, g6b]; decide
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, show fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw x6,0(x9)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT datarfi_wf (h := 0) (k := 3) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [memA, g9b]; decide)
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
  iapply (wp_spinP datarfi_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

/-- **The rule-12 reader in the logic**: `lw x10,0(x9); sw x10,0(x18); lw x11,0(x18); xor x12,x11,x11;
add x8,x8,x12; lw x13,0(x8); j .` proves `qDR1`: `lw x11,(z)` reads the hart's own `sw x10,(z)` and carries its
data view (`rfi_ldv`, above the first load's byte-0 source), the `xor`/`add` dependency carries it into the address
of `lw x13,(x)`, whose pre-view therefore contains it (`ld_winA`). -/
theorem datarfi_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp datarfi.img M 1 (ΨR datarfi.txt (qDR1 M)) (hartInit c (datarfi.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_loadU (r5 9) (r5 10) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_storeU (r5 18) (r5 10) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he2 := enc_loadU (r5 18) (r5 11) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he3 := enc_rtypeU (rs1 := r5 11) (rs2 := r5 11) (rd := r5 12) .XOR _ _ rfl rfl
  have he4 := enc_rtypeU (rs1 := r5 8) (rs2 := r5 12) (rd := r5 8) .ADD _ _ rfl rfl
  have he5 := enc_loadU (r5 8) (r5 13) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have hpc0 : datarfi.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (datarfi.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (datarfi.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have h18 : uxaXget (datarfi.file c) (r5 18) = 0x80003000#64 := by rw [file_gpr, hc]; decide
  have ha0 : paZ (uxaXget (datarfi.file c) (r5 9) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = yD := by
    rw [h9]; rfl
  -- `lw x10,0(x9)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT datarfi_wf (h := 1) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [h9]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qDR1, q4, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = 0x80410004#64 := by rw [hpc1, hpc0]; rfl
  have hv10 : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 10 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 10).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj rfl p hp
  have g18 : uxaXget g1 (r5 18) = 0x80003000#64 := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 10) v) (r5 18) = uxaXget f (r5 18) from fun _ _ => rfl, h18]
  have g8 : uxaXget g1 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 10) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, h8]
  have haz : paZ (memA g1 (BitVec.ofInt 12 0) (r5 18)) = zD := by rw [memA, g18]; rfl
  -- `sw x10,0(x18)`
  iapply (wp_sw (ws := ws1) (τ := tr1) hcl1 he1
    (kpreT datarfi_wf (h := 1) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide))
    (by unfold SailK.KAddr; rw [memA, g18]; decide)
    (fun tvs vf ts hst _ => by
      rw [stLab, haz, hev1]
      dsimp only [qDR1, q4, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 4 _, ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %tz %g2 %tr2 %ws2 %hst2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [stLab, haz, hev1] at hev2
  rw [haz] at hst2 hws2
  have hpc2' : g2 .PC = 0x80410008#64 := by rw [hpc2, hpc1']; rfl
  have g18b : uxaXget g2 (r5 18) = 0x80003000#64 := by rw [uxaXget_frame hfr2, g18]
  have g8b : uxaXget g2 (r5 8) = 0x80001000#64 := by rw [uxaXget_frame hfr2, g8]
  have haz2 : paZ (uxaXget g2 (r5 18) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = zD := by rw [g18b]; rfl
  -- `lw x11,0(x18)`: reads the own store (rule 12)
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT datarfi_wf (h := 1) (k := 2) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [g18b]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, haz2, hev2]
      dsimp only [qDR1, q4, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨_, Weak.wbytesLength 4 _, tz, by have := hst2.2.2; omega, rfl⟩, ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs2 %vi2 %g3 %tr3 %ws3 %hans2 %hld2 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  rw [ldLab, haz2, hev2] at hev3
  have hpc3' : g3 .PC = 0x8041000c#64 := by rw [hpc3, hpc2']; rfl
  have hv11 : noCmo M → ∀ p ∈ ltvs0, p.1 ≤ regv ws3 11 := by
    intro hnc p hp
    rw [hws3]
    show p.1 ≤ regv _ (r5 11).toNat
    rw [ldW_regv _ (by decide) tick3]
    rw [haz2, hws2] at hld2 ⊢
    refine rfi_ldv (w := ⟨datarfi.img, M, 1⟩) hnc hst2
      (by rw [show (stBytes 4 (uxaXget g1 (r5 10))).length = 4 from Weak.wbytesLength 4 _]; decide) tick2 _ _ _ hld2
      (fun h => by have := hans2.1; rw [h] at this; simp at this) ?_
    rw [show Weak.dsrcOfNum ((r5 10).toNat : Int) = [.DReg 10] by decide, srcsView_reg1, regv_fr]
    exact hv10 p hp
  have g8c : uxaXget g3 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr3, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 11) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, g8b]
  -- `xor x12,x11,x11`
  iapply (wp_alu (AluC.rtype .XOR) hcl3 he3
    (kpreT datarfi_wf (h := 1) (k := 3) (by decide) rfl he3 hag3 (by rw [hpc3']; decide)))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %g4 %tr4 %ws4 %hend4 %hev4 %hws4 Hst
  obtain ⟨hpc4, hag4, hfr4, hcl4⟩ := hend4
  have hpc4' : g4 .PC = 0x80410010#64 := by rw [hpc4, hpc3']; rfl
  have hv12 : noCmo M → ∀ p ∈ ltvs0, p.1 ≤ regv ws4 12 := by
    intro hnc p hp
    rw [hws4]
    show p.1 ≤ regv _ (r5 12).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 11, .DReg 11]
    rw [srcsView_reg2]
    exact Nat.le_trans (hv11 hnc p hp) (Nat.le_max_left _ _)
  have g12 : uxaXget g4 (r5 12) = 0#64 := by
    rw [uxaXget_frame hfr4, wrX_12]
    exact BitVec.xor_self
  have g8d : uxaXget g4 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr4, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 12) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, g8c]
  -- `add x8,x8,x12`
  iapply (wp_alu (AluC.rtype .ADD) hcl4 he4
    (kpreT datarfi_wf (h := 1) (k := 4) (by decide) rfl he4 hag4 (by rw [hpc4']; decide)))
  iframe Hst
  inext
  iintro %tick5 %tvs5 %vf5 %g5 %tr5 %ws5 %hend5 %hev5 %hws5 Hst
  obtain ⟨hpc5, hag5, hfr5, hcl5⟩ := hend5
  have hpc5' : g5 .PC = 0x80410014#64 := by rw [hpc5, hpc4']; rfl
  have hv8 : noCmo M → ∀ p ∈ ltvs0, p.1 ≤ regv ws5 8 := by
    intro hnc p hp
    rw [hws5]
    show p.1 ≤ regv _ (r5 8).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 8, .DReg 12]
    rw [srcsView_reg2]
    exact Nat.le_trans (hv12 hnc p hp) (Nat.le_max_right _ _)
  have g8x : uxaXget g5 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr5, wrX_8]
    show uxaXget g4 (r5 8) + uxaXget g4 (r5 12) = _
    rw [g8d, g12]; rfl
  have hax : paZ (uxaXget g5 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xD := by rw [g8x]; rfl
  -- `lw x13,0(x8)`
  iapply (wp_lw (ws := ws5) (τ := tr5) hcl5 he5
    (kpreT datarfi_wf (h := 1) (k := 5) (by decide) rfl he5 hag5 (by rw [hpc5']; decide))
    (by unfold SailK.KAddr; rw [g8x]; decide)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, hax, hev5, hev4, hev3]
      dsimp only [qDR1, q4, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨_, Weak.wbytesLength 4 _, tz, by have := hst2.2.2; omega, rfl⟩,
        ⟨ltvs2, rfl, hans2.1⟩, ⟨ltvs, rfl, hl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s0, b0⟩, r0, e0⟩ : ∃ tv r, ltvs0 = tv :: r := by
        cases ltvs0 with
        | nil => have := hans0.1; simp at this
        | cons tv r => exact ⟨tv, r, rfl⟩
      obtain ⟨⟨s1, b1⟩, r1, rfl⟩ : ∃ tv r, ltvs = tv :: r := by
        cases ltvs with
        | nil => simp at hl
        | cons tv r => exact ⟨tv, r, rfl⟩
      have hs0 := hv8 hnc (s0, b0) (by rw [e0]; exact List.mem_cons_self ..)
      rw [e0]
      have := (ld_winA (w := ⟨datarfi.img, M, 1⟩) hnc hld (v := s0) (by
        rw [show Weak.dsrcOfNum ((r5 8).toNat : Int) = [.DReg 8] by decide, srcsView_reg1, regv_fr]
        exact hs0)).2
      rw [hax] at this
      exact this))
  iframe Hst
  inext
  iintro %tick6 %la6 %tvs6 %vf6 %ltvs3 %vi3 %g6 %tr6 %ws6 %_ %_ %hend6 %_ %_ Hst
  obtain ⟨hpc6, hag6, _, hcl6⟩ := hend6
  iapply (wp_spinP datarfi_wf (h := 1) (by decide))
  · ipureintro
    exact ⟨hag6, by rw [hpc6, hpc5']; rfl, hcl6⟩
  · iexact Hst

end datarfiH

/-! ### datarfi: no error -/

/-- Hart 0's cover invariant: `x8 = x`, `x9 = y`; `x6 = 1` after the `li`. -/
def invDR0 (k : Nat) (X : BitVec 5 → BitVec 64) : Prop :=
  X (r5 8) = 0x80001000#64 ∧ X (r5 9) = 0x80002000#64 ∧ (1 ≤ k → X (r5 6) = 1#64)

/-- Hart 1's cover invariant: `x9 = y`, `x18 = z`, `x8 = x`; `x12 = 0` after the `xor`. -/
def invDR1 (k : Nat) (X : BitVec 5 → BitVec 64) : Prop :=
  X (r5 9) = 0x80002000#64 ∧ X (r5 18) = 0x80003000#64 ∧ X (r5 8) = 0x80001000#64 ∧ (4 ≤ k → X (r5 12) = 0#64)

theorem datarfi_noErrF : Prog.NoErrF datarfi :=
  noErrF_of_cover fun h hh => by
    have h2 : h < 2 := hh
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · have heA := enc_itypeU (r5 0) (r5 6) (BitVec.ofInt 12 1) .ADDI _ rfl
      have he0 := enc_storeU (r5 8) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
      have he1 := enc_fenceU (r5 0) (r5 0) 0#4 1#4 1#4
      have he2 := enc_storeU (r5 9) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
      refine ⟨_, cover_line datarfi_wf (h := 0) (by decide) invDR0
        (fun c hc => ⟨by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide, fun h => absurd h (by decide)⟩)
        (fun k hk => ?_)⟩
      rw [show (datarfi.prog 0).length = 4 from rfl] at hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact ⟨_, _, rfl, heA, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f heA hp trivial,
          ⟨hI.1, hI.2.1, fun _ => by rw [wrX_6]; rfl⟩⟩⟩
      · exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
          ⟨by decide, by unfold KAddr; rw [memA, hI.1]; decide⟩, ⟨hI.1, hI.2.1, fun _ => hI.2.2 (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he1, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he1 hp
          ⟨rfl, rfl, rfl, by decide⟩, ⟨hI.1, hI.2.1, fun _ => hI.2.2 (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he2, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he2 hp
          ⟨by decide, by unfold KAddr; rw [memA, hI.2.1]; decide⟩, ⟨hI.1, hI.2.1, fun _ => hI.2.2 (by decide)⟩⟩⟩
    · have he0 := enc_loadU (r5 9) (r5 10) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
      have he1 := enc_storeU (r5 18) (r5 10) (BitVec.ofInt 12 0) 4 2#3 rfl
      have he2 := enc_loadU (r5 18) (r5 11) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
      have he3 := enc_rtypeU (rs1 := r5 11) (rs2 := r5 11) (rd := r5 12) .XOR _ _ rfl rfl
      have he4 := enc_rtypeU (rs1 := r5 8) (rs2 := r5 12) (rd := r5 8) .ADD _ _ rfl rfl
      have he5 := enc_loadU (r5 8) (r5 13) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
      refine ⟨_, cover_line datarfi_wf (h := 1) (by decide) invDR1
        (fun c hc => ⟨by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide,
          fun h => absurd h (by decide)⟩)
        (fun k hk => ?_)⟩
      rw [show (datarfi.prog 1).length = 6 from rfl] at hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
          ⟨by decide, by unfold KAddr; rw [hI.1]; decide⟩, ⟨hI.1, hI.2.1, hI.2.2.1, fun h => absurd h (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he1, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he1 hp
          ⟨by decide, by unfold KAddr; rw [memA, hI.2.1]; decide⟩,
          ⟨hI.1, hI.2.1, hI.2.2.1, fun h => absurd h (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he2, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he2 hp
          ⟨by decide, by unfold KAddr; rw [hI.2.1]; decide⟩, ⟨hI.1, hI.2.1, hI.2.2.1, fun h => absurd h (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he3, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he3 hp trivial,
          ⟨hI.1, hI.2.1, hI.2.2.1, fun _ => by rw [wrX_12]; exact BitVec.xor_self⟩⟩⟩
      · exact ⟨_, _, rfl, he4, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he4 hp trivial,
          ⟨hI.1, hI.2.1, by
            rw [wrX_8]
            show uxaXget f (r5 8) + uxaXget f (r5 12) = _
            rw [hI.2.2.1, hI.2.2.2 (by decide)]; rfl, fun _ => hI.2.2.2 (by decide)⟩⟩⟩
      · exact ⟨_, _, rfl, he5, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he5 hp
          ⟨by decide, by unfold KAddr; rw [hI.2.2.1]; decide⟩,
          ⟨hI.1, hI.2.1, hI.2.2.1, fun _ => hI.2.2.2 (by decide)⟩⟩⟩

/-! ### datarfi: the verdict -/

/-- Ψ of datarfi (unguarded): the writer, the rule-12 reader, nothing for other indices. -/
def QsDR (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => qWW xD yD (stBytes 4 1) (stBytes 4 1) [.DReg 8] [.DReg 6] [.DReg 9] [.DReg 6] (memEvS τ)
  | 1 => fun τ => qDR1 M (memEvS τ)
  | _ => fun τ => memEvS τ = []

/-- **`sail_datarfi`** (plan §1.7 row 16, manual `litmus_datarfi`): MP whose reader reads its own store `sw a0,(z);
lw a1,(z)` and makes the data load address-dependent on that read is FORBIDDEN on Sail (rule 12), through the logic
(`datarfi_h0`, `datarfi_h1`, `rfi_ldv`, `mp_core`), and no hart havocs (`datarfi_noErrF`).  Scope (decisions Q2): no
FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_datarfi : Prog.SailForbidden datarfi Prog.O_datarfi := by
  refine ⟨fun d0 M run hv ho => ?_, datarfi_noErrF⟩
  have hlow : ∀ h τ, QsDR M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => qWW_low (by decide) (by decide) hq
    | 1, hq => qDR1_low hq
    | n + 2, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv datarfi.text
    (QsDR M) (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact datarfi_h0 M c hc
      | 1, _, hc => exact datarfi_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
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
  have hx0 : datarfi.img xD = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, xD]; omega))]; rfl
  have hy0 : datarfi.img yD = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, yD]; omega))]; rfl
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

end Weak.Prom.SailL

/-! ## 5. addrpo (row 18, manual `litmus:addrdatarfi_no`; rule 13), the valid-run half -/

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q3 q3_cases qLW qLW_writer isSt isLd isLd_cons tsOf tvsOf src0 PFRun
  PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf
  validRun_img byteAt_off src_of_val lw_st)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree)
open Weak.Prom.SailS0b (ixL wrX mPin)
open Weak.Prom.SailK (KAddr memA stBytes fenceLs)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_itypeU codeBase file_pc file_gpr file_agree
  start_get text_data img_mem obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel
open Weak.Prom.Prog.Lit (addrpo addrpo_wf)

/-- **`O_addrpo`** (plan §1.7): hart 0's load of `x` returns 1 and hart 1's pointer load of `y` returns `&z`. -/
def _root_.Weak.Prom.Prog.O_addrpo (T : Nat → List PLabel) (_ : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some Prog.locZ

/-- **THE ESCAPE of addrpo** (plan §1.6 "Pointer rows"): the first load-like answer of the memory entries is not
`locZ`. -/
def EAd (ev : Trace) : Prop := ∃ tvs, (loadsOf ev)[0]? = some tvs ∧ obsOf tvs ≠ 0x80003000

theorem eAd_append {ev : Trace} (h : EAd ev) (ev' : Trace) : EAd (ev ++ ev') := by
  obtain ⟨tvs, h0, hne⟩ := h
  refine ⟨tvs, ?_, hne⟩
  unfold loadsOf at h0 ⊢
  rw [List.filterMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h0).1]
  exact h0

/-- Hart 1's pattern when its pointer is `&z`: `ld y`, `ld z` (address from `x11`), `st x 1` above every byte's
source of the first load (rule 13, through the capture view). -/
def QAd1 : Trace → Prop :=
  q3 (isLd yD 4 [.DReg 9]) (fun _ e1 => isLd zD 4 [.DReg 11] e1)
    (fun e0 _ e2 => isSt xD (stBytes 4 1) [.DReg 8] [.DReg 6] e2 ∧ ∀ p ∈ tvsOf e0, p.1 < tsOf e2)

/-- Hart 1's timestamped entry is its store to `x`, the third entry, above every byte's source of the first. -/
theorem qAd1_writer {ev : Trace} {e : PEv} {t : Nat} (hQ : QAd1 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    e = (LStore false false xD (stBytes 4 1) [.DReg 8] [.DReg 6], some t) ∧
      ∃ e0 e1, ev = [e0, e1, e] ∧ isLd yD 4 [.DReg 9] e0 ∧ ∀ p ∈ tvsOf e0, p.1 < t := by
  have hld : ∀ {a n asrc} e', isLd a n asrc e' → e = e' → False := by
    rintro a n asrc e' ⟨_, rfl, _⟩ rfl; cases ht
  rcases q3_cases hQ with rfl | ⟨e0, rfl, h0⟩ | ⟨e0, e1, rfl, h0, h1⟩ | ⟨e0, e1, e2, rfl, h0, h1, ⟨t2, _, rfl⟩, h3⟩
  · cases he
  · exact (hld _ h0 (List.mem_singleton.1 he)).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · exact (hld _ h0 he).elim
    · exact (hld _ h1 he).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | rfl
    · exact (hld _ h0 he).elim
    · exact (hld _ h1 he).elim
    · cases ht; exact ⟨rfl, e0, e1, rfl, h0, h3⟩

theorem qAd1_low {ev : Trace} (h : QAd1 ev) : LowSt ev := by
  intro e he hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨rfl, -⟩ := qAd1_writer h he ht
  exact ⟨_, _, _, _, rfl, by decide⟩

/-- Byte 1 of `&z = 0x80003000` is `0x30`. -/
theorem obsOf_b1 {tvs : List (Nat × BitVec 8)} (hl : tvs.length = 4) (h : obsOf tvs = 0x80003000) :
    ∃ hj : 1 < tvs.length, (tvs[1]'hj).2 = 0x30#8 := by
  match tvs, hl with
  | [a, b, c, d], _ =>
    refine ⟨by simp, ?_⟩
    simp only [obsOf, List.map, leVal_cons, leVal_nil] at h
    have ha : a.2.toNat < 256 := a.2.isLt
    have hb : b.2.toNat < 256 := b.2.isLt
    have hc : c.2.toNat < 256 := c.2.isLt
    have hd : d.2.toNat < 256 := d.2.isLt
    apply BitVec.eq_of_toNat_eq
    show b.2.toNat = 0x30
    omega

section addrpoH

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **Hart 0 in the logic**: `lw x10,0(x8); fence rw,rw; sw x18,0(x9); j .` proves `qLW x y` (the store of `&z`
is above the load's byte-0 source: rule 4 through `fence rw,rw`). -/
theorem addrpo_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp addrpo.img M 0
      (ΨR addrpo.txt (qLW M xD yD 4 (stBytes 4 0x80003000) [.DReg 8] [.DReg 9] [.DReg 18]))
      (hartInit c (addrpo.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_loadU (r5 8) (r5 10) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 3#4 3#4
  have he2 := enc_storeU (r5 9) (r5 18) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : addrpo.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (addrpo.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (addrpo.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have h18 : uxaXget (addrpo.file c) (r5 18) = 0x80003000#64 := by rw [file_gpr, hc]; decide
  have ha0 : paZ (uxaXget (addrpo.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xD := by
    rw [h8]; rfl
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0
    (kpreT addrpo_wf (h := 0) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [h8]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = 0x80400004#64 := by rw [hpc1, hpc0]; rfl
  -- `fence rw,rw`
  iapply (wp_fence (pred := 3#4) (succ := 3#4) hcl1 he1 (by decide)
    (kpreT addrpo_wf (h := 0) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80400008#64 := by rw [hpc2, hpc1']; rfl
  have g9 : uxaXget g2 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 10) v) (r5 9) = uxaXget f (r5 9) from fun _ _ => rfl, h9]
  have g18 : uxaXget g2 (r5 18) = 0x80003000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 10) v) (r5 18) = uxaXget f (r5 18) from fun _ _ => rfl, h18]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) (r5 18) (r5 9) =
      LStore false false yD (stBytes 4 0x80003000) [.DReg 9] [.DReg 18] := by
    simp only [stLab, memA, g9, g18]; decide
  -- the order fact: byte 0's source is below the store floor after the fence
  have hfw : ∀ {s b r}, ltvs0 = (s, b) :: r → noCmo M → s ≤ ws2.wVwNew := by
    intro s b r e hnc
    rw [hws2, show fenceLs 3#4 3#4 = [LFence true true true true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceRW _ [LCtrl []] (tickL tick2) true true)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    subst e
    exact ld_b0 (w := ⟨addrpo.img, M, 0⟩) hnc hld0 rfl
  -- `sw x18,0(x9)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT addrpo_wf (h := 0) (k := 2) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [memA, g9]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab1, hev2, hev1]
      dsimp only [qLW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨ts, by have := hst.2.2; omega, rfl⟩, fun hnc => ?_⟩
      obtain ⟨⟨s0, b0⟩, r0, e0⟩ : ∃ tv r, ltvs0 = tv :: r := by
        cases ltvs0 with
        | nil => have := hans0.1; simp at this
        | cons tv r => exact ⟨tv, r, rfl⟩
      have h1 := hfw e0 hnc
      have h2 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h2
      rw [e0]
      show s0 < ts
      omega))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP addrpo_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

/-- **Hart 1 in the logic**: `li x6,1; lwu x11,0(x9); lw x12,0(x11); sw x6,0(x8); j .` proves `EAd ∨ QAd1`: if
the pointer is not `&z` the hart is doomed into the escape (`wp_doom`); otherwise the second load's address view
(the view of `x11`, above every byte's source of the pointer load: `ld_ldvj`) is captured (`ldPost_vcap`) and the
store is above it (rule 13, `stOk_lt`). -/
theorem addrpo_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp addrpo.img M 1 (ΨR addrpo.txt (fun ev => EAd ev ∨ QAd1 ev)) (hartInit c (addrpo.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := enc_itypeU (r5 0) (r5 6) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he0 := enc_loadU (r5 9) (r5 11) (BitVec.ofInt 12 0) true 4 (by decide) _ rfl
  have he1 := enc_loadU (r5 11) (r5 12) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he2 := enc_storeU (r5 8) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : addrpo.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (addrpo.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (addrpo.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x6,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT addrpo_wf (h := 1) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %hws0 Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80410004#64 := by rw [hpcA0, hpc0]; rfl
  have g6 : uxaXget g0 (r5 6) = 1#64 := by rw [uxaXget_frame hfr0, wrX_6]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 6) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 6) v) (r5 9) = uxaXget f (r5 9) from fun _ _ => rfl, h9]
  have hay : paZ (uxaXget g0 (r5 9) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = yD := by rw [g9]; rfl
  have hf0 : ∀ pc tvs vf, (fr ws0 pc tvs vf).wFwd = ∅ := fun pc tvs vf => by
    rw [(fr_v ..).2.2.1, hws0, (qWs_v ..).2.2.1]; rfl
  -- `lwu x11,0(x9)`: the pointer
  iapply (wp_load (u := true) (n := 4) (.inr (.inr (.inl rfl))) (ws := ws0) (τ := tr0) hcl0 he0
    (kpreT addrpo_wf (h := 1) (k := 1) (by decide) rfl he0 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [memA, g9]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, hay, hev0]
      dsimp only [QAd1, q3, memEvS, List.filter, List.nil_append]
      exact .inr ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs1 %vi1 %g1 %tr1 %ws1 %hans1 %hld1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, hay, hev0] at hev1
  by_cases hz : obsOf ltvs1 ≠ 0x80003000
  · -- THE ESCAPE: the pointer is not `&z`; the hart is doomed into `EAd`
    iapply (wp_doom (Ψ := ΨR addrpo.txt (fun ev => EAd ev ∨ QAd1 ev)) (D := fun τ => EAd (memEvS τ))
      (fun τ e hd => by rw [memEvS_append]; exact eAd_append hd _) (fun τ hd _ => .inl hd))
    · ipureintro
      rw [hev1]
      exact ⟨ltvs1, rfl, hz⟩
    · iexact Hst
  have hpc1' : g1 .PC = 0x80410008#64 := by rw [hpc1, hpcA]; rfl
  have hw := ans_val hans1 (show obsOf ltvs1 = 0x80003000 by omega)
  have g11 : uxaXget g1 (r5 11) = 0x80003000#64 := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 11) v) (r5 11) = v from
      fun _ _ => rfl]
    unfold SailK.ldVal
    rw [if_neg (by decide), hw]
    decide
  have hz2 : paZ (uxaXget g1 (r5 11) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = zD := by rw [g11]; rfl
  have hv11 : ∀ p ∈ ltvs1, p.1 ≤ regv ws1 11 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 11).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj (hf0 _ _ _) p hp
  have g8b : uxaXget g1 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 11) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, g8]
  have g6b : uxaXget g1 (r5 6) = 1#64 := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 11) v) (r5 6) = uxaXget f (r5 6) from fun _ _ => rfl, g6]
  -- `lw x12,0(x11)`: the dereference
  iapply (wp_lw (ws := ws1) (τ := tr1) hcl1 he1
    (kpreT addrpo_wf (h := 1) (k := 2) (by decide) rfl he1 hag1 (by rw [hpc1']; decide))
    (by unfold SailK.KAddr; rw [g11]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, hz2, hev1]
      dsimp only [QAd1, q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact .inr ⟨⟨ltvs1, rfl, hans1.1⟩, ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g2 %tr2 %ws2 %hans2 %hld2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [ldLab, hz2, hev1] at hev2
  have hpc2' : g2 .PC = 0x8041000c#64 := by rw [hpc2, hpc1']; rfl
  -- rule 13: the dereference's address view is captured
  have hcap : ∀ p ∈ ltvs1, p.1 ≤ ws2.wVcap := by
    intro p hp
    rw [hws2]
    refine Nat.le_trans ?_ (qWs_vcap _ _)
    refine Nat.le_trans ?_ (ldPost_vcap _ _ _ _ _)
    rw [show Weak.dsrcOfNum ((r5 11).toNat : Int) = [.DReg 11] by decide, srcsView_reg1, regv_fr]
    exact hv11 p hp
  have g8c : uxaXget g2 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr2, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 12) v) (r5 8) = uxaXget f (r5 8) from fun _ _ => rfl, g8b]
  have g6c : uxaXget g2 (r5 6) = 1#64 := by
    rw [uxaXget_frame hfr2, show ∀ (f : RegFile) (v : BitVec 64),
      uxaXget (wrX f (r5 12) v) (r5 6) = uxaXget f (r5 6) from fun _ _ => rfl, g6b]
  have hlab2 : stLab g2 4 (BitVec.ofInt 12 0) (r5 6) (r5 8) =
      LStore false false xD (stBytes 4 1) [.DReg 8] [.DReg 6] := by
    simp only [stLab, memA, g8c, g6c]; decide
  -- `sw x6,0(x8)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT addrpo_wf (h := 1) (k := 3) (by decide) rfl he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [memA, g8c]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab2, hev2]
      dsimp only [QAd1, q3, memEvS, List.filter, List.nil_append, List.cons_append]
      have h1 := (stOk_lt hst).2.2.1
      rw [fr_vcap] at h1
      exact .inr ⟨⟨ltvs1, rfl, hans1.1⟩, ⟨ltvs2, rfl, hans2.1⟩, ⟨ts, by omega, rfl⟩,
        fun p hp => Nat.lt_of_le_of_lt (hcap p hp) h1⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts3 %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP addrpo_wf (h := 1) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

end addrpoH

/-! ### addrpo: the verdict (valid-run half) -/

/-- The escapes of addrpo: hart 1's pointer is not `&z`. -/
def EsAd (h : Nat) (τ : Trace) : Prop := h = 1 ∧ EAd (memEvS τ)

/-- Ψ of addrpo (unguarded, outside the escape). -/
def QsAd (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => qLW M xD yD 4 (stBytes 4 0x80003000) [.DReg 8] [.DReg 9] [.DReg 18] (memEvS τ)
  | 1 => fun τ => QAd1 (memEvS τ)
  | _ => fun τ => memEvS τ = []

/-- **`sail_addrpo_valid`** (plan §1.7 row 18, manual `litmus:addrdatarfi_no`; the fallback `sail_<row>_valid`,
`SailForbidden`'s first component): over every valid run of machine v2 over the Sail emission of `Prog.Lit.addrpo`,
not (hart 0's `x` load returns 1 and hart 1's pointer load returns `&z`), through the logic and
`sail_adequacy_g` with the escape `EAd` (hart 1's pointer is not `&z`), which refutes the outcome directly; outside
it, rule 13 (`addrpo_h1`) and the fence (`addrpo_h0`) give `ts_x > s_y1 = ts_y > s_x = ts_x`.
`Prog.NoErrF addrpo` is NOT proved (decisions Q13): hart 1 dereferences an ARBITRARY pointer under `NoErrF`'s
arbitrary answers, and no class lemma covers a load from a misaligned or non-RAM address (no device-read or trap arms
in the walker; lane A1c).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_addrpo_valid : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 addrpo.img d0 addrpo.start M run →
    ¬ Prog.O_addrpo (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte addrpo.img M x) := by
  intro d0 M run hv ho
  have ho0 : run.obsLoad 0 0 = some 1 := by rw [obsLoad_obsL]; exact ho.1
  have ho1 : run.obsLoad 1 0 = some 0x80003000 := by rw [obsLoad_obsL]; exact ho.2
  have hlow : ∀ h τ, QsAd M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => fun e he hs => by
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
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

end Weak.Prom.SailL

/-! ## 6. mixSca (row 32 = 26j, mixed-size single-copy atomicity; no `ref_`) -/

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q1 q1_cases qS qS_writer qS_uniq isSt isLd tsOf tvsOf PFRun PFRun.trace PFRun.traceWf
  PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf loadLikeTvs obsOf kit_read0 validRun_img byteAt_none_of
  byteAt_some_of src_of_val lw_st last_order)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree)
open Weak.Prom.SailS0b (ixL wrX mPin)
open Weak.Prom.SailK (KAddr memA stBytes kstepI_sound noErrF_of_cover)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU codeBase file_pc file_gpr file_agree start_get text_data
  img_mem obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel
open Weak.Prom.Prog.Lit (mixSca mixSca_wf)

/-- **`O_mixSca`** (plan §1.7): hart 2's halfword load returns `0x0201` and the final byte at `x` is 2 (mixed sizes:
stated over the machine's byte-wise memory only; no `ref_`, decisions Q5). -/
def _root_.Weak.Prom.Prog.O_mixSca (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  obsL (T 2) 0 = some 0x0201 ∧ Prog.memVal B Prog.locX 1 = 2

/-- Hart 2's pattern: one 2-byte load at `x` whose bytes come from ONE read point (M9): no write to byte 0
between byte 0's and byte 1's sources. -/
def qL2 (M : List PMsg) : Trace → Prop :=
  q1 (fun e => isLd xD 2 [.DReg 8] e ∧
    (noCmo M → ∀ t0 v0 t1 v1, tvsOf e = [(t0, v0), (t1, v1)] → ¬ writesIn M xD t0 t1))

theorem qL2_nots {M : List PMsg} {ev : Trace} {e : PEv} (h : qL2 M ev) (he : e ∈ ev) : e.2 = none := by
  rcases q1_cases h with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩, _⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; rfl

section mixScaH

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **Hart A in the logic**: `sb x5,0(x8); j .` proves `qS x [1]`. -/
theorem mixSca_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp mixSca.img M 0 (ΨR mixSca.txt (qS xD (stBytes 1 1) [.DReg 8] [.DReg 5]))
      (hartInit c (mixSca.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_storeU (r5 8) (r5 5) (BitVec.ofInt 12 0) 1 0#3 rfl
  have hpc0 : mixSca.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h5 : uxaXget (mixSca.file c) (r5 5) = 1#64 := by rw [file_gpr, hc]; decide
  have h8 : uxaXget (mixSca.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have hlab0 : stLab (mixSca.file c) 1 (BitVec.ofInt 12 0) (r5 5) (r5 8) =
      LStore false false xD (stBytes 1 1) [.DReg 8] [.DReg 5] := by
    simp only [stLab, memA, h8, h5]; decide
  -- `sb x5,0(x8)`
  iapply (wp_store (n := 1) (.inl rfl) (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mixSca_wf (h := 0) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [memA, h8]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qS, q1, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %ts %g1 %tr1 %ws1 %_ %hend1 %_ %_ Hst
  obtain ⟨hpc1, hag1, _, hcl1⟩ := hend1
  iapply (wp_spinP mixSca_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag1, by rw [hpc1, hpc0]; rfl, hcl1⟩
  · iexact Hst

/-- **Hart B in the logic**: `sh x5,0(x8); j .` proves `qS x [2, 2]`. -/
theorem mixSca_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp mixSca.img M 1 (ΨR mixSca.txt (qS xD (stBytes 2 0x0202) [.DReg 8] [.DReg 5]))
      (hartInit c (mixSca.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_storeU (r5 8) (r5 5) (BitVec.ofInt 12 0) 2 1#3 rfl
  have hpc0 : mixSca.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
  have h5 : uxaXget (mixSca.file c) (r5 5) = 0x0202#64 := by rw [file_gpr, hc]; decide
  have h8 : uxaXget (mixSca.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have hlab0 : stLab (mixSca.file c) 2 (BitVec.ofInt 12 0) (r5 5) (r5 8) =
      LStore false false xD (stBytes 2 0x0202) [.DReg 8] [.DReg 5] := by
    simp only [stLab, memA, h8, h5]; decide
  -- `sh x5,0(x8)`
  iapply (wp_store (n := 2) (.inr (.inl rfl)) (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mixSca_wf (h := 1) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [memA, h8]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0]
      dsimp only [qS, q1, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %ts %g1 %tr1 %ws1 %_ %hend1 %_ %_ Hst
  obtain ⟨hpc1, hag1, _, hcl1⟩ := hend1
  iapply (wp_spinP mixSca_wf (h := 1) (by decide))
  · ipureintro
    exact ⟨hag1, by rw [hpc1, hpc0]; rfl, hcl1⟩
  · iexact Hst

/-- **Hart C in the logic**: `lh x10,0(x8); j .` proves `qL2` (M9, `loadOk_sp2`: the two non-forwarded bytes have
one read point). -/
theorem mixSca_h2 (M : List PMsg) (c : CPU) (hc : c.val = 2) :
    ⊢@{IProp GF} wp mixSca.img M 2 (ΨR mixSca.txt (qL2 M)) (hartInit c (mixSca.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := enc_loadU (r5 8) (r5 10) (BitVec.ofInt 12 0) false 2 (by decide) 1#3 rfl
  have hpc0 : mixSca.file c .PC = 0x80420000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (mixSca.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have ha0 : paZ (uxaXget (mixSca.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xD := by
    rw [h8]; rfl
  -- `lh x10,0(x8)`
  iapply (wp_load (u := false) (n := 2) (.inr (.inl rfl)) (ws := psInit) (τ := []) bndClean_none he0
    (kpreT mixSca_wf (h := 2) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [memA, h8]; decide)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, ha0]
      dsimp only [qL2, q1, memEvS, List.filter, List.nil_append]
      refine ⟨⟨ltvs, rfl, hl⟩, fun hnc t0 v0 t1 v1 htv => ?_⟩
      change ltvs = _ at htv
      subst htv
      have := loadOk_sp2 hnc hld.1 rfl
      rw [ha0] at this
      exact this))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs %vi %g1 %tr1 %ws1 %_ %_ %hend1 %_ %_ Hst
  obtain ⟨hpc1, hag1, _, hcl1⟩ := hend1
  iapply (wp_spinP mixSca_wf (h := 2) (by decide))
  · ipureintro
    exact ⟨hag1, by rw [hpc1, hpc0]; rfl, hcl1⟩
  · iexact Hst

end mixScaH

/-! ### mixSca: no error -/

/-- Every hart's cover invariant: `x8 = x`. -/
def invSca (_ : Nat) (X : BitVec 5 → BitVec 64) : Prop := X (r5 8) = 0x80001000#64

theorem mixSca_noErrF : Prog.NoErrF mixSca :=
  noErrF_of_cover fun h hh => by
    have h3 : h < 3 := hh
    have hinit : ∀ c : CPU, c.val = h → invSca 0 (uxaXget (mixSca.file c)) := fun c hc => by
      unfold invSca; rw [file_gpr, hc]
      rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with rfl | rfl | rfl <;> decide
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with rfl | rfl | rfl
    · have he0 := enc_storeU (r5 8) (r5 5) (BitVec.ofInt 12 0) 1 0#3 rfl
      refine ⟨_, cover_line mixSca_wf (h := 0) (by decide) invSca hinit (fun k hk => ?_)⟩
      rw [show (mixSca.prog 0).length = 1 from rfl] at hk
      obtain rfl : k = 0 := by omega
      exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
        ⟨by decide, by unfold KAddr; rw [memA, show uxaXget f (r5 8) = _ from hI]; decide⟩, hI⟩⟩
    · have he0 := enc_storeU (r5 8) (r5 5) (BitVec.ofInt 12 0) 2 1#3 rfl
      refine ⟨_, cover_line mixSca_wf (h := 1) (by decide) invSca hinit (fun k hk => ?_)⟩
      rw [show (mixSca.prog 1).length = 1 from rfl] at hk
      obtain rfl : k = 0 := by omega
      exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
        ⟨by decide, by unfold KAddr; rw [memA, show uxaXget f (r5 8) = _ from hI]; decide⟩, hI⟩⟩
    · have he0 := enc_loadU (r5 8) (r5 10) (BitVec.ofInt 12 0) false 2 (by decide) 1#3 rfl
      refine ⟨_, cover_line mixSca_wf (h := 2) (by decide) invSca hinit (fun k hk => ?_)⟩
      rw [show (mixSca.prog 2).length = 1 from rfl] at hk
      obtain rfl : k = 0 := by omega
      exact ⟨_, _, rfl, he0, fun mt f hI hp tick la => ⟨_, _, kstepI_sound _ _ mt tick la f he0 hp
        ⟨by decide, by unfold KAddr; rw [show uxaXget f (r5 8) = _ from hI]; decide⟩, hI⟩⟩

/-! ### mixSca: the verdict -/

/-- Ψ of mixSca (unguarded): A's byte store, B's halfword store, C's single-read-point load. -/
def QsSca (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => qS xD (stBytes 1 1) [.DReg 8] [.DReg 5] (memEvS τ)
  | 1 => fun τ => qS xD (stBytes 2 0x0202) [.DReg 8] [.DReg 5] (memEvS τ)
  | 2 => fun τ => qL2 M (memEvS τ)
  | _ => fun τ => memEvS τ = []

/-- **`sail_mixSca`** (plan §1.7 row 32 = 26j, mixed-size SCA; no `ref_`, decisions Q5): A `sb 1,(x)` ‖
B `sh 0x0202,(x)` ‖ C `lh a0,(x)` — C reading `0x0201` with the final byte at `x` being 2 is FORBIDDEN on Sail,
through the logic: C's byte 0 is A's store and byte 1 is B's (the load value), B is the last writer of `x`
(`last_order`), so B's write to `x` lies between C's two sources, against C's single read point (M9,
`mixSca_h2`); and no hart havocs (`mixSca_noErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only, no
devices/CMOs; the outcome is MIXED-SIZE (outside NA-6), stated over machine v2's byte-wise memory only. -/
theorem sail_mixSca : Prog.SailForbidden mixSca Prog.O_mixSca := by
  refine ⟨fun d0 M run hv ho => ?_, mixSca_noErrF⟩
  have hlow : ∀ h τ, QsSca M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => fun e he hs => by
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
        rw [qS_writer hq he ht]; exact ⟨_, _, _, _, rfl, by decide⟩
    | 1, hq => fun e he hs => by
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
        rw [qS_writer hq he ht]; exact ⟨_, _, _, _, rfl, by decide⟩
    | 2, hq => fun e he hs => by rw [qL2_nots hq he] at hs; cases hs
    | n + 3, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv mixSca.text
    (QsSca M) (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mixSca_h0 M c hc
      | 1, _, hc => exact mixSca_h1 M c hc
      | 2, _, hc => exact mixSca_h2 M c hc
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  have hQf : ∀ h, QsSca M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnc : noCmo M := noCmo_low hv (fun h => hlow h _ (hQf h))
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩; exact hQf (k + 3)
  obtain ⟨ho, hf⟩ := ho
  have ho2 : run.obsLoad 2 0 = some 0x0201 := by rw [obsLoad_obsL]; exact ho
  have hfin : PF.lastByte mixSca.img M xD = 2 := by
    have h := hf
    rw [Prog.memVal_succ, Prog.memVal_zero, Nat.mul_zero, Nat.add_zero] at h
    exact h
  -- C's answers: byte 0 is 1 (A's store), byte 1 is 2 (B's)
  rw [obsLoad_memEvS] at ho2
  rcases q1_cases (hQf 2) with hev | ⟨e, hev, ⟨tvs, rfl, hl⟩, hsp⟩
  · rw [hev] at ho2; simp [loadsOf] at ho2
  obtain ⟨⟨t0, v0⟩, ⟨t1, v1⟩, rfl⟩ : ∃ p q, tvs = [p, q] := by
    match tvs, hl with
    | [p, q], _ => exact ⟨p, q, rfl⟩
  have hm : (LLoad false false xD [(t0, v0), (t1, v1)] [.DReg 8], (none : Option Nat)) ∈ run.trace 2 :=
    mem_of_memEvS (by rw [hev]; simp)
  have hr0 : memByte run.cfg.pcImg M t0 xD = some v0 := kit_read0 hwf hm rfl
  have hr1 : memByte run.cfg.pcImg M t1 (xD + 1) = some v1 := kit_readj hwf hm rfl 1 (by simp)
  rw [validRun_img hv.1] at hr0 hr1
  rw [hev] at ho2
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, obsOf, List.map, leVal_cons, leVal_nil] at ho2
  have hb0 : v0.toNat < 256 := v0.isLt
  have hb1 : v1.toNat < 256 := v1.isLt
  have hv0 : v0 = 1#8 := BitVec.eq_of_toNat_eq (by show v0.toNat = 1; omega)
  have hv1 : v1 = 2#8 := BitVec.eq_of_toNat_eq (by show v1.toNat = 2; omega)
  subst hv0 hv1
  have hx0 : mixSca.img xD = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, xD]; omega))]; rfl
  have hx1 : mixSca.img (xD + 1) = some 0 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase, xD]; omega))]; rfl
  obtain ⟨kA, mA, rfl, hmA, hbA⟩ := src_of_val hr0 hx0 (by decide)
  obtain ⟨kB, mB, rfl, hmB, hbB⟩ := src_of_val hr1 hx1 (by decide)
  -- B's message is B's store: it writes 2 at `x`
  obtain ⟨eB, heB, hetB, hBx⟩ : ∃ e ∈ memEvS (run.trace 1), e.2 = some (kB + 1) ∧ mB.byteAt xD = some 2 := by
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hmB
    match h, hh, he with
    | 0, _, he =>
      rw [qS_writer (hQf 0) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hbB; cases hbB
    | 1, _, he =>
      have hlw' := hlw
      rw [qS_writer (hQf 1) he het] at hlw'
      obtain ⟨hpa, hd⟩ := lw_st hlw'
      exact ⟨e, he, het, byteAt_some_of hpa hd (by decide)⟩
    | 2, _, he => rw [qL2_nots (hQf 2) he] at het; cases het
  -- B is the last writer of `x` (the only message holding 2 there), so A's message is below it
  have hlt := last_order hfin (by rw [hx0]; decide) hmA (by rw [hbA]; rfl) (by rw [hbA]; decide) (j := kB)
    (fun k m hm hc hval => by
      obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hm
      match h, hh, he with
      | 0, _, he =>
        rw [qS_writer (hQf 0) he het] at hlw
        obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hval; cases hval
      | 1, _, he => have := qS_uniq (hQf 1) he het heB hetB; omega
      | 2, _, he => rw [qL2_nots (hQf 2) he] at het; cases het)
  exact hsp hnc (kA + 1) 1#8 (kB + 1) 2#8 rfl
    (PF.writesIn_of hmB (by rw [hBx]; rfl) (by omega) (Nat.le_refl _))

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_lbDatas
#print axioms Weak.Prom.SailL.sail_mpFAddr
#print axioms Weak.Prom.SailL.sail_datarfi
#print axioms Weak.Prom.SailL.sail_addrpo_valid
#print axioms Weak.Prom.SailL.sail_mixSca
