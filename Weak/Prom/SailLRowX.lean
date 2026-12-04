/-
Weak/Prom: **THE LR/SC ROWS over Sail, through the one base logic** (plan of record rev 2 §1.7 rows lbLrsc and
lrScSc, §2 lane D4): `sail_lbLrsc : Prog.SailForbidden Prog.Lit.lbLrsc O_lbLrsc` and
`sail_lrScSc : Prog.SailForbidden Prog.Lit.lrScSc O_lrScSc`.

Each row's program is `Prog.Lit.<row>` (SLitmus.lean: the model's own instructions, encoded by `enc`, physical RAM
addresses `x = locX`, `y = locY`, `z = locZ`, every hart ending in `j .`).  Its two halves:
* the FORBIDDEN half: each hart proves its trace invariant in the logic over its Sail instructions (SailLLeaf's
  `wp_load`/`wp_store`, SailLExcl's `wp_lr`/`wp_sc`, SailLView's `wp_spinP`), `sail_adequacy_textF` (the instance
  `E := False` of `sail_adequacy_g`) exports it for every valid run, and the logic-free contradiction of the deleted
  CoreLit5.lean / CoreLitM.lean (U-base `uvsxwtovlovs`) concludes;
* the NO-ERROR half `NoErrF`: one straight-line program cover per hart (`ProgCover`, SailKCover.lean, through the
  class lemmas at a FREE reservation predicate `P`: THE DISPATCH `kstepI_sound` (SailKStepI.lean) for `ld`, `sd`
  and `j .`, and `lr_classP`/`sc_classP` directly, as the dispatch has no exclusive arm), so
  `<row>_noErrFP : ∀ P, NoErrFP P <row>` and `<row>_noErrF` its instance.
* the outcomes `O_lrScSc`, `O_lbLrsc` are plan §1.7's, over the label streams `T` (SRow.lean's `memL`, `obsL`; the
  label classifiers `PLabel.isExLoad`/`isExStore` of §0); each is erase-invariant (`<row>_eraseInv`, the `hO` of
  `CplCor.refForbidden_of`).
* §1 the SC-aware cover (`covX`, `walkC_of_KX`); §2 lrScSc; §3 lbLrsc (`lrsc_contra`, SailLExcl's port of
  CoreLitBase; `qLD`, SailLRowKit).

THE RESERVATION CAVEAT (decisions Q3, fallback): the logic is at the FIXED hook `pstepV2` (= `pstepV2P
xv6_resv_matches`, D0b), so the forbidden halves are stated over `pstepV2`, i.e. at the model's own (opaque)
reservation predicate, not `∀ P`.  The proofs never inspect the predicate's value: every SC's gate
`b := xv6_resv_matches x[rs1]` is a free Boolean (each of its values is handled), so they are parametric in it in
substance; the `NoErrF` halves ARE stated at every predicate (`<row>_noErrFP`).
Scope of the statement: M-mode programs (the boot pins); `NoErrF` assumes text-faithful fetches.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLExcl
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI

/-! ## 0. Label classifiers (the outcome of lrScSc) -/

namespace Weak.Prom.PLabel

/-- An LR's memory label. -/
def isExLoad : PLabel → Bool
  | LExLoad .. => true
  | _ => false

/-- A successful SC's memory label (its exclusive write). -/
def isExStore : PLabel → Bool
  | LExStore .. => true
  | _ => false

end Weak.Prom.PLabel

/-! ## 1. The SC-aware straight-line cover -/

namespace Weak.Prom.SailK.RowX

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open LeanRV64D
open Weak (Image paZ)
open Weak.Prom.Prog (SProg enc codeBase file_pc file_gpr file_agree start_get)
open Weak.Prom.SailL (kpreT uxaXget_frame r5)
open PLabel

/-- The boundaries of hart `h` at an instruction index `k < n` (a clean boundary or the end of an SC), the PC there,
the pins, and every PINNED register of `pins` holding its value. -/
def covX (h n : Nat) (pins : List (BitVec 5 × BitVec 64)) (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = h ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndOk ix ∧ k < n ∧ f .PC = BitVec.ofNat 64 (codeBase h + 4 * k) ∧ agree (mPin mt) f ∧
    ∀ p ∈ pins, uxaXget f p.1 = p.2

/-- A walk's end is covered (its file framed by `fC`, which keeps the pins). -/
theorem covX_next {h n : Nat} {pins : List (BitVec 5 × BitVec 64)} {c : CPU} (hc : c.val = h)
    {k : Nat} (hk : k < n) {g fC : RegFile} {ix : Ix} {mt : Bool} (hb : bndOk ix)
    (hpc : g .PC = BitVec.ofNat 64 (codeBase h + 4 * k)) (hag : agree (mPin mt) g)
    (hfr : ∀ r, r ∉ cycW → g r = fC r) (hpin : ∀ p ∈ pins, uxaXget fC p.1 = p.2) :
    covX h n pins ⟨c, .pure (), g, none, ix⟩ :=
  ⟨c, k, g, ix, mt, hc, rfl, hb, hk, hpc, hag, fun p hp => by rw [uxaXget_frame hfr]; exact hpin p hp⟩

/-- **`covX` IS A PROGRAM COVER** if the start file holds the pins and every covered file walks into `covX`. -/
theorem covX_cover {P : BitVec 64 → Bool} {Pg : SProg} {h n : Nat} {pins : List (BitVec 5 × BitVec 64)}
    (h0 : ∀ p ∈ pins, Pg.gpr h p.1 = p.2) (hn : 0 < n)
    (hW : ∀ (c : CPU) (k : Nat) (f : RegFile) (mt : Bool), c.val = h → k < n →
      f .PC = BitVec.ofNat 64 (codeBase h + 4 * k) → agree (mPin mt) f → (∀ p ∈ pins, uxaXget f p.1 = p.2) →
      WalkC P Pg.txt (covX h n pins) c f) :
    ProgCover P Pg h (covX h n pins) := by
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    exact ⟨c, 0, _, _, false, hc, rfl, .inl bndClean_none, hn, by rw [file_pc, hc]; simp, file_agree _ _,
      fun p hp => by rw [file_gpr, hc]; exact h0 p hp⟩
  · obtain ⟨c, k, f, ix, mt, -, rfl, hb, -⟩ := hs
    exact ⟨rfl, rfl, hb⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hpin⟩ := hs
    exact hW c k f mt hc hk hpc hag hpin

/-- **A COVER'S WALK CLAUSE FROM A CLASS CONCLUSION WHOSE END FOLLOWS THE SC OUTCOME** (the SC class: end channel,
templates and frame depend on `sc`; SailKCover's `walkC_of_K` with `sc`-indexed data). -/
theorem walkC_of_KX {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} {cpu : CPU} {mt : Bool}
    {f : RegFile} {w : BitVec 32} {ixE : Bool → Ix} {tm : Bool → LAns → List Tm} {pc' : BitVec 64}
    {fC : Bool → RegFile} (hK : ∀ tick sc la, KStepXP P F mt tick la sc f w (ixE sc) (tm sc la) pc' (fC sc))
    (hE : ∀ tick sc (_ : LAns) (g : RegFile), g .PC = pc' → agree (mPin (mt || tick)) g →
      (∀ r, r ∉ cycW → g r = fC sc r) → Cov ⟨cpu, .pure (), g, none, ixE sc⟩) :
    WalkC P F Cov cpu f := by
  intro tick
  refine ⟨fun sc la => ?_, fun sc la res e => ?_⟩
  · obtain ⟨g, W, wd, la', e, -⟩ := hK tick sc la
    exact ⟨_, e⟩
  · obtain ⟨g, W, wd, la', e', hpc, hag, hfr⟩ := hK tick sc la
    rw [e'] at e
    cases e
    exact hE tick sc la g hpc hag hfr

theorem k3 {k : Nat} (h : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
theorem k5 {k : Nat} (h : k < 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega

end Weak.Prom.SailK.RowX

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open LeanRV64D.Functions (xv6_resv_matches)
open Weak (Image Dsrc paZ dsrcOfNum)
open Weak.Prom
open Weak.Prom.PF (Trace PEv q2 q2_cases isSt isLd tsOf src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad
  noCmo loadsOf loadLikeTvs validRun_img qLD byteAt_off byteAt_dat)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (imgWord)
open Weak.Prom.SailS0b (wrX)
open Weak.Prom.SailK (memA KAddr KPre stBytes scVal scSrcs NoErrFP noErrF_of_P noErrFP_of_cover ProgCover
  walkC_of_KStepP lr_classP sc_classP kstepI_sound)
open Weak.Prom.SailK.RowX (covX covX_next covX_cover walkC_of_KX k3 k5)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_lrU enc_scU codeBase file_pc file_gpr file_agree start_get
  text_data img_mem obsL memL memL_trace SailForbidden EraseInv)
open Weak.Prom.Prog.Lit (lbLrsc lbLrsc_wf lrScSc lrScSc_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 2. Row 37, LR;SC-fail;SC -/

/-- **`O_lrScSc`** (plan §1.7): hart 0's memory labels are the LR, then `LExFail` (the first SC failed: its
memory-level failure answer, or no reservation match and its end), and later some `LExStore` (the second SC
succeeded).  Through `sc_match`/`sc_nomatch` (SailKSc.lean) this is the manual's `a1 = 1 ∧ a3 = 0`. -/
def O_lrScSc (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  ∃ l rest, memL (T 0) = l :: LExFail :: rest ∧ l.isExLoad = true ∧ ∃ l' ∈ rest, l'.isExStore = true

theorem isExLoad_erase (l : PLabel) : l.erase.isExLoad = l.isExLoad := by cases l <;> rfl
theorem isExStore_erase (l : PLabel) : l.erase.isExStore = l.isExStore := by cases l <;> rfl
theorem erase_exFail {l : PLabel} (h : l.erase = LExFail) : l = LExFail := by cases l <;> first | rfl | cases h

/-- The shape of `O_lrScSc` sees a stream only up to `PLabel.erase`. -/
theorem lrScSc_shape_erase (L : List PLabel) :
    (∃ l rest, L.map PLabel.erase = l :: LExFail :: rest ∧ l.isExLoad = true ∧ ∃ l' ∈ rest, l'.isExStore = true) ↔
    (∃ l rest, L = l :: LExFail :: rest ∧ l.isExLoad = true ∧ ∃ l' ∈ rest, l'.isExStore = true) := by
  constructor
  · rintro ⟨l, rest, hL, hl, l', hl', hs⟩
    match L, hL with
    | a :: b :: r, hL =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨rfl, hb, rfl⟩ := hL
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl'
      exact ⟨a, r, by rw [erase_exFail hb], by rwa [isExLoad_erase] at hl, c, hc, by rwa [isExStore_erase] at hs⟩
  · rintro ⟨l, rest, rfl, hl, l', hl', hs⟩
    exact ⟨l.erase, rest.map PLabel.erase, rfl, by rwa [isExLoad_erase], l'.erase, List.mem_map_of_mem hl',
      by rwa [isExStore_erase]⟩

/-- `O_lrScSc` is erase-invariant (`CplCor.refForbidden_of`'s `hO`). -/
theorem lrScSc_eraseInv : EraseInv O_lrScSc := EraseInv.of_self fun T _ => by
  simp only [O_lrScSc]
  rw [Prog.memL_erase]
  exact lrScSc_shape_erase _

/-- After an `LExFail` in second position, no exclusive write: THE FORBIDDEN SHAPE's negation. -/
def noLate (L : List PLabel) : Prop := ∀ l rest, L = l :: LExFail :: rest → ∀ l' ∈ rest, l'.isExStore = false

theorem noLate_app {L N : List PLabel} (h : noLate L) (hN : ∀ l ∈ N, l.isExStore = false) : noLate (L ++ N) := by
  intro l rest e l' hl'
  match L, h, e with
  | [], _, e => exact hN l' (by rw [List.nil_append] at e; rw [e]; simp [hl'])
  | [a], _, e =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    exact hN l' (by rw [e.2]; exact List.mem_cons_of_mem _ hl')
  | a :: b :: L', h, e =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rcases List.mem_append.1 hl' with h1 | h1
    · exact h a L' rfl l' h1
    · exact hN l' h1

/-- lrScSc's hart-0 invariant over its memory entries: every timestamped entry is a 4-byte exclusive write at `x`;
no exclusive write after an `LExFail` in second position. -/
def RX (ev : Trace) : Prop :=
  (∀ e ∈ ev, e.2.isSome = true → ∃ d sa sv, e.1 = LExStore false false 0x80001000 d sa sv ∧ d.length = 4) ∧
    noLate (ev.map (·.1))

theorem RX_nil : RX [] := by
  refine ⟨fun _ h _ => ?_, fun _ _ e => ?_⟩
  · cases h
  · cases e

/-- Entries with no timestamp and no exclusive write keep `RX`. -/
theorem RX_app {ev new : Trace} (h : RX ev) (hn : ∀ e ∈ new, e.2 = none ∧ e.1.isExStore = false) :
    RX (ev ++ new) := by
  refine ⟨fun e he hs => ?_, ?_⟩
  · rcases List.mem_append.1 he with h1 | h1
    · exact h.1 e h1 hs
    · rw [(hn e h1).1] at hs; cases hs
  · rw [List.map_append]
    exact noLate_app h.2 (fun l hl => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      exact (hn e he).2)

theorem RX_one {l : PLabel} (hl : l.isExStore = false) :
    ∀ e ∈ [((l, none) : PEv)], e.2 = none ∧ e.1.isExStore = false :=
  fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨rfl, hl⟩

/-- The first SC's successful write, right after the LR: the second entry is not `LExFail`. -/
theorem RX_st {ev : Trace} (h : RX ev) (hl : ev.length = 1) {d : List (BitVec 8)} {sa sv : List Dsrc} {ts : Nat}
    (hd : d.length = 4) : RX (ev ++ [(LExStore false false 0x80001000 d sa sv, some ts)]) := by
  refine ⟨fun e he hs => ?_, ?_⟩
  · rcases List.mem_append.1 he with h1 | h1
    · exact h.1 e h1 hs
    · rw [List.mem_singleton] at h1; subst h1; exact ⟨d, sa, sv, rfl, hd⟩
  · match ev, hl with
    | [e0], _ =>
      intro l rest e
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq] at e
      cases e.2.1

/-- Every timestamped entry of an `RX` trace writes outside the text. -/
theorem RX_off : ∀ ev, RX ev → ∀ e ∈ ev, e.2.isSome = true → wrOff lrScSc.text e.1 := by
  intro ev hR e he hs b d hlw j hj
  obtain ⟨d', sa, sv, he1, hd⟩ := hR.1 e he hs
  rw [he1] at hlw
  obtain ⟨rfl, rfl⟩ := PF.lw_sc hlw
  exact text_data _ (by simp only [codeBase]; omega)

section hartX

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

theorem lrScSc_code : lrScSc.code 0 = [Prog.Asm.lr 4 10 8, Prog.Asm.sc 4 11 12 8, Prog.Asm.sc 4 13 14 8,
    SProg.jSelf] := rfl

/-- **The LR;SC;SC hart in the logic**: after the LR and the first SC (any gate, any outcome) the end of the SC has
cleared the reservation, so the second SC cannot succeed (`ScOk` needs a reservation): `RX` at every step. -/
theorem lrScSc_hart (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp lrScSc.img M 0 (ΨR lrScSc.txt RX) (hartInit c (lrScSc.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hh : (0 : Nat) < lrScSc.harts.length := by decide
  have he0 := enc_lrU (rs1 := r5 8) (rd := r5 10) false false 4 (Or.inl rfl) 2#3 rfl
  have he1 := enc_scU (rs2 := r5 12) (rs1 := r5 8) (rd := r5 11) false false 4 (Or.inl rfl) 2#3 rfl
  have he2 := enc_scU (rs2 := r5 14) (rs1 := r5 8) (rd := r5 13) false false 4 (Or.inl rfl) 2#3 rfl
  have hx : uxaXget (lrScSc.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have hka : ∀ f : RegFile, uxaXget f (r5 8) = 0x80001000#64 → ∀ n : Nat, n = 4 → KAddr (uxaXget f (r5 8)) n := by
    intro f h n hn; subst hn; rw [h]; exact ⟨by decide, by decide, by decide⟩
  have w10 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 10) v) (r5 8) = uxaXget f (r5 8) := fun _ _ => rfl
  have w11 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 11) v) (r5 8) = uxaXget f (r5 8) := fun _ _ => rfl
  have hpa : ∀ f : RegFile, uxaXget f (r5 8) = 0x80001000#64 → paZ (uxaXget f (r5 8)) = 0x80001000 := by
    intro f h; rw [h]; decide
  -- `lr.w x10, (x8)`
  iapply (wp_lr (ws := psInit) (τ := []) (Or.inl rfl) bndClean_none he0
    (kpreT lrScSc_wf (k := 0) hh rfl he0 (file_agree _ _) (by rw [file_pc, hc]; rfl)) (hka _ hx _ rfl)
    (fun _ _ _ _ _ _ hR => RX_app hR (RX_one rfl)))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs1 %vi1 %g1 %tr1 %ws1 %_ %_ %hend1 %hev1 %_ Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hx1 : uxaXget g1 (r5 8) = 0x80001000#64 := by rw [uxaXget_frame hfr1, w10, hx]
  have hl1 : (memEvS tr1).length = 1 := by rw [hev1]; rfl
  -- `sc.w x11, x12, (x8)` and its end
  obtain ⟨b1, hb1⟩ : ∃ b, xv6_resv_matches (uxaXget g1 (r5 8)) = b := ⟨_, rfl⟩
  iapply (wp_sc (ws := ws1) (τ := tr1) (Or.inl ⟨rfl, rfl⟩) hcl1 he1
    (kpreT lrScSc_wf (k := 1) hh rfl he1 hag1 (by rw [hpc1, file_pc, hc]; rfl)) (hka _ hx1 _ rfl) hb1
    (fun _ _ _ ev _ hres hR => by
      rcases hres with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, ts, -, rfl, -⟩
      · rwa [List.append_nil]
      · exact RX_app hR (RX_one rfl)
      · rw [hpa _ hx1]; exact RX_st hR hl1 (Weak.wbytesLength 4 _))
    (fun _ _ _ _ _ _ hR => RX_app hR (RX_one rfl)))
  iframe Hst
  inext
  iintro %tick2 %sc2 %tvs2 %vf2 %ev2 %ws2' %g2 %tr2 %ws2 %_ %hend2 %hcl2 %_ %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2⟩ := hend2
  have hx2 : uxaXget g2 (r5 8) = 0x80001000#64 := by rw [uxaXget_frame hfr2, w11, hx1]
  have hres2 : ws2.wRes = none := by rw [hws2]
  -- `sc.w x13, x14, (x8)`: no reservation, so no successful write
  obtain ⟨b2, hb2⟩ : ∃ b, xv6_resv_matches (uxaXget g2 (r5 8)) = b := ⟨_, rfl⟩
  iapply (wp_sc (ws := ws2) (τ := tr2) (Or.inl ⟨rfl, rfl⟩) hcl2 he2
    (kpreT lrScSc_wf (k := 2) hh rfl he2 hag2 (by rw [hpc2, hpc1, file_pc, hc]; rfl)) (hka _ hx2 _ rfl) hb2
    (fun pc tvs vf ev _ hres hR => by
      rcases hres with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, ts, ⟨R, hR', -⟩, -, -⟩
      · rwa [List.append_nil]
      · exact RX_app hR (RX_one rfl)
      · have e : (fr ws2 (paZ (g2 .PC)) pc tvs).wRes = none := hres2
        rw [e] at hR'; cases hR')
    (fun _ _ _ _ _ _ hR => RX_app hR (RX_one rfl)))
  iframe Hst
  inext
  iintro %tick3 %sc3 %tvs3 %vf3 %ev3 %ws3' %g3 %tr3 %ws3 %_ %hend3 %hcl3 %_ %_ Hst
  obtain ⟨hpc3, hag3, -⟩ := hend3
  -- `j .` forever
  iapply (wp_spinP lrScSc_wf hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2, hpc1, file_pc, hc]; rfl, hcl3⟩
  · iexact Hst

end hartX

/-- `lrScSc`'s hart 0 cover (`x8 = x` pinned), at every platform `P`. -/
theorem lrScSc_cover (P : BitVec 64 → Bool) : ProgCover P lrScSc 0 (covX 0 4 [(r5 8, 0x80001000#64)]) := by
  have he0 := enc_lrU (rs1 := r5 8) (rd := r5 10) false false 4 (Or.inl rfl) 2#3 rfl
  have he1 := enc_scU (rs2 := r5 12) (rs1 := r5 8) (rd := r5 11) false false 4 (Or.inl rfl) 2#3 rfl
  have he2 := enc_scU (rs2 := r5 14) (rs1 := r5 8) (rd := r5 13) false false 4 (Or.inl rfl) 2#3 rfl
  refine covX_cover (by decide) (by decide) fun c k f mt hc hk hpc hag hpin => ?_
  have h8 : uxaXget f (r5 8) = 0x80001000#64 := hpin _ (List.mem_singleton_self _)
  have hh : (0 : Nat) < lrScSc.harts.length := by decide
  have pinW : ∀ (rd : BitVec 5) (v : BitVec 64), (∀ g : RegFile, uxaXget (wrX g rd v) (r5 8) = uxaXget g (r5 8)) →
      ∀ p ∈ [(r5 8, 0x80001000#64)], uxaXget (wrX f rd v) p.1 = p.2 := by
    intro rd v hw p hp
    rw [List.mem_singleton] at hp; subst hp; rw [hw]; exact h8
  have hka : KAddr (uxaXget f (r5 8)) 4 := by rw [h8]; exact ⟨by decide, by decide, by decide⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · -- `lr.w x10, (x8)`
    have hp := kpreT lrScSc_wf (k := 0) hh rfl he0 hag hpc
    exact walkC_of_KStepP (fun tick la => lr_classP P lrScSc.txt mt tick la f false false (Or.inl rfl) he0 hp hka)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 1) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr (pinW _ _ fun _ => rfl))
  · -- `sc.w x11, x12, (x8)`
    have hp := kpreT lrScSc_wf (k := 1) hh rfl he1 hag hpc
    exact walkC_of_KX (fun tick sc la => (sc_classP P lrScSc.txt mt tick la f (Or.inl ⟨rfl, rfl⟩) he1 hp hka sc).1)
      (fun tick sc la g hpc' hag' hfr => covX_next hc (k := 2) (by decide)
        (sc_classP P lrScSc.txt mt tick la f (Or.inl ⟨rfl, rfl⟩) he1 hp hka sc).2.bndOk
        (by rw [hpc', hpc]; rfl) hag' hfr (pinW _ _ fun _ => rfl))
  · -- `sc.w x13, x14, (x8)`
    have hp := kpreT lrScSc_wf (k := 2) hh rfl he2 hag hpc
    exact walkC_of_KX (fun tick sc la => (sc_classP P lrScSc.txt mt tick la f (Or.inl ⟨rfl, rfl⟩) he2 hp hka sc).1)
      (fun tick sc la g hpc' hag' hfr => covX_next hc (k := 3) (by decide)
        (sc_classP P lrScSc.txt mt tick la f (Or.inl ⟨rfl, rfl⟩) he2 hp hka sc).2.bndOk
        (by rw [hpc', hpc]; rfl) hag' hfr (pinW _ _ fun _ => rfl))
  · -- `j .`
    have hp := kpreT lrScSc_wf (k := 3) hh rfl Prog.enc_jSelf' hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lrScSc.txt mt tick la f Prog.enc_jSelf' hp ⟨rfl, rfl⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 3) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr hpin)

/-- **`lrScSc` HAS NO ERROR AT EVERY RESERVATION PREDICATE `P`.** -/
theorem lrScSc_noErrFP (P : BitVec 64 → Bool) : NoErrFP P lrScSc :=
  noErrFP_of_cover fun h hh => by
    have h0 : h = 0 := by have : h < 1 := hh; omega
    subst h0
    exact ⟨_, lrScSc_cover P⟩

/-- `Prog.NoErrF lrScSc` (the model's own predicate). -/
theorem lrScSc_noErrF : Prog.NoErrF lrScSc := noErrF_of_P (lrScSc_noErrFP _)

/-- **ROW 37, `sail_lrScSc`: LR;SC-fail;SC is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_lrScSc`; zalrsc.adoc
"Regardless of success or failure, executing an SC.W instruction invalidates any reservation held by this hart"),
through the one base logic: over every valid run of machine v2 over the Sail emission of `Prog.Lit.lrScSc`, hart 0's
memory labels are never the LR, `LExFail`, then a later `LExStore`; and no hart with text-faithful fetches reaches a
Sail error (`NoErrF`). The first SC's every branch ends with the end-of-SC `LExFail` (`wp_bndSC`: the reservation
cleared), so the second SC's success needs a reservation the state does not hold. RESERVATION CAVEAT (decisions Q3
fallback): stated over `pstepV2`, the model's own reservation predicate; the proof never inspects it (each SC's gate is
a free Boolean), and the no-error half holds at every predicate (`lrScSc_noErrFP`). Scope of the statement: M-mode
programs (the boot pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_lrScSc : SailForbidden lrScSc O_lrScSc := by
  refine .intro lrScSc_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, -, -, -, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv lrScSc.text
    (fun _ τ => RX (memEvS τ)) (fun _ => RX_nil) (fun _ _ hq => wrOff_of RX_off hq)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      have h0 : h = 0 := by have : h < 1 := hlt; omega
      subst h0
      exact lrScSc_hart M c hc)
  refine ⟨fun hO => ?_, hN fun _ _ hs => Prog.text_start hs⟩
  have hf := hQ 0 (run.trace 0).length
  rw [List.take_of_length_le (Nat.le_refl _)] at hf
  obtain ⟨l, rest, hm, -, l', hl', hst⟩ := hO
  rw [memL_trace] at hm
  rw [hf.2 l rest hm l' hl'] at hst
  cases hst

/-! ## 3. Row 5, LB+lrsc (the manual's `litmus_lb_lrsc`) -/

/-- **`O_lbLrsc`** (plan §1.7): both harts' first loads (`ld a0,(x)`, `ld a3,(z)`) return 0. -/
def O_lbLrsc (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 0 ∧ obsL (T 1) 0 = some 0

theorem lbLrsc_eraseInv : EraseInv O_lbLrsc := EraseInv.of_self fun T B => by simp [O_lbLrsc]

/-- LB+lrsc's hart-0 invariant: `qLS` (SailLExcl) at `x`/`y`/`z`, 8 bytes. -/
abbrev RLS (M : List PMsg) : Trace → Prop := qLS M 0x80001000 0x80002000 0x80003000 8

theorem qLS_nil {M : List PMsg} {x y z : Int} {n : Nat} : qLS M x y z n [] := by
  refine ⟨fun _ h _ _ => ?_, fun _ h => ?_⟩
  · cases h
  · cases h

/-- `qLS` of the first load alone. -/
theorem qLS_one {M : List PMsg} {x y z : Int} {n : Nat} {tvs : List (Nat × BitVec 8)} {sa : List Dsrc}
    (hl : tvs.length = n) : qLS M x y z n [(LLoad false false x tvs sa, none)] := by
  refine ⟨fun e he t ht => ?_, fun tvs' hh => ?_⟩
  · rw [List.mem_singleton] at he; subst he; cases ht
  · have e0 : (loadsOf [((LLoad false false x tvs sa, none) : PEv)]).head? = some tvs := rfl
    rw [e0, Option.some.injEq] at hh
    subst hh
    exact ⟨hl, sa, List.mem_singleton_self _, fun _ d as' vs' t hin => by simp at hin⟩

/-- **Extending an LB+lrsc trace that starts with its load**: the new timestamped entries are `n`-byte stores at `z`
or exclusive stores at `y`, and every new store at `z` writing 0 at byte 0 is above the load's byte-0 source. -/
theorem qLS_app {M : List PMsg} {x y z : Int} {n : Nat} {tvs0 : List (Nat × BitVec 8)} {sa0 : List Dsrc}
    {rest new : Trace} (h : qLS M x y z n ((LLoad false false x tvs0 sa0, none) :: rest))
    (hT : ∀ e ∈ new, ∀ t, e.2 = some t → (∃ d sa sv, e.1 = LStore false false z d sa sv ∧ d.length = n) ∨
      ∃ d sa sv, e.1 = LExStore false false y d sa sv ∧ d.length = n)
    (hS : noCmo M → ∀ d as' vs' t, (LStore false false z d as' vs', some t) ∈ new → d[0]? = some 0 →
      src0 ((LLoad false false x tvs0 sa0, none) : PEv) < t) :
    qLS M x y z n ((LLoad false false x tvs0 sa0, none) :: rest ++ new) := by
  refine ⟨fun e he t ht => ?_, fun tvs hh => ?_⟩
  · rcases List.mem_append.1 he with h1 | h1
    · exact h.1 e h1 t ht
    · exact hT e h1 t ht
  · have e0 : (loadsOf ((LLoad false false x tvs0 sa0, none) :: rest ++ new)).head? = some tvs0 := rfl
    rw [e0, Option.some.injEq] at hh
    subst hh
    obtain ⟨hl, sa, hin, hlt⟩ := h.2 _ rfl
    refine ⟨hl, sa, List.mem_append_left _ hin, fun hnc d as' vs' t hm hd => ?_⟩
    rcases List.mem_append.1 hm with h1 | h1
    · exact hlt hnc d as' vs' t h1 hd
    · exact hS hnc d as' vs' t h1 hd

/-- Every timestamped entry of an `RLS` trace writes outside the text (`y`, `z` are data). -/
theorem RLS_off (M : List PMsg) : ∀ ev, RLS M ev → ∀ e ∈ ev, e.2.isSome = true → wrOff lbLrsc.text e.1 := by
  intro ev hR e he hs b d hlw j hj
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  rcases hR.1 e he t ht with ⟨d', sa, sv, he1, hd⟩ | ⟨d', sa, sv, he1, hd⟩ <;> rw [he1] at hlw
  · obtain ⟨rfl, rfl⟩ := PF.lw_st hlw; exact text_data _ (by simp only [codeBase]; omega)
  · obtain ⟨rfl, rfl⟩ := PF.lw_sc hlw; exact text_data _ (by simp only [codeBase]; omega)

/-- LB+lrsc's hart-1 invariant: the LB hart `ld z; sd x` (8 bytes, `qLD`). -/
abbrev RLD (M : List PMsg) : Trace → Prop := qLD M 0x80003000 0x80001000 8 [.DReg 18] [.DReg 8] [.DReg 13]

theorem RLD_off (M : List PMsg) : ∀ ev, RLD M ev → ∀ e ∈ ev, e.2.isSome = true → wrOff lbLrsc.text e.1 := by
  intro ev hQ e he hs b d hlw j hj
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨d', hd, ⟨t1, _, rfl⟩, _⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases hs
    · obtain ⟨rfl, rfl⟩ := PF.lw_st hlw
      exact text_data _ (by simp only [codeBase]; omega)

/-- An LR keeps every register view (`lrPost`: the load's byte fold and the reservation). -/
theorem lrPost_regv (ws : PState) (aq rl : Bool) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc)
    (vi r : Nat) : regv (lrPost ws aq rl a tvs asrc vi) r = regv ws r := by
  unfold regv
  rw [show (lrPost ws aq rl a tvs asrc vi).wRegv = ws.wRegv from (Mach.loadBytes_fields _ _ _ _ _).2.1]

/-- A load's register write and the tick keep every other register's view. -/
theorem regv_ldW_ne (ws : PState) {rd : BitVec 5} {r : Nat} (h : r ≠ rd.toNat) (h1 : r ≠ 49) (h2 : r ≠ 41)
    (tick : Bool) : regv (qWs ws (ldW rd ++ tickL tick)) r = regv ws r := by
  rw [qWs_append, tick_regv _ _ _ h1 h2]
  unfold ldW
  split
  · rfl
  · show regv (qpost ws (LRegW rd.toNat [.DLdRes])) r = _
    rw [qpost_regv, if_neg h]

/-- After a SUCCESSFUL SC and its end, `rd`'s view is the SC's result view (M4: `rd := [DLdRes]`). -/
theorem regv_scEnd (ws : PState) {rd : BitVec 5} (h : rd ≠ 0) (tick : Bool) (x : Option PResv) :
    regv { qWs ws (scW rd (scSrcs true) ++ tickL tick) with wRes := x } rd.toNat = ws.wLdv :=
  ldW_regv ws h tick

section hartLS

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **The LB+lrsc hart 0 in the logic** (`ld x10,(x8); lr.d x11,(x9); sc.d x12,x10,(x9); sd x12,(x18)`): `qLS` at
every step.  The SC's dependency (M4): on its success branch its EXT puts its write above `x10`'s view, which is
above every byte's source of the `ld` (the load's register write); the success register `x12`'s view is the SC's
timestamp, and the `sd`'s EXT puts its write above it.  On every other branch `x12 = 1`, so the `sd` writes 1 at
byte 0. -/
theorem lbLrsc_hart0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp lbLrsc.img M 0 (ΨR lbLrsc.txt (RLS M)) (hartInit c (lbLrsc.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hh : (0 : Nat) < lbLrsc.harts.length := by decide
  have he0 := enc_loadU (rs1 := r5 8) (rd := r5 10) (BitVec.ofInt 12 0) false 8 (by decide) 3#3 rfl
  have he1 := enc_lrU (rs1 := r5 9) (rd := r5 11) false false 8 (Or.inr rfl) 3#3 rfl
  have he2 := enc_scU (rs2 := r5 10) (rs1 := r5 9) (rd := r5 12) false false 8 (Or.inr rfl) 3#3 rfl
  have he3 := enc_storeU (rs1 := r5 18) (rs2 := r5 12) (BitVec.ofInt 12 0) 8 3#3 rfl
  have h8 : uxaXget (lbLrsc.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (lbLrsc.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have h18 : uxaXget (lbLrsc.file c) (r5 18) = 0x80003000#64 := by rw [file_gpr, hc]; decide
  have w10 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 10) v) (r5 9) = uxaXget f (r5 9) ∧
      uxaXget (wrX f (r5 10) v) (r5 18) = uxaXget f (r5 18) := fun _ _ => ⟨rfl, rfl⟩
  have w11 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 11) v) (r5 9) = uxaXget f (r5 9) ∧
      uxaXget (wrX f (r5 11) v) (r5 18) = uxaXget f (r5 18) := fun _ _ => ⟨rfl, rfl⟩
  have w12 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 12) v) (r5 18) = uxaXget f (r5 18) ∧
      uxaXget (wrX f (r5 12) v) (r5 12) = v := fun _ _ => ⟨rfl, rfl⟩
  have ha0 : paZ (memA (lbLrsc.file c) (BitVec.ofInt 12 0) (r5 8)) = 0x80001000 := by rw [memA, h8]; decide
  -- `ld x10, 0(x8)`
  iapply (wp_load (ws := psInit) (τ := []) (by decide) bndClean_none he0
    (kpreT lbLrsc_wf (k := 0) hh rfl he0 (file_agree _ _) (by rw [file_pc, hc]; rfl))
    (by rw [memA, h8]; exact ⟨by decide, by decide, by decide⟩)
    (fun _ _ ltvs _ hl _ _ => by rw [ldLab]; erw [ha0]; exact qLS_one hl))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs0 %vi0 %g1 %tr1 %ws1 %_ %_ %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hev1' : memEvS tr1 = [(LLoad false false 0x80001000 ltvs0 (dsrcOfNum (r5 8).toNat), none)] := by
    rw [hev1, ldLab]; erw [ha0]; rfl
  -- the data dependency: every byte's source of the load is below `x10`'s view
  have hs0 : src0 ((LLoad false false 0x80001000 ltvs0 (dsrcOfNum (r5 8).toNat), none) : PEv) ≤ regv ws1 10 := by
    have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 10 := by
      intro p hp
      have e := ldW_regv (ldPost (fr psInit (paZ (lbLrsc.file c .PC)) tvs1 vf1)
        (paZ (memA (lbLrsc.file c) (BitVec.ofInt 12 0) (r5 8))) ltvs0 (dsrcOfNum (r5 8).toNat) vi0)
        (rd := r5 10) (by decide) tick1
      rw [hws1]
      exact Nat.le_trans (ld_ldvj rfl p hp) (Nat.le_of_eq e.symm)
    show ((ltvs0.head?.map Prod.fst).getD 0) ≤ _
    cases ltvs0 with
    | nil => exact Nat.zero_le _
    | cons p r => exact hdd p (List.mem_cons_self ..)
  have g9 : uxaXget g1 (r5 9) = 0x80002000#64 := by rw [uxaXget_frame hfr1, (w10 _ _).1, h9]
  have g18 : uxaXget g1 (r5 18) = 0x80003000#64 := by rw [uxaXget_frame hfr1, (w10 _ _).2, h18]
  -- `lr.d x11, (x9)`
  iapply (wp_lr (ws := ws1) (τ := tr1) (Or.inr rfl) hcl1 he1
    (kpreT lbLrsc_wf (k := 1) hh rfl he1 hag1 (by rw [hpc1, file_pc, hc]; rfl))
    (by rw [g9]; exact ⟨by decide, by decide, by decide⟩)
    (fun _ _ _ _ _ _ hR => by
      rw [hev1'] at hR ⊢
      exact qLS_app hR (fun e he t ht => by rw [List.mem_singleton] at he; subst he; cases ht)
        (fun _ d as' vs' t hin => by simp at hin)))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g2 %tr2 %ws2 %_ %_ %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hreg2 : regv ws2 10 = regv ws1 10 := by
    rw [hws2, regv_ldW_ne _ (by decide) (by decide) (by decide), lrPost_regv]; rfl
  have g29 : uxaXget g2 (r5 9) = 0x80002000#64 := by rw [uxaXget_frame hfr2, (w11 _ _).1, g9]
  have g218 : uxaXget g2 (r5 18) = 0x80003000#64 := by rw [uxaXget_frame hfr2, (w11 _ _).2, g18]
  have hpy : paZ (uxaXget g2 (r5 9)) = 0x80002000 := by rw [g29]; decide
  -- `sc.d x12, x10, (x9)` and its end
  obtain ⟨b, hb⟩ : ∃ b, xv6_resv_matches (uxaXget g2 (r5 9)) = b := ⟨_, rfl⟩
  iapply (wp_sc (ws := ws2) (τ := tr2) (Or.inr ⟨rfl, rfl⟩) hcl2 he2
    (kpreT lbLrsc_wf (k := 2) hh rfl he2 hag2 (by rw [hpc2, hpc1, file_pc, hc]; rfl))
    (by rw [g29]; exact ⟨by decide, by decide, by decide⟩) hb
    (fun _ _ _ ev _ hres hR => by
      rw [hev2, hev1'] at hR ⊢
      refine qLS_app hR (fun e he t ht => ?_) (fun _ d as' vs' t hin => ?_)
      · rcases hres with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, ts, -, rfl, -⟩
        · cases he
        · rw [List.mem_singleton] at he; subst he; cases ht
        · rw [List.mem_singleton] at he; subst he
          exact .inr ⟨stBytes 8 (uxaXget g2 (r5 10)), _, _, by rw [hpy], Weak.wbytesLength 8 _⟩
      · rcases hres with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, ts, -, rfl, -⟩ <;> simp at hin)
    (fun _ _ _ _ _ _ hR => by
      rw [hev2, hev1'] at hR ⊢
      exact qLS_app hR (fun e he t ht => by rw [List.mem_singleton] at he; subst he; cases ht)
        (fun _ d as' vs' t hin => by simp at hin)))
  iframe Hst
  inext
  iintro %tick3 %sc %tvs3 %vf3 %ev %ws1s %g3 %tr3 %ws3 %hres %hend3 %hcl3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3⟩ := hend3
  have g318 : uxaXget g3 (r5 18) = 0x80003000#64 := by rw [uxaXget_frame hfr3, (w12 _ _).1, g218]
  have g312 : uxaXget g3 (r5 12) = scVal (b && sc) := by rw [uxaXget_frame hfr3, (w12 _ _).2]
  -- the SC's dependency: after a success, `x12`'s view is above the load's byte-0 source
  have hdep : (b && sc) = true →
      src0 ((LLoad false false 0x80001000 ltvs0 (dsrcOfNum (r5 8).toNat), none) : PEv) < regv ws3 12 := by
    intro hbs
    rcases hres with ⟨rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | ⟨-, -, ts, hok, -, hws1s⟩
    · simp at hbs
    · simp at hbs
    · have h1 := (scOk_lt hok).2.1
      rw [show dsrcOfNum ((r5 10).toNat : Int) = [.DReg 10] by decide] at h1
      have e : ∀ pc' tvs' vf', regv (fr ws2 pc' tvs' vf') 10 = regv ws2 10 := fun _ _ _ => rfl
      have h1' : regv ws2 10 < ts := by simpa [srcsView, dsrcView, e] using h1
      have h2 : ts ≤ ws1s.wLdv := by rw [hws1s]; exact (scPost_ts _ _ _ _ _ _ _).1
      have h3 : regv ws3 12 = ws1s.wLdv := by
        rw [hbs] at hws3; rw [hws3]; exact regv_scEnd ws1s (rd := r5 12) (by decide) tick3 none
      omega
  have g3pc : g3 .PC = BitVec.ofNat 64 (codeBase 0 + 4 * 3) := by rw [hpc3, hpc2, hpc1, file_pc, hc]; rfl
  have hpz : paZ (memA g3 (BitVec.ofInt 12 0) (r5 18)) = 0x80003000 := by rw [memA, g318]; decide
  -- `sd x12, 0(x18)`
  iapply (wp_store (ws := ws3) (τ := tr3) (by decide) hcl3 he3 (kpreT lbLrsc_wf (k := 3) hh rfl he3 hag3 g3pc)
    (by rw [memA, g318]; exact ⟨by decide, by decide, by decide⟩)
    (fun _ _ tsd hst hR => by
      rw [hev3, hev2, hev1'] at hR ⊢
      rw [stLab, hpz]
      refine qLS_app hR (fun e he t ht => ?_) (fun _ d as' vs' t hin hd => ?_)
      · rw [List.mem_singleton] at he; subst he
        exact .inl ⟨_, _, _, rfl, Weak.wbytesLength 8 _⟩
      · rw [List.mem_singleton] at hin
        cases hin
        rw [g312] at hd
        cases hbs : (b && sc)
        · rw [hbs] at hd; exact absurd hd (by decide)
        · have h1 := (stOk_lt hst).2.1
          rw [show dsrcOfNum ((r5 12).toNat : Int) = [.DReg 12] by decide] at h1
          have e : ∀ pc' tvs' vf', regv (fr ws3 pc' tvs' vf') 12 = regv ws3 12 := fun _ _ _ => rfl
          have h1' : regv ws3 12 < tsd := by simpa [srcsView, dsrcView, e] using h1
          have := hdep hbs
          omega))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %ts4 %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, -, hcl4⟩ := hend4
  -- `j .` forever
  iapply (wp_spinP lbLrsc_wf hh)
  · ipureintro
    exact ⟨hag4, by rw [hpc4, g3pc]; rfl, hcl4⟩
  · iexact Hst

/-- **The LB+lrsc hart 1 in the logic** (`ld x13,(x18); sd x13,(x8)`, 8 bytes): `qLD` (every byte's source of the
load below the store: the load's register write, then the store's EXT). -/
theorem lbLrsc_hart1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp lbLrsc.img M 1 (ΨR lbLrsc.txt (RLD M)) (hartInit c (lbLrsc.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hh : (1 : Nat) < lbLrsc.harts.length := by decide
  have he0 := enc_loadU (rs1 := r5 18) (rd := r5 13) (BitVec.ofInt 12 0) false 8 (by decide) 3#3 rfl
  have he1 := enc_storeU (rs1 := r5 8) (rs2 := r5 13) (BitVec.ofInt 12 0) 8 3#3 rfl
  have h18 : uxaXget (lbLrsc.file c) (r5 18) = 0x80003000#64 := by rw [file_gpr, hc]; decide
  have h8 : uxaXget (lbLrsc.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have ha0 : paZ (memA (lbLrsc.file c) (BitVec.ofInt 12 0) (r5 18)) = 0x80003000 := by rw [memA, h18]; decide
  -- `ld x13, 0(x18)`
  iapply (wp_load (ws := psInit) (τ := []) (by decide) bndClean_none he0
    (kpreT lbLrsc_wf (k := 0) hh rfl he0 (file_agree _ _) (by rw [file_pc, hc]; rfl))
    (by rw [memA, h18]; exact ⟨by decide, by decide, by decide⟩)
    (fun _ _ ltvs _ hl _ _ => by
      rw [ldLab]
      erw [ha0]
      dsimp only [RLD, qLD, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %_ %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab] at hev1
  erw [ha0] at hev1
  have g8 : uxaXget g1 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr1, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 13) v) (r5 8) =
      uxaXget f (r5 8) from fun _ _ => rfl, h8]
  have ha1 : paZ (memA g1 (BitVec.ofInt 12 0) (r5 8)) = 0x80001000 := by rw [memA, g8]; decide
  -- the data dependency, EVERY byte: below the view of `x13`
  have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 13 := by
    intro p hp
    have e := ldW_regv (ldPost (fr psInit (paZ (lbLrsc.file c .PC)) tvs vf)
      (paZ (memA (lbLrsc.file c) (BitVec.ofInt 12 0) (r5 18))) ltvs0 (dsrcOfNum (r5 18).toNat) vi0)
      (rd := r5 13) (by decide) tick
    rw [hws1]
    exact Nat.le_trans (ld_ldvj rfl p hp) (Nat.le_of_eq e.symm)
  -- `sd x13, 0(x8)`
  iapply (wp_store (ws := ws1) (τ := tr1) (by decide) hcl1 he1
    (kpreT lbLrsc_wf (k := 1) hh rfl he1 hag1 (by rw [hpc1, file_pc, hc]; rfl))
    (by rw [memA, g8]; exact ⟨by decide, by decide, by decide⟩)
    (fun _ _ ts hst _ => by
      rw [stLab, ha1, hev1]
      dsimp only [RLD, qLD, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 8 _, ⟨ts, by have := hst.2.2; omega, rfl⟩,
        fun _ p hp => ?_⟩
      have h1 := (stOk_lt hst).2.1
      rw [show dsrcOfNum ((r5 13).toNat : Int) = [.DReg 13] by decide] at h1
      have e : ∀ pc' tvs' vf', regv (fr ws1 pc' tvs' vf') 13 = regv ws1 13 := fun _ _ _ => rfl
      have h1' : regv ws1 13 < ts := by simpa [srcsView, dsrcView, e] using h1
      exact Nat.lt_of_le_of_lt (hdd p hp) h1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %ts %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP lbLrsc_wf hh)
  · ipureintro
    exact ⟨hag2, by rw [hpc2, hpc1, file_pc, hc]; rfl, hcl2⟩
  · iexact Hst

end hartLS

/-- A GPR write keeps the pins it does not touch. -/
theorem pinsW {f : RegFile} {pins : List (BitVec 5 × BitVec 64)} {rd : BitVec 5} {v : BitVec 64}
    (hd : ∀ p ∈ pins, ∀ g : RegFile, uxaXget (wrX g rd v) p.1 = uxaXget g p.1)
    (hp : ∀ p ∈ pins, uxaXget f p.1 = p.2) : ∀ p ∈ pins, uxaXget (wrX f rd v) p.1 = p.2 :=
  fun p h => (hd p h f).trans (hp p h)

/-- `lbLrsc`'s hart 0 cover (`x8 = x`, `x9 = y`, `x18 = z` pinned), at every platform `P`. -/
theorem lbLrsc_cover0 (P : BitVec 64 → Bool) :
    ProgCover P lbLrsc 0 (covX 0 5 [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64), (r5 18, 0x80003000#64)]) := by
  have he0 := enc_loadU (rs1 := r5 8) (rd := r5 10) (BitVec.ofInt 12 0) false 8 (by decide) 3#3 rfl
  have he1 := enc_lrU (rs1 := r5 9) (rd := r5 11) false false 8 (Or.inr rfl) 3#3 rfl
  have he2 := enc_scU (rs2 := r5 10) (rs1 := r5 9) (rd := r5 12) false false 8 (Or.inr rfl) 3#3 rfl
  have he3 := enc_storeU (rs1 := r5 18) (rs2 := r5 12) (BitVec.ofInt 12 0) 8 3#3 rfl
  refine covX_cover (by decide) (by decide) fun c k f mt hc hk hpc hag hpin => ?_
  have h8 : uxaXget f (r5 8) = 0x80001000#64 := hpin (r5 8, 0x80001000#64) (by simp)
  have h9 : uxaXget f (r5 9) = 0x80002000#64 := hpin (r5 9, 0x80002000#64) (by simp)
  have h18 : uxaXget f (r5 18) = 0x80003000#64 := hpin (r5 18, 0x80003000#64) (by simp)
  have hh : (0 : Nat) < lbLrsc.harts.length := by decide
  have hw : ∀ (rd : BitVec 5) (v : BitVec 64), rd = r5 10 ∨ rd = r5 11 ∨ rd = r5 12 →
      ∀ p ∈ [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64), (r5 18, 0x80003000#64)], ∀ g : RegFile,
        uxaXget (wrX g rd v) p.1 = uxaXget g p.1 := by
    intro rd v hrd p hp g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hrd with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> rfl
  rcases k5 hk with rfl | rfl | rfl | rfl | rfl
  · -- `ld x10, 0(x8)`
    have hp := kpreT lbLrsc_wf (k := 0) hh rfl he0 hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lbLrsc.txt mt tick la f he0 hp
        ⟨by decide, by rw [h8]; exact ⟨by decide, by decide, by decide⟩⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 1) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr (pinsW (hw _ _ (.inl rfl)) hpin))
  · -- `lr.d x11, (x9)`
    have hp := kpreT lbLrsc_wf (k := 1) hh rfl he1 hag hpc
    exact walkC_of_KStepP (fun tick la => lr_classP P lbLrsc.txt mt tick la f false false (Or.inr rfl) he1 hp
        (by rw [h9]; exact ⟨by decide, by decide, by decide⟩))
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 2) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr (pinsW (hw _ _ (.inr (.inl rfl))) hpin))
  · -- `sc.d x12, x10, (x9)`
    have hp := kpreT lbLrsc_wf (k := 2) hh rfl he2 hag hpc
    have ha : KAddr (uxaXget f (r5 9)) 8 := by rw [h9]; exact ⟨by decide, by decide, by decide⟩
    exact walkC_of_KX (fun tick sc la => (sc_classP P lbLrsc.txt mt tick la f (Or.inr ⟨rfl, rfl⟩) he2 hp ha sc).1)
      (fun tick sc la g hpc' hag' hfr => covX_next hc (k := 3) (by decide)
        (sc_classP P lbLrsc.txt mt tick la f (Or.inr ⟨rfl, rfl⟩) he2 hp ha sc).2.bndOk
        (by rw [hpc', hpc]; rfl) hag' hfr (pinsW (hw _ _ (.inr (.inr rfl))) hpin))
  · -- `sd x12, 0(x18)`
    have hp := kpreT lbLrsc_wf (k := 3) hh rfl he3 hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lbLrsc.txt mt tick la f he3 hp
        ⟨by decide, by rw [memA, h18]; exact ⟨by decide, by decide, by decide⟩⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 4) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr hpin)
  · -- `j .`
    have hp := kpreT lbLrsc_wf (k := 4) hh rfl Prog.enc_jSelf' hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lbLrsc.txt mt tick la f Prog.enc_jSelf' hp ⟨rfl, rfl⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 4) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr hpin)

/-- `lbLrsc`'s hart 1 cover (`x18 = z`, `x8 = x` pinned), at every platform `P`. -/
theorem lbLrsc_cover1 (P : BitVec 64 → Bool) :
    ProgCover P lbLrsc 1 (covX 1 3 [(r5 18, 0x80003000#64), (r5 8, 0x80001000#64)]) := by
  have he0 := enc_loadU (rs1 := r5 18) (rd := r5 13) (BitVec.ofInt 12 0) false 8 (by decide) 3#3 rfl
  have he1 := enc_storeU (rs1 := r5 8) (rs2 := r5 13) (BitVec.ofInt 12 0) 8 3#3 rfl
  refine covX_cover (by decide) (by decide) fun c k f mt hc hk hpc hag hpin => ?_
  have h18 : uxaXget f (r5 18) = 0x80003000#64 := hpin (r5 18, 0x80003000#64) (by simp)
  have h8 : uxaXget f (r5 8) = 0x80001000#64 := hpin (r5 8, 0x80001000#64) (by simp)
  have hh : (1 : Nat) < lbLrsc.harts.length := by decide
  have hw : ∀ (v : BitVec 64), ∀ p ∈ [(r5 18, 0x80003000#64), (r5 8, 0x80001000#64)], ∀ g : RegFile,
      uxaXget (wrX g (r5 13) v) p.1 = uxaXget g p.1 := by
    intro v p hp g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  rcases k3 hk with rfl | rfl | rfl
  · -- `ld x13, 0(x18)`
    have hp := kpreT lbLrsc_wf (k := 0) hh rfl he0 hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lbLrsc.txt mt tick la f he0 hp
        ⟨by decide, by rw [h18]; exact ⟨by decide, by decide, by decide⟩⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 1) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr (pinsW (hw _) hpin))
  · -- `sd x13, 0(x8)`
    have hp := kpreT lbLrsc_wf (k := 1) hh rfl he1 hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lbLrsc.txt mt tick la f he1 hp
        ⟨by decide, by rw [memA, h8]; exact ⟨by decide, by decide, by decide⟩⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 2) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr hpin)
  · -- `j .`
    have hp := kpreT lbLrsc_wf (k := 2) hh rfl Prog.enc_jSelf' hag hpc
    exact walkC_of_KStepP (fun tick la => kstepI_sound P lbLrsc.txt mt tick la f Prog.enc_jSelf' hp ⟨rfl, rfl⟩)
      (fun tick la g hcl hpc' hag' hfr => covX_next hc (k := 2) (by decide) (.inl hcl)
        (by rw [hpc', hpc]; rfl) hag' hfr hpin)

/-- **`lbLrsc` HAS NO ERROR AT EVERY RESERVATION PREDICATE `P`.** -/
theorem lbLrsc_noErrFP (P : BitVec 64 → Bool) : NoErrFP P lbLrsc :=
  noErrFP_of_cover fun h hh => by
    have h2 : h < 2 := hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · exact ⟨_, lbLrsc_cover0 P⟩
    · exact ⟨_, lbLrsc_cover1 P⟩

/-- `Prog.NoErrF lbLrsc` (the model's own predicate). -/
theorem lbLrsc_noErrF : Prog.NoErrF lbLrsc := noErrF_of_P (lbLrsc_noErrFP _)

/-- Ψ of LB+lrsc: `qLS` for hart 0, `qLD` (`z`/`x`) for hart 1, nothing else. -/
def QLS (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => RLS M (memEvS τ)
  | 1 => fun τ => RLD M (memEvS τ)
  | _ => fun τ => memEvS τ = []

/-- **ROW 5, `sail_lbLrsc`: LB+lrsc (the manual's `litmus_lb_lrsc`, mm-explanatory.adoc) is FORBIDDEN END TO END ON
SAIL** (plan §1.7 `O_lbLrsc`), through the one base logic: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.lbLrsc` (init `x = z = 1`), not both first loads return 0; and no hart with text-faithful fetches reaches a
Sail error (`NoErrF`). The dependency is through the SUCCESSFUL SC's result register (M4): hart 0 proves `qLS`, hart 1
`qLD`, and `lrsc_contra` (SailLExcl, CoreLitBase's) closes the cycle `t₁ = s₀ < t_z = s₁ < t₁`. RESERVATION CAVEAT
(decisions Q3 fallback): stated over `pstepV2`, the model's own reservation predicate; the proof never inspects it (the
SC's gate is a free Boolean), and the no-error half holds at every predicate (`lbLrsc_noErrFP`). Scope of the statement:
M-mode programs (the boot pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_lbLrsc : SailForbidden lbLrsc O_lbLrsc := by
  refine .intro lbLrsc_noErrF fun d0 M run hv => ?_
  have hQT : ∀ h τ, QLS M h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff lbLrsc.text e.1 := by
    intro h τ hq
    match h, hq with
    | 0, hq => exact wrOff_of (RLS_off M) hq
    | 1, hq => exact wrOff_of (RLD_off M) hq
    | n + 2, hq => exact wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq
  obtain ⟨hQ, hpart, -, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv lbLrsc.text (QLS M)
    (fun h => match h with | 0 => qLS_nil | 1 => trivial | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact lbLrsc_hart0 M c hc
      | 1, _, hc => exact lbLrsc_hart1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN fun _ _ hs => Prog.text_start hs⟩
  simp only [O_lbLrsc, ← Prog.obsLoad_obsL] at hO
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
  have hix : lbLrsc.img 0x80001000 = some 1#8 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase]; omega))]; rfl
  have hiz : lbLrsc.img 0x80003000 = some 1#8 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase]; omega))]; rfl
  exact lrsc_contra (i := 0) (j := 1) (y := 0x80002000) hpart hwf hnc (by decide : 0 < 8)
    (by rw [himg]; exact hix) (by decide) (by rw [himg]; exact hiz) (by decide)
    (fun m hpa _ => byteAt_off hpa (.inl (by decide)))
    (fun m hpa _ => byteAt_off hpa (.inl (by decide)))
    (fun m hpa hd => byteAt_off hpa (.inr (by rw [hd]; decide)))
    (fun m hpa hd => byteAt_off hpa (.inr (by rw [hd]; decide)))
    (fun m hpa => by simpa using byteAt_dat hpa 0)
    (hQf 0) (hQf 1) hnot hO

end Weak.Prom.SailL
