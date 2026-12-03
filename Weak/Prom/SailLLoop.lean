/-
Weak/Prom: **S-2 P4, `sail_mpLoop` — MP FOREVER END TO END ON SAIL, through the one base logic, by Löb** (plan
`S2_plan.md` rev 3, P4: "`sail_mpLoop` (Löb)", §1: "`tLoop` (every trace, no done premise, Löb)"; the template was
Mini's `mini_lit_mpLoop`, on the jj bookmark `weak-archive`).

The program is `Prog.Lit.mpLoop` (SLitmus.lean; the model's own instructions, encoded by `enc`, `x = locX`,
`y = locY` physical RAM):
  hart 0:  `sw x6,0(x12); fence w,w; sw x6,0(x13); beq x0,x0,-12`     (x6 = 1, x12 = x, x13 = y)
  hart 1:  `lw x10,0(x13); fence r,r; lw x11,0(x12); beq x0,x0,-12`   (x12 = x, x13 = y)
Both harts loop forever through the BACKWARD branch (`beq_class`: taken, the model's `x0 == x0`).  Each
instruction's class lemma is applied at its encoding (SEnc.lean's `enc_<class>U`), its `KPre` from the program
(`kpreT`, SProg.lean `kpreP`).
* `sail_mpLoop`: over every valid run, every hart's trace satisfies `qLoopP`: among its memory entries, a data load
  immediately after a flag load that returned 1 returned 1.  No done premise (Sail harts never finish).
* Each hart's wp is a Löb induction at the loop head (`lp_h0`, `lp_h1`).  Hart 0's Ψ: every memory entry is a
  data store, or a flag store above a data store of the hart.  Hart 1's Ψ: every memory entry is a flag or data load;
  a data load right after a flag load sees (no CMO ⇒) no data write between their byte-0 sources.  Hart 1's loop
  invariant: its forward bank stays empty (it never stores).
The trace patterns are the full stack's (CoreLitLoop.lean), at the program's addresses, over `memEvS`.
* Its form (plan of record rev 2 §1.7, lane D1a): `sail_mpLoop : Prog.SailForbidden Prog.Lit.mpLoop O_mpLoop`, the
  outcome "some hart's label stream breaks `qLoopL`" (`qLoopP` over the label streams, `qLoopL_trace`); the `NoErrF`
  half from the straight-line cover (SailKCoverL.lean `noErrF_lines`; the backward branch's target is the loop head,
  an instruction of the code); the previous statement is the corollary `sail_mpLoop_run`.
Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLView
import Weak.Prom.SailKCoverL

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv isSt isLd tsOf src0 PFRun PFRun.trace PFRun.traceWf PFRun.fulfils exU tidAt noCmo
  obsOf obsOf_b0 kit_read kit_read0 src_of_val validRun_img write_msg byteAt_pd byteAt_none_of tvs_cons writesIn_of
  memByte_succ)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree)
open Weak.Prom.SailS0b (mPin)
open Weak.Prom.SailK (memA stBytes bTgt fenceLs beq_class)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU enc_btypeU codeBase file_pc file_gpr file_agree start_get
  text_data img_mem memL memL_trace memL_erase SailForbidden EraseInv)
open Weak.Prom.SailK.LineCov (noErrF_lines)
open Weak.Prom.Prog.Lit (mpLoop mpLoop_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The invariants and the property -/

abbrev xP : Int := 0x80001000
abbrev yP : Int := 0x80002000
abbrev dP : List (BitVec 8) := stBytes 4 1

def stDP (e : PEv) : Prop := isSt xP dP [.DReg 12] [.DReg 6] e
def stFP (e : PEv) : Prop := isSt yP dP [.DReg 13] [.DReg 6] e

/-- Hart 0's Ψ: every memory entry is a data store, or a flag store above some data store of the hart. -/
def Q0P (ev : Trace) : Prop := ∀ e ∈ ev, stDP e ∨ (stFP e ∧ ∃ e' ∈ ev, stDP e' ∧ tsOf e' < tsOf e)

/-- `R` of every adjacent pair (CoreLitLoop.lean `adj`). -/
def adj (R : PEv → PEv → Prop) (ev : Trace) : Prop :=
  ∀ i e0 e1, ev[i]? = some e0 → ev[i + 1]? = some e1 → R e0 e1

theorem adj_snoc {R : PEv → PEv → Prop} {ev : Trace} {e : PEv} (h : adj R ev)
    (hl : ∀ e0, ev.getLast? = some e0 → R e0 e) : adj R (ev ++ [e]) := by
  intro i e0 e1 h0 h1
  have hi1 : i + 1 < ev.length + 1 := by
    have := (List.getElem?_eq_some_iff.1 h1).1; simpa using this
  by_cases hi : i + 1 < ev.length
  · rw [List.getElem?_append_left (by omega)] at h0
    rw [List.getElem?_append_left hi] at h1
    exact h i e0 e1 h0 h1
  · have hi' : i + 1 = ev.length := by omega
    rw [List.getElem?_append_right (by omega), hi', Nat.sub_self] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    rw [List.getElem?_append_left (by omega)] at h0
    exact hl e0 (by rw [List.getLast?_eq_getElem?, show ev.length - 1 = i by omega]; exact h0)

def ldFP (e : PEv) : Prop := isLd yP 4 [.DReg 13] e
def ldDP (e : PEv) : Prop := isLd xP 4 [.DReg 12] e

/-- Hart 1's Ψ: flag or data loads; a data load right after a flag load sees no data write in between. -/
def Q1P (M : List PMsg) (ev : Trace) : Prop :=
  (∀ e ∈ ev, ldFP e ∨ ldDP e) ∧
    adj (fun e0 e1 => ldFP e0 → ldDP e1 → noCmo M → ¬ writesIn M xP (src0 e1) (src0 e0)) ev

/-- The value a plain load at `a` returned. -/
def ldRetP (a : Int) (e : PEv) : Option Nat :=
  match e.1 with
  | LLoad _ _ b tvs _ => if b = a then some (obsOf tvs) else none
  | _ => none

/-- **THE PROPERTY**: among the memory entries of the trace, every data load that immediately follows a flag load
that returned 1 returned 1. -/
def qLoopP (τ : Trace) : Prop :=
  ∀ i e0 e1, (memEvS τ)[i]? = some e0 → (memEvS τ)[i + 1]? = some e1 → ldRetP yP e0 = some 1 →
    ∀ v, ldRetP xP e1 = some v → v = 1

/-- The value a plain load LABEL at `a` returned (`ldRetP` of the label). -/
def ldRetL (a : Int) : PLabel → Option Nat
  | LLoad _ _ b tvs _ => if b = a then some (obsOf tvs) else none
  | _ => none

theorem ldRetP_L (a : Int) (e : PEv) : ldRetP a e = ldRetL a e.1 := by
  obtain ⟨l, t⟩ := e; cases l <;> rfl

theorem ldRetL_erase (a : Int) (l : PLabel) : ldRetL a l.erase = ldRetL a l := by
  cases l <;> first | rfl | simp only [PLabel.erase, ldRetL, Prog.obsOf_eraseTs]

/-- Among the labels `ML`, every data load right after a flag load that returned 1 returned 1. -/
def loopOk (ML : List PLabel) : Prop :=
  ∀ i l0 l1, ML[i]? = some l0 → ML[i + 1]? = some l1 → ldRetL yP l0 = some 1 → ∀ v, ldRetL xP l1 = some v → v = 1

theorem loopOk_map {α : Type} (g : α → PLabel) (E : List α) : loopOk (E.map g) ↔
    ∀ i x0 x1, E[i]? = some x0 → E[i + 1]? = some x1 → ldRetL yP (g x0) = some 1 →
      ∀ v, ldRetL xP (g x1) = some v → v = 1 := by
  unfold loopOk
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · intro H i x0 x1 h0 h1
    exact H i (g x0) (g x1) ⟨x0, h0, rfl⟩ ⟨x1, h1, rfl⟩
  · rintro H i l0 l1 ⟨x0, h0, rfl⟩ ⟨x1, h1, rfl⟩
    exact H i x0 x1 h0 h1

/-- **THE PROPERTY over a label stream** (`qLoopP` on SRow's streams): among the memory labels (`memL`), every data
load right after a flag load that returned 1 returned 1. -/
def qLoopL (L : List PLabel) : Prop := loopOk (memL L)

theorem qLoopL_trace (τ : Trace) : qLoopL (τ.map (·.1)) ↔ qLoopP τ := by
  unfold qLoopL
  rw [memL_trace, loopOk_map]
  simp only [qLoopP, ldRetP_L]

theorem qLoopL_erase (L : List PLabel) : qLoopL (L.map PLabel.erase) ↔ qLoopL L := by
  unfold qLoopL
  rw [memL_erase, loopOk_map]
  simp only [ldRetL_erase, loopOk]

/-- **`O_mpLoop`** (plan §1.7: `sail_mpLoop`'s outcome is its invariant over all runs): some hart's label stream
breaks `qLoopL`. -/
def O_mpLoop (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := ∃ h, ¬ qLoopL (T h)

theorem mpLoop_eraseInv : EraseInv O_mpLoop := EraseInv.of_self fun T B => by simp only [O_mpLoop, qLoopL_erase]

/-- `mpLoop` has no error (straight-line covers; bases `x12`, `x13`; the backward branch to the loop head). -/
theorem mpLoop_noErrF : Prog.NoErrF mpLoop :=
  noErrF_lines mpLoop_wf (fun _ => [(r5 12, 0x80001000#64), (r5 13, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

theorem Q0P_snoc {ev : Trace} {e : PEv} (h : Q0P ev)
    (he : stDP e ∨ (stFP e ∧ ∃ e' ∈ ev, stDP e' ∧ tsOf e' < tsOf e)) : Q0P (ev ++ [e]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases h x hx with h1 | ⟨h1, e', he', h2⟩
    · exact .inl h1
    · exact .inr ⟨h1, e', List.mem_append_left _ he', h2⟩
  · rw [List.mem_singleton] at hx; subst hx
    rcases he with h1 | ⟨h1, e', he', h2⟩
    · exact .inl h1
    · exact .inr ⟨h1, e', List.mem_append_left _ he', h2⟩

theorem ldFP_D {e : PEv} (hF : ldFP e) (hD : ldDP e) : False := by
  obtain ⟨_, rfl, _⟩ := hF
  obtain ⟨_, he, _⟩ := hD
  simp at he

theorem Q1P_flag {M : List PMsg} {ev : Trace} {tvs : List (Nat × BitVec 8)} (h : Q1P M ev) (hl : tvs.length = 4) :
    Q1P M (ev ++ [(LLoad false false yP tvs [.DReg 13], none)]) := by
  have hF : ldFP (LLoad false false yP tvs [.DReg 13], none) := ⟨tvs, rfl, hl⟩
  refine ⟨fun e he => ?_, adj_snoc h.2 (fun _ _ _ hD => (ldFP_D hF hD).elim)⟩
  rcases List.mem_append.1 he with he | he
  · exact h.1 e he
  · rw [List.mem_singleton] at he; subst he; exact .inl hF

theorem Q1P_data {M : List PMsg} {ev : Trace} {eF : PEv} {tvs : List (Nat × BitVec 8)} (h : Q1P M (ev ++ [eF]))
    (hl : tvs.length = 4)
    (hord : noCmo M → ¬ writesIn M xP (src0 (LLoad false false xP tvs [.DReg 12], none)) (src0 eF)) :
    Q1P M (ev ++ [eF] ++ [(LLoad false false xP tvs [.DReg 12], none)]) := by
  have hD : ldDP (LLoad false false xP tvs [.DReg 12], none) := ⟨tvs, rfl, hl⟩
  refine ⟨fun e he => ?_, adj_snoc h.2 (fun e0 he0 _ _ => ?_)⟩
  · rcases List.mem_append.1 he with he | he
    · exact h.1 e he
    · rw [List.mem_singleton] at he; subst he; exact .inr hD
  · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at he0
    subst he0
    exact hord

/-! ## 2. The harts, by Löb induction at the loop head -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

abbrev txLP : Image := mpLoop.txt

/-- The backward branch `beq x0,x0,-12` at a loop end: the halfword offset. -/
abbrev offLP : BitVec 12 := BitVec.ofInt 12 (-6)

theorem offLP_eq : (BitVec.ofInt 13 (-12) : BitVec 13) = offLP ++ 0#1 := by decide

/-- The loop's code (both harts but the instructions). -/
theorem code0 : mpLoop.code 0 = [Prog.Asm.sw 6 12, Prog.Asm.fWW, Prog.Asm.sw 6 13,
    .BTYPE (offLP ++ 0#1, .Regidx (r5 0), .Regidx (r5 0), .BEQ), SProg.jSelf] := by
  rw [← offLP_eq]; rfl
theorem code1 : mpLoop.code 1 = [Prog.Asm.lw 10 13, Prog.Asm.fRR, Prog.Asm.lw 11 12,
    .BTYPE (offLP ++ 0#1, .Regidx (r5 0), .Regidx (r5 0), .BEQ), SProg.jSelf] := by
  rw [← offLP_eq]; rfl

/-- **HART 0's LOOP**: `sw; fence w,w; sw; beq` keeps `Q0P` (Löb at the loop head). -/
theorem lp_h0 (M : List PMsg) (γ : GName) (cpu : CPU) :
    ⊢@{IProp GF} ∀ (mt : Bool) (f : RegFile) (ix : Ix) (ws : PState) (τ : Trace),
      ⌜agree (mPin mt) f ∧ f .PC = 0x80400000#64 ∧ bndClean ix ∧ uxaXget f (r5 6) = 1#64 ∧
        uxaXget f (r5 12) = 0x80001000#64 ∧ uxaXget f (r5 13) = 0x80002000#64⌝ -∗
      hartSt γ ws τ -∗ wpH γ ⟨mpLoop.img, M, 0⟩ (ΨR txLP Q0P) ⟨cpu, .pure (), f, none, ix⟩ := by
  have he0 := enc_storeU (r5 12) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 1#4 1#4
  have he2 := enc_storeU (r5 13) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he3 := enc_btypeU (r5 0) (r5 0) offLP .BEQ 0#3 rfl
  iloeb as IH
  iintro %mt %f %ix %ws %τ %hs Hst
  obtain ⟨hag, hpc, hc, h6, h12, h13⟩ := hs
  have hl0 : stLab f 4 (BitVec.ofInt 12 0) (r5 6) (r5 12) = LStore false false xP dP [.DReg 12] [.DReg 6] := by
    simp only [stLab, memA, h12, h6]; decide
  -- `sw x6,0(x12)`
  iapply (wp_sw (ws := ws) (τ := τ) hc he0
    (kpreT mpLoop_wf (h := 0) (k := 0) (by decide) (by rw [code0]; rfl) he0 hag (by rw [hpc]; decide))
    (by unfold SailK.KAddr; rw [memA, h12]; decide)
    (fun tvs vf ts hst hR => by rw [hl0]; exact Q0P_snoc hR (.inl ⟨ts, by have := hst.2.2; omega, rfl⟩)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hl0] at hev1
  have hpc1' : g1 .PC = 0x80400004#64 := by rw [hpc1, hpc]; rfl
  -- `fence w,w`
  iapply (wp_fence (pred := 1#4) (succ := 1#4) hcl1 he1 (by decide)
    (kpreT mpLoop_wf (h := 0) (k := 1) (by decide) (by rw [code0]; rfl) he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80400008#64 := by rw [hpc2, hpc1']; rfl
  have e6 : uxaXget g2 (r5 6) = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, h6]
  have e12 : uxaXget g2 (r5 12) = 0x80001000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, h12]
  have e13 : uxaXget g2 (r5 13) = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, h13]
  have hl1 : stLab g2 4 (BitVec.ofInt 12 0) (r5 6) (r5 13) = LStore false false yP dP [.DReg 13] [.DReg 6] := by
    simp only [stLab, memA, e13, e6]; decide
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, show fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw x6,0(x13)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT mpLoop_wf (h := 0) (k := 2) (by decide) (by rw [code0]; rfl) he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [memA, e13]; decide)
    (fun tvs vf ts hst hR => by
      rw [hl1]
      have h1 := Nat.lt_of_le_of_lt (PF.stPreA_ge _ false false _ _).2.2.2.1 hst.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      refine Q0P_snoc hR (.inr ⟨⟨ts, by omega, rfl⟩, _, ?_, ⟨tx, by have := hst1.2.2; omega, rfl⟩,
        by simp only [tsOf, Option.getD_some]; omega⟩)
      rw [hev2, hev1]; simp))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  have hpc3' : g3 .PC = 0x8040000c#64 := by rw [hpc3, hpc2']; rfl
  -- `beq x0,x0,-12`: back to the loop head
  iapply (wp_br hcl3 (fun tick la => beq_class _ _ tick la g3 he3
    (kpreT mpLoop_wf (h := 0) (k := 3) (by decide) (by rw [code0]; rfl) he3 hag3 (by rw [hpc3']; decide))))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %g4 %tr4 %ws4 %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, hfr4, hcl4⟩ := hend4
  iapply IH
  · ipureintro
    refine ⟨hag4, by rw [hpc4, beq_self_eq_true, if_pos rfl, hpc3']; rfl, hcl4, ?_, ?_, ?_⟩ <;>
      rw [uxaXget_frame hfr4, uxaXget_frame hfr3]
    · exact e6
    · exact e12
    · exact e13
  · iexact Hst

/-- **HART 1's LOOP**: `lw; fence r,r; lw; beq` keeps `Q1P` (Löb at the loop head; its forward bank stays empty). -/
theorem lp_h1 (M : List PMsg) (γ : GName) (cpu : CPU) :
    ⊢@{IProp GF} ∀ (mt : Bool) (f : RegFile) (ix : Ix) (ws : PState) (τ : Trace),
      ⌜agree (mPin mt) f ∧ f .PC = 0x80410000#64 ∧ bndClean ix ∧ uxaXget f (r5 12) = 0x80001000#64 ∧
        uxaXget f (r5 13) = 0x80002000#64 ∧ ws.wFwd = ∅⌝ -∗
      hartSt γ ws τ -∗ wpH γ ⟨mpLoop.img, M, 1⟩ (ΨR txLP (Q1P M)) ⟨cpu, .pure (), f, none, ix⟩ := by
  have he0 := enc_loadU (r5 13) (r5 10) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_fenceU (r5 0) (r5 0) 0#4 2#4 2#4
  have he2 := enc_loadU (r5 12) (r5 11) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he3 := enc_btypeU (r5 0) (r5 0) offLP .BEQ 0#3 rfl
  iloeb as IH
  iintro %mt %f %ix %ws %τ %hs Hst
  obtain ⟨hag, hpc, hc, h12, h13, hfw⟩ := hs
  have ha0 : paZ (uxaXget f (r5 13) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = yP := by rw [h13]; rfl
  -- `lw x10,0(x13)`
  iapply (wp_lw (ws := ws) (τ := τ) hc he0
    (kpreT mpLoop_wf (h := 1) (k := 0) (by decide) (by rw [code1]; rfl) he0 hag (by rw [hpc]; decide))
    (by unfold SailK.KAddr; rw [h13]; decide)
    (fun tvs vf ltvs vi hl _ hR => by rw [ldLab, ha0]; exact Q1P_flag hR hl))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = 0x80410004#64 := by rw [hpc1, hpc]; rfl
  -- `fence r,r`
  iapply (wp_fence (pred := 2#4) (succ := 2#4) hcl1 he1 (by decide)
    (kpreT mpLoop_wf (h := 1) (k := 1) (by decide) (by rw [code1]; rfl) he1 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = 0x80410008#64 := by rw [hpc2, hpc1']; rfl
  have hwX : ∀ (g : RegFile) (v : BitVec 64), uxaXget (SailS0b.wrX g (r5 10) v) (r5 12) = uxaXget g (r5 12) ∧
      uxaXget (SailS0b.wrX g (r5 10) v) (r5 13) = uxaXget g (r5 13) ∧
      uxaXget (SailS0b.wrX g (r5 11) v) (r5 12) = uxaXget g (r5 12) ∧
      uxaXget (SailS0b.wrX g (r5 11) v) (r5 13) = uxaXget g (r5 13) := fun g v => ⟨rfl, rfl, rfl, rfl⟩
  have e12 : uxaXget g2 (r5 12) = 0x80001000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, (hwX _ _).1, h12]
  have e13 : uxaXget g2 (r5 13) = 0x80002000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, (hwX _ _).2.1, h13]
  have ha1 : paZ (uxaXget g2 (r5 12) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xP := by rw [e12]; rfl
  have hfw2 : ws2.wFwd = ∅ := by
    rw [hws2, (qWs_v ..).2.2.1, (fpost_v ..).2.2.1, hws1, (qWs_v ..).2.2.1]
    unfold ldPost; rw [Mach.loadRunV_fwd]; exact hfw
  -- the order fact: byte 0 of the flag answer is below the load floor after the fence
  have hfr : ∀ {s b r}, ltvs0 = (s, b) :: r → noCmo M → s ≤ ws2.wVrNew := by
    intro s b r e hnc
    rw [hws2, show fenceLs 2#4 2#4 = [LFence true false true false] by decide]
    refine Nat.le_trans ?_ (qWs_fenceR _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    subst e
    exact ld_b0 (w := ⟨mpLoop.img, M, 1⟩) hnc hld0 hfw
  -- `lw x11,0(x12)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT mpLoop_wf (h := 1) (k := 2) (by decide) (by rw [code1]; rfl) he2 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [e12]; decide)
    (fun tvs vf ltvs vi hl hld hR => by
      rw [ldLab, ha1]
      rw [hev2, hev1] at hR ⊢
      refine Q1P_data hR hl (fun hnc => ?_)
      obtain ⟨s0, b0, r0, e0⟩ := tvs_cons hans0.1 (by decide)
      obtain ⟨s1, b1, r1, rfl⟩ := tvs_cons hl (by decide)
      rw [e0]
      have := (ld_win (w := ⟨mpLoop.img, M, 1⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hfr e0 hnc)).2
      rw [ha1] at this
      exact this))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs1 %vi1 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  have hpc3' : g3 .PC = 0x8041000c#64 := by rw [hpc3, hpc2']; rfl
  -- `beq x0,x0,-12`: back to the loop head
  iapply (wp_br hcl3 (fun tick la => beq_class _ _ tick la g3 he3
    (kpreT mpLoop_wf (h := 1) (k := 3) (by decide) (by rw [code1]; rfl) he3 hag3 (by rw [hpc3']; decide))))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %g4 %tr4 %ws4 %hend4 %_ %hws4 Hst
  obtain ⟨hpc4, hag4, hfr4, hcl4⟩ := hend4
  iapply IH $$ %_ %g4 %_ %ws4 %_
  · ipureintro
    refine ⟨hag4, by rw [hpc4, beq_self_eq_true, if_pos rfl, hpc3']; rfl, hcl4, ?_, ?_, ?_⟩
    · rw [uxaXget_frame hfr4, uxaXget_frame hfr3, (hwX _ _).2.2.1, e12]
    · rw [uxaXget_frame hfr4, uxaXget_frame hfr3, (hwX _ _).2.2.2, e13]
    · rw [hws4, (qWs_v ..).2.2.1, (fpost_v ..).2.2.1, hws3, (qWs_v ..).2.2.1]
      unfold ldPost; rw [Mach.loadRunV_fwd]; exact hfw2
  · iexact Hst

end harts

/-! ## 3. The glue: from the exports to the property -/

/-- Ψ of the loop (unguarded): `Q0P` for hart 0, `Q1P` for hart 1, nothing for other indices. -/
def QsLP (M : List PMsg) : Nat → Trace → Prop
  | 0 => fun τ => Q0P (memEvS τ)
  | 1 => fun τ => Q1P M (memEvS τ)
  | _ => fun τ => memEvS τ = []

section glue

variable {run : PFRun HState DevStates} {M : List PMsg}

/-- Every message is hart 0's word 1: at the data, or at the flag above a data message. -/
theorem msg_shapeP (hQ : ∀ h, QsLP M h (run.trace h))
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) {k : Nat} {m : PMsg} (hm : M[k]? = some m) :
    m.data = dP ∧ (m.pa = xP ∨ (m.pa = yP ∧ ∃ k' m', k' < k ∧ M[k']? = some m' ∧ m'.pa = xP ∧ m'.data = dP)) := by
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  match h, he with
  | 0, he =>
    rcases (hQ 0 : Q0P _) e he with ⟨t, _, rfl⟩ | ⟨⟨t, _, rfl⟩, e', he', ⟨t', ht', rfl⟩, hlt⟩
    · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      exact ⟨hlw.2.symm, .inl hlw.1.symm⟩
    · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      simp only [Option.some.injEq] at het
      have hlt' : t' < t := hlt
      obtain ⟨m', hm', hpa', hd'⟩ := write_msg hwf (mem_of_memEvS he') rfl rfl
      exact ⟨hlw.2.symm, .inr ⟨hlw.1.symm, t' - 1, m', by omega, hm', hpa', hd'⟩⟩
  | 1, he =>
    rcases (hQ 1).1 e he with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases het
  | n + 2, he =>
    rw [show memEvS (run.trace (n + 2)) = [] from hQ (n + 2)] at he; cases he

/-- A byte of the data word: byte 0 is 1 when read from a message, every other byte is 0. -/
theorem byteXP {img : Image} (himg : ∀ j : Nat, j < 4 → img (xP + j) = some 0)
    (hsh : ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.data = dP ∧ (m.pa = xP ∨ m.pa = yP))
    {t : Nat} (j : Nat) (hj : j < 4) {v : BitVec 8}
    (hb : memByte img M t (xP + j) = some v) : v = if j = 0 ∧ t ≠ 0 then 1 else 0 := by
  cases t with
  | zero =>
    simp only [memByte, himg j hj, Option.some.injEq] at hb
    subst hb; simp
  | succ k =>
    obtain ⟨m, hm, hbm⟩ := memByte_succ hb
    obtain ⟨hd, hpa | hpa⟩ := hsh k m hm
    · rw [byteAt_pd hpa hd, if_pos (by omega), show (xP + j - xP).toNat = j by omega] at hbm
      have hdl : dP = [1, 0, 0, 0] := by decide
      rw [hdl] at hbm
      match j, hj, hbm with
      | 0, _, hbm => simp at hbm; simp [hbm]
      | 1, _, hbm => simp at hbm; simp [hbm]
      | 2, _, hbm => simp at hbm; simp [hbm]
      | 3, _, hbm => simp at hbm; simp [hbm]
    · rw [byteAt_pd hpa hd, if_neg (by show ¬ ((0x80002000 : Int) ≤ 0x80001000 + (j : Int)); omega)] at hbm
      cases hbm

/-- **THE READER'S PAIRS** (per iteration): the flag load's 1 is a flag message, above a data message; the data
load's byte 0 therefore cannot read the image, so it reads a data message: the word 1. -/
theorem reader_okP (himg : ∀ j : Nat, j < 4 → run.cfg.pcImg (xP + j) = some 0) (himgY : run.cfg.pcImg yP = some 0)
    (hQ : ∀ h, QsLP M h (run.trace h)) (hnc : noCmo M)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) : qLoopP (run.trace 1) := by
  intro i e0 e1 h0 h1 hr0 v hr1
  have hm0 := List.mem_of_getElem? h0
  have hm1 := List.mem_of_getElem? h1
  have hQ1 : Q1P M (memEvS (run.trace 1)) := hQ 1
  have hF : ldFP e0 := by
    rcases hQ1.1 e0 hm0 with hh | ⟨tvs, rfl, _⟩
    · exact hh
    · simp [ldRetP, show xP ≠ yP by decide] at hr0
  have hD : ldDP e1 := by
    rcases hQ1.1 e1 hm1 with ⟨tvs, rfl, _⟩ | hh
    · simp [ldRetP, show yP ≠ xP by decide] at hr1
    · exact hh
  have hord := hQ1.2 i e0 e1 h0 h1 hF hD hnc
  obtain ⟨tvs0, rfl, hl0⟩ := hF
  obtain ⟨tvs1, rfl, hl1⟩ := hD
  simp only [ldRetP, if_true, Option.some.injEq] at hr0 hr1
  obtain ⟨s0, b0, r0, rfl⟩ := tvs_cons hl0 (by decide)
  have hb0 : memByte run.cfg.pcImg M s0 yP = some b0 := kit_read0 hwf (mem_of_memEvS hm0) rfl
  have hv0 : b0.toNat = 1 := by have := obsOf_b0 hr0; simpa using this
  obtain ⟨k, m, rfl, hm, hbm⟩ := src_of_val hb0 himgY (by intro hh; rw [hh] at hv0; simp at hv0)
  have hsh : ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.data = dP ∧ (m.pa = xP ∨ m.pa = yP) := fun _ _ hm =>
    have hs := msg_shapeP hQ hpart hwf hm
    ⟨hs.1, hs.2.imp_right (·.1)⟩
  obtain ⟨hd, hpa | ⟨_, k', m', hk', hm', hpa', hd'⟩⟩ := msg_shapeP hQ hpart hwf hm
  · rw [byteAt_none_of hpa hd (by decide)] at hbm; cases hbm
  · match tvs1, hl1 with
    | [(t1, v1), (u1, w1), (u2, w2), (u3, w3)], _ =>
      obtain ⟨hb1, hb2, hb3, hb4, -⟩ := kit_read hwf (mem_of_memEvS hm1) (base := xP)
        (tvs := [(t1, v1), (u1, w1), (u2, w2), (u3, w3)]) rfl
      have ht1 : t1 ≠ 0 := by
        rintro rfl
        have hbX : (m'.byteAt xP).isSome = true := by rw [byteAt_pd hpa' hd']; decide
        exact hord (writesIn_of (lo := 0) (hi := k + 1) hm' hbX (by omega) (by omega))
      have e1 := byteXP himg hsh 0 (by decide) (by simpa using hb1)
      have e2 := byteXP himg hsh 1 (by decide) hb2
      have e3 := byteXP himg hsh 2 (by decide) (by rw [show xP + (2 : Nat) = xP + 1 + 1 by omega]; exact hb3)
      have e4 := byteXP himg hsh 3 (by decide) (by rw [show xP + (3 : Nat) = xP + 1 + 1 + 1 by omega]; exact hb4)
      simp only [ht1, ne_eq, not_false_eq_true, _root_.and_true, if_true, Nat.succ_ne_zero, _root_.false_and,
        if_false] at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rw [← hr1]; rfl

end glue

/-- **`sail_mpLoop`** (VETTED, plan P4/P5; retargeted, plan of record rev 2 §2 lane A1a; restated as
`SailForbidden`, §1.7, lane D1a): MP FOREVER END TO END ON SAIL, proved through the one base logic by Löb induction
at the loop heads.  Over every initial device fabric, every final memory and every valid run of machine v2 over the
real Sail emission of `Prog.Lit.mpLoop` (its image and its harts at their boundaries, SProg.lean) — no hart ever
finishes, and no done premise is needed — every hart's label stream satisfies `qLoopL`: among its memory labels,
every data load immediately after a flag load that returned 1 returned 1 (`O_mpLoop` never holds); and no hart
havocs (`NoErrF`).  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_mpLoop : SailForbidden mpLoop O_mpLoop := by
  refine ⟨fun d0 M run hv => ?_, mpLoop_noErrF⟩
  suffices hall : ∀ h, qLoopP (run.trace h) by
    rintro ⟨h, hn⟩
    exact hn ((qLoopL_trace _).2 (hall h))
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
  obtain ⟨hQ, hpart, _, hwf⟩ := sail_adequacy_text (hlc := HasLC.hasLC) (GF := sailGF) hv mpLoop.text (QsLP M)
    (fun h => match h with
      | 0 => fun _ he => by cases he
      | 1 => ⟨fun _ he => (by cases he), fun _ _ _ h => (by simp [memEvS] at h)⟩
      | _ + 2 => rfl) hQT
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        change ⊢ wp mpLoop.img M 0 (ΨR txLP Q0P) (hartInit c (mpLoop.file c))
        unfold wp hartInit
        iintro %γ Hst
        iapply (lp_h0 M γ c) $$ %false %(mpLoop.file c) %ixNone %psInit %([] : Trace)
        · ipureintro
          exact ⟨file_agree _ _, by rw [file_pc, hc]; rfl, bndClean_none, by rw [file_gpr, hc]; decide,
            by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide⟩
        · iexact Hst
      | 1, _, hc =>
        change ⊢ wp mpLoop.img M 1 (ΨR txLP (Q1P M)) (hartInit c (mpLoop.file c))
        unfold wp hartInit
        iintro %γ Hst
        iapply (lp_h1 M γ c) $$ %false %(mpLoop.file c) %ixNone %psInit %([] : Trace)
        · ipureintro
          exact ⟨file_agree _ _, by rw [file_pc, hc]; rfl, bndClean_none, by rw [file_gpr, hc]; decide,
            by rw [file_gpr, hc]; decide, rfl⟩
        · iexact Hst
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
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

/-- **`sail_mpLoop`'s previous statement** (S-2 P4, over the traces), a corollary of `sail_mpLoop`: over every valid
run of `Prog.Lit.mpLoop`, every hart's trace satisfies `qLoopP`.  Scope: no FENCE.I, fetch-image-only, single-size
(NA-6), no devices/CMOs. -/
theorem sail_mpLoop_run : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 mpLoop.img d0 mpLoop.start M run → ∀ h, qLoopP (run.trace h) := fun _ _ _ hv h =>
  (qLoopL_trace _).1 (Classical.byContradiction fun hn => sail_mpLoop.valid hv ⟨h, hn⟩)

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_mpLoop
