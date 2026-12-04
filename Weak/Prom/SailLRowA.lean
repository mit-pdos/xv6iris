/-
Weak/Prom: **THE AMO ROWS over Sail, through the one base logic** (plan of record rev 2, series U, §1.7 rows
mpAmoRlAq, mpFAmo, mpAmoCtrl, amoStorePart, mpAmoData, parInc; §2 lane D3).

Every row is `sail_<row> : Prog.SailForbidden Prog.Lit.<row> Prog.O_<row>` (SRow.lean), with `O_<row>` (defined
next to the row, as `Weak.Prom.Prog.O_<row>`) exactly plan §1.7's outcome, proved THROUGH THE SAIL LOGIC: each hart's
wp over the row's Sail program (the leaves of SailLLeaf.lean and SailLExcl.lean's `wp_amo` at the instructions'
encodings, `kpreT`), the verdict from `sail_adequacy_textF` (`adeqA` below) and the exclusive glue of SailLExcl.lean
§6 (`amoRel_glue`, `amoW_glue`, `pi_writer`), and the `NoErrF` half from a PROGRAM COVER per hart (`noErrF_linesA`
below: SailKCoverL's straight-line cover with an AMO arm, the AMO class lemma `amo_classP` at its answer-dependent
end channel `ixA`).  The machine-level arguments are those of the deleted U-base proofs (CoreLitA.lean
`lit_mpAmoRlAq`, `lit_mpFAmo`, `lit_amoStorePart`, `lit_mpAmoData`, `lit_mpAmoCtrl`; CoreLitPI.lean `lit_parInc`),
re-derived over machine v2's SPLIT AMO (`LAmoLd` then `LAmoSt`, SailLExcl `AmoOk`) in the logic:
* rule 6 (row 10): a release AMO's write is above the store view (`amoOk_lt`); rule 5: an acquire AMO raises the
  load floor to its write timestamp (`amoStPost_ts`);
* rule 4 (row 11): a `fence rw,w` raises the store floor; a `fence r,rw` after an AMO covers it as a load (its post
  holds the write timestamp in `vrOld`, M0 (i), (iv));
* row 11b: the AMO as a load, then `fence r,rw`, puts a later store above the AMO's write;
* M0 (v), rows 28/28c: the AMO's result register carries its write timestamp (`wLdv`), so a data (`addi`) or a
  control (`bne`, `LCtrl`, rule 11's capture view) dependency puts a later store above it;
* row 23, ATOMICITY (`exclOk`, rvwmo.adoc's Atomicity Axiom): no other hart writes between an AMO's read and its
  write, so of two increments the later one reads the earlier one's result, and the final value is 2.
An AMO is TWO memory entries (`LAmoLd`, `LAmoSt`: plan §1.7, parInc's `dn h 2`).
* §1 the toolkit: the AMO line cover (`amoOk`, `lineOkA`, `linesOkA`, `progCover_lineA`, `noErrF_linesA`), the
  AMO read below its write without the no-CMO premise (`amoOk_src0F`), the written labels (`LowW`, `adeqA`).
* §2–§7 the rows.
Scope of every verdict here (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs.
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates).
-/
import Weak.Prom.SailLHart
import Weak.Prom.SailLExcl

namespace Weak.Prom.SailL.RowA

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum)
open Weak.Prom
open Weak.Prom.SailL
open Weak.Prom.PF (Trace PEv PFRun PFRun.trace PFRun.traceWf PFRun.fulfils exU tidAt noCmo byteAt_none_of
  byteAt_some_of validRun_img)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree LAns Tm)
open Weak.Prom.SailS0b (mPin wrX ixL)
open Weak.Prom.SailK (KPre KAddr KStepXP WalkC ProgCover cycW kstepI_sound KSide walkC_of_KStepP amo_classP
  noErrF_of_P noErrFP_of_cover jSelf_classP bTgt jTgt stBytes)
open Weak.Prom.SailK.LineCov (pinV pinV_mem pinV_none kaddrB kaddr_of pcAt pcAt_succ atIdx atIdx_of lineOk covL
  pins_end pins_wrX addr_of uxaXget_wrX_ne)
open Weak.Prom.Prog (SProg enc codeBase file_pc file_gpr file_agree start_get text_data obsL doneL memVal EraseInv
  SailForbidden)
open Weak.Prom.SailL.RowF (lX lY lZ ds)
open Weak.Prom.Prog.Lit (mpAmoRlAq mpAmoRlAq_wf mpFAmo mpFAmo_wf mpAmoCtrl mpAmoCtrl_wf amoStorePart
  amoStorePart_wf mpAmoData mpAmoData_wf parInc parInc_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The toolkit -/

/-! ### 1a. The AMO line cover -/

/-- A cover's walk clause from a class conclusion whose END CHANNEL depends on the answers (the AMO's `ixA`;
SailKCover's `walkC_of_K` at a fixed channel). -/
theorem walkC_ofA {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} {cpu : CPU} {mt : Bool} {f : RegFile}
    {w : BitVec 32} {ixE : LAns → Ix} {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hK : ∀ tick sc la, KStepXP P F mt tick la sc f w (ixE la) (tm la) pc' (fC la))
    (hE : ∀ tick la (g : RegFile), g .PC = pc' → agree (mPin (mt || tick)) g →
      (∀ r, r ∉ cycW → g r = fC la r) → Cov ⟨cpu, .pure (), g, none, ixE la⟩) :
    WalkC P F Cov cpu f := by
  intro tick
  refine ⟨fun sc la => ?_, fun sc la res e => ?_⟩
  · obtain ⟨g, W, wd, la', e, -⟩ := hK tick sc la
    exact ⟨_, e⟩
  · obtain ⟨g, W, wd, la', e', hpc, hag, hfr⟩ := hK tick sc la
    rw [e'] at e
    cases e
    exact hE tick la g hpc hag hfr

/-- The pinned base `rs1` is an aligned RAM access of `n` bytes (an AMO has no offset). -/
def amoB (G : List (BitVec 5 × BitVec 64)) (rs1 : BitVec 5) (n : Nat) : Bool :=
  match pinV G rs1 with
  | some v => kaddrB v n
  | none => false

theorem amoAddr_of {G : List (BitVec 5 × BitVec 64)} {f : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2)
    {rs1 : BitVec 5} {n : Nat} (h : amoB G rs1 n = true) : KAddr (uxaXget f rs1) n := by
  unfold amoB at h
  split at h
  · next v hv => rw [hG _ (pinV_mem hv)]; exact kaddr_of h
  · cases h

/-- Not `amocas` (the AMO class's operations). -/
def notCas : amoop → Bool
  | .AMOCAS => false
  | _ => true

theorem notCas_ne {op : amoop} (h : notCas op = true) : op ≠ .AMOCAS := by
  rintro rfl; cases h

/-- **THE AMO CHECK** of instruction `i` at index `k` of a code of length `n`: an `amo<op>.{w,d}` (not `amocas`) at a
pinned base, aligned in RAM, its `rd` unpinned, its successor an index. -/
def amoOk (G : List (BitVec 5 × BitVec 64)) (n k : Nat) : instruction → Bool
  | .AMO (op, _, _, .Regidx _, .Regidx rs1, w, .Regidx rd) =>
      notCas op && (w == 4 || w == 8) && amoB G rs1 w.toNat && (pinV G rd).isNone &&
        decide (k + 1 < n)
  | _ => false

/-- **THE LINE CHECK WITH AMOs**: SailKCoverL's `lineOk`, or the AMO check. -/
def lineOkA (G : List (BitVec 5 × BitVec 64)) (h n k : Nat) (i : instruction) : Bool :=
  lineOk G h n k i || amoOk G n k i

/-- The line check of every instruction of a code from index `k`. -/
def linesOkA (G : List (BitVec 5 × BitVec 64)) (h n : Nat) : Nat → List instruction → Bool
  | _, [] => true
  | k, i :: is => lineOkA G h n k i && linesOkA G h n (k + 1) is

theorem linesOkA_get {G : List (BitVec 5 × BitVec 64)} {h n : Nat} :
    ∀ {k : Nat} {l : List instruction}, linesOkA G h n k l = true → ∀ {j : Nat} {i : instruction},
      l[j]? = some i → lineOkA G h n (k + j) i = true
  | _, [], _, _, _, hj => by cases hj
  | k, i0 :: l, hl, j, i, hj => by
    simp only [linesOkA, Bool.and_eq_true] at hl
    cases j with
    | zero => cases hj; exact hl.1
    | succ j =>
      have := linesOkA_get hl.2 (j := j) (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-- The walk clause at a covered boundary of an instruction passing SailKCoverL's line check (its
`progCover_line`, one instruction). -/
theorem walk_line (P : BitVec 64 → Bool) {Pg : SProg} {h : Nat} {G : List (BitVec 5 × BitVec 64)} {c : CPU}
    (hc : c.val = h) {k : Nat} {f : RegFile} {mt : Bool} {i : instruction} {w : BitVec 32} (he : enc i = some w)
    (hp : KPre Pg.txt mt f w) (hpc : f .PC = pcAt h k) (hG : ∀ p ∈ G, uxaXget f p.1 = p.2)
    (hl : lineOk G h (Pg.code h).length k i = true) : WalkC P Pg.txt (covL Pg h G) c f := by
  have next : ∀ (k' : Nat) (mt' : Bool) (g fC : RegFile), k' < (Pg.code h).length → bndClean (ixL w) →
      g .PC = pcAt h k' → agree (mPin mt') g → (∀ r, r ∉ cycW → g r = fC r) →
      (∀ p ∈ G, uxaXget fC p.1 = uxaXget f p.1) → covL Pg h G ⟨c, .pure (), g, none, ixL w⟩ :=
    fun k' mt' g fC hk' hcl' hpc' hag' hfr hC => ⟨c, k', g, ixL w, mt', hc, rfl, hcl', hk', hpc', hag',
      pins_end hG hfr hC⟩
  cases i with
  | STORE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
    simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    obtain ⟨⟨hn, ha⟩, hk1⟩ := hl
    have hs : KSide f (.STORE (imm, .Regidx rs2, .Regidx rs1, n)) :=
      ⟨by rcases hn with ((h1 | h1) | h1) | h1 <;> simp [h1], addr_of hG ha⟩
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hs)
      (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
        (fun _ _ => rfl))
  | LOAD x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
    simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true']
      at hl
    obtain ⟨⟨⟨hn, ha⟩, hrd⟩, hk1⟩ := hl
    have hs : KSide f (.LOAD (imm, .Regidx rs1, .Regidx rd, u, n)) :=
      ⟨by rcases hn with ((h1 | h1) | h1) | ⟨h1, h2⟩ <;> simp [*], addr_of hG ha⟩
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hs)
      (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g _ hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
        (pins_wrX _ hrd))
  | ITYPE x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    simp only [lineOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp trivial)
      (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g _ hl.2 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
        (pins_wrX _ hl.1))
  | RTYPE x =>
    obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    simp only [lineOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp trivial)
      (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g _ hl.2 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
        (pins_wrX _ hl.1))
  | FENCE x =>
    obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
    simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq]
      at hl
    obtain ⟨⟨⟨⟨hfm, hr1⟩, hrd⟩, hnp⟩, hk1⟩ := hl
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp ⟨hfm, hr1, hrd, hnp⟩)
      (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
        (fun _ _ => rfl))
  | BTYPE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
    simp only [lineOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
    obtain ⟨⟨hb, hk1⟩, ht⟩ := hl
    obtain ⟨k', hk', hkt⟩ := atIdx_of ht
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hb)
      (fun tick la g hcl' hpc' hag' hfr => by
        split at hpc'
        · exact next k' _ g f hk' hcl' (by rw [hpc', hpc, hkt]) hag' hfr (fun _ _ => rfl)
        · exact next (k + 1) _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr (fun _ _ => rfl))
  | JAL x =>
    obtain ⟨imm, ⟨rd⟩⟩ := x
    simp only [lineOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
    obtain ⟨⟨hrd, hb⟩, ht⟩ := hl
    obtain ⟨k', hk', hkt⟩ := atIdx_of ht
    exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp ⟨hrd, hb⟩)
      (fun tick la g hcl' hpc' hag' hfr => next k' _ g f hk' hcl' (by rw [hpc', hpc, hkt]) hag' hfr
        (fun _ _ => rfl))
  | _ => simp [lineOk] at hl

/-- **THE STRAIGHT-LINE COVER WITH AMOs IS A PROGRAM COVER** of hart `h` at every reservation predicate `P`
(SailKCoverL's `covL`): from the start file's pinned registers and the line check of the code; an AMO step is the
AMO class (`amo_classP`) at its answer-dependent end channel. -/
theorem progCover_lineA (P : BitVec 64 → Bool) {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    (G : List (BitVec 5 × BitVec 64)) (h0 : G.all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : linesOkA G h (Pg.code h).length 0 (Pg.code h) = true) : ProgCover P Pg h (covL Pg h G) := by
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    refine ⟨c, 0, _, _, false, hc, rfl, bndClean_none, by simp [SProg.code], by rw [file_pc, hc]; rfl, file_agree _ _,
      fun p hp => ?_⟩
    rw [file_gpr, hc]
    have := List.all_eq_true.1 h0 p hp
    simpa using this
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hs
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hG⟩ := hs
    have hki : (Pg.code h)[k]? = some (Pg.code h)[k] := List.getElem?_eq_getElem hk
    obtain ⟨w, he⟩ := Option.isSome_iff_exists.1 (hP.enc h _ (List.getElem_mem hk))
    have hp := kpreT hP hh hki he hag hpc
    have hl : lineOkA G h (Pg.code h).length k (Pg.code h)[k] = true := by
      have := linesOkA_get hok hki; rwa [Nat.zero_add] at this
    generalize (Pg.code h)[k] = i at he hp hl
    rcases Bool.or_eq_true_iff.1 hl with hl | hl
    · exact walk_line P hc he hp hpc hG hl
    cases i with
    | AMO x =>
      obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
      simp only [amoOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
      obtain ⟨⟨⟨⟨hop, hn⟩, ha⟩, hrd⟩, hk1⟩ := hl
      have hK := fun tick la => amo_classP P Pg.txt mt tick la f op (notCas_ne hop) aq rl hn he hp
        (amoAddr_of hG ha)
      exact walkC_ofA (fun tick sc la => (hK tick la).1 sc)
        (fun tick la g hpc' hag' hfr => ⟨c, k + 1, g, _, mt || tick, hc, rfl, (hK tick la).2, hk1,
          by rw [hpc', hpc, pcAt_succ], hag', pins_end hG hfr (pins_wrX _ hrd)⟩)
    | _ => simp [amoOk] at hl

/-- **`Prog.NoErrF` FROM THE LINE CHECKS WITH AMOs** (the `NoErrF` half of an AMO row's `SailForbidden`): one
pinned-register list per hart, its start values and its code's line check, both decided by the kernel. -/
theorem noErrF_linesA {Pg : SProg} (hP : Pg.wf) (Gs : Nat → List (BitVec 5 × BitVec 64))
    (h0 : ∀ h < Pg.harts.length, (Gs h).all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : ∀ h < Pg.harts.length, linesOkA (Gs h) h (Pg.code h).length 0 (Pg.code h) = true) : Prog.NoErrF Pg :=
  noErrF_of_P (noErrFP_of_cover fun h hh => ⟨_, progCover_lineA _ hP hh (Gs h) (h0 h hh) (hok h hh)⟩)

/-! ### 1b. The AMO's read below its write, any memory -/

/-- **THE AMO READS BELOW ITS WRITE** (COH on byte 0): SailLExcl's `amoOk_src0` without its no-CMO premise (the
read's coherence floor holds its byte-0 source whatever invalidate view it absorbs). -/
theorem amoOk_src0F {w : HW} {ws : PState} {aq rl : Bool} {a : Int} {s : Nat} {b : BitVec 8}
    {r : List (Nat × BitVec 8)} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {vi ts : Nat}
    (h : AmoOk w ws aq rl a ((s, b) :: r) dat asrc vsrc vi ts) : s < ts := by
  obtain ⟨-, hlen, -, -, hcoh, -⟩ := h
  rw [← hlen] at hcoh
  have h1 : coh (amoRdPost ws aq a ((s, b) :: r) asrc vi) a < ts := hcoh.1
  have e : coh (amoRdPost ws aq a ((s, b) :: r) asrc vi) a =
      coh (loadBytes aq (max (ldPre ws aq false (srcsView ws asrc)) vi)
        (loadByte ws aq (max (ldPre ws aq false (srcsView ws asrc)) vi) a s) (a + 1) r) a := rfl
  have h2 := (PF.loadBytes_mono aq (max (ldPre ws aq false (srcsView ws asrc)) vi)
    (loadByte ws aq (max (ldPre ws aq false (srcsView ws asrc)) vi) a s) (a + 1) r).2.2.2.2.2.2.2.2.2.2.1 a
  have h3 : coh (loadByte ws aq (max (ldPre ws aq false (srcsView ws asrc)) vi) a s) a =
      max (coh ws a) (max (max (max (ldPre ws aq false (srcsView ws asrc)) vi) (fwdView ws aq a s)) s) :=
    PF.coh_insert_self ws a _
  omega

/-! ### 1c. Written labels -/

/-- Every timestamped memory entry of `ev` is a plain store or an AMO write wholly below the code (so: no CMO, off
the text). -/
def LowW (ev : Trace) : Prop :=
  ∀ e ∈ ev, ∀ t, e.2 = some t → ∃ a d as1 vs1, (e.1 = LStore false false a d as1 vs1 ∨
    ∃ rl, e.1 = LAmoSt rl a d as1 vs1) ∧ a + d.length ≤ codeBase 0

theorem lowW_nil : LowW [] := fun _ he => by cases he

/-- **THE ADEQUACY OF AN AMO ROW** (`sail_adequacy_textF` at the text range of `Pg`; SailLHart's `adeq_row` with
AMO writes): harts proving `ΨR Pg.txt (R h)` with patterns whose writes are plain stores or AMO writes below the
code (`LowW`) give `R h` of every hart's final memory entries, A0's exports (iii), (v), no cache-block operation,
and the fetch export. -/
theorem adeqA {Pg : SProg} {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 Pg.img d0 Pg.start M run) (R : Nat → Trace → Prop) (hR0 : ∀ h, R h [])
    (hlow : ∀ h ev, R h ev → LowW ev)
    (hwp : ∀ (h : Nat) (s : HState), Pg.start[h]? = some s → ∀ [InvGS_gen HasLC.hasLC sailGF],
      ⊢@{IProp sailGF} wp Pg.img M h (ΨR Pg.txt (R h)) s) :
    (∀ h, R h (memEvS (run.trace h))) ∧
    (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh)) ∧
    run.traceWf M ∧ noCmo M ∧ ∀ h, fetchesOk Pg.txt (run.trace h) := by
  have hQT : ∀ h τ, R h (memEvS τ) → ∀ e ∈ τ, e.2.isSome = true → wrOff Pg.text e.1 := by
    intro h τ hq
    refine wrOff_of (R := R h) (fun ev hR e he hs b d hlw j hj => ?_) hq
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, d', as1, vs1, he1, hb⟩ := hlow h ev hR e he t ht
    rcases he1 with he1 | ⟨rl, he1⟩ <;> rw [he1] at hlw <;>
      simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw <;> obtain ⟨rfl, rfl⟩ := hlw <;>
      exact text_data _ (by omega)
  obtain ⟨hQ, hpart, _, hwf, hF⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Pg.text
    (fun h τ => R h (memEvS τ)) (fun h => hR0 h) hQT (fun h s hs _ => hwp h s hs)
  have hQf : ∀ h, R h (memEvS (run.trace h)) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  refine ⟨hQf, hpart, hwf, noCmo_of hv (fun hh e he hs k b len a hcm => ?_), hF⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
  obtain ⟨_, _, _, _, he1, _⟩ := hlow hh _ (hQf hh) e hm t ht
  rcases he1 with he1 | ⟨_, he1⟩ <;> rw [he1] at hcm <;> cases hcm

theorem lowW_of_lowSt {ev : Trace} (h : Hart.LowSt ev) : LowW ev := fun e he t ht => by
  obtain ⟨a, d, as1, vs1, he1, hb⟩ := h e he t ht
  exact ⟨a, d, as1, vs1, .inl he1, hb⟩

theorem lowW_qSA {x y : Int} {n : Nat} {aq rl : Bool} {dx : List (BitVec 8)} {Dw : List (BitVec 8) → Prop}
    {as0 vs0 as1 vs1 : List Dsrc} (hx : x + dx.length ≤ codeBase 0)
    (hy : ∀ d, Dw d → y + d.length ≤ codeBase 0) :
    ∀ ev, qSA x y n aq rl dx Dw as0 vs0 as1 vs1 ev → LowW ev := fun _ hQ e he t ht => by
  rcases qSA_writer hQ he ht with rfl | ⟨d, rfl, hd, _⟩
  · exact ⟨_, _, _, _, .inl rfl, hx⟩
  · exact ⟨_, _, _, _, .inr ⟨_, rfl⟩, hy d hd⟩

theorem lowW_qAR {M : List PMsg} {y x : Int} {n : Nat} {aq rl : Bool} {Dr : List (BitVec 8) → Prop}
    {as0 vs0 as1 : List Dsrc} (hy : ∀ d, Dr d → y + d.length ≤ codeBase 0) :
    ∀ ev, qAR M y x n aq rl Dr as0 vs0 as1 ev → LowW ev := fun _ hQ e he t ht => by
  rcases PF.q3_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨⟨d, ⟨t1, _, rfl⟩, hd⟩, _⟩⟩ |
      ⟨e0, e1, e2, rfl, ⟨_, rfl, _⟩, ⟨⟨d, ⟨t1, _, rfl⟩, hd⟩, _⟩, ⟨_, rfl, _⟩, _⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl
    · cases ht
    · exact ⟨_, _, _, _, .inr ⟨_, rfl⟩, hy d hd⟩
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · exact ⟨_, _, _, _, .inr ⟨_, rfl⟩, hy d hd⟩
    · cases ht

theorem lowW_qAW {a b : Int} {n : Nat} {aq rl : Bool} {Da : List (BitVec 8) → Prop} {db : List (BitVec 8)}
    {as0 vs0 as1 vs1 : List Dsrc} (ha : ∀ d, Da d → a + d.length ≤ codeBase 0)
    (hb : b + db.length ≤ codeBase 0) :
    ∀ ev, qAW a b n aq rl Da db as0 vs0 as1 vs1 ev → LowW ev := fun _ hQ e he t ht => by
  rcases qAW_writer hQ he ht with ⟨d, rfl, hd⟩ | ⟨rfl, _⟩
  · exact ⟨_, _, _, _, .inr ⟨_, rfl⟩, ha d hd⟩
  · exact ⟨_, _, _, _, .inl rfl, hb⟩

/-! ### 1d. Small facts -/

theorem swap_ne : amoop.AMOSWAP ≠ .AMOCAS := fun h => by cases h
theorem add_ne : amoop.AMOADD ≠ .AMOCAS := fun h => by cases h

/-- A swap AMO of a word writes the word's bytes (`amoVal .AMOSWAP` is its first operand). -/
theorem amoData_swap (x : BitVec 64) (b : Nat → BitVec 8) :
    SailK.amoData .AMOSWAP (4 : Int).toNat x b = stBytes 4 x := by
  show Weak.WeakInterpProj.wbytes 4 (x.setWidth 32) = Weak.WeakInterpProj.wbytes 4 x
  simp only [Weak.WeakInterpProj.wbytes]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range'_1] at hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * j + i < 32 := by omega
  simp [hi, this]

/-- An ALU instruction's post (`wp_addi`/`wp_alu`; SailLRowD's `alu_regv`): `rd` gets the view of the sources,
every other GPR keeps its view. -/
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

/-! ## 2. Row 10, MP+amo.rl+amo.aq -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]


/-- Hart 0's pattern (CoreLitA `qSA`): `sw x6,(x8)` of 1, then the release swap of 1 at `y` above it. -/
abbrev RAR0 : Trace → Prop :=
  qSA lX lY 4 false true (stBytes 4 1) (fun d => d = stBytes 4 1) (ds 8) (ds 6) (ds 9) (ds 6)

/-- Hart 1's pattern (CoreLitA `qAR`): the acquire swap of 0 at `y` reading below its write, then `lw x11,(x8)`
with no write to `x` between its source and the swap's write. -/
abbrev RAR1 (M : List PMsg) : Trace → Prop :=
  qAR M lY lX 4 true false (fun d => d = stBytes 4 0) (ds 9) (ds 0) (ds 8)

/-- **Row 10's writer** `li x6,1; sw x6,0(x8); amoswap.w.rl x0,x6,(x9); j .` proves `RAR0` (rule 6: the release
AMO's write is above the store view, which holds the store). -/
theorem mpAR_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp mpAmoRlAq.img M 0 (ΨR mpAmoRlAq.txt RAR0) (hartInit c (mpAmoRlAq.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := Prog.enc_itypeU (r5 0) (r5 6) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he1 := Prog.enc_storeU (r5 8) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he2 := Prog.enc_amoU (r5 9) (r5 6) (r5 0) .AMOSWAP false true 4 swap_ne (by decide) _ rfl 2#3 rfl
  have hpc0 : mpAmoRlAq.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (mpAmoRlAq.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpAmoRlAq.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x6,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT mpAmoRlAq_wf (h := 0) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80400004#64 := by rw [hpcA0, hpc0]; rfl
  have g6 : uxaXget g0 (r5 6) = 1#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 6) v) (r5 6) = v from
      fun _ _ => rfl]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h9]
  have hlab0 : stLab g0 4 (BitVec.ofInt 12 0) (r5 6) (r5 8) = LStore false false lX (stBytes 4 1) (ds 8) (ds 6) := by
    simp only [stLab, SailK.memA, g8, g6]; rfl
  -- `sw x6,0(x8)`
  iapply (wp_sw (ws := ws0) (τ := tr0) hcl0 he1
    (kpreT mpAmoRlAq_wf (h := 0) (k := 1) (by decide) rfl he1 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [SailK.memA, g8]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0, hev0]
      dsimp only [qSA, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick1 %tvs1 %vf1 %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0, hev0] at hev1
  have hpc1' : g1 .PC = 0x80400008#64 := by rw [hpc1, hpcA]; rfl
  have g6' : uxaXget g1 (r5 6) = 1#64 := by rw [uxaXget_frame hfr1, g6]
  have g9' : uxaXget g1 (r5 9) = 0x80002000#64 := by rw [uxaXget_frame hfr1, g9]
  have hpy : paZ (uxaXget g1 (r5 9)) = lY := by rw [g9']; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget g1 (r5 6)) b = stBytes 4 1 := fun b => by
    rw [amoData_swap, g6']; rfl
  -- the order fact: the store is below the store view
  have hvw : tx ≤ ws1.wVwOld := by rw [hws1, (qWs_v ..).2.1]; exact stPost_vw ..
  -- `amoswap.w.rl x0,x6,(x9)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := false) (rl := true) (ws := ws1) (τ := tr1) (.inl rfl) hcl1 he2
    (kpreT mpAmoRlAq_wf (h := 0) (k := 2) (by decide) rfl he2 hag1 (by rw [hpc1']; decide))
    (by unfold SailK.KAddr; rw [g9']; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev1, hpy]
      dsimp only [qSA, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have hlt := (amoOk_lt hamo).2.2
      rw [(fr_v ..).2.1] at hlt
      have h2 := (hlt.2 rfl).2
      rw [hev1, hpy, hdat]
      dsimp only [qSA, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hans.1⟩,
        ⟨⟨_, ⟨ts, by omega, rfl⟩, rfl⟩, by simp only [PF.tsOf, Option.getD_some]; omega⟩⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %ts2 %g2 %tr2 %ws2 %_ %_ %hend2 %hcl2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _⟩ := hend2
  iapply (wp_spinP mpAmoRlAq_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag2, by rw [hpc2, hpc1']; rfl, hcl2⟩
  · iexact Hst

/-- **Row 10's reader** `amoswap.w.aq x10,x0,(x9); lw x11,0(x8); j .` proves `RAR1` (the AMO reads below its write,
COH; rule 5: the acquire AMO raises the load floor to its write timestamp, so the load's pre-view is above it). -/
theorem mpAR_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp mpAmoRlAq.img M 1 (ΨR mpAmoRlAq.txt (RAR1 M)) (hartInit c (mpAmoRlAq.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have he0 := Prog.enc_amoU (r5 9) (r5 0) (r5 10) .AMOSWAP true false 4 swap_ne (by decide) _ rfl 2#3 rfl
  have he1 := Prog.enc_loadU (r5 8) (r5 11) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have hpc0 : mpAmoRlAq.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
  have h0 : uxaXget (mpAmoRlAq.file c) (r5 0) = 0#64 := by rw [file_gpr, hc]; decide
  have h8 : uxaXget (mpAmoRlAq.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpAmoRlAq.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have hpy : paZ (uxaXget (mpAmoRlAq.file c) (r5 9)) = lY := by rw [h9]; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget (mpAmoRlAq.file c) (r5 0)) b = stBytes 4 0 :=
    fun b => by rw [amoData_swap, h0]; rfl
  -- `amoswap.w.aq x10,x0,(x9)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := true) (rl := false) (ws := psInit) (τ := []) (.inl rfl)
    bndClean_none he0
    (kpreT mpAmoRlAq_wf (h := 1) (k := 0) (by decide) rfl he0 (file_agree _ _) (by rw [hpc0]; decide))
    (by unfold SailK.KAddr; rw [h9]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hpy]
      dsimp only [qAR, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [hpy, hdat] at hamo
      rw [hpy, hdat]
      dsimp only [qAR, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      obtain ⟨t0, v0, r0, rfl⟩ := PF.tvs_cons hans.1 (by decide)
      exact ⟨⟨_, rfl, hans.1⟩, ⟨_, ⟨ts, by omega, rfl⟩, rfl⟩, amoOk_src0F hamo⟩))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs0 %vi0 %ts0 %g1 %tr1 %ws1 %hans0 %hamo0 %hend1 %hcl1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1⟩ := hend1
  have hts0 := (amoOk_lt hamo0).2.2.1
  rw [hpy, hdat] at hev1 hamo0
  have hpc1' : g1 .PC = 0x80410004#64 := by rw [hpc1, hpc0]; rfl
  have g8 : uxaXget g1 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), h8]
  have hpx : paZ (uxaXget g1 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = lX := by rw [g8]; rfl
  -- rule 5: the acquire AMO's write timestamp is below the load floor
  have hacq : ts0 ≤ ws1.wVrNew := by
    rw [hws1]
    exact Nat.le_trans ((amoStPost_ts ..).2.2.2 rfl).1 (qWs_v ..).2.2.2.1
  -- `lw x11,0(x8)`
  iapply (wp_lw (ws := ws1) (τ := tr1) hcl1 he1
    (kpreT mpAmoRlAq_wf (h := 1) (k := 1) (by decide) rfl he1 hag1 (by rw [hpc1']; decide))
    (by unfold SailK.KAddr; rw [g8]; decide)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, hpx, hev1]
      dsimp only [qAR, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      obtain ⟨t0, v0, r0, e0⟩ := PF.tvs_cons hans0.1 (by decide)
      obtain ⟨t1, v1, r1, rfl⟩ := PF.tvs_cons hl (by decide)
      subst e0
      refine ⟨⟨_, rfl, hans0.1⟩, ⟨⟨_, ⟨ts0, by omega, rfl⟩, rfl⟩, amoOk_src0F hamo0⟩,
        ⟨_, rfl, hl⟩, fun hnc => ?_⟩
      have := (ld_win (w := ⟨mpAmoRlAq.img, M, 1⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hacq)).2
      rw [hpx] at this
      exact this))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs1 %vi1 %g2 %tr2 %ws2 %_ %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP mpAmoRlAq_wf (h := 1) (by decide))
  · ipureintro
    exact ⟨hag2, by rw [hpc2, hpc1']; rfl, hcl2⟩
  · iexact Hst

end harts


/-- **`O_mpAmoRlAq`** (plan §1.7): hart 1's acquire swap read 1 and its data load 0. -/
def _root_.Weak.Prom.Prog.O_mpAmoRlAq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem _root_.Weak.Prom.Prog.mpAmoRlAq_eraseInv : EraseInv Prog.O_mpAmoRlAq :=
  EraseInv.of_self fun T B => by simp [Prog.O_mpAmoRlAq]


/-- `mpAmoRlAq` has no error: straight-line covers with the AMO arm, bases `x8`, `x9` pinned. -/
theorem mpAmoRlAq_noErrF : Prog.NoErrF mpAmoRlAq :=
  noErrF_linesA mpAmoRlAq_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of row 10: the writer, the reader, nothing else. -/
def RAR (M : List PMsg) : Nat → PF.Trace → Prop
  | 0 => RAR0
  | 1 => RAR1 M
  | _ => PF.q0

/-- **ROW 10, `sail_mpAmoRlAq`: MP+amo.rl+amo.aq is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpAmoRlAq`; CoreLitA
`lit_mpAmoRlAq`), through the one base logic: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.mpAmoRlAq`, not (hart 1's acquire swap read 1 and its data load read 0); and no hart havocs (`NoErrF`).
Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem _root_.Weak.Prom.SailL.sail_mpAmoRlAq : SailForbidden mpAmoRlAq Prog.O_mpAmoRlAq := by
  refine ⟨fun d0 M run hv hO => ?_, mpAmoRlAq_noErrF⟩
  simp only [Prog.O_mpAmoRlAq, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqA hv (RAR M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qSA (by decide) (fun d hd => by rw [hd]; decide) ev hR
      | 1, hR => lowW_qAR (fun d hd => by rw [hd]; decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mpAR_h0 M c hc
      | 1, _, hc => exact mpAR_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have himg := validRun_img hv.1
  exact amoRel_glue hpart hwf hnc (w := 0) (r := 1) (cy := 1#8) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by decide)
    (fun m hpa hd => ⟨by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; decide, byteAt_none_of hpa hd (by decide)⟩)
    (fun d m hd hpa hda => byteAt_none_of hpa (hda.trans hd) (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 0#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ## 3. Row 11, MP+fence.rw.w-amo+amo-fence.r.rw -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]


/-- Hart 0's pattern: `sw x5,(x8)` of 1, then the swap of 1 at `y` above it. -/
abbrev RFA0 : Trace → Prop :=
  qSA lX lY 4 false false (stBytes 4 1) (fun d => d = stBytes 4 1) (ds 8) (ds 5) (ds 9) (ds 5)

/-- Hart 1's pattern: the swap of 2 at `y` reading below its write, then `lw x11,(x8)` with no write to `x` between
its source and the swap's write. -/
abbrev RFA1 (M : List PMsg) : Trace → Prop :=
  qAR M lY lX 4 false false (fun d => d = stBytes 4 2) (ds 9) (ds 7) (ds 8)

/-- **Row 11's writer** `li x5,1; sw x5,0(x8); fence rw,w; amoswap.w x0,x5,(x9); j .` proves `RFA0` (rule 4: the
fence raises the store floor to the store view, below the AMO's write). -/
theorem mpFA_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp mpFAmo.img M 0 (ΨR mpFAmo.txt RFA0) (hartInit c (mpFAmo.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := Prog.enc_itypeU (r5 0) (r5 5) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he1 := Prog.enc_storeU (r5 8) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he2 := Prog.enc_fenceU (r5 0) (r5 0) 0#4 3#4 1#4
  have he3 := Prog.enc_amoU (r5 9) (r5 5) (r5 0) .AMOSWAP false false 4 swap_ne (by decide) _ rfl 2#3 rfl
  have hpc0 : mpFAmo.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (mpFAmo.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpFAmo.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x5,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT mpFAmo_wf (h := 0) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80400004#64 := by rw [hpcA0, hpc0]; rfl
  have g5 : uxaXget g0 (r5 5) = 1#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 5) v) (r5 5) = v from
      fun _ _ => rfl]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h9]
  have hlab0 : stLab g0 4 (BitVec.ofInt 12 0) (r5 5) (r5 8) = LStore false false lX (stBytes 4 1) (ds 8) (ds 5) := by
    simp only [stLab, SailK.memA, g8, g5]; rfl
  -- `sw x5,0(x8)`
  iapply (wp_sw (ws := ws0) (τ := tr0) hcl0 he1
    (kpreT mpFAmo_wf (h := 0) (k := 1) (by decide) rfl he1 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [SailK.memA, g8]; decide)
    (fun tvs vf ts hst _ => by
      rw [hlab0, hev0]
      dsimp only [qSA, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick1 %tvs1 %vf1 %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0, hev0] at hev1
  have hpc1' : g1 .PC = 0x80400008#64 := by rw [hpc1, hpcA]; rfl
  -- `fence rw,w`
  iapply (wp_fence (pred := 3#4) (succ := 1#4) hcl1 he2 (by decide)
    (kpreT mpFAmo_wf (h := 0) (k := 2) (by decide) rfl he2 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [hev1] at hev2
  have hpc2' : g2 .PC = 0x8040000c#64 := by rw [hpc2, hpc1']; rfl
  have g5' : uxaXget g2 (r5 5) = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, g5]
  have g9' : uxaXget g2 (r5 9) = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, g9]
  have hpy : paZ (uxaXget g2 (r5 9)) = lY := by rw [g9']; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget g2 (r5 5)) b = stBytes 4 1 := fun b => by
    rw [amoData_swap, g5']; rfl
  -- the order fact: the store is below the store floor after the fence
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, show SailK.fenceLs 3#4 1#4 = [LFence true true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) true false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `amoswap.w x0,x5,(x9)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := false) (rl := false) (ws := ws2) (τ := tr2) (.inl rfl) hcl2 he3
    (kpreT mpFAmo_wf (h := 0) (k := 3) (by decide) rfl he3 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [g9']; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev2, hpy]
      dsimp only [qSA, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [(fr_v ..).2.2.2.2.1] at h2
      rw [hev2, hpy, hdat]
      dsimp only [qSA, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hans.1⟩,
        ⟨⟨_, ⟨ts, by omega, rfl⟩, rfl⟩, by simp only [PF.tsOf, Option.getD_some]; omega⟩⟩))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs3 %vi3 %ts3 %g3 %tr3 %ws3 %_ %_ %hend3 %hcl3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _⟩ := hend3
  iapply (wp_spinP mpFAmo_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

/-- **Row 11's reader** `li x7,2; amoswap.w x10,x7,(x9); fence r,rw; lw x11,0(x8); j .` proves `RFA1` (the AMO
reads below its write; M0 (i): its post holds the write timestamp in `vrOld`, which the fence raises the load floor
to, so the load's pre-view is above it). -/
theorem mpFA_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} wp mpFAmo.img M 1 (ΨR mpFAmo.txt (RFA1 M)) (hartInit c (mpFAmo.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := Prog.enc_itypeU (r5 0) (r5 7) (BitVec.ofInt 12 2) .ADDI _ rfl
  have he1 := Prog.enc_amoU (r5 9) (r5 7) (r5 10) .AMOSWAP false false 4 swap_ne (by decide) _ rfl 2#3 rfl
  have he2 := Prog.enc_fenceU (r5 0) (r5 0) 0#4 2#4 3#4
  have he3 := Prog.enc_loadU (r5 8) (r5 11) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have hpc0 : mpFAmo.file c .PC = 0x80410000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (mpFAmo.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpFAmo.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x7,2`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT mpFAmo_wf (h := 1) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80410004#64 := by rw [hpcA0, hpc0]; rfl
  have g7 : uxaXget g0 (r5 7) = 2#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 7) v) (r5 7) = v from
      fun _ _ => rfl]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h9]
  have hpy : paZ (uxaXget g0 (r5 9)) = lY := by rw [g9]; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget g0 (r5 7)) b = stBytes 4 2 := fun b => by
    rw [amoData_swap, g7]; rfl
  -- `amoswap.w x10,x7,(x9)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := false) (rl := false) (ws := ws0) (τ := tr0) (.inl rfl) hcl0 he1
    (kpreT mpFAmo_wf (h := 1) (k := 1) (by decide) rfl he1 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [g9]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev0, hpy]
      dsimp only [qAR, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [hpy, hdat] at hamo
      rw [hev0, hpy, hdat]
      dsimp only [qAR, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      obtain ⟨t0, v0, r0, rfl⟩ := PF.tvs_cons hans.1 (by decide)
      exact ⟨⟨_, rfl, hans.1⟩, ⟨_, ⟨ts, by omega, rfl⟩, rfl⟩, amoOk_src0F hamo⟩))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs0 %vi0 %ts0 %g1 %tr1 %ws1 %hans0 %hamo0 %hend1 %hcl1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1⟩ := hend1
  have hts0 := (amoOk_lt hamo0).2.2.1
  rw [hpy, hdat] at hev1 hamo0
  rw [hev0] at hev1
  have hpc1' : g1 .PC = 0x80410008#64 := by rw [hpc1, hpcA]; rfl
  -- `fence r,rw`
  iapply (wp_fence (pred := 2#4) (succ := 3#4) hcl1 he2 (by decide)
    (kpreT mpFAmo_wf (h := 1) (k := 2) (by decide) rfl he2 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [hev1] at hev2
  have hpc2' : g2 .PC = 0x8041000c#64 := by rw [hpc2, hpc1']; rfl
  have g8' : uxaXget g2 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), g8]
  have hpx : paZ (uxaXget g2 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = lX := by rw [g8']; rfl
  -- M0 (i) + the fence: the AMO's write timestamp is below the load floor
  have hfl : ts0 ≤ ws2.wVrNew := by
    rw [hws2, show SailK.fenceLs 2#4 3#4 = [LFence true false true true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceR _ [LCtrl []] (tickL tick2) false true)
    rw [(fpost_v ..).1, hws1, (qWs_v ..).1]
    exact (amoStPost_ts ..).2.1
  -- `lw x11,0(x8)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 he3
    (kpreT mpFAmo_wf (h := 1) (k := 3) (by decide) rfl he3 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [g8']; decide)
    (fun tvs vf ltvs vi hl hld _ => by
      rw [ldLab, hpx, hev2]
      dsimp only [qAR, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      obtain ⟨t0, v0, r0, e0⟩ := PF.tvs_cons hans0.1 (by decide)
      obtain ⟨t1, v1, r1, rfl⟩ := PF.tvs_cons hl (by decide)
      subst e0
      refine ⟨⟨_, rfl, hans0.1⟩, ⟨⟨_, ⟨ts0, by omega, rfl⟩, rfl⟩, amoOk_src0F hamo0⟩,
        ⟨_, rfl, hl⟩, fun hnc => ?_⟩
      have := (ld_win (w := ⟨mpFAmo.img, M, 1⟩) hnc hld (by rw [(fr_v ..).2.2.2.1]; exact hfl)).2
      rw [hpx] at this
      exact this))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs1 %vi1 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP mpFAmo_wf (h := 1) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

end harts


/-- **`O_mpFAmo`** (plan §1.7, as mpFF): hart 1's swap read 1 and its data load 0. -/
def _root_.Weak.Prom.Prog.O_mpFAmo (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem _root_.Weak.Prom.Prog.mpFAmo_eraseInv : EraseInv Prog.O_mpFAmo :=
  EraseInv.of_self fun T B => by simp [Prog.O_mpFAmo]


/-- `mpFAmo` has no error: straight-line covers with the AMO arm, bases `x8`, `x9` pinned. -/
theorem mpFAmo_noErrF : Prog.NoErrF mpFAmo :=
  noErrF_linesA mpFAmo_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of row 11. -/
def RFA (M : List PMsg) : Nat → PF.Trace → Prop
  | 0 => RFA0
  | 1 => RFA1 M
  | _ => PF.q0

/-- **ROW 11, `sail_mpFAmo`: MP+fence.rw.w-amo+amo-fence.r.rw is FORBIDDEN END TO END ON SAIL** (plan §1.7
`O_mpFAmo`; CoreLitA `lit_mpFAmo`), through the one base logic: over every valid run of machine v2 over the Sail
emission of `Prog.Lit.mpFAmo`, not (hart 1's swap read 1 and its data load read 0); and no hart havocs (`NoErrF`).
Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem _root_.Weak.Prom.SailL.sail_mpFAmo : SailForbidden mpFAmo Prog.O_mpFAmo := by
  refine ⟨fun d0 M run hv hO => ?_, mpFAmo_noErrF⟩
  simp only [Prog.O_mpFAmo, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqA hv (RFA M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qSA (by decide) (fun d hd => by rw [hd]; decide) ev hR
      | 1, hR => lowW_qAR (fun d hd => by rw [hd]; decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mpFA_h0 M c hc
      | 1, _, hc => exact mpFA_h1 M c hc
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have himg := validRun_img hv.1
  exact amoRel_glue hpart hwf hnc (w := 0) (r := 1) (cy := 1#8) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by decide)
    (fun m hpa hd => ⟨by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa hd (v := 1#8) (by decide)]; decide, byteAt_none_of hpa hd (by decide)⟩)
    (fun d m hd hpa hda => byteAt_none_of hpa (hda.trans hd) (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ## 4. Row 11b, AMO-store-part+fence.r.rw (reader: `fence r,r`) -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- Hart 0's pattern (CoreLitA `qAW`): the swap of 1 at `y`, then `sw x28,(x18)` of 2 at `z` above its write. -/
abbrev RAS0 : Trace → Prop :=
  qAW lY lZ 4 false false (fun d => d = stBytes 4 1) (stBytes 4 2) (ds 9) (ds 5) (ds 18) (ds 28)

/-- **Row 11b's writer** `li x5,1; amoswap.w x10,x5,(x9); fence r,rw; li x28,2; sw x28,0(x18); j .` proves `RAS0`
(M0 (i): the AMO's post holds its write timestamp in `vrOld`; the fence raises the store floor to it). -/
theorem amoSP_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp amoStorePart.img M 0 (ΨR amoStorePart.txt RAS0) (hartInit c (amoStorePart.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := Prog.enc_itypeU (r5 0) (r5 5) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he1 := Prog.enc_amoU (r5 9) (r5 5) (r5 10) .AMOSWAP false false 4 swap_ne (by decide) _ rfl 2#3 rfl
  have he2 := Prog.enc_fenceU (r5 0) (r5 0) 0#4 2#4 3#4
  have heB := Prog.enc_itypeU (r5 0) (r5 28) (BitVec.ofInt 12 2) .ADDI _ rfl
  have he4 := Prog.enc_storeU (r5 18) (r5 28) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : amoStorePart.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h9 : uxaXget (amoStorePart.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  have h18 : uxaXget (amoStorePart.file c) (r5 18) = 0x80003000#64 := by rw [file_gpr, hc]; decide
  -- `li x5,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT amoStorePart_wf (h := 0) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80400004#64 := by rw [hpcA0, hpc0]; rfl
  have g5 : uxaXget g0 (r5 5) = 1#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 5) v) (r5 5) = v from
      fun _ _ => rfl]; rfl
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h9]
  have g18 : uxaXget g0 (r5 18) = 0x80003000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h18]
  have hpy : paZ (uxaXget g0 (r5 9)) = lY := by rw [g9]; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget g0 (r5 5)) b = stBytes 4 1 := fun b => by
    rw [amoData_swap, g5]; rfl
  -- `amoswap.w x10,x5,(x9)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := false) (rl := false) (ws := ws0) (τ := tr0) (.inl rfl) hcl0 he1
    (kpreT amoStorePart_wf (h := 0) (k := 1) (by decide) rfl he1 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [g9]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev0, hpy]
      dsimp only [qAW, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [hev0, hpy, hdat]
      dsimp only [qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs, rfl, hans.1⟩, _, ⟨ts, by omega, rfl⟩, rfl⟩))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs0 %vi0 %ts0 %g1 %tr1 %ws1 %hans0 %hamo0 %hend1 %hcl1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1⟩ := hend1
  have hts0 := (amoOk_lt hamo0).2.2.1
  rw [hpy, hdat, hev0] at hev1
  have hpc1' : g1 .PC = 0x80400008#64 := by rw [hpc1, hpcA]; rfl
  have hvr : ts0 ≤ ws1.wVrOld := by rw [hws1, (qWs_v ..).1]; exact (amoStPost_ts ..).2.1
  -- `fence r,rw`
  iapply (wp_fence (pred := 2#4) (succ := 3#4) hcl1 he2 (by decide)
    (kpreT amoStorePart_wf (h := 0) (k := 2) (by decide) rfl he2 hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [hev1] at hev2
  have hpc2' : g2 .PC = 0x8040000c#64 := by rw [hpc2, hpc1']; rfl
  -- the order fact: the AMO's write is below the store floor after the fence
  have hvw : ts0 ≤ ws2.wVwNew := by
    rw [hws2, show SailK.fenceLs 2#4 3#4 = [LFence true false true true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceRW _ [LCtrl []] (tickL tick2) false true)
    rw [(fpost_v ..).1]; exact hvr
  -- `li x28,2`
  iapply (wp_addi (ws := ws2) (τ := tr2) hcl2 heB
    (kpreT amoStorePart_wf (h := 0) (k := 3) (by decide) rfl heB hag2 (by rw [hpc2']; decide)))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  rw [hev2] at hev3
  have hpc3' : g3 .PC = 0x80400010#64 := by rw [hpc3, hpc2']; rfl
  have g28 : uxaXget g3 (r5 28) = 2#64 := by
    rw [uxaXget_frame hfr3, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 28) v) (r5 28) = v from
      fun _ _ => rfl]; rfl
  have g18' : uxaXget g3 (r5 18) = 0x80003000#64 := by
    rw [uxaXget_frame hfr3, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr2, uxaXget_frame hfr1,
      uxaXget_wrX_ne _ _ (by decide), g18]
  have hvw3 : ts0 ≤ ws3.wVwNew := by
    rw [hws3]; exact Nat.le_trans (by rw [(fpost_v ..).2.2.2.2]; exact hvw) (qWs_v ..).2.2.2.2
  have hlab : stLab g3 4 (BitVec.ofInt 12 0) (r5 28) (r5 18) =
      LStore false false lZ (stBytes 4 2) (ds 18) (ds 28) := by
    simp only [stLab, SailK.memA, g18', g28]; rfl
  -- `sw x28,0(x18)`
  iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he4
    (kpreT amoStorePart_wf (h := 0) (k := 4) (by decide) rfl he4 hag3 (by rw [hpc3']; decide))
    (by unfold SailK.KAddr; rw [SailK.memA, g18']; decide)
    (fun tvs vf ts hst _ => by
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      rw [hlab, hev3]
      dsimp only [qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨_, ⟨ts0, by omega, rfl⟩, rfl⟩, ⟨ts, by omega, rfl⟩,
        by simp only [PF.tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %ts4 %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
  iapply (wp_spinP amoStorePart_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag4, by rw [hpc4, hpc3']; rfl, hcl4⟩
  · iexact Hst

end harts

/-- **`O_amoStorePart`** (plan §1.7): hart 1's load of `z` read 2 and its load of `y` read 0. -/
def _root_.Weak.Prom.Prog.O_amoStorePart (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 2 ∧ obsL (T 1) 1 = some 0

theorem _root_.Weak.Prom.Prog.amoStorePart_eraseInv : EraseInv Prog.O_amoStorePart :=
  EraseInv.of_self fun T B => by simp [Prog.O_amoStorePart]

/-- `amoStorePart` has no error: straight-line covers with the AMO arm, bases `x9`, `x18` pinned. -/
theorem amoStorePart_noErrF : Prog.NoErrF amoStorePart :=
  noErrF_linesA amoStorePart_wf (fun _ => [(r5 9, 0x80002000#64), (r5 18, 0x80003000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of row 11b: the writer, the reader (SailLHart's `hartRR`: `lw; fence r,r; lw`), nothing else. -/
def RAS (M : List PMsg) : Nat → PF.Trace → Prop
  | 0 => RAS0
  | 1 => PF.qRR M lZ lY 4 (ds 18) (ds 9)
  | _ => PF.q0

/-- **ROW 11b, `sail_amoStorePart`: AMO-store-part+fence.r.rw is FORBIDDEN END TO END ON SAIL** (plan §1.7
`O_amoStorePart`; CoreLitA `lit_amoStorePart`), through the one base logic: over every valid run of machine v2 over
the Sail emission of `Prog.Lit.amoStorePart`, not (hart 1's load of `z` read 2 and its load of `y` read 0); and no
hart havocs (`NoErrF`).  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem _root_.Weak.Prom.SailL.sail_amoStorePart : SailForbidden amoStorePart Prog.O_amoStorePart := by
  refine ⟨fun d0 M run hv hO => ?_, amoStorePart_noErrF⟩
  simp only [Prog.O_amoStorePart, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqA hv (RAS M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qAW (fun d hd => by rw [hd]; decide) (by decide) ev hR
      | 1, hR => lowW_of_lowSt (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact amoSP_h0 M c hc
      | 1, _, hc =>
        exact Hart.hartRR amoStorePart_wf M c hc (by decide) (r5 10) (r5 18) (r5 11) (r5 9) _ _ (pw := false)
          (sw := false) (xa := 0x80003000#64) (xb := 0x80002000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) RowF.kaZ RowF.kaY
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have himg := validRun_img hv.1
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (vf := 2) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by rw [himg]; exact Hart.img_low _ rfl (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 1#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa (hda.trans hd) (v := 1#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ## 5. Row 28, MP+amo-data+fence.r.r -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- Hart 0's pattern: the swap of 2 at `x`, then `sw x5,(x9)` at `y` (its data `x10 + 5`, any 4 bytes) above its
write. -/
def RAD0 (ev : Trace) : Prop :=
  ∃ db : List (BitVec 8), db.length = 4 ∧
    qAW lX lY 4 false false (fun d => d = stBytes 4 2) db (ds 8) (ds 7) (ds 9) (ds 5) ev

/-- **Row 28's writer** `li x7,2; amoswap.w x10,x7,(x8); addi x5,x10,5; sw x5,0(x9); j .` proves `RAD0` (M0 (v): the
AMO's result register holds its write timestamp; the data dependency `addi` carries it into the store's data view,
which its write is above). -/
theorem mpAD_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp mpAmoData.img M 0 (ΨR mpAmoData.txt RAD0) (hartInit c (mpAmoData.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := Prog.enc_itypeU (r5 0) (r5 7) (BitVec.ofInt 12 2) .ADDI _ rfl
  have he1 := Prog.enc_amoU (r5 8) (r5 7) (r5 10) .AMOSWAP false false 4 swap_ne (by decide) _ rfl 2#3 rfl
  have heB := Prog.enc_itypeU (r5 10) (r5 5) (BitVec.ofInt 12 5) .ADDI _ rfl
  have he3 := Prog.enc_storeU (r5 9) (r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : mpAmoData.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (mpAmoData.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpAmoData.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x7,2`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT mpAmoData_wf (h := 0) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80400004#64 := by rw [hpcA0, hpc0]; rfl
  have g7 : uxaXget g0 (r5 7) = 2#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 7) v) (r5 7) = v from
      fun _ _ => rfl]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h9]
  have hpx : paZ (uxaXget g0 (r5 8)) = lX := by rw [g8]; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget g0 (r5 7)) b = stBytes 4 2 := fun b => by
    rw [amoData_swap, g7]; rfl
  -- `amoswap.w x10,x7,(x8)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := false) (rl := false) (ws := ws0) (τ := tr0) (.inl rfl) hcl0 he1
    (kpreT mpAmoData_wf (h := 0) (k := 1) (by decide) rfl he1 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [g8]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev0, hpx]
      dsimp only [RAD0, qAW, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨stBytes 4 0, rfl, ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [hev0, hpx, hdat]
      dsimp only [RAD0, qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨stBytes 4 0, rfl, ⟨ltvs, rfl, hans.1⟩, _, ⟨ts, by omega, rfl⟩, rfl⟩))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs0 %vi0 %ts0 %g1 %tr1 %ws1 %hans0 %hamo0 %hend1 %hcl1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1⟩ := hend1
  have hts0 := (amoOk_lt hamo0).2.2.1
  rw [hpx, hdat, hev0] at hev1
  have hpc1' : g1 .PC = 0x80400008#64 := by rw [hpc1, hpcA]; rfl
  -- M0 (v): the result register holds the AMO's write timestamp
  have hreg : ts0 ≤ regv ws1 (r5 10).toNat := by
    rw [hws1, ldW_regv _ (by decide) _]; exact (amoStPost_ts ..).1
  -- `addi x5,x10,5`
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 heB
    (kpreT mpAmoData_wf (h := 0) (k := 2) (by decide) rfl heB hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [hev1] at hev2
  have hpc2' : g2 .PC = 0x8040000c#64 := by rw [hpc2, hpc1']; rfl
  have g9' : uxaXget g2 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), g9]
  -- the data dependency: `x5`'s view holds `x10`'s
  have hreg5 : ts0 ≤ regv ws2 (r5 5).toNat := by
    rw [hws2, alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl,
      show dsrcsOfNums [((r5 10).toNat : Int)] = [.DReg (r5 10).toNat] from rfl]
    show ts0 ≤ max (regv ws1 (r5 10).toNat) 0
    omega
  have hlab : stLab g2 4 (BitVec.ofInt 12 0) (r5 5) (r5 9) =
      LStore false false lY (stBytes 4 (uxaXget g2 (r5 5))) (ds 9) (ds 5) := by
    simp only [stLab, SailK.memA, g9']; rfl
  -- `sw x5,0(x9)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he3
    (kpreT mpAmoData_wf (h := 0) (k := 3) (by decide) rfl he3 hag2 (by rw [hpc2']; decide))
    (by unfold SailK.KAddr; rw [SailK.memA, g9']; decide)
    (fun tvs vf ts hst _ => by
      have h1 := (stOk_lt hst).2.1
      rw [Hart.dsrc_reg (by decide : r5 5 ≠ 0)] at h1
      have h1' : regv ws2 (r5 5).toNat < ts := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h1
      rw [hlab, hev2]
      dsimp only [RAD0, qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨_, Weak.wbytesLength 4 _, ⟨ltvs0, rfl, hans0.1⟩, ⟨_, ⟨ts0, by omega, rfl⟩, rfl⟩,
        ⟨ts, by omega, rfl⟩, by simp only [PF.tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts3 %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP mpAmoData_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2']; rfl, hcl3⟩
  · iexact Hst

end harts

/-- **`O_mpAmoData`** (plan §1.7): hart 1's load of `y` read 5 and its load of `x` read 0. -/
def _root_.Weak.Prom.Prog.O_mpAmoData (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 5 ∧ obsL (T 1) 1 = some 0

theorem _root_.Weak.Prom.Prog.mpAmoData_eraseInv : EraseInv Prog.O_mpAmoData :=
  EraseInv.of_self fun T B => by simp [Prog.O_mpAmoData]

/-- `mpAmoData` has no error: straight-line covers with the AMO arm, bases `x8`, `x9` pinned. -/
theorem mpAmoData_noErrF : Prog.NoErrF mpAmoData :=
  noErrF_linesA mpAmoData_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of row 28. -/
def RAD (M : List PMsg) : Nat → PF.Trace → Prop
  | 0 => RAD0
  | 1 => PF.qRR M lY lX 4 (ds 9) (ds 8)
  | _ => PF.q0

/-- **ROW 28, `sail_mpAmoData`: MP+amo-data+fence.r.r is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpAmoData`;
CoreLitA `lit_mpAmoData`), through the one base logic: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.mpAmoData`, not (hart 1's load of `y` read 5 and its load of `x` read 0); and no hart havocs (`NoErrF`).
Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem _root_.Weak.Prom.SailL.sail_mpAmoData : SailForbidden mpAmoData Prog.O_mpAmoData := by
  refine ⟨fun d0 M run hv hO => ?_, mpAmoData_noErrF⟩
  simp only [Prog.O_mpAmoData, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqA hv (RAD M)
    (fun h => match h with | 0 => ⟨stBytes 4 0, rfl, trivial⟩ | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, ⟨db, hdl, hR⟩ => lowW_qAW (fun d hd => by rw [hd]; decide) (by rw [hdl]; decide) ev hR
      | 1, hR => lowW_of_lowSt (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mpAD_h0 M c hc
      | 1, _, hc =>
        exact Hart.hartRR mpAmoData_wf M c hc (by decide) (r5 11) (r5 9) (r5 12) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) RowF.kaY RowF.kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have himg := validRun_img hv.1
  obtain ⟨db, -, h0⟩ := hQ 0
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (vf := 5) (db := db) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by rw [himg]; exact Hart.img_low _ rfl (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (fun m hpa _ => PF.byteAt_off hpa (.inl (by decide)))
    h0 (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ## 6. Row 28c, MP+amo-ctrl+fence.r.r -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- Hart 0's pattern: the swap of 2 at `x`, then `sw x6,(x9)` of 1 at `y` above its write. -/
abbrev RAC0 : Trace → Prop :=
  qAW lX lY 4 false false (fun d => d = stBytes 4 2) (stBytes 4 1) (ds 8) (ds 5) (ds 9) (ds 6)

/-- **Row 28c's writer** `li x5,2; amoswap.w x10,x5,(x8); bne x10,x0,+4; li x6,1; sw x6,0(x9); j .` proves `RAC0`
(M0 (v): the AMO's result register holds its write timestamp; the branch's `LCtrl [x10]` raises the capture view to
it (rule 11), and the store's write is above the capture view). -/
theorem mpAC_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} wp mpAmoCtrl.img M 0 (ΨR mpAmoCtrl.txt RAC0) (hartInit c (mpAmoCtrl.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have heA := Prog.enc_itypeU (r5 0) (r5 5) (BitVec.ofInt 12 2) .ADDI _ rfl
  have he1 := Prog.enc_amoU (r5 8) (r5 5) (r5 10) .AMOSWAP false false 4 swap_ne (by decide) _ rfl 2#3 rfl
  have heb := Prog.enc_btypeU (r5 10) 0#5 2#12 .BNE _ rfl
  have heB := Prog.enc_itypeU (r5 0) (r5 6) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he4 := Prog.enc_storeU (r5 9) (r5 6) (BitVec.ofInt 12 0) 4 2#3 rfl
  have hpc0 : mpAmoCtrl.file c .PC = 0x80400000#64 := by rw [file_pc, hc]; rfl
  have h8 : uxaXget (mpAmoCtrl.file c) (r5 8) = 0x80001000#64 := by rw [file_gpr, hc]; decide
  have h9 : uxaXget (mpAmoCtrl.file c) (r5 9) = 0x80002000#64 := by rw [file_gpr, hc]; decide
  -- `li x5,2`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT mpAmoCtrl_wf (h := 0) (k := 0) (by decide) rfl heA (file_agree _ _) (by rw [hpc0]; decide)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = 0x80400004#64 := by rw [hpcA0, hpc0]; rfl
  have g5 : uxaXget g0 (r5 5) = 2#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 5) v) (r5 5) = v from
      fun _ _ => rfl]; rfl
  have g8 : uxaXget g0 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h8]
  have g9 : uxaXget g0 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h9]
  have hpx : paZ (uxaXget g0 (r5 8)) = lX := by rw [g8]; rfl
  have hdat : ∀ b, SailK.amoData .AMOSWAP (4 : Int).toNat (uxaXget g0 (r5 5)) b = stBytes 4 2 := fun b => by
    rw [amoData_swap, g5]; rfl
  -- `amoswap.w x10,x5,(x8)`
  iapply (wp_amo (op := .AMOSWAP) swap_ne (aq := false) (rl := false) (ws := ws0) (τ := tr0) (.inl rfl) hcl0 he1
    (kpreT mpAmoCtrl_wf (h := 0) (k := 1) (by decide) rfl he1 hag0 (by rw [hpcA]; decide))
    (by unfold SailK.KAddr; rw [g8]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev0, hpx]
      dsimp only [qAW, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [hev0, hpx, hdat]
      dsimp only [qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs, rfl, hans.1⟩, _, ⟨ts, by omega, rfl⟩, rfl⟩))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs0 %vi0 %ts0 %g1 %tr1 %ws1 %hans0 %hamo0 %hend1 %hcl1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1⟩ := hend1
  have hts0 := (amoOk_lt hamo0).2.2.1
  rw [hpx, hdat, hev0] at hev1
  have hpc1' : g1 .PC = 0x80400008#64 := by rw [hpc1, hpcA]; rfl
  -- M0 (v): the result register holds the AMO's write timestamp
  have hreg : ts0 ≤ regv ws1 (r5 10).toNat := by
    rw [hws1, ldW_regv _ (by decide) _]; exact (amoStPost_ts ..).1
  -- `bne x10,x0,+4`
  iapply (wp_btype (off := 2#12) (rs2 := 0#5) (rs1 := r5 10) (op := .BNE) hcl1 heb
    (kpreT mpAmoCtrl_wf (h := 0) (k := 2) (by decide) rfl heb hag1 (by rw [hpc1']; decide)))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [hev1] at hev2
  have hpc2' : g2 .PC = 0x8040000c#64 := by rw [hpc2, Hart.bTgt4, ite_self, hpc1']; rfl
  -- the control dependency: the capture view after the branch holds `x10`'s view
  have hcap : regv ws1 (r5 10).toNat ≤ ws2.wVcap := by
    rw [hws2]
    unfold brL
    rw [List.cons_append, show ∀ (ws : PState) (l : PLabel) (ls : List PLabel), qWs ws (l :: ls) =
      qWs (qpost ws l) ls from fun _ _ _ => rfl]
    refine Nat.le_trans ?_ (qWs_vcap _ _)
    show regv ws1 (r5 10).toNat ≤
      max (srcsView _ (dsrcsOfNums [((r5 10).toNat : Int), ((0#5 : BitVec 5).toNat : Int)])) _
    simp only [dsrcsOfNums, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      Hart.dsrc_reg (by decide : r5 10 ≠ 0), show dsrcOfNum (((0#5 : BitVec 5).toNat : Nat) : Int) = [] by decide,
      List.append_nil, srcsView, List.foldr_cons, List.foldr_nil, dsrcView, Hart.regv_fpost, Hart.regv_LInstr]
    omega
  -- `li x6,1`
  iapply (wp_addi (ws := ws2) (τ := tr2) hcl2 heB
    (kpreT mpAmoCtrl_wf (h := 0) (k := 3) (by decide) rfl heB hag2 (by rw [hpc2']; decide)))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  rw [hev2] at hev3
  have hpc3' : g3 .PC = 0x80400010#64 := by rw [hpc3, hpc2']; rfl
  have g6 : uxaXget g3 (r5 6) = 1#64 := by
    rw [uxaXget_frame hfr3, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 6) v) (r5 6) = v from
      fun _ _ => rfl]; rfl
  have g9' : uxaXget g3 (r5 9) = 0x80002000#64 := by
    rw [uxaXget_frame hfr3, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr2, uxaXget_frame hfr1,
      uxaXget_wrX_ne _ _ (by decide), g9]
  have hcap3 : ws2.wVcap ≤ ws3.wVcap := by rw [hws3]; exact qWs_vcap (fpost (qpost ws2 LInstr) _ _ _) _
  have hlab : stLab g3 4 (BitVec.ofInt 12 0) (r5 6) (r5 9) = LStore false false lY (stBytes 4 1) (ds 9) (ds 6) := by
    simp only [stLab, SailK.memA, g9', g6]; rfl
  -- `sw x6,0(x9)`
  iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he4
    (kpreT mpAmoCtrl_wf (h := 0) (k := 4) (by decide) rfl he4 hag3 (by rw [hpc3']; decide))
    (by unfold SailK.KAddr; rw [SailK.memA, g9']; decide)
    (fun tvs vf ts hst _ => by
      have h1 := (stOk_lt hst).2.2.1
      rw [fr_vcap] at h1
      rw [hlab, hev3]
      dsimp only [qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨_, ⟨ts0, by omega, rfl⟩, rfl⟩, ⟨ts, by omega, rfl⟩,
        by simp only [PF.tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %ts4 %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
  iapply (wp_spinP mpAmoCtrl_wf (h := 0) (by decide))
  · ipureintro
    exact ⟨hag4, by rw [hpc4, hpc3']; rfl, hcl4⟩
  · iexact Hst

end harts

/-- **`O_mpAmoCtrl`** (plan §1.7, as mpFF): hart 1's load of `y` read 1 and its load of `x` read 0. -/
def _root_.Weak.Prom.Prog.O_mpAmoCtrl (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem _root_.Weak.Prom.Prog.mpAmoCtrl_eraseInv : EraseInv Prog.O_mpAmoCtrl :=
  EraseInv.of_self fun T B => by simp [Prog.O_mpAmoCtrl]

/-- `mpAmoCtrl` has no error: straight-line covers with the AMO arm (the branch to the next instruction), bases
`x8`, `x9` pinned. -/
theorem mpAmoCtrl_noErrF : Prog.NoErrF mpAmoCtrl :=
  noErrF_linesA mpAmoCtrl_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of row 28c. -/
def RAC (M : List PMsg) : Nat → PF.Trace → Prop
  | 0 => RAC0
  | 1 => PF.qRR M lY lX 4 (ds 9) (ds 8)
  | _ => PF.q0

/-- **ROW 28c, `sail_mpAmoCtrl`: MP+amo-ctrl+fence.r.r is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpAmoCtrl`;
CoreLitA `lit_mpAmoCtrl`), through the one base logic: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.mpAmoCtrl`, not (hart 1's load of `y` read 1 and its load of `x` read 0); and no hart havocs (`NoErrF`).
Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem _root_.Weak.Prom.SailL.sail_mpAmoCtrl : SailForbidden mpAmoCtrl Prog.O_mpAmoCtrl := by
  refine ⟨fun d0 M run hv hO => ?_, mpAmoCtrl_noErrF⟩
  simp only [Prog.O_mpAmoCtrl, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqA hv (RAC M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qAW (fun d hd => by rw [hd]; decide) (by decide) ev hR
      | 1, hR => lowW_of_lowSt (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mpAC_h0 M c hc
      | 1, _, hc =>
        exact Hart.hartRR mpAmoCtrl_wf M c hc (by decide) (r5 11) (r5 9) (r5 12) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) RowF.kaY RowF.kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have himg := validRun_img hv.1
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (vf := 1) (by decide)
    (by rw [himg]; exact Hart.img_low _ rfl (by decide)) (by rw [himg]; exact Hart.img_low _ rfl (by decide))
    (fun d m hd hpa hda => ⟨by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; rfl,
      by rw [byteAt_some_of hpa (hda.trans hd) (v := 2#8) (by decide)]; decide,
      byteAt_none_of hpa (hda.trans hd) (by decide)⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ## 7. Row 23, Par-Inc (atomicity) -/

/-- An increment's write (parInc's `Da`, of the read's answers): 4 bytes, byte 0 one above the read's byte 0. -/
def DaPI (tvs : List (Nat × BitVec 8)) (d : List (BitVec 8)) : Prop :=
  d.length = 4 ∧ ∀ t v r, tvs = (t, v) :: r → d[0]? = some (v + 1)

/-- `amoadd.w` of 1: byte 0 of its write is one above byte 0 of its answer. -/
theorem amoData_add0 (b : Nat → BitVec 8) {tvs : List (Nat × BitVec 8)}
    (ha : Weak.Prom.answers 4 (SailS0.wordOf b 4) tvs) {t : Nat} {v : BitVec 8} {r : List (Nat × BitVec 8)}
    (htv : tvs = (t, v) :: r) : (SailK.amoData .AMOADD (4 : Int).toNat 1#64 b)[0]? = some (v + 1) := by
  have hv : v = (SailS0.wordOf b 4).extractLsb' 0 8 := by
    have := ha.2 0 (by decide)
    rw [htv] at this
    exact Option.some.inj this
  subst hv
  show some (((1#64).setWidth 32 + SailS0.wordOf b 4).extractLsb' (8 * 0) 8) = _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mul_zero, Nat.shiftRight_zero]
  have h1 : (1#64).toNat = 1 := rfl
  have h1' : (1 : BitVec 8).toNat = 1 := rfl
  rw [h1, h1']
  omega

theorem lowW_qPI {M : List PMsg} {h : Nat} : ∀ ev, qPI M h lX 4 DaPI (ds 6) (ds 5) ev → LowW ev :=
  fun _ hQ e he t ht => by
  rcases PF.q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨⟨d, ⟨t1, _, rfl⟩, hd⟩, _⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl
    · cases ht
    · exact ⟨_, _, _, _, .inr ⟨_, rfl⟩, by rw [hd.1]; decide⟩

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- **Row 23's hart** `li x5,1; amoadd.w x10,x5,(x6); j .` (either hart) proves `qPI` (the AMO reads below its write,
COH; ATOMICITY: no other hart writes `x` between its read's source and its write, `exclOk`; its write is byte 0 of
the answer plus one). -/
theorem parInc_h (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h) (hh : h < 2) :
    ⊢@{IProp GF} wp parInc.img M h (ΨR parInc.txt (qPI M h lX 4 DaPI (ds 6) (ds 5)))
      (hartInit c (parInc.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hh2 : h = 0 ∨ h = 1 := by omega
  have hprog : parInc.prog h = [Prog.Asm.addi 5 0 1, Prog.Asm.amoadd 4 10 5 6] := by
    rcases hh2 with rfl | rfl <;> rfl
  have hcode := Hart.code_eq hprog
  have heA := Prog.enc_itypeU (r5 0) (r5 5) (BitVec.ofInt 12 1) .ADDI _ rfl
  have he1 := Prog.enc_amoU (r5 6) (r5 5) (r5 10) .AMOADD false false 4 add_ne (by decide) _ rfl 2#3 rfl
  have h6 : uxaXget (parInc.file c) (r5 6) = 0x80001000#64 := by
    rw [file_gpr, hc]; rcases hh2 with rfl | rfl <;> decide
  -- `li x5,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none heA
    (kpreT parInc_wf (k := 0) hh (by rw [hcode]; rfl) heA (file_agree _ _) (Hart.pc0 hc)))
  iframe Hst
  inext
  iintro %tick0 %tvs0 %vf0 %g0 %tr0 %ws0 %hend0 %hev0 %_ Hst
  obtain ⟨hpcA0, hag0, hfr0, hcl0⟩ := hend0
  have hpcA : g0 .PC = pcAt h 1 := by rw [hpcA0, Hart.pc0 hc, pcAt_succ]
  have g5 : uxaXget g0 (r5 5) = 1#64 := by
    rw [uxaXget_frame hfr0, show ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 5) v) (r5 5) = v from
      fun _ _ => rfl]; rfl
  have g6 : uxaXget g0 (r5 6) = 0x80001000#64 := by
    rw [uxaXget_frame hfr0, uxaXget_wrX_ne _ _ (by decide), h6]
  have hpx : paZ (uxaXget g0 (r5 6)) = lX := by rw [g6]; rfl
  -- `amoadd.w x10,x5,(x6)`
  iapply (wp_amo (op := .AMOADD) add_ne (aq := false) (rl := false) (ws := ws0) (τ := tr0) (.inl rfl) hcl0 he1
    (kpreT parInc_wf (k := 1) hh (by rw [hcode]; rfl) he1 hag0 hpcA)
    (by unfold SailK.KAddr; rw [g6]; decide)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hev0, hpx]
      dsimp only [qPI, PF.q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      have h2 := (amoOk_lt hamo).2.2.1
      rw [hpx] at hamo
      rw [hev0, hpx, g5]
      dsimp only [qPI, PF.q2, memEvS, List.filter, List.nil_append, List.cons_append]
      obtain ⟨t0, v0, r0, rfl⟩ := PF.tvs_cons hans.1 (by decide)
      exact ⟨⟨_, rfl, hans.1⟩, ⟨_, ⟨ts, by omega, rfl⟩, Weak.wbytesLength _ _,
        fun t v r e => amoData_add0 (la 0) hans e⟩, amoOk_src0F hamo, hamo.2.2.2.1.1⟩))
  iframe Hst
  inext
  iintro %tick1 %la1 %tvs1 %vf1 %ltvs1 %vi1 %ts1 %g1 %tr1 %ws1 %_ %_ %hend1 %hcl1 %_ %_ Hst
  obtain ⟨hpc1, hag1, _⟩ := hend1
  iapply (wp_spinP parInc_wf (h := h) hh)
  · ipureintro
    exact ⟨hag1, by rw [hpc1, hpcA, pcAt_succ, Hart.endPC_eq hprog]; rfl, hcl1⟩
  · iexact Hst

end harts

/-- The message of a fulfilling write entry of hart `h`'s trace: its base, data and AUTHOR `h` (A0 (v)). -/
theorem write_msgT {P D : Type} {run : PFRun P D} {M : List PMsg} (hwf : run.traceWf M) {h : Nat} {e : PEv}
    (he : e ∈ run.trace h) {ts : Nat} (het : e.2 = some ts) {base : Int} {data : List (BitVec 8)}
    (hw : labelWrite e.1 = some (base, data)) :
    ∃ m, M[ts - 1]? = some m ∧ m.pa = base ∧ m.data = data ∧ m.tid = some h := by
  have hx := (hwf h e he).2
  rw [het] at hx
  simp only [hw] at hx
  exact hx

/-- A `qPI` hart has at most one timestamped memory entry. -/
theorem qPI_ts_uniq {M : List PMsg} {h : Nat} {a : Int} {n : Nat}
    {Da : List (Nat × BitVec 8) → List (BitVec 8) → Prop} {asrc vsrc : List Dsrc} {ev : Trace}
    (hQ : qPI M h a n Da asrc vsrc ev) {l l' : PLabel} {t t' : Nat} (he : (l, some t) ∈ ev)
    (he' : (l', some t') ∈ ev) : t = t' := by
  rcases PF.q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨_, rfl, _⟩, _⟩
  · cases he
  · rw [List.mem_singleton] at he; cases he
  · have h1 : (l, some t) = e1 := by
      rcases List.mem_cons.1 he with h | h
      · cases h
      · simpa using h
    have h2 : (l', some t') = e1 := by
      rcases List.mem_cons.1 he' with h | h
      · cases h
      · simpa using h
    have := congrArg Prod.snd (h1.trans h2.symm)
    simpa using this

/-- **The Par-Inc contradiction, for one order of the two AMO writes** (CoreLitPI `parInc_case`, on the split pair):
`ka < kb`, A by hart `i`, B by hart `j ≠ i`.  B's atomicity window excludes A's write, and the only writes to `x` are
the two AMOs, so B read A's result; A read below `ka + 1`, so it read the image's 0; byte 0: A writes 1, B writes 2,
and B is the last write to `x`. -/
theorem parInc_case {run : PFRun HState DevStates} {M : List PMsg} {img : Image} (himg : run.cfg.pcImg = img)
    (hx : img lX = some 0) (hpart : PartOk run M) (hwf : run.traceWf M)
    (hQ : ∀ h, h < 2 → qPI M h lX 4 DaPI (ds 6) (ds 5) (memEvS (run.trace h)))
    (hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = []) {i j : Nat} (hij : i ≠ j) {ka kb : Nat} {ma mb : PMsg}
    (hma : M[ka]? = some ma) (hmb : M[kb]? = some mb) (hta : ma.tid = some i) (htb : mb.tid = some j)
    (hlt : ka < kb) (hfin : PF.lastByte img M lX = 1) : False := by
  obtain ⟨ia, hia2, hia, tvsA, hinA0, hinA, hlA, hpaA, hdA, hsA, -⟩ := pi_writer hpart hwf hQ hout hma
  obtain ⟨ib, hib2, hib, tvsB, hinB0, hinB, hlB, hpaB, hdB, hsB, hexB⟩ := pi_writer hpart hwf hQ hout hmb
  rw [hta] at hia; cases hia
  rw [htb] at hib; cases hib
  obtain ⟨uA, vA, rA, rfl⟩ := PF.tvs_cons hlA (by decide)
  obtain ⟨uB, vB, rB, rfl⟩ := PF.tvs_cons hlB (by decide)
  change uA < ka + 1 at hsA
  change uB < kb + 1 at hsB
  change ¬ writesInBy M (fun tid => tid ≠ some j) lX uB kb at hexB
  have hrA := (PF.kit_read hwf (mem_of_memEvS hinA0) rfl).1
  have hrB := (PF.kit_read hwf (mem_of_memEvS hinB0) rfl).1
  rw [himg] at hrA hrB
  have hcov : ∀ {m : PMsg} {u : Nat} {v : BitVec 8} {r : List (Nat × BitVec 8)}, m.pa = lX →
      DaPI ((u, v) :: r) m.data → m.byteAt lX = some (v + 1) := by
    intro m u v r hpa hd
    have := PF.byteAt_dat hpa 0
    rw [show lX + ((0 : Nat) : Int) = lX by omega] at this
    rw [this]; exact hd.2 u v r rfl
  have hcovA := hcov hpaA hdA
  have hcovB := hcov hpaB hdB
  -- every message is one of the two AMO writes (each hart has one timestamped memory entry)
  have hwr : ∀ (k : Nat) (m : PMsg), M[k]? = some m → k = ka ∨ k = kb := by
    intro k m hm
    obtain ⟨h, hh, -, -, -, hin, -⟩ := pi_writer hpart hwf hQ hout hm
    rcases (by omega : h = i ∨ h = j) with rfl | rfl
    · left; have := qPI_ts_uniq (hQ h hh) hin hinA; omega
    · right; have := qPI_ts_uniq (hQ h hh) hin hinB; omega
  -- B's atomicity window excludes A's write: B read at or above A
  have hgeB : ka + 1 ≤ uB := by
    rcases Nat.lt_or_ge uB (ka + 1) with h | h
    · exact absurd ⟨ka + 1, h, by omega, ma, by simpa using hma, by rw [hcovA]; rfl, by rw [hta]; simpa using hij⟩
        hexB
    · exact h
  -- so B read A's result
  obtain ⟨kB', rfl⟩ : ∃ k', uB = k' + 1 := ⟨uB - 1, by omega⟩
  obtain ⟨mB', hmB', hbB'⟩ := PF.memByte_succ hrB
  have hkB : kB' = ka := by
    rcases hwr kB' mB' hmB' with h | h
    · exact h
    · omega
  subst hkB
  rw [hma] at hmB'; cases hmB'
  rw [hcovA] at hbB'; cases hbB'
  -- A read the image
  have hA0 : uA = 0 := by
    cases uA with
    | zero => rfl
    | succ k'' =>
      exfalso
      obtain ⟨mA', hmA', _⟩ := PF.memByte_succ hrA
      rcases hwr k'' mA' hmA' with h | h <;> omega
  subst hA0
  simp only [Weak.Prom.memByte] at hrA
  rw [hx] at hrA; cases hrA
  -- B is the last write to `x`, and it wrote 2
  have hl := PF.lastByte_eq_of (img := img) hmb (by rw [hcovB]; rfl) (fun k m' hk hm' => by
    rcases hwr k m' hm' with h | h <;> omega)
  rw [hfin, hcovB] at hl
  revert hl; decide

/-- **`O_parInc`** (plan §1.7): both harts done (an AMO is 2 memory entries: `dn h 2`) and the final 4-byte value of
`x` is 1. -/
def _root_.Weak.Prom.Prog.O_parInc (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ doneL 2 (T 1) ∧ memVal B Prog.locX 4 = 1

theorem _root_.Weak.Prom.Prog.parInc_eraseInv : EraseInv Prog.O_parInc :=
  EraseInv.of_self fun T B => by simp [Prog.O_parInc]

/-- `parInc` has no error: straight-line covers with the AMO arm, base `x6` pinned. -/
theorem parInc_noErrF : Prog.NoErrF parInc :=
  noErrF_linesA parInc_wf (fun _ => [(r5 6, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of row 23: both harts `qPI`. -/
def RPI (M : List PMsg) : Nat → PF.Trace → Prop
  | 0 => qPI M 0 lX 4 DaPI (ds 6) (ds 5)
  | 1 => qPI M 1 lX 4 DaPI (ds 6) (ds 5)
  | _ => PF.q0

/-- **ROW 23, `sail_parInc`: Par-Inc is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_parInc`, atomicity `exclOk`;
CoreLitPI `lit_parInc`), through the one base logic: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.parInc` in which both harts made their two memory entries (the AMO's read and write halves), the final
4-byte value of `x` is not 1; and no hart havocs (`NoErrF`).  Scope: no FENCE.I, fetch-image-only, single-size (NA-6),
no devices/CMOs. -/
theorem _root_.Weak.Prom.SailL.sail_parInc : SailForbidden parInc Prog.O_parInc := by
  refine ⟨fun d0 M run hv hO => ?_, parInc_noErrF⟩
  obtain ⟨hd0, hd1, hfin⟩ := hO
  have hd0' := (Prog.doneL_trace 2 (run.trace 0)).1 hd0
  have hd1' := (Prog.doneL_trace 2 (run.trace 1)).1 hd1
  obtain ⟨hQ, hpart, hwf, -, -⟩ := adeqA hv (RPI M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qPI ev hR
      | 1, hR => lowW_qPI ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowW_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact parInc_h M c hc (by decide)
      | 1, _, hc => exact parInc_h M c hc (by decide)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have hQ' : ∀ h, h < 2 → qPI M h lX 4 DaPI (ds 6) (ds 5) (memEvS (run.trace h)) := fun h hh => by
    match h, hh with
    | 0, _ => exact hQ 0
    | 1, _ => exact hQ 1
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    exact hQ (k + 2)
  -- each done hart's AMO write is a message by it
  have hmsg : ∀ i, i < 2 → 2 ≤ (memEvS (run.trace i)).length →
      ∃ (k : Nat) (m : PMsg), M[k]? = some m ∧ m.tid = some i := by
    intro i hi hl
    obtain ⟨e0, e1, hev, -, ⟨⟨d, ⟨t, -, rfl⟩, -⟩, -⟩⟩ := PF.q2_full (hQ' i hi) hl
    obtain ⟨m, hm, -, -, htid⟩ := write_msgT hwf
      (mem_of_memEvS (τ := run.trace i) (e := (LAmoSt false lX d (ds 6) (ds 5), some t)) (by rw [hev]; simp))
      rfl rfl
    exact ⟨_, m, hm, htid⟩
  obtain ⟨ka, ma, hma, hta⟩ := hmsg 0 (by decide) hd0'
  obtain ⟨kb, mb, hmb, htb⟩ := hmsg 1 (by decide) hd1'
  have hb0 : PF.lastByte parInc.img M lX = 1 := by
    have := Prog.memVal_b0 (B := fun x => PF.lastByte parInc.img M x) (a := Prog.locX) (n := 4) (by decide)
      (PF.lastByte_lt _ _ _)
    rw [hfin] at this
    exact this.symm
  have hx : parInc.img lX = some 0 := Hart.img_low _ rfl (by decide)
  have himg := validRun_img hv.1
  rcases Nat.lt_trichotomy ka kb with h | h | h
  · exact parInc_case himg hx hpart hwf hQ' hout (by decide : (0 : Nat) ≠ 1) hma hmb hta htb h hb0
  · subst h; rw [hma] at hmb; cases hmb; rw [hta] at htb; cases htb
  · exact parInc_case himg hx hpart hwf hQ' hout (by decide : (1 : Nat) ≠ 0) hmb hma htb hta h hb0

end Weak.Prom.SailL.RowA
