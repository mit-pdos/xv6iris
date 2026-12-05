/-
Weak/Prom: **S-2, the examples' shared toolkit** (plan `S2_plan.md` rev 3, P4; plan of record rev 2 lane D0a): views
through the posts of the leaf rules (the quiet-post calculus's arithmetic: the fences `qWs_fenceW`/`R`/`RW`, the
capture view `qpost_vcap`/`qWs_vcap`/`ldPost_vcap`/`fr_vcap`, a store's EXT `stOk_lt`), the END IDIOM rules `wp_spin`
(`j .` forever, Löb) and `wp_spinP` (at a program's `endPC`), the kit's premise at an instruction of a program `SProg`
over its TEXT image (`kpreT`, from SProg.lean's `kpreP`), the load facts (`ld_b0`, `ld_ldv`, EVERY byte `ld_ldvj`,
`ldW_regv`, `ld_win`; a load's value is its answered word, `obsOf_answers`/`ans_val`), and the memory entries
(`memEvS`) read through the trace patterns (TraceKit.lean `q2`, `qWW`/`qRR`) and their read-back lemmas.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLLeaf
import Weak.Prom.SLitmus

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt loadsOf obsOf
  loadLikeTvs kit_read0 fulfil_entry noCmo notCmo qRR q2 q2_cases isLd isLd_cons src0 obsOf_b0
  validRun_partition validRun_soloD validRun_traceNone)
open Weak.Prom.HL (bndClean)
open Weak.Prom.SailS0 (imgWord agree wordOf)
open Weak.Prom.SailS0b (mPin)
open Weak.Prom.SailK (KPre KAddr jTgt cycW)
open Weak.Prom.Prog (SProg enc codeBase)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Views through the posts -/

theorem qpost_v (ws : PState) (l : PLabel) : (qpost ws l).wVrOld = ws.wVrOld ∧ (qpost ws l).wVwOld = ws.wVwOld ∧
    (qpost ws l).wFwd = ws.wFwd ∧ ws.wVrNew ≤ (qpost ws l).wVrNew ∧ ws.wVwNew ≤ (qpost ws l).wVwNew := by
  cases l <;> first
    | exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
    | (refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> simp only [qpost, fencePost] <;> split <;> omega)

theorem qWs_v : ∀ (ws : PState) (ls : List PLabel), (qWs ws ls).wVrOld = ws.wVrOld ∧
    (qWs ws ls).wVwOld = ws.wVwOld ∧ (qWs ws ls).wFwd = ws.wFwd ∧ ws.wVrNew ≤ (qWs ws ls).wVrNew ∧
    ws.wVwNew ≤ (qWs ws ls).wVwNew
  | ws, [] => ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | ws, l :: ls => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := qpost_v ws l
    obtain ⟨b1, b2, b3, b4, b5⟩ := qWs_v (qpost ws l) ls
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, Nat.le_trans a4 b4, Nat.le_trans a5 b5⟩

/-- `fence ·w, ·w` raises the store floor to the store view. -/
theorem qWs_fenceW (ws : PState) (L1 L2 : List PLabel) (pr sr : Bool) :
    ws.wVwOld ≤ (qWs ws (L1 ++ LFence pr true sr true :: L2)).wVwNew := by
  rw [qWs_append]
  have h1 := qWs_v ws L1
  have h2 := (qWs_v (qpost (qWs ws L1) (LFence pr true sr true)) L2).2.2.2.2
  refine Nat.le_trans ?_ h2
  simp only [qpost, fencePost, if_true]
  rw [← h1.2.1]; omega

/-- `fence r·, r·` raises the load floor to the load view. -/
theorem qWs_fenceR (ws : PState) (L1 L2 : List PLabel) (pw sw : Bool) :
    ws.wVrOld ≤ (qWs ws (L1 ++ LFence true pw true sw :: L2)).wVrNew := by
  rw [qWs_append]
  have h1 := qWs_v ws L1
  have h2 := (qWs_v (qpost (qWs ws L1) (LFence true pw true sw)) L2).2.2.2.1
  refine Nat.le_trans ?_ h2
  simp only [qpost, fencePost, if_true]
  rw [← h1.1]; omega

/-- `fence r·, ·w` raises the store floor to the load view. -/
theorem qWs_fenceRW (ws : PState) (L1 L2 : List PLabel) (pw sr : Bool) :
    ws.wVrOld ≤ (qWs ws (L1 ++ LFence true pw sr true :: L2)).wVwNew := by
  rw [qWs_append]
  have h1 := qWs_v ws L1
  have h2 := (qWs_v (qpost (qWs ws L1) (LFence true pw sr true)) L2).2.2.2.2
  refine Nat.le_trans ?_ h2
  simp only [qpost, fencePost, if_true]
  rw [← h1.1]; omega

/-- The deterministic labels never lower the capture view (rule 13's `vcap`). -/
theorem qpost_vcap (ws : PState) (l : PLabel) : ws.wVcap ≤ (qpost ws l).wVcap := by
  cases l <;> first | exact Nat.le_refl _ | exact Nat.le_max_right _ _

theorem qWs_vcap : ∀ (ws : PState) (ls : List PLabel), ws.wVcap ≤ (qWs ws ls).wVcap
  | _, [] => Nat.le_refl _
  | ws, l :: ls => Nat.le_trans (qpost_vcap ws l) (qWs_vcap (qpost ws l) ls)

/-- Rule 13's ADDRESS CAPTURE: a load's post capture view holds its address view. -/
theorem ldPost_vcap (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) :
    srcsView ws asrc ≤ (ldPost ws a tvs asrc vi).wVcap := by
  unfold ldPost loadRunV; exact Nat.le_max_left _ _

theorem fr_vcap (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) :
    (fr ws pc tvs vf).wVcap = ws.wVcap := Nat.zero_max _

/-- A plain store's fulfil is above its address, data and capture views and the store floor (`StOk`'s EXT). -/
theorem stOk_lt {w : HW} {ws : PState} {a : Int} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {ts : Nat}
    (h : StOk w ws a dat asrc vsrc ts) :
    srcsView ws asrc < ts ∧ srcsView ws vsrc < ts ∧ ws.wVcap < ts ∧ ws.wVwNew < ts := by
  obtain ⟨h1, h2, h3, h4, _⟩ := PF.stPreA_ge ws false false (srcsView ws asrc) (srcsView ws vsrc)
  have := h.2.2; omega

theorem fr_v (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) :
    (fr ws pc tvs vf).wVrOld = ws.wVrOld ∧ (fr ws pc tvs vf).wVwOld = ws.wVwOld ∧ (fr ws pc tvs vf).wFwd = ws.wFwd ∧
    (fr ws pc tvs vf).wVrNew = ws.wVrNew ∧ (fr ws pc tvs vf).wVwNew = ws.wVwNew ∧
    (fr ws pc tvs vf).wRegv = ws.wRegv := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fpost_v (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) :
    (fpost (qpost ws LInstr) pc tvs vf).wVrOld = ws.wVrOld ∧ (fpost (qpost ws LInstr) pc tvs vf).wVwOld = ws.wVwOld ∧
    (fpost (qpost ws LInstr) pc tvs vf).wFwd = ws.wFwd ∧ (fpost (qpost ws LInstr) pc tvs vf).wVrNew = ws.wVrNew ∧
    (fpost (qpost ws LInstr) pc tvs vf).wVwNew = ws.wVwNew := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A store's post holds its timestamp in the store view. -/
theorem stPost_vw (ws : PState) (a : Int) (n : Nat) (asrc vsrc : List Dsrc) (ts : Nat) :
    ts ≤ (stPost ws a n asrc vsrc ts).wVwOld := by
  show ts ≤ (storeRun ws false _ _ a n ts).wVwOld
  rw [(PF.storeRun_mono ..).2.2.1]; omega

/-! ## 1b. A concrete functor bundle (Mini's `miniGF`, LitBase.lean:31, at this logic's `HSt`) -/

section gf
open Iris COFE Auth HeapView

/-- The functors the logic needs: invariants (0–2), later credits (3), the hart ghost variable (4). -/
noncomputable def sailGF : BundledGFunctors := fun n =>
  match n with
  | 0 => ⟨InvMapF, by infer_instance⟩
  | 1 => ⟨constOF CoPsetDisjL, by infer_instance⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet), by infer_instance⟩
  | 3 => ⟨AuthURF (constOF Credit), by infer_instance⟩
  | 4 => ⟨GhostVarF HSt, by infer_instance⟩
  | _ => ⟨constOF Unit, by infer_instance⟩

instance : WsatGpreS sailGF where
  inv := { τ := 0, transp := by unfold sailGF; rfl }
  enabled := { τ := 1, transp := by unfold sailGF; rfl }
  disabled := { τ := 2, transp := by unfold sailGF; rfl }

instance : LcGpreS sailGF where
  lc_elem := { τ := 3, transp := by unfold sailGF; rfl }

instance : InvGpreS sailGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance : GhostVarG sailGF HSt where
  elemG := { τ := 4, transp := by unfold sailGF; rfl }

end gf

/-! ## 2. The end idiom -/

section spin

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}

/-- **THE END IDIOM** `j .` at `pc`: the hart loops forever, with no memory entry (Löb). -/
theorem wp_spin {pc : BitVec 64} (hal : pc.toNat % 4 = 0) (hlo : 0x80000000 ≤ pc.toNat)
    (hhi : pc.toNat + 4 ≤ 0x88000000) (hw : imgWord F (paZ pc) 4 = some 0x6f#32) :
    ⊢@{IProp GF} ∀ (mt : Bool) (f : RegFile) (ix : Ix) (ws : PState) (τ : Trace),
      ⌜agree (mPin mt) f ∧ f .PC = pc ∧ bndClean ix⌝ -∗ hartSt γ ws τ -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iloeb as IH
  iintro %mt %f %ix %ws %τ %hs Hst
  obtain ⟨hag, hpc, hc⟩ := hs
  iapply (wp_jal (off := 0) hc
    (by rw [show ((0 : BitVec 20) ++ 0#1 : BitVec 21) = 0#21 by decide]; exact Prog.enc_jSelf)
    ⟨hag, by rw [hpc]; exact hal, by rw [hpc]; exact hlo, by rw [hpc]; exact hhi, by rw [hpc]; exact hw⟩)
  iframe Hst
  inext
  iintro %tick %tvs %vf %g %tr %ws' %hend %_ %_ Hst
  obtain ⟨hpc', hag', _, hc'⟩ := hend
  iapply IH
  · ipureintro
    exact ⟨hag', by rw [hpc', hpc]; simp [jTgt], hc'⟩
  · iexact Hst

end spin

/-! ## 3. The kit's premise at an instruction of a program, over its text image -/

/-- Register `n` (the mnemonics' `X n`, SAsm.lean). -/
abbrev r5 (n : Nat) : BitVec 5 := BitVec.ofNat 5 n

/-- `KPre` from the pins and the (decidable) facts at the PC. -/
theorem kpre {F : Image} {mt : Bool} {f : RegFile} {wd : BitVec 32} {pc : BitVec 64} (hag : agree (mPin mt) f)
    (hpc : f .PC = pc)
    (h : pc.toNat % 4 = 0 ∧ 0x80000000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0x88000000 ∧ imgWord F (paZ pc) 4 = some wd) :
    KPre F mt f wd := by
  rw [← hpc] at h; exact ⟨hag, h⟩

/-- On the text range, the text image's words are the image's. -/
theorem imgWord_textOf (F : Image) (T : Int → Bool) (a : Int) :
    ∀ n : Nat, (∀ j : Nat, j < n → T (a + j) = true) → imgWord (textOf F T) a n = imgWord F a n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [imgWord, imgWord_textOf F T a n (fun j hj => h j (by omega)), textOf, h n (by omega), if_true]

/-- The text image holds `enc` of instruction `k` of hart `h` at `codeBase h + 4k` (SProg.lean `img_word`, on the
text range). -/
theorem txt_word {P : SProg} (hP : P.wf) {h k : Nat} {i : LeanRV64D.instruction} {w : BitVec 32}
    (hh : h < P.harts.length) (hk : (P.code h)[k]? = some i) (he : enc i = some w) :
    imgWord P.txt ((codeBase h + 4 * k : Nat) : Int) 4 = some w := by
  have hkl : k < (P.code h).length := (List.getElem?_eq_some_iff.1 hk).1
  unfold SProg.txt
  rw [imgWord_textOf _ _ _ 4 (fun j hj => (Prog.text_iff hP _).2 ⟨h, hh, by omega, by omega⟩), Prog.img_word hP hh hk,
    he]

/-- **`kpreT`**: the kit's `KPre` over the program's TEXT image (the image of the rules' fetch guard, `SProg.txt`)
at instruction `k` of hart `h` (SProg.lean `kpreP`, plus the text range there). -/
theorem kpreT {P : SProg} (hP : P.wf) {h k : Nat} {i : LeanRV64D.instruction} {w : BitVec 32} {mt : Bool}
    {f : RegFile} (hh : h < P.harts.length) (hk : (P.code h)[k]? = some i) (he : enc i = some w)
    (hag : agree (mPin mt) f) (hpc : f .PC = BitVec.ofNat 64 (codeBase h + 4 * k)) : KPre P.txt mt f w := by
  obtain ⟨_, h1, h2, h3, _⟩ := Prog.kpreP hP hh hk he hag hpc
  have hkl : k < (P.code h).length := (List.getElem?_eq_some_iff.1 hk).1
  have hs := hP.size h
  simp only [Prog.maxCode] at hs
  have h8 : h < 8 := Nat.lt_of_lt_of_le hh hP.harts
  have hpcN : (f .PC).toNat = codeBase h + 4 * k := by
    rw [hpc, BitVec.toNat_ofNat]; simp only [codeBase]; omega
  refine ⟨hag, h1, h2, h3, ?_⟩
  rw [paZ, hpcN]
  exact txt_word hP hh hk he

section spinP

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {R : Trace → Prop}

/-- **THE END IDIOM OF A PROGRAM** (`SProg.code`'s `j .`, `wp_spin`): hart `h` at its `endPC` loops forever over
the text image, with no memory entry. -/
theorem wp_spinP {P : SProg} (hP : P.wf) {h : Nat} (hh : h < P.harts.length) :
    ⊢@{IProp GF} ∀ (mt : Bool) (f : RegFile) (ix : Ix) (ws : PState) (τ : Trace),
      ⌜agree (mPin mt) f ∧ f .PC = BitVec.ofNat 64 (P.endPC h) ∧ bndClean ix⌝ -∗ hartSt γ ws τ -∗
        wpH γ w (ΨR P.txt R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro %mt %f %ix %ws %τ %hs Hst
  obtain ⟨hag, hpc, hc⟩ := hs
  obtain ⟨_, h1, h2, h3, h4⟩ := kpreT hP hh (k := (P.prog h).length) (by simp [SProg.code]) Prog.enc_jSelf' hag
    (by rw [hpc]; rfl)
  rw [hpc] at h1 h2 h3 h4
  iapply (wp_spin h1 h2 h3 h4)
  · ipureintro; exact ⟨hag, hpc, hc⟩
  · iexact Hst

end spinP

/-- The GPRs are outside the cycle's write set: a class step keeps every GPR of its frame. -/
theorem uxaXget_frame {g fC : RegFile} (h : ∀ r, r ∉ cycW → g r = fC r) (i : BitVec 5) : uxaXget g i = uxaXget fC i :=
  (uxaXget_congr fC g (fun r hr => (h r (fun hm => by
    simp only [cycW, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hr (by decide)))) i)

/-! ## 4. Memory entries: the adapters -/

theorem isMemL_wr {l : PLabel} (h : (labelWrite l).isSome = true) : isMemL l = true := by
  cases l <;> first | rfl | cases h

theorem isMemL_ld {l : PLabel} (h : (loadLikeTvs l).isSome = true) : isMemL l = true := by
  cases l <;> first | rfl | cases h

theorem loadsOf_memEvS (τ : Trace) : loadsOf (memEvS τ) = loadsOf τ := by
  induction τ with
  | nil => rfl
  | cons e r ih =>
    unfold memEvS loadsOf at *
    rw [List.filter_cons]
    split
    · rw [List.filterMap_cons, List.filterMap_cons, ih]
    · rename_i hm
      rw [List.filterMap_cons, ih]
      cases hl : loadLikeTvs e.1 with
      | none => rfl
      | some _ => exact absurd (isMemL_ld (by rw [hl]; rfl)) hm

theorem obsLoad_memEvS {P D : Type} (run : PFRun P D) (h k : Nat) :
    run.obsLoad h k = ((loadsOf (memEvS (run.trace h)))[k]?).map obsOf := by
  unfold PFRun.obsLoad; rw [loadsOf_memEvS]

theorem mem_of_memEvS {τ : Trace} {e : PEv} (he : e ∈ memEvS τ) : e ∈ τ := (List.mem_filter.1 he).1

/-- Every message is the write of a memory entry of its author (A0 (iii) + (v); as CoreKitV `kit_writer`). -/
theorem writerS {P D : Type} {run : PFRun P D} {M : List PMsg}
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) {k : Nat} {m : PMsg} (hm : M[k]? = some m) :
    ∃ h, ∃ e ∈ memEvS (run.trace h), e.2 = some (k + 1) ∧ labelWrite e.1 = some (m.pa, m.data) := by
  obtain ⟨h, e, he, het⟩ := fulfil_entry hm hpart
  have hx := (hwf h e he).2
  rw [het] at hx
  rcases hlw : labelWrite e.1 with _ | ⟨b, d⟩
  · simp only [hlw] at hx
  · simp only [hlw] at hx
    obtain ⟨m', hm', hpa, hdata, _⟩ := hx
    simp only [Nat.add_sub_cancel] at hm'
    rw [hm] at hm'; cases hm'
    exact ⟨h, e, List.mem_filter.2 ⟨he, isMemL_wr (by rw [hlw]; rfl)⟩, het, by rw [hpa, hdata, hlw]⟩

/-- Every fulfilling write entry of a trace whose memory entries meet `R` meets `R`'s write constraint. -/
theorem wrOff_of {T : Int → Bool} {R : Trace → Prop} (hR : ∀ ev, R ev → ∀ e ∈ ev, e.2.isSome = true → wrOff T e.1)
    {τ : Trace} (h : R (memEvS τ)) : ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1 := by
  intro e he hs base data hlw
  exact hR _ h e (List.mem_filter.2 ⟨he, isMemL_wr (by rw [hlw]; rfl)⟩) hs base data hlw

/-! ## 5. Loads under no cache-block operation -/

theorem noInvalS {M : List PMsg} (hnc : noCmo M) : ∀ t a, ¬ cmoAt M isInvalK t a := by
  rintro t a ⟨m, k, len, hm, hcls, _⟩
  have := hnc (t - 1) m hm
  rw [hcls] at this; cases this

/-- **A plain load, no CMO, no forwarding**: its byte-0 source is below the post's load view. -/
theorem ld_b0 {w : HW} {ws : PState} {a : Int} {s : Nat} {b : BitVec 8} {r : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {vi : Nat} (hnc : noCmo w.M) (hld : LdOk w ws a ((s, b) :: r) asrc vi) (hf : ws.wFwd = ∅) :
    s ≤ (ldPost ws a ((s, b) :: r) asrc vi).wVrOld := by
  have := invalCite_vi0 (noInvalS hnc) hld.2
  subst this
  unfold ldPost; rw [loadRunV_zero]
  have h := (PF.loadRun_b0 ws false false (srcsView ws asrc) a s b r).2.1
  rw [PF.fwdView_empty hf] at h
  omega

/-- **A plain load, no CMO, no forwarding**: its byte-0 source is below the post's load-result view (rule 10's
data dependency through `DLdRes`). -/
theorem ld_ldv {w : HW} {ws : PState} {a : Int} {s : Nat} {b : BitVec 8} {r : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {vi : Nat} (hnc : noCmo w.M) (hld : LdOk w ws a ((s, b) :: r) asrc vi) (hf : ws.wFwd = ∅) :
    s ≤ (ldPost ws a ((s, b) :: r) asrc vi).wLdv := by
  have := invalCite_vi0 (noInvalS hnc) hld.2
  subst this
  unfold ldPost; rw [loadRunV_zero]
  have h := (PF.loadRun_b0 ws false false (srcsView ws asrc) a s b r).1
  rw [PF.fwdView_empty hf] at h
  omega

theorem qpost_regv (ws : PState) (rd : Nat) (srcs : List Dsrc) (r : Nat) :
    regv (qpost ws (LRegW rd srcs)) r = if r = rd then srcsView ws srcs else regv ws r := by
  unfold qpost regv
  by_cases h : r = rd
  · subst h; simp only [lookupInsert, Option.getD_some, if_true]
  · simp only; rw [lookupInsertNe (Ne.symm h), if_neg h]

theorem tick_regv (ws : PState) (tick : Bool) (r : Nat) (h1 : r ≠ 49) (h2 : r ≠ 41) :
    regv (qWs ws (tickL tick)) r = regv ws r := by
  cases tick
  · rfl
  · show regv (qpost (qpost ws (LRegW 49 [])) (LRegW 41 [])) r = _
    rw [qpost_regv, if_neg h2, qpost_regv, if_neg h1]

/-- A load's byte fold, no forwarding: EVERY answered byte's source is below the load-result view. -/
theorem loadBytes_ldv {aq : Bool} {vpre : Nat} : ∀ (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)),
    ws.wFwd = ∅ → ∀ p ∈ tvs, p.1 ≤ (loadBytes aq vpre ws a tvs).wLdv
  | _, _, [], _, _, hp => by cases hp
  | ws, a, (t, b) :: r, hf, p, hp => by
    show p.1 ≤ (loadBytes aq vpre (loadByte ws aq vpre a t) (a + 1) r).wLdv
    obtain ⟨-, -, -, -, -, -, -, -, -, hm, -⟩ := PF.loadBytes_mono aq vpre (loadByte ws aq vpre a t) (a + 1) r
    rcases List.mem_cons.1 hp with rfl | hp
    · refine Nat.le_trans ?_ hm
      show t ≤ max ws.wLdv (max vpre (fwdView ws aq a t))
      rw [PF.fwdView_empty hf]; omega
    · exact loadBytes_ldv (loadByte ws aq vpre a t) (a + 1) r hf p hp

/-- **A plain load, no forwarding: EVERY byte's source is below the post's load-result view** (rule 10's data
dependency through `DLdRes`, for any byte: the byte-`j` fact of `lb_core`). -/
theorem ld_ldvj {ws : PState} {a : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc} {vi : Nat}
    (hf : ws.wFwd = ∅) : ∀ p ∈ tvs, p.1 ≤ (ldPost ws a tvs asrc vi).wLdv :=
  loadBytes_ldv (aq := false) (vpre := max (ldPre ws false false (srcsView ws asrc)) vi) ws a tvs hf

/-- A load's register write gives `rd` the load-result view (the tick writes CSRs only). -/
theorem ldW_regv (ws : PState) {rd : BitVec 5} (h : rd ≠ 0) (tick : Bool) :
    regv (qWs ws (ldW rd ++ tickL tick)) rd.toNat = ws.wLdv := by
  have := rd.isLt
  rw [qWs_append, tick_regv _ _ _ (by omega) (by omega)]
  unfold ldW; rw [if_neg h]
  show regv (qpost ws (LRegW rd.toNat [.DLdRes])) rd.toNat = _
  rw [qpost_regv, if_pos rfl]; simp [srcsView, dsrcView]

/-- **A plain load, no CMO**: byte 0 is the memory's at its source, with no write to it between its source and any
view below the load floor. -/
theorem ld_win {w : HW} {ws : PState} {a : Int} {s : Nat} {b : BitVec 8} {r : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {vi v : Nat} (hnc : noCmo w.M) (hld : LdOk w ws a ((s, b) :: r) asrc vi) (hv : v ≤ ws.wVrNew) :
    memByte w.img w.M s a = some b ∧ ¬ writesIn w.M a s v := by
  obtain ⟨hb, hw⟩ := PF.loadOk_b0nc hnc hld.1
  refine ⟨hb, fun hwi => hw (PF.writesIn_mono hwi ?_)⟩
  have := (PF.ldPre_ge ws false false (srcsView ws asrc)).2.1
  omega

/-- The little-endian value of a word of bytes. -/
theorem wordOf_toNat (f : Nat → BitVec 8) :
    ∀ n, (wordOf f n).toNat = leVal ((List.range n).map fun j => (f j).toNat)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, leVal_append, List.length_map, List.length_range, ← wordOf_toNat f n]
    show (((f n) ++ wordOf f n).cast _).toNat = _
    rw [BitVec.toNat_cast, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (wordOf f n).isLt,
      Nat.shiftLeft_eq, Nat.pow_mul]
    simp only [List.map_cons, List.map_nil, leVal_cons, leVal_nil, Nat.mul_zero, Nat.add_zero, Nat.reducePow]
    rw [Nat.add_comm, Nat.mul_comm (f n).toNat]

/-- **The value of a load is its word** (`answers`): `obsOf` reads the answered bytes little-endian. -/
theorem obsOf_answers {n : Nat} {wd : BitVec (8 * n)} {ltvs : List (Nat × BitVec 8)} (ha : answers n wd ltvs) :
    obsOf ltvs = wd.toNat := by
  rw [← SailS0.wordOf_nthByte wd, wordOf_toNat]
  unfold obsOf; congr 1
  apply List.ext_getElem (by simp [ha.1])
  intro j h1 _
  simp only [List.getElem_map, List.getElem_range]
  exact congrArg BitVec.toNat (SailS0.answers_nthByte ha j (by simpa [ha.1] using h1))

/-- A load that observed `v` answered the word `v` (the spike's `ans4_val`, any width). -/
theorem ans_val {n : Nat} {wd : BitVec (8 * n)} {ltvs : List (Nat × BitVec 8)} (ha : answers n wd ltvs) {v : Nat}
    (hv : obsOf ltvs = v) : wd = BitVec.ofNat (8 * n) v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hv, obsOf_answers ha, Nat.mod_eq_of_lt wd.isLt]

/-! ## 6. Read-back from the exports -/

/-- `qRR`'s outcome (CoreLitH `qRR_out`, over `memEvS`). -/
theorem qRR_outS {P D : Type} {run : PFRun P D} {M : List PMsg} {h : Nat} {a0 a1 : Int} {n : Nat}
    {as0 as1 : List Dsrc} {v0 v1 : Nat} (hwf : run.traceWf M) (hn : 0 < n)
    (hQ : qRR M a0 a1 n as0 as1 (memEvS (run.trace h)))
    (ho0 : run.obsLoad h 0 = some v0) (ho1 : run.obsLoad h 1 = some v1) :
    ∃ s0 s1 b0 b1, memByte run.cfg.pcImg M s0 a0 = some b0 ∧ b0.toNat = v0 % 256 ∧
      memByte run.cfg.pcImg M s1 a1 = some b1 ∧ b1.toNat = v1 % 256 ∧ (noCmo M → ¬ writesIn M a1 s1 s0) := by
  rw [obsLoad_memEvS] at ho0 ho1
  rcases q2_cases hQ with hev | ⟨e0, hev, hP0⟩ | ⟨e0, e1, hev, hP0, hP1, hord⟩
  · rw [hev] at ho0; simp [loadsOf] at ho0
  · obtain ⟨tvs0, rfl, _⟩ := hP0
    rw [hev] at ho1; simp [loadsOf, loadLikeTvs] at ho1
  · obtain ⟨t0, b0, r0, rfl, _⟩ := isLd_cons hP0 hn
    obtain ⟨t1, b1, r1, rfl, _⟩ := isLd_cons hP1 hn
    have hm0 := mem_of_memEvS (τ := run.trace h)
      (e := (LLoad false false a0 ((t0, b0) :: r0) as0, (none : Option Nat))) (by rw [hev]; simp)
    have hm1 := mem_of_memEvS (τ := run.trace h)
      (e := (LLoad false false a1 ((t1, b1) :: r1) as1, (none : Option Nat))) (by rw [hev]; simp)
    rw [hev] at ho0 ho1
    simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some, Option.some.injEq] at ho0 ho1
    exact ⟨t0, t1, b0, b1, kit_read0 hwf hm0 rfl, obsOf_b0 ho0, kit_read0 hwf hm1 rfl, obsOf_b0 ho1, hord⟩

/-- **No cache-block operation** in the final memory, if no fulfilling entry of any trace is one. -/
theorem noCmo_of {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run)
    (hn : ∀ hh, ∀ e ∈ run.trace hh, e.2.isSome = true → ∀ k b len a, e.1 ≠ LCmo k b len a) : noCmo M := by
  intro k m hm
  have hlt : k < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨hh, ⟨hful, _⟩, _⟩ := (validRun_partition hv).1 (k + 1) (by omega) (by omega)
  cases hp : ps[hh]? with
  | none =>
    have : run.fulfils hh = [] := by unfold PFRun.fulfils fulfilsOf; rw [validRun_traceNone hv.1 hp]; rfl
    rw [this] at hful; cases hful
  | some p =>
  obtain ⟨_, _, P0, _, hs⟩ := validRun_soloD hv.1 hh p hp
  rw [hv.2] at hs
  unfold PFRun.fulfils fulfilsOf at hful
  obtain ⟨⟨l0, o0⟩, he, het⟩ := List.mem_filterMap.1 hful
  simp only at het
  subst het
  have hne := hn hh _ he rfl
  simp only at hne
  obtain ⟨A, B, htr⟩ := List.append_of_mem he
  rw [htr] at hs
  obtain ⟨z, _, hB⟩ := SailS0.solo_split hs
  cases hB with
  | step _ _ _ p' ws' prom' _ _ _ hm1 _ =>
  cases hm1 with
  | store _ rl _ _ _ _ _ _ hlog => rw [Nat.add_sub_cancel, hm] at hlog; cases hlog; cases rl <;> rfl
  | amoSt _ _ _ _ _ _ _ _ _ _ _ hlog => rw [Nat.add_sub_cancel, hm] at hlog; cases hlog; rfl
  | sc _ _ _ _ _ _ _ _ _ _ hlog => rw [Nat.add_sub_cancel, hm] at hlog; cases hlog; rfl
  | cmo k' b len a => exact absurd rfl (hne k' b len a)

end Weak.Prom.SailL
