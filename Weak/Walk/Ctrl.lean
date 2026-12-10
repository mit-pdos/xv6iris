/-
Weak/Walk: **RULE 11 ALONG A SOLO RUN**: the control/capture view `wVcap`, the register views and the load-result view
`wLdv` along a hart's solo run of the promise machine (PromiseMach/Solo.lean `PromiseMach.soloSteps`), and the facts a
run-level refutation reads off them.

RVWMO rule 11 (a store is ordered after a branch whose condition depends on an earlier load) is, at the machine, two
arms of `PromiseMach.memStep` (PromiseMach/Step.lean): a control label `LCtrl srcs` raises `wVcap` to its sources'
view (`memStep.ctrl`), and every fulfilling arm has `wVcap` in its pre-view (`stPre`; the EXT premises of `store`,
`amoSt`, `sc` and `cmo`).  A load's result reaches a register view through `LRegW r [.DLdRes]` (`memStep.regW`), and
`wLdv` is raised by every answered byte of a load (`loadByte`).  So:
* arms: `memStep_vcap_mono`, `memStep_fulfil_gt_vcap`, `memStep_ctrl_vcap`, `memStep_regv_keep`, `memStep_regW`,
  `memStep_ldv_mono`, `memStep_nowrite`, and `memStep_load_facts` (a plain load from an empty forward bank: its
  admissibility, its cited invalidate view, and every answered byte, the cited view and the pre-view below the post's
  `wLdv`);
* solo runs: `solo_fulfil_gt_vcap`, `solo_nowrite`, `solo_ctrl_ldv` (RULE 11 ON A LOAD'S RESULT: every fulfil after a
  control label reading a register that took the load result is above the load-result view), `solo_fence_r` (a
  `fence r,·r` puts the load floor above the read view);
* `nsl_all` (a segment's side condition from its non-silent labels) and `validRun_store_msg` (a fulfilled plain
  store's message is its label's).
Program-agnostic; the first client is the checked message-passing row (Litmus/Proof/MpCheck.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Walk.Solo
import Weak.PromiseMach.Run
import Weak.PromiseMach.ViewKit

namespace Weak.Walk

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.PromiseMach
open PLabel

/-- **Every entry of a segment meets `p`** when every non-silent label does and `LSilent` does (`nsl_mem`; `isSil`). -/
theorem nsl_all {tr : Trace} {p : PLabel → Prop} (hs : p .LSilent) (h : ∀ l ∈ nsl tr, p l) : ∀ e ∈ tr, p e.1 := by
  rintro ⟨l, o⟩ he
  cases hsl : isSil l
  · exact h l (nsl_mem he hsl)
  · cases l <;> first | exact hs | cases hsl

/-! ## 1. Field facts of the posts -/

theorem cohRaise_vcap : ∀ (ws : PState) (a : Int) (n ts : Nat), (cohRaise ws a n ts).wVcap = ws.wVcap
  | _, _, 0, _ => rfl
  | _, a, n + 1, ts => (cohRaise_vcap _ (a + 1) n ts).trans rfl

theorem cohRaise_regv : ∀ (ws : PState) (a : Int) (n ts : Nat), (cohRaise ws a n ts).wRegv = ws.wRegv
  | _, _, 0, _ => rfl
  | _, a, n + 1, ts => (cohRaise_regv _ (a + 1) n ts).trans rfl

theorem cohRaise_ldv : ∀ (ws : PState) (a : Int) (n ts : Nat), (cohRaise ws a n ts).wLdv = ws.wLdv
  | _, _, 0, _ => rfl
  | _, a, n + 1, ts => (cohRaise_ldv _ (a + 1) n ts).trans rfl

theorem loadRunV_vcap (ws : PState) (aq rl : Bool) (va vi : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRunV ws aq rl va vi base tvs).wVcap = max va ws.wVcap := by
  show max va (loadBytes aq (max (ldPre ws aq rl va) vi) ws base tvs).wVcap = max va ws.wVcap
  rw [(loadBytes_fields aq _ ws base tvs).2.2]

theorem loadRunV_regv (ws : PState) (aq rl : Bool) (va vi : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRunV ws aq rl va vi base tvs).wRegv = ws.wRegv :=
  (loadBytes_fields aq (max (ldPre ws aq rl va) vi) ws base tvs).2.1

theorem loadRunV_ldv (ws : PState) (aq rl : Bool) (va vi : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    ws.wLdv ≤ (loadRunV ws aq rl va vi base tvs).wLdv :=
  (loadBytes_mono aq (max (ldPre ws aq rl va) vi) ws base tvs).2.2.2.2.2.2.2.2.2.1

/-- A load's byte fold from an empty forward bank: every answered byte, joined with the pre-view, is below the
post's `wLdv` and `wVrOld` (`loadByte`; `fwdView_empty`). -/
theorem loadBytes_ge (aq : Bool) (vpre : Nat) : ∀ (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)),
    ws.wFwd = ∅ → ∀ p ∈ tvs, max vpre p.1 ≤ (loadBytes aq vpre ws a tvs).wLdv ∧
      max vpre p.1 ≤ (loadBytes aq vpre ws a tvs).wVrOld
  | _, _, [], _, _, hp => by cases hp
  | ws, a, (t, v) :: r, hf, p, hp => by
    simp only [loadBytes]
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨_, _, _, _, _, _, i7, _, _, i10, _, _⟩ := loadBytes_mono aq vpre (loadByte ws aq vpre a t) (a + 1) r
      have e1 : (loadByte ws aq vpre a t).wLdv = max ws.wLdv (max vpre (fwdView ws aq a t)) := rfl
      have e2 : (loadByte ws aq vpre a t).wVrOld = max ws.wVrOld (max vpre (fwdView ws aq a t)) := rfl
      rw [fwdView_empty hf] at e1 e2
      rw [e1] at i10
      rw [e2] at i7
      exact ⟨by show max vpre t ≤ _; omega, by show max vpre t ≤ _; omega⟩
    · exact loadBytes_ge aq vpre (loadByte ws aq vpre a t) (a + 1) r hf p hp

/-- A source's view is below the view of a list holding it. -/
theorem srcsView_ge {ws : PState} {s : Dsrc} : ∀ {srcs : List Dsrc}, s ∈ srcs → dsrcView ws s ≤ srcsView ws srcs
  | [], h => by cases h
  | s' :: srcs, h => by
    show dsrcView ws s ≤ max (dsrcView ws s') (srcsView ws srcs)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (srcsView_ge h) (Nat.le_max_right _ _)

/-! ## 2. The arms -/

section arms

variable {img : Image} {log : List PMsg} {i : Nat} {prom prom' : GSet Nat} {ws ws' : PState} {l : PLabel}
  {ots : Option Nat}

/-- `wVcap` never decreases (`loadRunV`, `storeRun` and `cmoPost` join into it; `memStep.ctrl` raises it). -/
theorem memStep_vcap_mono (h : memStep img log i prom ws l ots ws' prom') : ws.wVcap ≤ ws'.wVcap := by
  cases h with
  | load aq rl base tvs asrc _ vi _ => rw [loadRunV_vcap]; exact Nat.le_max_right _ _
  | store aq rl base data asrc vsrc ts =>
    show ws.wVcap ≤ (storeRun ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) base
      data.length ts).wVcap
    rw [(storeRun_mono ..).2.2.2.2.2.1]; exact Nat.le_max_right _ _
  | amoLd aq base tvs asrc _ vi _ =>
    show ws.wVcap ≤ (loadRunV ws aq false (srcsView ws asrc) vi base tvs).wVcap
    rw [loadRunV_vcap]; exact Nat.le_max_right _ _
  | amoSt rl base data asrc vsrc ts R =>
    show ws.wVcap ≤ (storeRun ws rl (srcsView ws asrc) ts base data.length ts).wVcap
    rw [(storeRun_mono ..).2.2.2.2.2.1]; exact Nat.le_max_right _ _
  | lr aq rl base tvs asrc _ vi _ =>
    show ws.wVcap ≤ (loadRunV ws aq rl (srcsView ws asrc) vi base tvs).wVcap
    rw [loadRunV_vcap]; exact Nat.le_max_right _ _
  | sc aq rl base data asrc vsrc ts R =>
    show ws.wVcap ≤ (storeRun ws rl (srcsView ws asrc) ts base data.length ts).wVcap
    rw [(storeRun_mono ..).2.2.2.2.2.1]; exact Nat.le_max_right _ _
  | ctrl srcs => exact Nat.le_max_right _ _
  | cmo k base len asrc ts =>
    show ws.wVcap ≤ max (srcsView ws asrc) (cohRaise ws base len ts).wVcap
    rw [cohRaise_vcap]; exact Nat.le_max_right _ _
  | _ => exact Nat.le_refl _

/-- **EVERY FULFIL IS ABOVE THE CAPTURE VIEW** (`stPre ∋ wVcap`; the EXT premises of `store`, `amoSt`, `sc`,
`cmo`). -/
theorem memStep_fulfil_gt_vcap {ts : Nat} (h : memStep img log i prom ws l (some ts) ws' prom') : ws.wVcap < ts := by
  cases h with
  | store aq rl base data asrc vsrc ts _ _ _ hext => unfold stPreA stPre at hext; omega
  | amoSt rl base data asrc vsrc ts R _ _ _ _ _ _ _ hext => unfold stPre at hext; omega
  | sc aq rl base data asrc vsrc ts R _ _ _ _ _ _ hext => unfold stPreA stPre at hext; omega
  | cmo k base len asrc ts _ _ _ hext => unfold stPre at hext; omega

/-- RULE 11: a control label raises `wVcap` to its sources' view (`memStep.ctrl`). -/
theorem memStep_ctrl_vcap {srcs : List Dsrc} (h : memStep img log i prom ws (LCtrl srcs) ots ws' prom') :
    srcsView ws srcs ≤ ws'.wVcap := by
  cases h with
  | ctrl srcs => exact Nat.le_max_left _ _

/-- Only `LRegW r _` writes register view `r` (`memStep.regW`). -/
theorem memStep_regv_keep {r : Nat} (hl : ∀ s, l ≠ LRegW r s) (h : memStep img log i prom ws l ots ws' prom') :
    regv ws' r = regv ws r := by
  have hR : ∀ {ws1 : PState}, ws1.wRegv = ws.wRegv → regv ws1 r = regv ws r := fun e => by unfold regv; rw [e]
  cases h with
  | load aq rl base tvs asrc _ vi _ => exact hR (loadRunV_regv ws aq rl (srcsView ws asrc) vi base tvs)
  | store aq rl base data asrc vsrc ts =>
    exact hR (storeRun_mono ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) base
      data.length ts).1
  | amoLd aq base tvs asrc _ vi _ => exact hR (loadRunV_regv ws aq false (srcsView ws asrc) vi base tvs)
  | amoSt rl base data asrc vsrc ts R => exact hR (storeRun_mono ws rl (srcsView ws asrc) ts base data.length ts).1
  | lr aq rl base tvs asrc _ vi _ => exact hR (loadRunV_regv ws aq rl (srcsView ws asrc) vi base tvs)
  | sc aq rl base data asrc vsrc ts R => exact hR (storeRun_mono ws rl (srcsView ws asrc) ts base data.length ts).1
  | cmo k base len asrc ts => exact hR (cohRaise_regv ws base len ts)
  | regW rd srcs =>
    have hne : rd ≠ r := fun e => hl srcs (by rw [e])
    show (get? (insert ws.wRegv rd (srcsView ws srcs)) r).getD 0 = (get? ws.wRegv r).getD 0
    rw [lookupInsertNe hne]
  | _ => rfl

/-- `LRegW r srcs` sets register view `r` to its sources' view (`memStep.regW`). -/
theorem memStep_regW {r : Nat} {srcs : List Dsrc} (h : memStep img log i prom ws (LRegW r srcs) ots ws' prom') :
    regv ws' r = srcsView ws srcs := by
  cases h with
  | regW r srcs =>
    show (get? (insert ws.wRegv r (srcsView ws srcs)) r).getD 0 = srcsView ws srcs
    rw [lookupInsert]; rfl

/-- `wLdv` never decreases except at `LInstr` (`memStep.instr` resets it). -/
theorem memStep_ldv_mono (hl : l ≠ LInstr) (h : memStep img log i prom ws l ots ws' prom') : ws.wLdv ≤ ws'.wLdv := by
  cases h with
  | load aq rl base tvs asrc _ vi _ => exact loadRunV_ldv ..
  | store aq rl base data asrc vsrc ts =>
    show ws.wLdv ≤ (storeRun ws rl (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) base
      data.length ts).wLdv
    rw [(storeRun_mono ..).2.2.2.2.2.2.2.1]; exact Nat.le_refl _
  | amoLd aq base tvs asrc _ vi _ => exact loadRunV_ldv ws aq false (srcsView ws asrc) vi base tvs
  | amoSt rl base data asrc vsrc ts R =>
    show ws.wLdv ≤ max (storeRun ws rl (srcsView ws asrc) ts base data.length ts).wLdv ts
    rw [(storeRun_mono ..).2.2.2.2.2.2.2.1]; exact Nat.le_max_left _ _
  | lr aq rl base tvs asrc _ vi _ => exact loadRunV_ldv ws aq rl (srcsView ws asrc) vi base tvs
  | sc aq rl base data asrc vsrc ts R =>
    show ws.wLdv ≤ max (storeRun ws rl (srcsView ws asrc) ts base data.length ts).wLdv ts
    rw [(storeRun_mono ..).2.2.2.2.2.2.2.1]; exact Nat.le_max_left _ _
  | cmo k base len asrc ts =>
    show ws.wLdv ≤ (cohRaise ws base len ts).wLdv
    rw [cohRaise_ldv]; exact Nat.le_refl _
  | instr => exact absurd rfl hl
  | _ => exact Nat.le_refl _

/-- A step with no write label fulfils nothing and keeps the forward bank. -/
theorem memStep_nowrite (hl : labelWrite l = none) (h : memStep img log i prom ws l ots ws' prom') :
    ots = none ∧ ws'.wFwd = ws.wFwd := by
  cases h with
  | load aq rl base tvs asrc _ vi _ => exact ⟨rfl, loadRunV_fwd ..⟩
  | amoLd aq base tvs asrc _ vi _ => exact ⟨rfl, loadRunV_fwd ws aq false (srcsView ws asrc) vi base tvs⟩
  | lr aq rl base tvs asrc _ vi _ => exact ⟨rfl, loadRunV_fwd ws aq rl (srcsView ws asrc) vi base tvs⟩
  | store => cases hl
  | amoSt => cases hl
  | sc => cases hl
  | cmo => cases hl
  | _ => exact ⟨rfl, rfl⟩

/-- **A PLAIN LOAD FROM AN EMPTY FORWARD BANK**: admissible at its pre-view, its cited view `vi`; every answered byte,
`vi` and the pre-view itself are below the post's `wLdv`; every byte is below the post's `wVrOld` (`loadRunV` folds
at `max (ldPre …) vi`; `loadByte`; `fwdView_empty`).  The last conjunct lets one rule-11 cut on the second load
bound a first load ordered before it by a fence. -/
theorem memStep_load_facts {aq rl : Bool} {b : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc}
    (hf : ws.wFwd = ∅) (hne : tvs ≠ []) (h : memStep img log i prom ws (LLoad aq rl b tvs asrc) ots ws' prom') :
    ots = none ∧ ∃ vi, loadOk img log ws (ldPre ws aq rl (srcsView ws asrc)) b tvs ∧
      invalCite log ws (ldPre ws aq rl (srcsView ws asrc)) vi b tvs ∧
      (∀ p ∈ tvs, p.1 ≤ ws'.wLdv ∧ p.1 ≤ ws'.wVrOld) ∧ vi ≤ ws'.wLdv ∧
      ldPre ws aq rl (srcsView ws asrc) ≤ ws'.wLdv := by
  cases h with
  | load aq rl b tvs asrc hok vi hci =>
    have hge := loadBytes_ge aq (max (ldPre ws aq rl (srcsView ws asrc)) vi) ws b tvs hf
    have e1 : (loadRunV ws aq rl (srcsView ws asrc) vi b tvs).wLdv =
        (loadBytes aq (max (ldPre ws aq rl (srcsView ws asrc)) vi) ws b tvs).wLdv := rfl
    have e2 : (loadRunV ws aq rl (srcsView ws asrc) vi b tvs).wVrOld =
        (loadBytes aq (max (ldPre ws aq rl (srcsView ws asrc)) vi) ws b tvs).wVrOld := rfl
    obtain ⟨p0, hp0⟩ : ∃ p, p ∈ tvs := by
      cases tvs with
      | nil => exact absurd rfl hne
      | cons p r => exact ⟨p, List.mem_cons_self ..⟩
    have h0 := (hge p0 hp0).1
    rw [← e1, ← e2] at hge
    rw [← e1] at h0
    refine ⟨rfl, vi, hok, hci, fun p hp => ?_, by omega, by omega⟩
    obtain ⟨t1, t2⟩ := hge p hp
    exact ⟨by omega, by omega⟩

end arms

/-! ## 3. Solo runs -/

section solo

variable {P : Type} {pst : P → Unit → PLabel → P → Unit → Prop} {img : Image} {M : List PMsg} {i : Nat}

/-- Every fulfil of a solo run is above the capture view at its start. -/
theorem solo_fulfil_gt_vcap {x y : P × PState × GSet Nat} {tr : Trace} (h : soloSteps pst img M i x tr y) :
    ∀ e ∈ tr, ∀ ts, e.2 = some ts → x.2.1.wVcap < ts := by
  induction h with
  | refl => intro e he; cases he
  | step x l o p' ws' prom' tr y _ hm _ ih =>
    intro e he ts hts
    rcases List.mem_cons.1 he with rfl | he
    · simp only at hts; subst hts; exact memStep_fulfil_gt_vcap hm
    · exact Nat.lt_of_le_of_lt (memStep_vcap_mono hm) (ih e he ts hts)

/-- A solo run with no write label fulfils nothing and keeps the forward bank. -/
theorem solo_nowrite {x y : P × PState × GSet Nat} {tr : Trace} (h : soloSteps pst img M i x tr y)
    (hw : ∀ e ∈ tr, labelWrite e.1 = none) : (∀ e ∈ tr, e.2 = none) ∧ y.2.1.wFwd = x.2.1.wFwd := by
  induction h with
  | refl => exact ⟨fun e he => (by cases he), rfl⟩
  | step x l o p' ws' prom' tr y _ hm _ ih =>
    obtain ⟨h1, h2⟩ := memStep_nowrite (hw _ (List.mem_cons_self ..)) hm
    obtain ⟨k1, k2⟩ := ih (fun e he => hw e (List.mem_cons_of_mem _ he))
    refine ⟨fun e he => ?_, k2.trans h2⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact k1 e he

/-- `wLdv` never decreases along a solo run with no `LInstr`. -/
theorem solo_ldv_mono {x y : P × PState × GSet Nat} {tr : Trace} (h : soloSteps pst img M i x tr y)
    (hl : ∀ e ∈ tr, e.1 ≠ LInstr) : x.2.1.wLdv ≤ y.2.1.wLdv := by
  induction h with
  | refl => exact Nat.le_refl _
  | step x l o p' ws' prom' tr y _ hm _ ih =>
    exact Nat.le_trans (memStep_ldv_mono (hl _ (List.mem_cons_self ..)) hm)
      (ih (fun e he => hl e (List.mem_cons_of_mem _ he)))

/-- Register view `r` is unchanged along a solo run with no `LRegW r _`. -/
theorem solo_regv_keep {x y : P × PState × GSet Nat} {tr : Trace} {r : Nat} (h : soloSteps pst img M i x tr y)
    (hl : ∀ e ∈ tr, ∀ s, e.1 ≠ LRegW r s) : regv y.2.1 r = regv x.2.1 r := by
  induction h with
  | refl => rfl
  | step x l o p' ws' prom' tr y _ hm _ ih =>
    exact (ih (fun e he => hl e (List.mem_cons_of_mem _ he))).trans
      (memStep_regv_keep (hl _ (List.mem_cons_self ..)) hm)

/-- **RULE 11 ON A LOAD'S RESULT** (`DLdRes` → `LRegW r` → `LCtrl` reading `r`): every later fulfil is above the
load-result view at the start.  The cut entries carry ANY `o1`/`o2` (a register write and a control label fulfil
nothing). -/
theorem solo_ctrl_ldv {x y : P × PState × GSet Nat} {B C D : Trace} {r : Nat} {srcs : List Dsrc} {o1 o2 : Option Nat}
    (h : soloSteps pst img M i x (B ++ (LRegW r [.DLdRes], o1) :: C ++ (LCtrl srcs, o2) :: D) y)
    (hB : ∀ e ∈ B, e.1 ≠ LInstr) (hC : ∀ e ∈ C, ∀ s, e.1 ≠ LRegW r s) (hr : .DReg r ∈ srcs) :
    ∀ e ∈ D, ∀ ts, e.2 = some ts → x.2.1.wLdv < ts := by
  rw [List.append_assoc, List.cons_append] at h
  obtain ⟨z1, h1, h2⟩ := solo_split h
  cases h2 with
  | step _ _ _ p1 ws1 prom1 _ _ _ hm1 h3 =>
  obtain ⟨z2, h4, h5⟩ := solo_split h3
  cases h5 with
  | step _ _ _ p3 ws3 prom3 _ _ _ hm3 h6 =>
  have k1 := solo_ldv_mono h1 hB
  have k2 : regv ws1 r = srcsView z1.2.1 [.DLdRes] := memStep_regW hm1
  have k3 : regv z2.2.1 r = regv ws1 r := solo_regv_keep h4 hC
  have k4 : dsrcView z2.2.1 (.DReg r) ≤ srcsView z2.2.1 srcs := srcsView_ge hr
  have k5 := memStep_ctrl_vcap hm3
  have k6 := solo_fulfil_gt_vcap h6
  have e2 : srcsView z1.2.1 [.DLdRes] = max z1.2.1.wLdv 0 := rfl
  have e4 : dsrcView z2.2.1 (.DReg r) = regv z2.2.1 r := rfl
  intro e he ts hts
  have k7 : ws3.wVcap < ts := k6 e he ts hts
  omega

/-- **A FENCE r,·r** (`fencePost`): the load floor after it is above the read view before it.  Any `o` (a fence
fulfils nothing). -/
theorem solo_fence_r {x y : P × PState × GSet Nat} {B C : Trace} {pw sw : Bool} {o : Option Nat}
    (h : soloSteps pst img M i x (B ++ (LFence true pw true sw, o) :: C) y) : x.2.1.wVrOld ≤ y.2.1.wVrNew := by
  obtain ⟨z, h1, h2⟩ := solo_split h
  cases h2 with
  | step _ _ _ p' ws' prom' _ _ _ hm h3 =>
  obtain ⟨k1, -, -, -⟩ := (solo_vle h1).1
  obtain ⟨-, -, k3, -⟩ := (solo_vle h3).1
  cases hm with
  | fence =>
    have k2 : z.2.1.wVrOld ≤ (fencePost z.2.1 true pw true sw).wVrNew := by
      show z.2.1.wVrOld ≤ max z.2.1.wVrNew (max z.2.1.wVrOld (if pw then z.2.1.wVwOld else 0))
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have k3' : (fencePost z.2.1 true pw true sw).wVrNew ≤ y.2.1.wVrNew := k3
    exact Nat.le_trans k1 (Nat.le_trans k2 k3')

end solo

/-- A fulfilled plain store's message is its label's (`memStep.store`; `validRun_soloD`; `solo_at`). -/
theorem validRun_store_msg {Pp D : Type} {pstep : Pp → D → PLabel → Pp → D → Prop} {img : Image} {d0 : D}
    {ps : List Pp} {M : List PMsg} {run : PFRun Pp D} (hv : validRun pstep img d0 ps M run) {h : Nat}
    {aq rl : Bool} {a : Int} {d : List (BitVec 8)} {asrc vsrc : List Dsrc} {ts : Nat}
    (he : (LStore aq rl a d asrc vsrc, some ts) ∈ run.trace h) : M[ts - 1]? = some ⟨a, d, some h, stClass rl⟩ := by
  unfold PFRun.trace at he
  cases hp : ps[h]? with
  | none => rw [validRun_traceNone hv.1 hp] at he; cases he
  | some p =>
    obtain ⟨_, _, _, _, hs⟩ := validRun_soloD hv.1 h p hp
    rw [hv.2] at hs
    obtain ⟨_, _, z, ⟨_, ws', pr'⟩, _, _, hm, _⟩ := solo_at hs he
    have hm' : memStep img M h z.2.2 z.2.1 (LStore aq rl a d asrc vsrc) (some ts) ws' pr' := hm
    cases hm' with
    | store _ _ _ _ _ _ _ _ hmsg => exact hmsg

end Weak.Walk
