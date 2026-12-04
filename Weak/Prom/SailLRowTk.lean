/-
Weak/Prom: **THE SHARED ROW TOOLKIT** (the fix pass after lane F's review, finding "oneconstruct-5"): the small
machine and program facts that the row files SailLRowCo (lane D1b), SailLRowD (lane D2), SailLRowA (lane D3) and
SailLRowH (lane H) had each stated for themselves, now stated ONCE (the copies were verbatim; lane H's header named
lane D1b's §1 and lane D2's §1b as their sources).
* The coherence floor through the posts: `coh_qpost`, `coh_qWs`, `coh_fr`; a store (`coh_stPost`) and a load
  (`coh_ldPost`) raise it at their byte 0; `cohBelow_b0`.
* The register views through the posts: `alu_regv` (an ALU instruction's post), `regv_fr`, `srcsView_reg1`,
  `srcsView_reg2`.
* Instruction `k` of a hart's program: `code_k`, `enc_k`.
The larger toolkit copies (the line covers with an AMO arm of SailLRowA/SailLRowH, the adequacy wrappers
`Hart.adeq_row`/`RowA.adeqA`/`RowH.adeqW`, the two `LowSt`s, `Hart.hartS`/`Co.hart_S`) differ in formulation and are
U-final.md §8's follow-ups.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLRowKit
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum)
open Weak.Prom
open Weak.Prom.PF (Trace PEv PFRun PFRun.trace q2 q2_cases qWW qRR qWR qLW qS isSt isLd src0 tsOf noCmo)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree)
open Weak.Prom.SailS0b (wrX ixL mPin)
open Weak.Prom.SailK (KAddr KPre memA stBytes cycW ProgCover Cover WalkC walkC_of_KStepP kstepI_sound KSide
  jSelf_classP NoErrFP noErrFP_of_cover noErrF_of_P)
open Weak.Prom.Prog (SProg enc codeBase locX file_pc file_gpr file_agree start_get)
open Weak.Prom.Prog.Asm (X)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The coherence floor through the posts (lane D1b's §1, the deleted CoreLitH/CoreLitCo) -/

theorem coh_qpost (ws : PState) (l : PLabel) (a : Int) : coh (qpost ws l) a = coh ws a := by
  cases l <;> rfl

theorem coh_qWs : ∀ (ws : PState) (ls : List PLabel) (a : Int), coh (qWs ws ls) a = coh ws a
  | _, [], _ => rfl
  | ws, l :: ls, a => (coh_qWs (qpost ws l) ls a).trans (coh_qpost ws l a)

theorem coh_fr (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) (a : Int) :
    coh (fr ws pc tvs vf) a = coh ws a := rfl

/-- A store raises the coherence floor of its byte 0 to its timestamp. -/
theorem coh_stPost (ws : PState) (a : Int) {n : Nat} (hn : 0 < n) (asr vsr : List Dsrc) (ts : Nat) :
    ts ≤ coh (stPost ws a n asr vsr ts) a := by
  unfold stPost
  rw [PF.acqPost_false]
  have := (PF.storeRun_mono ws false (srcsView ws asr) (max (srcsView ws asr) (srcsView ws vsr)) a n
    ts).2.2.2.2.2.2.2.2.2.2.1 0 hn
  simpa using this

/-- A load raises the coherence floor of its byte 0 to the byte's source. -/
theorem coh_ldPost (ws : PState) (a : Int) (t : Nat) (v : BitVec 8) (r : List (Nat × BitVec 8)) (asr : List Dsrc)
    (vi : Nat) : t ≤ coh (ldPost ws a ((t, v) :: r) asr vi) a := by
  have e : coh (ldPost ws a ((t, v) :: r) asr vi) a = coh (loadBytes false
      (max (ldPre ws false false (srcsView ws asr)) vi)
      (loadByte ws false (max (ldPre ws false false (srcsView ws asr)) vi) a t) (a + 1) r) a := rfl
  rw [e]
  refine Nat.le_trans ?_ ((PF.loadBytes_mono false _ _ (a + 1) r).2.2.2.2.2.2.2.2.2.2.1 a)
  show t ≤ coh { ws with wCoh := insert ws.wCoh a (max (coh ws a)
    (max (max (max (ldPre ws false false (srcsView ws asr)) vi) (fwdView ws false a t)) t)) } a
  rw [PF.coh_insert_self]
  omega

/-- COH of a store's byte 0 (CoreKitV `cohBelow_b0`). -/
theorem cohBelow_b0 {ws : PState} {base : Int} {n ts : Nat} (h : cohBelow ws base n ts) (hn : 0 < n) :
    coh ws base < ts := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h.1

/-! ## 2. Register views through the posts (lane D2's §1b) -/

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

/-! ## 3. Instruction `k` of a hart's program -/

theorem code_k {P : SProg} {h : Nat} {is : List instruction} (hprog : P.prog h = is) {k : Nat} {i : instruction}
    (hk : is[k]? = some i) : (P.code h)[k]? = some i := by
  rw [SProg.code, hprog, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk

theorem enc_k {P : SProg} (hP : P.wf) {h k : Nat} {i : instruction} (hk : (P.code h)[k]? = some i) :
    ∃ w, enc i = some w :=
  Option.isSome_iff_exists.1 (hP.enc h i (List.mem_of_getElem? hk))

end Weak.Prom.SailL
