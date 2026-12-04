/-
Weak/Prom: **THE EXCLUSIVE RULES** (plan of record rev 2 §1.6 "Rules"/"Leaves", §2 lane D0b): LR, SC with the end
of an SC, the split AMO, over the base logic (SailLLogic, the emission `pstepV2` at the model's own reservation
predicate) and the kit's exclusive classes (SailKLr `lr_class`, SailKSc `sc_class`, SailKAmo `amo_class`; each the
fixed-hook instance of its `_classP`, which holds at every reservation predicate `P`).
* §1 the machine's exclusive arms at the instruction's front state: `LrOk`/`lrPost` (`memStep.lr`), `ScOk`/`scPost`
  (`memStep.sc`), the failure answer and the end of an SC (`memStep.scFail`), `AmoOk`/`amoRdPost`/`amoStPost`
  (`memStep.amoLd` then `memStep.amoSt` on its post: THE AMO is the split pair), `ScRes` (the SC's memory outcome
  at its gate `b` and SC outcome `sc`); their inversions `memStep_lr`, `memStep_sc`, `memStep_exFail`,
  `memStep_amo`.
* §2 the cuts: `cls_cut0` (no memory template: the SC without a reservation match), `cls_cut2` (two memory templates:
  the AMO's read and write halves).
* §3 the rules: `wp_bndSC` (THE END OF AN SC: at `ScEnd` the only step is the end-of-SC `LExFail`, inverting
  `bndStepP` through `pstepV2P_bndSC` (A1b) / `pstepV2_scBnd` (A4); then the boundary is clean), `wp_Klr` (fetch,
  `LCtrl []`, the LR, its register write: SailLRules' `wp_Krd` at `LExLoad`), `wp_Ksc` (the SC class's shape over
  `wp_KG`: end channel, templates and
  `rd` following the SC outcome), `wp_Kamo` (fetch, `LCtrl []`, the AMO read, the AMO write, the register write).
* §4 the leaves over `enc i = some w`: `wp_lr`, `wp_sc` (the class, then the end of the SC: its continuation is at a
  clean boundary), `wp_amo` (every operation but `amocas`).
* §5 the view facts: `qWs_res` (an LR's reservation survives deterministic labels), `scOk_lt`, `scPost_ts`,
  `amoStPost_ts` (the AMO's single op at its write timestamp: the result view, `vrOld`, `vwOld`, the acquire floors),
  `amoOk_lt` (its EXT, rule 6 for a release write), `amoOk_src0` (the read below the write).
* §6 the glue at run level over `memEvS` (CoreLitA/CoreLitBase/CoreLitPI ported to the split pair): the patterns
  `qAW`, `qSA`, `qAR`, `qLS`, `qPI` with their writer lemmas, and `amoW_glue` (rows 11b/28/28c), `amoRel_glue`
  (rows 10/11), `lrsc_contra` (lbLrsc), `pi_writer` (parInc).
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates).
-/
import Weak.Prom.SailLRowKit
import Weak.Prom.SailKLr
import Weak.Prom.SailKSc
import Weak.Prom.SailKAmo

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open LeanRV64D.Functions (xv6_resv_matches)
open Weak (Image Dsrc paZ dsrcOfNum)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Weak.Prom.HL (bndClean)
open Weak.Prom.SailS0 (Tm LAns fetchTm tickTm wordOf okL pfxL nsl okL_split)
open Weak.Prom.SailS0b (ixL ixG wrX)
open Weak.Prom.Prog (enc)
open Weak.Prom.SailK (KStep KStepX KPre KAddr ScEnd scLab scEx scTm scSrcs scVal lrTm amoTm ixA amoData ldVal
  stBytes lr_class sc_class amo_class pstepV2_scBnd)
open LeanRV64D (amoop)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The machine's exclusive arms -/

/-- An LR's (or an AMO read's, `rl = false`) facts at its pre-state (`memStep.lr`/`memStep.amoLd`). -/
def LrOk (w : HW) (ws : PState) (aq rl : Bool) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc)
    (vi : Nat) : Prop :=
  loadOk w.img w.M ws (ldPre ws aq rl (srcsView ws asrc)) a tvs ∧
    invalCite w.M ws (ldPre ws aq rl (srcsView ws asrc)) vi a tvs

/-- An LR's post (`memStep.lr`): the load's, and the reservation of its bytes at its read view (M16, M5). -/
def lrPost (ws : PState) (aq rl : Bool) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) :
    PState :=
  { loadRunV ws aq rl (srcsView ws asrc) vi a tvs with
    wRes := some ⟨a, tvs.map Prod.fst, readViewV ws aq rl (srcsView ws asrc) vi a tvs⟩ }

/-- A successful SC's facts at its pre-state (`memStep.sc`): a reservation, the exclusive message, atomicity on the
LR's bytes, the LR's sources below, COH, EXT (with the reservation's view, rule 8). -/
def ScOk (w : HW) (ws : PState) (aq rl : Bool) (a : Int) (dat : List (BitVec 8)) (asrc vsrc : List Dsrc)
    (ts : Nat) : Prop :=
  ∃ R : PResv, ws.wRes = some R ∧ w.M[ts - 1]? = some ⟨a, dat, some w.h, .excl⟩ ∧
    exclOk w.M w.h R.rvBase R.rvTs ts ∧ (∀ t ∈ R.rvTs, t < ts) ∧ cohBelow ws a dat.length ts ∧
    max (stPreA ws aq rl (srcsView ws asrc) (srcsView ws vsrc)) R.rvView < ts

/-- A successful SC's post (`memStep.sc`): the exclusive forward view `ts`, the success register's view `⊔= ts`
(M4), the reservation cleared. -/
def scPost (ws : PState) (aq rl : Bool) (a : Int) (n : Nat) (asrc : List Dsrc) (ts : Nat) : PState :=
  { acqPost (storeRun ws rl (srcsView ws asrc) ts a n ts) aq ts with
    wLdv := max (storeRun ws rl (srcsView ws asrc) ts a n ts).wLdv ts, wRes := none }

/-- An AMO read half's post (`memStep.amoLd`): the load's, and the AMO slot. -/
def amoRdPost (ws : PState) (aq : Bool) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) :
    PState :=
  { loadRunV ws aq false (srcsView ws asrc) vi a tvs with wRmw := some ⟨a, tvs.map Prod.fst, aq⟩ }

/-- **THE AMO's FACTS** (the split pair, M10): the read half's at the pre-state, the write half's at the post-read
state: the exclusive message of the read's width, atomicity on the read's bytes (`exclOk`), COH, EXT. -/
def AmoOk (w : HW) (ws : PState) (aq rl : Bool) (a : Int) (tvs : List (Nat × BitVec 8)) (dat : List (BitVec 8))
    (asrc vsrc : List Dsrc) (vi ts : Nat) : Prop :=
  LrOk w ws aq false a tvs asrc vi ∧ tvs.length = dat.length ∧ w.M[ts - 1]? = some ⟨a, dat, some w.h, .excl⟩ ∧
    exclOk w.M w.h a (tvs.map Prod.fst) ts ∧ cohBelow (amoRdPost ws aq a tvs asrc vi) a dat.length ts ∧
    stPre (amoRdPost ws aq a tvs asrc vi) rl (srcsView (amoRdPost ws aq a tvs asrc vi) asrc)
      (srcsView (amoRdPost ws aq a tvs asrc vi) vsrc) < ts

/-- An AMO write half's post (`memStep.amoSt`): the single op at `ts` (`amoPost`, the READ half's aq), the slot
consumed. -/
def amoStPost (ws1 : PState) (aq rl : Bool) (a : Int) (n : Nat) (asrc : List Dsrc) (ts : Nat) : PState :=
  { amoPost (storeRun ws1 rl (srcsView ws1 asrc) ts a n ts) aq ts with wRmw := none }

/-- **THE SC's MEMORY OUTCOME** at its gate `b` (the reservation match) and SC outcome `sc`, from the front's state
`ws0`: its memory entries `ev` and post `ws1`.  No match: nothing; a match and `sc`: the successful exclusive write
(`ScOk`, `scPost`); a match and `¬ sc`: the failure answer `LExFail` (the reservation cleared). -/
def ScRes (w : HW) (ws0 : PState) (b sc : Bool) (a : Int) (dat : List (BitVec 8)) (asrc vsrc : List Dsrc)
    (ev : Trace) (ws1 : PState) : Prop :=
  (b = false ∧ ev = [] ∧ ws1 = ws0) ∨
  (b = true ∧ sc = false ∧ ev = [(LExFail, none)] ∧ ws1 = { ws0 with wRes := none }) ∨
  (b = true ∧ sc = true ∧ ∃ ts, ScOk w ws0 false false a dat asrc vsrc ts ∧
    ev = [(LExStore false false a dat asrc vsrc, some ts)] ∧ ws1 = scPost ws0 false false a dat.length asrc ts)

section inv
variable {img : Image} {M : List PMsg} {h : Nat} {pr pr' : GSet Nat} {ws ws' : PState} {o : Option Nat}

theorem memStep_lr {aq rl : Bool} {a : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc}
    (hm : memStep img M h pr ws (LExLoad aq rl a tvs asrc) o ws' pr') :
    o = none ∧ ∃ vi, LrOk ⟨img, M, h⟩ ws aq rl a tvs asrc vi ∧ ws' = lrPost ws aq rl a tvs asrc vi := by
  cases hm with
  | lr _ _ _ _ _ hl vi hci => exact ⟨rfl, vi, ⟨hl, hci⟩, rfl⟩

theorem memStep_sc {aq rl : Bool} {a : Int} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc}
    (hm : memStep img M h pr ws (LExStore aq rl a dat asrc vsrc) o ws' pr') :
    ∃ ts, o = some ts ∧ ScOk ⟨img, M, h⟩ ws aq rl a dat asrc vsrc ts ∧
      ws' = scPost ws aq rl a dat.length asrc ts := by
  cases hm with
  | sc _ _ _ _ _ _ ts R hR _ hM hex hlt hcoh hext => exact ⟨ts, rfl, ⟨R, hR, hM, hex, hlt, hcoh, hext⟩, rfl⟩

theorem memStep_exFail (hm : memStep img M h pr ws LExFail o ws' pr') :
    o = none ∧ ws' = { ws with wRes := none } := by
  cases hm with
  | scFail => exact ⟨rfl, rfl⟩

theorem memStep_amoLd {aq : Bool} {a : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc}
    (hm : memStep img M h pr ws (LAmoLd aq a tvs asrc) o ws' pr') :
    o = none ∧ ∃ vi, LrOk ⟨img, M, h⟩ ws aq false a tvs asrc vi ∧ ws' = amoRdPost ws aq a tvs asrc vi := by
  cases hm with
  | amoLd _ _ _ _ hl vi hci => exact ⟨rfl, vi, ⟨hl, hci⟩, rfl⟩

/-- **THE SPLIT AMO PAIR**: the read half at `ws`, then the write half at its post, is the AMO (`AmoOk`). -/
theorem memStep_amo {pr1 pr1' : GSet Nat} {ws1 : PState} {o1 : Option Nat} {aq rl : Bool} {a : Int}
    {tvs : List (Nat × BitVec 8)} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc}
    (h1 : memStep img M h pr ws (LAmoLd aq a tvs asrc) o1 ws1 pr1)
    (h2 : memStep img M h pr1' ws1 (LAmoSt rl a dat asrc vsrc) o ws' pr') :
    o1 = none ∧ ∃ vi ts, o = some ts ∧ AmoOk ⟨img, M, h⟩ ws aq rl a tvs dat asrc vsrc vi ts ∧
      ws1 = amoRdPost ws aq a tvs asrc vi ∧ ws' = amoStPost ws1 aq rl a dat.length asrc ts := by
  cases h1 with
  | amoLd _ _ _ _ hl vi hci =>
    cases h2 with
    | amoSt _ _ _ _ _ ts R hR hb hlen _ hM hex hcoh hext =>
      cases hR
      refine ⟨rfl, vi, ts, rfl, ⟨⟨hl, hci⟩, by simpa using hlen, hM, hex, hcoh, hext⟩, rfl, rfl⟩

end inv

/-! ## 2. Cuts -/

section cut
variable {img : Image} {M : List PMsg} {h : Nat}

theorem pfxL_len : ∀ {ts : List Tm} {ls : List PLabel}, pfxL ts ls → ls.length ≤ ts.length
  | _, [], _ => Nat.zero_le _
  | _ :: _, _ :: _, h => Nat.succ_le_succ (pfxL_len h.2)
  | [], _ :: _, h => h.elim

/-- THE CUT of a class with no memory template after the front: no memory entry; a complete run ends at `qWs` of
the front's state. -/
theorem cls_cut0 {ws ws' : PState} {tr : Trace} {pc : Int} {wd : BitVec 32} {Lq : List PLabel}
    (hLq : ∀ l ∈ Lq, qdet l = true) (hp : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ Lq.map Tm.lab) (nsl tr))
    (hr : mrun img M h (qpost ws LInstr) tr ws') :
    memEvS tr = [] ∧ (okL ([fetchTm pc wd, .lab (LCtrl [])] ++ Lq.map Tm.lab) (nsl tr) →
      ∃ tvs vf, ws' = qWs (fr ws pc tvs vf) Lq) := by
  refine ⟨?_, fun hok => ?_⟩
  · rcases pfxL_split hp with h1 | ⟨ls1, ls2, hn, hok1, hp2⟩
    · exact front_pfx h1
    obtain ⟨tr1, tr2, rfl, e1, e2⟩ := nsl_cut hn
    obtain ⟨wsm, hr1, -⟩ := mrun_split hr
    rw [← e1] at hok1
    obtain ⟨_, _, _, hev1⟩ := front_run hok1 hr1
    have h2 : memEvS tr2 = [] := memEvS_nil fun l hl => qdet_mem (hLq _ (pfxL_labs hp2 l (e2 ▸ hl)))
    rw [memEvS_append, hev1, h2]; rfl
  · obtain ⟨ls1, ls2, hn, hok1, hok2⟩ := okL_split hok
    obtain ⟨tr1, tr2, rfl, e1, e2⟩ := nsl_cut hn
    obtain ⟨wsm, hr1, hr2⟩ := mrun_split hr
    rw [← e1] at hok1
    obtain ⟨tvs, vf, rfl, _⟩ := front_run hok1 hr1
    exact ⟨tvs, vf, (mrun_qdetL hr2 (e2.trans (okL_labs hok2)) hLq).1⟩

/-- THE CUT of a class with TWO memory templates after the front (the AMO's halves): no memory entry, the first
only (never a complete run), or both, each a memory step, the second from the first's post. -/
theorem cls_cut2 {ws ws' : PState} {tr : Trace} {pc : Int} {wd : BitVec 32} {T1 T2 : Tm} {Lq : List PLabel}
    (hT1 : ∀ l, T1.ok l → isMemL l = true) (hT2 : ∀ l, T2.ok l → isMemL l = true)
    (hLq : ∀ l ∈ Lq, qdet l = true)
    (hp : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ T1 :: T2 :: Lq.map Tm.lab) (nsl tr))
    (hr : mrun img M h (qpost ws LInstr) tr ws') :
    memEvS tr = [] ∨
    (∃ tvs vf l1 o1 pr1 pr1' ws1, T1.ok l1 ∧ memStep img M h pr1 (fr ws pc tvs vf) l1 o1 ws1 pr1' ∧
      memEvS tr = [(l1, o1)] ∧ (nsl tr).length ≤ 3) ∨
    ∃ tvs vf l1 o1 pr1 pr1' ws1 l2 o2 pr2 pr2' ws2 ls, T1.ok l1 ∧ T2.ok l2 ∧
      memStep img M h pr1 (fr ws pc tvs vf) l1 o1 ws1 pr1' ∧ memStep img M h pr2 ws1 l2 o2 ws2 pr2' ∧
      ws' = qWs ws2 ls ∧ memEvS tr = [(l1, o1), (l2, o2)] ∧
      (okL ([fetchTm pc wd, .lab (LCtrl [])] ++ T1 :: T2 :: Lq.map Tm.lab) (nsl tr) → ls = Lq) := by
  have hp' : pfxL (([fetchTm pc wd, .lab (LCtrl [])] ++ [T1]) ++ T2 :: Lq.map Tm.lab) (nsl tr) := by
    rw [List.append_assoc]; exact hp
  rcases pfxL_split hp' with h1 | ⟨ls1, ls2, hn, hok1, hp2⟩
  · have hlen := pfxL_len h1
    rcases cls_cut (Lq := []) hT1 (fun _ h => by cases h) h1 hr with h0 |
      ⟨tvs, vf, l, o, pr, pr', ws1, _, hT, hm, _, hev, _⟩
    · exact .inl h0
    · exact .inr (.inl ⟨tvs, vf, l, o, pr, pr', ws1, hT, hm, hev, by simpa using hlen⟩)
  obtain ⟨tr1, tr2, rfl, e1, e2⟩ := nsl_cut hn
  obtain ⟨wsm, hr1, hr2⟩ := mrun_split hr
  rw [← e1] at hok1
  rcases cls_cut (Lq := []) hT1 (fun _ h => by cases h) (SailS0.okL_pfxL hok1) hr1 with h0 |
    ⟨tvs, vf, l1, o1, pr1, pr1', ws1, ls0, hT, hm1, hws, hev1, hls⟩
  · exfalso
    obtain ⟨l, hl, hTl⟩ := SailS0.okL_ex hok1 T1 (by simp)
    obtain ⟨o, ho⟩ := SailS0.mem_nsl hl
    have : (l, o) ∈ memEvS tr1 := List.mem_filter.2 ⟨ho, hT1 l hTl⟩
    rw [h0] at this; cases this
  have e0 : ls0 = [] := hls hok1
  subst e0
  match ls2, hp2, e2 with
  | [], _, e2 =>
    have h2 : memEvS tr2 = [] := memEvS_nil (by rw [e2]; intro l hl; cases hl)
    refine .inr (.inl ⟨tvs, vf, l1, o1, pr1, pr1', ws1, hT, hm1, by rw [memEvS_append, hev1, h2]; rfl, ?_⟩)
    rw [nsl_append, e2, List.append_nil, okL_len hok1]; simp
  | l2 :: ls, hp2, e2 =>
    have hq : ∀ x ∈ ls, qdet x = true := fun x hx => hLq _ (pfxL_labs hp2.2 x hx)
    have hws' : wsm = ws1 := hws
    rw [hws'] at hr2
    obtain ⟨o2, pr2, pr2', ws2, hm2, hws2, hev2⟩ := mem_cut (hT2 l2 hp2.1) e2 hq hr2
    refine .inr (.inr ⟨tvs, vf, l1, o1, pr1, pr1', ws1, l2, o2, pr2, pr2', ws2, ls, hT, hp2.1, hm1, hm2, hws2,
      by rw [memEvS_append, hev1, hev2]; rfl, fun hok => ?_⟩)
    have hok' : okL (([fetchTm pc wd, .lab (LCtrl [])] ++ [T1]) ++ T2 :: Lq.map Tm.lab) (nsl (tr1 ++ tr2)) := by
      rw [List.append_assoc]; exact hok
    obtain ⟨a, b, he, h1, h2⟩ := okL_split hok'
    have := List.append_inj (he.symm.trans (by rw [nsl_append, e2])) (by rw [okL_len h1, okL_len hok1])
    rw [this.2] at h2
    exact okL_labs h2.2

/-- `rd`'s write of the SC (`scTm`'s tail), as labels. -/
def scW (rd : BitVec 5) (srcs : List Dsrc) : List PLabel := if rd = 0 then [] else [LRegW rd.toNat srcs]

theorem scW_qdet (rd : BitVec 5) (srcs : List Dsrc) : ∀ l ∈ scW rd srcs, qdet l = true := by
  unfold scW; split <;> simp [qdet]

theorem scTm_eq (pc : BitVec 64) (wd : BitVec 32) (ex : List Tm) (rd : BitVec 5) (srcs : List Dsrc) (tick : Bool) :
    scTm pc wd ex rd srcs ++ tickTm tick =
      [fetchTm (paZ pc) wd, .lab (LCtrl [])] ++ ex ++ (scW rd srcs ++ tickL tick).map Tm.lab := by
  rw [tickTm_eq]; unfold scTm scW; split <;> simp

/-- THE CUT of the SC class: a prefix run has no memory entry or the SC's memory outcome (`ScRes`); a complete run
has the outcome and ends at `qWs` of its post. -/
theorem sc_cut {w : HW} {ws ws' : PState} {tr : Trace} {pc : Int} {wd : BitVec 32} {b sc : Bool} {a v : BitVec 64}
    {n : Nat} {rs2 rs1 : BitVec 5} {Lq : List PLabel} (hLq : ∀ l ∈ Lq, qdet l = true)
    (hp : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ scEx b sc a n v rs2 rs1 ++ Lq.map Tm.lab) (nsl tr))
    (hr : mrun w.img w.M w.h (qpost ws LInstr) tr ws') :
    (memEvS tr = [] ∨ ∃ tvs vf ev ws1, ScRes w (fr ws pc tvs vf) b sc (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat)
      (dsrcOfNum rs2.toNat) ev ws1 ∧ memEvS tr = ev) ∧
    (okL ([fetchTm pc wd, .lab (LCtrl [])] ++ scEx b sc a n v rs2 rs1 ++ Lq.map Tm.lab) (nsl tr) →
      ∃ tvs vf ev ws1, ScRes w (fr ws pc tvs vf) b sc (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat)
        (dsrcOfNum rs2.toNat) ev ws1 ∧ memEvS tr = ev ∧ ws' = qWs ws1 Lq) := by
  cases b
  · have hp' : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ Lq.map Tm.lab) (nsl tr) := hp
    obtain ⟨h0, hok⟩ := cls_cut0 hLq hp' hr
    refine ⟨.inl h0, fun hc => ?_⟩
    obtain ⟨tvs, vf, rfl⟩ := hok hc
    exact ⟨tvs, vf, [], _, .inl ⟨rfl, rfl, rfl⟩, h0, rfl⟩
  · have hT : ∀ l, Tm.ok (.lab (scLab sc a n v rs2 rs1)) l → isMemL l = true := fun l hl => by
      cases hl; cases sc <;> rfl
    have key : ∀ tvs vf l o pr pr' ws1, Tm.ok (.lab (scLab sc a n v rs2 rs1)) l →
        memStep w.img w.M w.h pr (fr ws pc tvs vf) l o ws1 pr' →
        ScRes w (fr ws pc tvs vf) true sc (paZ a) (stBytes n v) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat)
          [(l, o)] ws1 := by
      intro tvs vf l o pr pr' ws1 hTl hm
      cases hTl
      cases sc
      · obtain ⟨rfl, rfl⟩ := memStep_exFail hm; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
      · obtain ⟨ts, rfl, hsc, rfl⟩ := memStep_sc hm; exact .inr (.inr ⟨rfl, rfl, ts, hsc, rfl, rfl⟩)
    have hp' : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ .lab (scLab sc a n v rs2 rs1) :: Lq.map Tm.lab) (nsl tr) :=
      hp
    refine ⟨?_, fun hok => ?_⟩
    · rcases cls_cut hT hLq hp' hr with h0 | ⟨tvs, vf, l, o, pr, pr', ws1, ls, hTl, hm, _, hev, _⟩
      · exact .inl h0
      · exact .inr ⟨tvs, vf, _, ws1, key tvs vf l o pr pr' ws1 hTl hm, hev⟩
    · have hok' : okL ([fetchTm pc wd, .lab (LCtrl [])] ++ .lab (scLab sc a n v rs2 rs1) :: Lq.map Tm.lab)
          (nsl tr) := hok
      rcases cls_cut hT hLq (SailS0.okL_pfxL hok') hr with h0 |
        ⟨tvs, vf, l, o, pr, pr', ws1, ls, hTl, hm, hws, hev, hls⟩
      · exfalso
        obtain ⟨l, hl, hTl⟩ := SailS0.okL_ex hok' (.lab (scLab sc a n v rs2 rs1)) (by simp)
        obtain ⟨o, ho⟩ := SailS0.mem_nsl hl
        have : (l, o) ∈ memEvS tr := List.mem_filter.2 ⟨ho, hT l hTl⟩
        rw [h0] at this; cases this
      · exact ⟨tvs, vf, _, ws1, key tvs vf l o pr pr' ws1 hTl hm, hev, by rw [hws, hls hok']⟩

end cut

/-! ## 3. The rules -/

section rules

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}
variable {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace}

/-- **THE END OF AN SC** (M16 (c1); the generalised `pstepV2_bnd`): at an SC's end channel (`ScEnd`) the only step is
the end-of-SC `LExFail` (`pstepV2_scBnd`, A4, over A1b's `pstepV2P_bndSC`), clearing the reservation; then the
boundary is clean (`ScEnd`'s last conjunct). -/
theorem wp_bndSC (hE : ScEnd ix) (hob : R (memEvS τ) → R (memEvS τ ++ [(LExFail, none)])) :
    hartSt γ ws τ ∗ ▷ (hartSt γ { ws with wRes := none } (τ ++ [(LExFail, none)]) -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), f, none, { ix with scEnd := true }⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wpH_lift (s := ⟨cpu, .pure (), f, none, ix⟩) HL.sailErr_pure)
  iframe Hst
  inext
  iintro %l %ots %s' %ws1 %pr %pr' %d %d' %hp %hm %hΨ
  obtain ⟨rfl, rfl, -⟩ := pstepV2_scBnd hE hp
  obtain ⟨rfl, rfl⟩ := memStep_exFail hm
  imodintro
  isplitr
  · ipureintro
    intro hf
    rw [memEvS_mem τ (l := LExFail) none rfl]
    exact hob (hΨ (fetchesOk_append.1 hf).1)
  iexact Hk

/-- **AN LR** (fetch, `LCtrl []`, the LR of `n` bytes answered by the stream's head, then the deterministic labels
`Lw`, its register write): the obligation is `R` with the LR entry for every answer meeting the LR's facts at the
front's state; the post is `lrPost` then `Lw` and the tick. -/
theorem wp_Klr {wd : BitVec 32} {n : Nat} {aq rl : Bool} {a : Int} {asrc : List Dsrc} {Lw : List PLabel}
    {pc' : BitVec 64} {fC : LAns → RegFile} (hc : bndClean ix)
    (hK : ∀ tick la, KStep F mt tick la f wd
      ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (wordOf (la 0) n)
        (fun tvs => LExLoad aq rl a tvs asrc)] ++ Lw.map Tm.lab) pc' (fC la))
    (hLw : ∀ l ∈ Lw, qdet l = true)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = n → LrOk w (fr ws (paZ (f .PC)) tvs vf) aq rl a ltvs asrc vi →
      R (memEvS τ) → R (memEvS τ ++ [(LExLoad aq rl a ltvs asrc, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick la tvs vf ltvs vi g tr ws', ⌜Weak.Prom.answers n (wordOf (la 0) n) ltvs⌝ -∗
        ⌜LrOk w (fr ws (paZ (f .PC)) tvs vf) aq rl a ltvs asrc vi⌝ -∗ ⌜KEnd mt tick g pc' (fC la) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(LExLoad aq rl a ltvs asrc, none)]⌝ -∗
        ⌜ws' = qWs (lrPost (fr ws (paZ (f .PC)) tvs vf) aq rl a ltvs asrc vi) (Lw ++ tickL tick)⌝ -∗
        hartSt γ ws' tr -∗ wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wp_Krd (mk := fun tvs => LExLoad aq rl a tvs asrc) hc hK (fun _ => rfl) hLw
    (fun tvs vf ltvs o pr pr' ws1 hl hm hR => by
      obtain ⟨rfl, vi, hld, _⟩ := memStep_lr hm; exact hob tvs vf ltvs vi hl hld hR))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs %o %pr %pr' %ws1 %g %tr %ws' %hans %hm %hend %hmem %hws Hst
  obtain ⟨rfl, vi, hld, rfl⟩ := memStep_lr hm
  ihave H := Hk $$ %tick %la %tvs %vf %ltvs %vi %g %tr %ws' %hans %hld %hend %hmem %hws
  iapply H
  iexact Hst

/-- **AN SC** (the SC class's shape, `wp_KG`): at the gate `b`, for every SC outcome `sc`: fetch, `LCtrl []`, the
exclusive write if `b` (`scLab sc`), `rd`'s write; the end channel `ixE sc` and `rd`'s value follow `sc`.  The
obligation is `R` with the SC's memory outcome (`ScRes`); the continuation is at the SC's end channel (`wp_bndSC`
takes the end-of-SC step). -/
theorem wp_Ksc {wd : BitVec 32} {b : Bool} {a v : BitVec 64} {n : Nat} {rs2 rs1 rd : BitVec 5} {ixE : Bool → Ix}
    {pc' : BitVec 64} {fC : Bool → RegFile} (hc : bndClean ix)
    (hK : ∀ tick la sc, KStepX F mt tick la sc f wd (ixE sc)
      (scTm (f .PC) wd (scEx b sc a n v rs2 rs1) rd (scSrcs (b && sc))) pc' (fC sc))
    (hob : ∀ tvs vf sc ev ws1, ScRes w (fr ws (paZ (f .PC)) tvs vf) b sc (paZ a) (stBytes n v)
      (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ev ws1 → R (memEvS τ) → R (memEvS τ ++ ev)) :
    hartSt γ ws τ ∗ ▷ (∀ tick sc tvs vf ev ws1 g tr ws', ⌜ScRes w (fr ws (paZ (f .PC)) tvs vf) b sc (paZ a)
          (stBytes n v) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ev ws1⌝ -∗
        ⌜KEndX mt tick g pc' (fC sc)⌝ -∗ ⌜memEvS tr = memEvS τ ++ ev⌝ -∗
        ⌜ws' = qWs ws1 (scW rd (scSrcs (b && sc)) ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixE sc⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hq : ∀ sc tick, ∀ l ∈ scW rd (scSrcs (b && sc)) ++ tickL tick, qdet l = true := fun sc tick l hl => by
    rcases List.mem_append.1 hl with h | h
    · exact scW_qdet rd _ _ h
    · exact qdet_tick tick _ h
  iintro ⟨Hst, Hk⟩
  iapply (wp_KG (ixE := fun sc _ => ixE sc) (tm := fun sc _ => scTm (f .PC) wd (scEx b sc a n v rs2 rs1) rd
    (scSrcs (b && sc))) (fC := fun sc _ => fC sc) hc (fun tick la sc => hK tick la sc)
    (fun tick sc la tr ws' hp hmr hR => by
      have hp : pfxL (scTm (f .PC) wd (scEx b sc a n v rs2 rs1) rd (scSrcs (b && sc)) ++ tickTm tick) (nsl tr) := hp
      rw [scTm_eq] at hp
      rcases (sc_cut (hq sc tick) hp hmr).1 with h0 | ⟨tvs, vf, ev, ws1, hres, hev⟩
      · rw [h0, List.append_nil]; exact hR
      · rw [hev]; exact hob tvs vf sc ev ws1 hres hR))
  iframe Hst
  inext
  iintro %tick %sc %la %g %tr %ws' %hend %hok %hmr Hst
  have hok : okL (scTm (f .PC) wd (scEx b sc a n v rs2 rs1) rd (scSrcs (b && sc)) ++ tickTm tick) (nsl tr) := hok
  rw [scTm_eq] at hok
  obtain ⟨tvs, vf, ev, ws1, hres, hev, hws⟩ := (sc_cut (hq sc tick) (SailS0.okL_pfxL hok) hmr).2 hok
  have hmem : memEvS (τ ++ (LInstr, none) :: tr) = memEvS τ ++ ev := by
    rw [memEvS_append, show memEvS ((LInstr, none) :: tr) = memEvS tr from rfl, hev]
  ihave H := Hk $$ %tick %sc %tvs %vf %ev %ws1 %g %(τ ++ (LInstr, none) :: tr) %ws' %hres %hend %hmem %hws
  iapply H
  iexact Hst

/-- **THE SPLIT AMO** (fetch, `LCtrl []`, the read half of `n` bytes answered by the stream's head, the write half of
`dat la`, then the deterministic labels `Lw`): two obligations — the read alone (a prefix) and the pair, with the
AMO's facts (`AmoOk`); the post is the pair's (`amoRdPost` then `amoStPost`), then `Lw` and the tick; the end channel
`ixE la` (the read slot) follows the stream. -/
theorem wp_Kamo {wd : BitVec 32} {n : Nat} {aq rl : Bool} {a : Int} {asrc vsrc : List Dsrc}
    {dat : LAns → List (BitVec 8)} {Lw : List PLabel} {ixE : LAns → Ix} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hc : bndClean ix)
    (hK : ∀ tick la sc, KStepX F mt tick la sc f wd (ixE la)
      ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (wordOf (la 0) n) (fun tvs => LAmoLd aq a tvs asrc),
        .lab (LAmoSt rl a (dat la) asrc vsrc)] ++ Lw.map Tm.lab) pc' (fC la))
    (hLw : ∀ l ∈ Lw, qdet l = true)
    (hobR : ∀ tvs vf ltvs vi, ltvs.length = n → LrOk w (fr ws (paZ (f .PC)) tvs vf) aq false a ltvs asrc vi →
      R (memEvS τ) → R (memEvS τ ++ [(LAmoLd aq a ltvs asrc, none)]))
    (hobW : ∀ (la : LAns) tvs vf ltvs vi ts, Weak.Prom.answers n (wordOf (la 0) n) ltvs →
      AmoOk w (fr ws (paZ (f .PC)) tvs vf) aq rl a ltvs (dat la) asrc vsrc vi ts → R (memEvS τ) →
        R (memEvS τ ++ [(LAmoLd aq a ltvs asrc, none), (LAmoSt rl a (dat la) asrc vsrc, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick la tvs vf ltvs vi ts g tr ws',
        ⌜Weak.Prom.answers n (wordOf (la 0) n) ltvs⌝ -∗
        ⌜AmoOk w (fr ws (paZ (f .PC)) tvs vf) aq rl a ltvs (dat la) asrc vsrc vi ts⌝ -∗
        ⌜KEndX mt tick g pc' (fC la)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(LAmoLd aq a ltvs asrc, none), (LAmoSt rl a (dat la) asrc vsrc, some ts)]⌝ -∗
        ⌜ws' = qWs (amoStPost (amoRdPost (fr ws (paZ (f .PC)) tvs vf) aq a ltvs asrc vi) aq rl a (dat la).length asrc
          ts) (Lw ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗ wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixE la⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hshape : ∀ tick (la : LAns), ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (wordOf (la 0) n)
      (fun tvs => LAmoLd aq a tvs asrc), .lab (LAmoSt rl a (dat la) asrc vsrc)] ++ Lw.map Tm.lab) ++ tickTm tick =
      [fetchTm (paZ (f .PC)) wd, .lab (LCtrl [])] ++ .rd n (wordOf (la 0) n) (fun tvs => LAmoLd aq a tvs asrc) ::
        .lab (LAmoSt rl a (dat la) asrc vsrc) :: (Lw ++ tickL tick).map Tm.lab := fun tick la => by
    rw [tickTm_eq, List.map_append]; simp
  have hT1 : ∀ (la : LAns) l, Tm.ok (.rd n (wordOf (la 0) n) (fun tvs => LAmoLd aq a tvs asrc)) l →
      isMemL l = true := fun la l ⟨_, _, e⟩ => by subst e; rfl
  have hT2 : ∀ (la : LAns) l, Tm.ok (.lab (LAmoSt rl a (dat la) asrc vsrc)) l → isMemL l = true :=
    fun la l hl => by cases hl; rfl
  have hq : ∀ tick, ∀ l ∈ Lw ++ tickL tick, qdet l = true := fun tick l hl => by
    rcases List.mem_append.1 hl with h | h
    · exact hLw _ h
    · exact qdet_tick tick _ h
  iintro ⟨Hst, Hk⟩
  iapply (wp_KG (ixE := fun _ la => ixE la) (fC := fun _ la => fC la) hc (fun tick la sc => hK tick la sc)
    (fun tick sc la tr ws' hp hmr hR => by
      rw [hshape] at hp
      rcases cls_cut2 (hT1 la) (hT2 la) (hq tick) hp hmr with h0 |
        ⟨tvs, vf, l1, o1, pr1, pr1', ws1, ⟨ltvs, hans, rfl⟩, hm1, hev, _⟩ |
        ⟨tvs, vf, l1, o1, pr1, pr1', ws1, l2, o2, pr2, pr2', ws2, ls, ⟨ltvs, hans, rfl⟩, hl2, hm1, hm2, _, hev,
          _⟩
      · rw [h0, List.append_nil]; exact hR
      · obtain ⟨rfl, vi, hld, _⟩ := memStep_amoLd hm1
        rw [hev]; exact hobR tvs vf ltvs vi hans.1 hld hR
      · cases hl2
        obtain ⟨rfl, vi, ts, rfl, hok, _⟩ := memStep_amo hm1 hm2
        rw [hev]; exact hobW la tvs vf ltvs vi ts hans hok hR))
  iframe Hst
  inext
  iintro %tick %sc %la %g %tr %ws' %hend %hok %hmr Hst
  rw [hshape] at hok
  rcases cls_cut2 (hT1 la) (hT2 la) (hq tick) (SailS0.okL_pfxL hok) hmr with h0 |
    ⟨_, _, _, _, _, _, _, _, _, _, hlen⟩ |
    ⟨tvs, vf, l1, o1, pr1, pr1', ws1, l2, o2, pr2, pr2', ws2, ls, ⟨ltvs, hans, rfl⟩, hl2, hm1, hm2, hws, hev,
      hls⟩
  · exfalso
    obtain ⟨l, hl, ⟨ltvs, _, rfl⟩⟩ := SailS0.okL_ex hok
      (.rd n (wordOf (la 0) n) (fun tvs => LAmoLd aq a tvs asrc)) (by simp)
    obtain ⟨o, ho⟩ := SailS0.mem_nsl hl
    have : (LAmoLd aq a ltvs asrc, o) ∈ memEvS tr := List.mem_filter.2 ⟨ho, rfl⟩
    rw [h0] at this; cases this
  · exfalso
    have := okL_len hok
    simp at this; omega
  · cases hl2
    obtain ⟨rfl, vi, ts, rfl, hamo, rfl, rfl⟩ := memStep_amo hm1 hm2
    rw [hls hok] at hws
    have hmem : memEvS (τ ++ (LInstr, none) :: tr) =
        memEvS τ ++ [(LAmoLd aq a ltvs asrc, none), (LAmoSt rl a (dat la) asrc vsrc, some ts)] := by
      rw [memEvS_append, show memEvS ((LInstr, none) :: tr) = memEvS tr from rfl, hev]
    ihave H := Hk $$ %tick %la %tvs %vf %ltvs %vi %ts %g %(τ ++ (LInstr, none) :: tr) %ws' %hans %hamo %hend %hmem
      %hws
    iapply H
    iexact Hst

/-! ## 4. The leaves over the encoder -/

theorem lrTm_eq (pc a : BitVec 64) (wd : BitVec 32) (n : Nat) (aq sg : Bool) (rs1 rd : BitVec 5) (la : LAns) :
    lrTm pc a wd n aq sg rs1 rd la = [fetchTm (paZ pc) wd, .lab (LCtrl []), .rd n (wordOf (la 0) n)
      (fun tvs => LExLoad aq sg (paZ a) tvs (dsrcOfNum rs1.toNat))] ++ (ldW rd).map Tm.lab := by
  unfold lrTm ldW; split <;> rfl

/-- **AN LR** (`lr.w`/`lr.d`, every `aq`/`rl`; SailKLr `lr_class`): the entry `LExLoad aq (aq && rl)` of `x[rs1]`,
`rd` gets the sign-extended answer, the reservation (`lrPost`). -/
theorem wp_lr {aq rl : Bool} {n : Int} {rs1 rd : BitVec 5} {wd : BitVec 32} (hn : n = 4 ∨ n = 8) (hc : bndClean ix)
    (he : enc (.LOADRES (aq, rl, .Regidx rs1, n, .Regidx rd)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (uxaXget f rs1) n.toNat)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = n.toNat → LrOk w (fr ws (paZ (f .PC)) tvs vf) aq (aq && rl)
      (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat) vi → R (memEvS τ) →
        R (memEvS τ ++ [(LExLoad aq (aq && rl) (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat), none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws',
        ⌜Weak.Prom.answers n.toNat (wordOf (la 0) n.toNat) ltvs⌝ -∗
        ⌜LrOk w (fr ws (paZ (f .PC)) tvs vf) aq (aq && rl) (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal true n.toNat (la 0))) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++
          [(LExLoad aq (aq && rl) (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat), none)]⌝ -∗
        ⌜ws' = qWs (lrPost (fr ws (paZ (f .PC)) tvs vf) aq (aq && rl) (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat)
          vi) (ldW rd ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Klr hc (fun tick la => by rw [← lrTm_eq]; exact lr_class F mt tick la f aq rl hn he hp ha) (ldW_qdet rd) hob

/-- The channel after an SC and its end (`wp_sc`): the class's end channel `ixG w (b && sc) none b`, the end-of-SC
`LExFail` emitted. -/
abbrev scEndIx (wd : BitVec 32) (b sc : Bool) : Ix := { ixG wd (b && sc) none b with scEnd := true }

/-- **AN SC AND ITS END** (`sc.w`/`sc.d`, `rl = false`, `aq` free; SailKSc `sc_class`, then `wp_bndSC`): at the gate
`b` (the model's reservation match on `x[rs1]`, `hb`), for every SC outcome `sc`: the SC's memory outcome (`ScRes`),
`rd := scVal (b && sc)` (sources `[DLdRes]` after a success), the tick, then the end-of-SC `LExFail`; the
continuation is at a clean boundary (`scEndIx`).  Two obligations: the class's (`R` with the outcome) and the end's. -/
theorem wp_sc {aq b : Bool} {wn : Int} {n : Nat} {rs2 rs1 rd : BitVec 5} {wd : BitVec 32}
    (hn : (wn = 4 ∧ n = 4) ∨ (wn = 8 ∧ n = 8)) (hc : bndClean ix)
    (he : enc (.STORECON (aq, false, .Regidx rs2, .Regidx rs1, wn, .Regidx rd)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (uxaXget f rs1) n) (hb : xv6_resv_matches (uxaXget f rs1) = b)
    (hob : ∀ tvs vf sc ev ws1, ScRes w (fr ws (paZ (f .PC)) tvs vf) b sc (paZ (uxaXget f rs1))
      (stBytes n (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ev ws1 → R (memEvS τ) →
        R (memEvS τ ++ ev))
    (hobE : ∀ tvs vf sc ev ws1, ScRes w (fr ws (paZ (f .PC)) tvs vf) b sc (paZ (uxaXget f rs1))
      (stBytes n (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ev ws1 → R (memEvS τ ++ ev) →
        R (memEvS τ ++ ev ++ [(LExFail, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick sc tvs vf ev ws1 g tr ws', ⌜ScRes w (fr ws (paZ (f .PC)) tvs vf) b sc
          (paZ (uxaXget f rs1)) (stBytes n (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ev ws1⌝ -∗
        ⌜KEndX mt tick g (f .PC + 4) (wrX f rd (scVal (b && sc)))⌝ -∗ ⌜bndClean (scEndIx wd b sc)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ ev ++ [(LExFail, none)]⌝ -∗
        ⌜ws' = { qWs ws1 (scW rd (scSrcs (b && sc)) ++ tickL tick) with wRes := none }⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, scEndIx wd b sc⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  subst hb
  have hK : ∀ tick la sc, KStepX F mt tick la sc f wd
      (ixG wd (xv6_resv_matches (uxaXget f rs1) && sc) none (xv6_resv_matches (uxaXget f rs1)))
      (scTm (f .PC) wd (scEx (xv6_resv_matches (uxaXget f rs1)) sc (uxaXget f rs1) n (uxaXget f rs2) rs2 rs1) rd
        (scSrcs (xv6_resv_matches (uxaXget f rs1) && sc))) (f .PC + 4)
      (wrX f rd (scVal (xv6_resv_matches (uxaXget f rs1) && sc))) :=
    fun tick la sc => (sc_class F mt tick la f hn he hp ha sc).1
  iintro ⟨Hst, Hk⟩
  iapply (wp_Ksc hc hK hob)
  iframe Hst
  inext
  iintro %tick %sc %tvs %vf %ev %ws1 %g %tr %ws' %hres %hend %hmem %hws Hst
  have hE := (sc_class F mt tick (fun _ _ => 0) f hn he hp ha sc).2
  iapply (wp_bndSC hE (fun hR => by
    rw [hmem] at hR ⊢; exact hobE tvs vf sc ev ws1 hres hR))
  iframe Hst
  inext
  iintro Hst
  have hmem' : memEvS (tr ++ [(LExFail, none)]) = memEvS τ ++ ev ++ [(LExFail, none)] := by
    rw [memEvS_mem tr (l := LExFail) none rfl, hmem]
  ihave H := Hk $$ %tick %sc %tvs %vf %ev %ws1 %g %(tr ++ [(LExFail, none)]) %{ ws' with wRes := none } %hres %hend
    %hE.2.2.2 %hmem' %(by rw [hws])
  iapply H
  iexact Hst

theorem amoTm_eq (pc a : BitVec 64) (wd : BitVec 32) (n : Nat) (aq rl : Bool) (rs2 rs1 rd : BitVec 5)
    (d : List (BitVec 8)) (la : LAns) :
    amoTm pc a wd n aq rl rs2 rs1 rd d la = [fetchTm (paZ pc) wd, .lab (LCtrl []), .rd n (wordOf (la 0) n)
      (fun tvs => LAmoLd aq (paZ a) tvs (dsrcOfNum rs1.toNat)),
      .lab (LAmoSt rl (paZ a) d (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat))] ++ (ldW rd).map Tm.lab := by
  unfold amoTm ldW; split <;> rfl

/-- **AN AMO** (`amo<op>.w`/`.d`, every operation but `amocas`, every `aq`/`rl`; SailKAmo `amo_class`): the split
pair at `x[rs1]` — the read `LAmoLd aq`, the write `LAmoSt rl` of `amoData op n x[rs2]` of the answer — and `rd`
gets the sign-extended answer; the end channel `ixA` (the read slot) is clean. -/
theorem wp_amo {op : amoop} (hop : op ≠ .AMOCAS) {aq rl : Bool} {n : Int} {rs2 rs1 rd : BitVec 5} {wd : BitVec 32}
    (hn : n = 4 ∨ n = 8) (hc : bndClean ix)
    (he : enc (.AMO (op, aq, rl, .Regidx rs2, .Regidx rs1, n, .Regidx rd)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (uxaXget f rs1) n.toNat)
    (hobR : ∀ tvs vf ltvs vi, ltvs.length = n.toNat → LrOk w (fr ws (paZ (f .PC)) tvs vf) aq false
      (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat) vi → R (memEvS τ) →
        R (memEvS τ ++ [(LAmoLd aq (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat), none)]))
    (hobW : ∀ (la : LAns) tvs vf ltvs vi ts, Weak.Prom.answers n.toNat (wordOf (la 0) n.toNat) ltvs →
      AmoOk w (fr ws (paZ (f .PC)) tvs vf) aq rl (paZ (uxaXget f rs1)) ltvs (amoData op n.toNat (uxaXget f rs2) (la 0))
        (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) vi ts → R (memEvS τ) →
      R (memEvS τ ++ [(LAmoLd aq (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat), none),
        (LAmoSt rl (paZ (uxaXget f rs1)) (amoData op n.toNat (uxaXget f rs2) (la 0)) (dsrcOfNum rs1.toNat)
          (dsrcOfNum rs2.toNat), some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi ts g tr ws',
        ⌜Weak.Prom.answers n.toNat (wordOf (la 0) n.toNat) ltvs⌝ -∗
        ⌜AmoOk w (fr ws (paZ (f .PC)) tvs vf) aq rl (paZ (uxaXget f rs1)) ltvs
          (amoData op n.toNat (uxaXget f rs2) (la 0)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) vi ts⌝ -∗
        ⌜KEndX mt tick g (f .PC + 4) (wrX f rd (ldVal true n.toNat (la 0)))⌝ -∗
        ⌜bndClean (ixA wd (uxaXget f rs1) n.toNat la)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(LAmoLd aq (paZ (uxaXget f rs1)) ltvs (dsrcOfNum rs1.toNat), none),
          (LAmoSt rl (paZ (uxaXget f rs1)) (amoData op n.toNat (uxaXget f rs2) (la 0)) (dsrcOfNum rs1.toNat)
            (dsrcOfNum rs2.toNat), some ts)]⌝ -∗
        ⌜ws' = qWs (amoStPost (amoRdPost (fr ws (paZ (f .PC)) tvs vf) aq (paZ (uxaXget f rs1)) ltvs
          (dsrcOfNum rs1.toNat) vi) aq rl (paZ (uxaXget f rs1)) (amoData op n.toNat (uxaXget f rs2) (la 0)).length
          (dsrcOfNum rs1.toNat) ts) (ldW rd ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixA wd (uxaXget f rs1) n.toNat la⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hK : ∀ tick la sc, KStepX F mt tick la sc f wd (ixA wd (uxaXget f rs1) n.toNat la)
      ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n.toNat (wordOf (la 0) n.toNat)
        (fun tvs => LAmoLd aq (paZ (uxaXget f rs1)) tvs (dsrcOfNum rs1.toNat)),
        .lab (LAmoSt rl (paZ (uxaXget f rs1)) (amoData op n.toNat (uxaXget f rs2) (la 0)) (dsrcOfNum rs1.toNat)
          (dsrcOfNum rs2.toNat))] ++ (ldW rd).map Tm.lab) (f .PC + 4) (wrX f rd (ldVal true n.toNat (la 0))) :=
    fun tick la sc => by rw [← amoTm_eq]; exact (amo_class F mt tick la f op hop aq rl hn he hp ha).1 sc
  iintro ⟨Hst, Hk⟩
  iapply (wp_Kamo (ixE := fun la => ixA wd (uxaXget f rs1) n.toNat la)
    (dat := fun la => amoData op n.toNat (uxaXget f rs2) (la 0)) hc hK (ldW_qdet rd) hobR hobW)
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs %vi %ts %g %tr %ws' %hans %hamo %hend %hmem %hws Hst
  ihave H := Hk $$ %tick %la %tvs %vf %ltvs %vi %ts %g %tr %ws' %hans %hamo %hend
    %(amo_class F mt tick la f op hop aq rl hn he hp ha).2 %hmem %hws
  iapply H
  iexact Hst

end rules

/-! ## 5. View facts -/

theorem qpost_res (ws : PState) (l : PLabel) : (qpost ws l).wRes = ws.wRes := by cases l <;> rfl

/-- Deterministic labels keep the reservation (an LR's survives to its SC). -/
theorem qWs_res : ∀ (ws : PState) (ls : List PLabel), (qWs ws ls).wRes = ws.wRes
  | _, [] => rfl
  | ws, l :: ls => (qWs_res (qpost ws l) ls).trans (qpost_res ws l)

/-- **A successful SC's EXT** (`ScOk`): its write is above its address, data and capture views, the store floor, the
reservation's view (rule 8) and the LR's sources. -/
theorem scOk_lt {w : HW} {ws : PState} {aq rl : Bool} {a : Int} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc}
    {ts : Nat} (h : ScOk w ws aq rl a dat asrc vsrc ts) :
    srcsView ws asrc < ts ∧ srcsView ws vsrc < ts ∧ ws.wVcap < ts ∧ ws.wVwNew < ts ∧
      ∃ R : PResv, ws.wRes = some R ∧ R.rvView < ts ∧ ∀ t ∈ R.rvTs, t < ts := by
  obtain ⟨R, hR, -, -, hlt, -, hext⟩ := h
  obtain ⟨h1, h2, h3, h4, -⟩ := PF.stPreA_ge ws aq rl (srcsView ws asrc) (srcsView ws vsrc)
  exact ⟨by omega, by omega, by omega, by omega, R, hR, by omega, hlt⟩

/-- A successful SC's post holds its timestamp in the result view (M4: `rd`'s `[DLdRes]`) and the store view. -/
theorem scPost_ts (ws : PState) (aq rl : Bool) (a : Int) (n : Nat) (asrc : List Dsrc) (ts : Nat) :
    ts ≤ (scPost ws aq rl a n asrc ts).wLdv ∧ ts ≤ (scPost ws aq rl a n asrc ts).wVwOld := by
  refine ⟨Nat.le_max_right _ _, ?_⟩
  show ts ≤ (storeRun ws rl (srcsView ws asrc) ts a n ts).wVwOld
  rw [(PF.storeRun_mono ..).2.2.1]; omega

/-- **THE AMO's SINGLE OP** (`amoPost`, M0): its post holds the write timestamp in the result view, `vrOld`, `vwOld`
and, for an acquire read half, both new-floors (rule 5). -/
theorem amoStPost_ts (ws1 : PState) (aq rl : Bool) (a : Int) (n : Nat) (asrc : List Dsrc) (ts : Nat) :
    ts ≤ (amoStPost ws1 aq rl a n asrc ts).wLdv ∧ ts ≤ (amoStPost ws1 aq rl a n asrc ts).wVrOld ∧
    ts ≤ (amoStPost ws1 aq rl a n asrc ts).wVwOld ∧
    (aq = true → ts ≤ (amoStPost ws1 aq rl a n asrc ts).wVrNew ∧
      ts ≤ (amoStPost ws1 aq rl a n asrc ts).wVwNew) := by
  have := (PF.storeRun_mono ws1 rl (srcsView ws1 asrc) ts a n ts).2.2.1
  refine ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, ?_, fun h => ?_⟩
  · show ts ≤ (storeRun ws1 rl (srcsView ws1 asrc) ts a n ts).wVwOld; omega
  · subst h; exact ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩

/-- **THE AMO's EXT** (`AmoOk`): its write is above its address and data views (at the post-read state), the store
floor, and for a release write the old load and store views (rule 6). -/
theorem amoOk_lt {w : HW} {ws : PState} {aq rl : Bool} {a : Int} {tvs : List (Nat × BitVec 8)}
    {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {vi ts : Nat} (h : AmoOk w ws aq rl a tvs dat asrc vsrc vi ts) :
    srcsView (amoRdPost ws aq a tvs asrc vi) asrc < ts ∧ srcsView (amoRdPost ws aq a tvs asrc vi) vsrc < ts ∧
      ws.wVwNew < ts ∧ (rl = true → ws.wVrOld < ts ∧ ws.wVwOld < ts) := by
  obtain ⟨-, -, -, -, -, hst⟩ := h
  obtain ⟨-, -, e3, -, -, -, i7, -, i9, -⟩ :=
    PF.loadBytes_mono aq (max (ldPre ws aq false (srcsView ws asrc)) vi) ws a tvs
  have e3' : (amoRdPost ws aq a tvs asrc vi).wVwOld = ws.wVwOld := e3
  have i7' : ws.wVrOld ≤ (amoRdPost ws aq a tvs asrc vi).wVrOld := i7
  have i9' : ws.wVwNew ≤ (amoRdPost ws aq a tvs asrc vi).wVwNew := i9
  unfold stPre at hst
  refine ⟨by omega, by omega, by omega, fun hrl => ?_⟩
  subst hrl; simp only [if_true] at hst; omega

/-- **THE AMO READS BELOW ITS WRITE** (COH on byte 0; no CMO): its byte-0 source is below its write timestamp. -/
theorem amoOk_src0 {w : HW} {ws : PState} {aq rl : Bool} {a : Int} {s : Nat} {b : BitVec 8}
    {r : List (Nat × BitVec 8)} {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {vi ts : Nat} (hnc : PF.noCmo w.M)
    (h : AmoOk w ws aq rl a ((s, b) :: r) dat asrc vsrc vi ts) : s < ts := by
  obtain ⟨hrd, hlen, -, -, hcoh, -⟩ := h
  obtain rfl := invalCite_vi0 (noInvalS hnc) hrd.2
  rw [← hlen] at hcoh
  have h1 : coh (amoRdPost ws aq a ((s, b) :: r) asrc 0) a < ts := hcoh.1
  have e : coh (amoRdPost ws aq a ((s, b) :: r) asrc 0) a =
      coh (loadRun ws aq false (srcsView ws asrc) a ((s, b) :: r)) a := by
    unfold amoRdPost; rw [loadRunV_zero]; rfl
  have := (PF.loadRun_b0 ws aq false (srcsView ws asrc) a s b r).2.2.2.1
  omega

/-! ## 6. The exclusive glue (run level, over `memEvS`; CoreLitA/CoreLitBase/CoreLitPI on the split AMO pair) -/

section glue
open Weak.Prom.PF (PEv PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo q2 q3 q2_cases
  q3_cases isLd isSt isAmoLd isAmoSt src0 tsOf tvsOf qRR qRR_nots qLD write_msg mp_core loadsOf obsOf src_of_val
  memByte_succ isLd_cons isAmoLd_cons kit_read obsOf_b0 tvs_cons)
variable {P D : Type} {run : PFRun P D} {M : List PMsg}

/-- The partition export of `sail_adequacy` (every fulfilled timestamp is exactly one hart's, its message's author). -/
abbrev PartOk (run : PFRun P D) (M : List PMsg) : Prop :=
  ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h)

/-- An AMO pair at `a` (its data in `Da`), then a store of `db` at `b` above its write (the writer of rows 11b, 28,
28c: CoreLitA `qAW`). -/
def qAW (a b : Int) (n : Nat) (aq rl : Bool) (Da : List (BitVec 8) → Prop) (db : List (BitVec 8))
    (as0 vs0 as1 vs1 : List Dsrc) : Trace → Prop :=
  q3 (isAmoLd aq a n as0) (fun _ e1 => ∃ d, isAmoSt rl a d as0 vs0 e1 ∧ Da d)
    (fun _ e1 e2 => isSt b db as1 vs1 e2 ∧ tsOf e1 < tsOf e2)

theorem qAW_writer {a b : Int} {n : Nat} {aq rl : Bool} {Da : List (BitVec 8) → Prop} {db : List (BitVec 8)}
    {as0 vs0 as1 vs1 : List Dsrc} {ev : Trace} {e : PEv} {t : Nat} (hQ : qAW a b n aq rl Da db as0 vs0 as1 vs1 ev)
    (he : e ∈ ev) (ht : e.2 = some t) : (∃ d, e = (LAmoSt rl a d as0 vs0, some t) ∧ Da d) ∨
      (e = (LStore false false b db as1 vs1, some t) ∧
        ∃ d t0, 0 < t0 ∧ (LAmoSt rl a d as0 vs0, some t0) ∈ ev ∧ Da d ∧ t0 < t) := by
  rcases q3_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨d, ⟨t1, _, rfl⟩, hd⟩⟩ |
      ⟨e0, e1, e2, rfl, ⟨_, rfl, _⟩, ⟨d, ⟨t1, h1, rfl⟩, hd⟩, ⟨t2, _, rfl⟩, hlt⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl
    · cases ht
    · cases ht; exact .inl ⟨d, rfl, hd⟩
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · cases ht; exact .inl ⟨d, rfl, hd⟩
    · cases ht; exact .inr ⟨rfl, d, t1, h1, by simp, hd, hlt⟩

/-- The writer of a message among a writer `w` and a reader `r` without timestamped entries. -/
theorem writer_w (hpart : PartOk run M)
    (hwf : run.traceWf M) {w r : Nat} (hr : ∀ e ∈ memEvS (run.trace r), e.2 = none)
    (hnot : ∀ h, h ≠ w → h ≠ r → memEvS (run.trace h) = []) {k : Nat} {m : PMsg} (hm : M[k]? = some m) :
    ∃ e ∈ memEvS (run.trace w), e.2 = some (k + 1) ∧ labelWrite e.1 = some (m.pa, m.data) := by
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  by_cases hhw : h = w
  · subst hhw; exact ⟨e, he, het, hlw⟩
  by_cases hhr : h = r
  · subst hhr; rw [hr e he] at het; cases het
  · rw [hnot h hhw hhr] at he; cases he

/-- **Rows 11b, 28, 28c** (CoreLitA `amoW_glue`, on the split pair): the writer `w`'s AMO at `a` (data in `Da`: a
non-zero byte at `a`, nothing at `b`), then its store at `b` above it (`qAW`); the reader `r` loads `b` then `a` with
no write to `a` between (`qRR`); no other hart has a memory entry; the image holds 0 at `a` and `b`.  Then the reader
cannot see the store (a non-zero low byte) and miss the AMO. -/
theorem amoW_glue (hpart : PartOk run M)
    (hwf : run.traceWf M) (hnc : noCmo M) {w r : Nat} {a b : Int} {n : Nat} {aq rl : Bool}
    {Da : List (BitVec 8) → Prop} {db : List (BitVec 8)} {as0 vs0 as1 vs1 bs0 bs1 : List Dsrc} {vf : Nat}
    (hn : 0 < n) (ha : run.cfg.pcImg a = some 0) (hb : run.cfg.pcImg b = some 0)
    (hDa : ∀ d (m : PMsg), Da d → m.pa = a → m.data = d →
      (m.byteAt a).isSome ∧ m.byteAt a ≠ some 0 ∧ m.byteAt b = none)
    (hdb : ∀ m : PMsg, m.pa = b → m.data = db → m.byteAt a = none)
    (hQw : qAW a b n aq rl Da db as0 vs0 as1 vs1 (memEvS (run.trace w)))
    (hQr : qRR M b a n bs0 bs1 (memEvS (run.trace r)))
    (hnot : ∀ h, h ≠ w → h ≠ r → memEvS (run.trace h) = []) (hvf : vf % 256 ≠ 0) :
    ¬ (run.obsLoad r 0 = some vf ∧ run.obsLoad r 1 = some 0) := by
  rintro ⟨ho0, ho1⟩
  obtain ⟨s0, s1, b0, b1, hr0, hv0, hr1, hv1, hord⟩ := qRR_outS hwf hn hQr ho0 ho1
  have hW := fun k m hm => writer_w hpart hwf (fun e he => qRR_nots hQr he) hnot (k := k) (m := m) hm
  refine mp_core hnc ha hb hr0 (fun h => by rw [h] at hv0; simp at hv0; omega) hr1
    (BitVec.eq_of_toNat_eq (by rw [hv1]; rfl)) hord ?_ ?_
  · intro k m hm hbm
    obtain ⟨e, he, het, hlw⟩ := hW k m hm
    rcases qAW_writer hQw he het with ⟨d, rfl, hd⟩ | ⟨rfl, d, t0, ht0, hin, hd, hlt⟩
    · obtain ⟨hpa, hda⟩ := PF.lw_amoSt hlw; rw [(hDa d m hd hpa hda).2.2] at hbm; cases hbm
    · obtain ⟨m', hm', hpa', hd'⟩ := write_msg hwf (mem_of_memEvS hin) rfl rfl
      exact ⟨t0 - 1, m', hm', (hDa d m' hd hpa' hd').1, by omega⟩
  · intro k m hm hbm
    obtain ⟨e, he, het, hlw⟩ := hW k m hm
    rcases qAW_writer hQw he het with ⟨d, rfl, hd⟩ | ⟨rfl, _⟩
    · obtain ⟨hpa, hda⟩ := PF.lw_amoSt hlw; exact (hDa d m hd hpa hda).2.1 hbm
    · obtain ⟨hpa, hda⟩ := PF.lw_st hlw; rw [hdb m hpa hda] at hbm; cases hbm

/-- A store of `dx` at `x`, then an AMO pair at `y` (data in `Dw`) above it (the writer of rows 10, 11: CoreLitA
`qSA`). -/
def qSA (x y : Int) (n : Nat) (aq rl : Bool) (dx : List (BitVec 8)) (Dw : List (BitVec 8) → Prop)
    (as0 vs0 as1 vs1 : List Dsrc) : Trace → Prop :=
  q3 (isSt x dx as0 vs0) (fun _ e1 => isAmoLd aq y n as1 e1)
    (fun e0 _ e2 => (∃ d, isAmoSt rl y d as1 vs1 e2 ∧ Dw d) ∧ tsOf e0 < tsOf e2)

theorem qSA_writer {x y : Int} {n : Nat} {aq rl : Bool} {dx : List (BitVec 8)} {Dw : List (BitVec 8) → Prop}
    {as0 vs0 as1 vs1 : List Dsrc} {ev : Trace} {e : PEv} {t : Nat} (hQ : qSA x y n aq rl dx Dw as0 vs0 as1 vs1 ev)
    (he : e ∈ ev) (ht : e.2 = some t) : e = (LStore false false x dx as0 vs0, some t) ∨
      ∃ d, e = (LAmoSt rl y d as1 vs1, some t) ∧ Dw d ∧
        ∃ t0, 0 < t0 ∧ (LStore false false x dx as0 vs0, some t0) ∈ ev ∧ t0 < t := by
  rcases q3_cases hQ with rfl | ⟨e0, rfl, ⟨t0, _, rfl⟩⟩ | ⟨e0, e1, rfl, ⟨t0, _, rfl⟩, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, e2, rfl, ⟨t0, h0, rfl⟩, ⟨_, rfl, _⟩, ⟨⟨d, ⟨t2, _, rfl⟩, hd⟩, hlt⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht; exact .inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl
    · cases ht; exact .inl rfl
    · cases ht
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht; exact .inl rfl
    · cases ht
    · cases ht; exact .inr ⟨d, rfl, hd, t0, h0, by simp, hlt⟩

/-- An AMO pair at `y` (data in `Dr`) reading below its write, then a load of `x` with no write to `x` between its
source and the AMO's write (the reader of rows 10, 11: CoreLitA `qAR`). -/
def qAR (M : List PMsg) (y x : Int) (n : Nat) (aq rl : Bool) (Dr : List (BitVec 8) → Prop)
    (as0 vs0 as1 : List Dsrc) : Trace → Prop :=
  q3 (isAmoLd aq y n as0) (fun e0 e1 => (∃ d, isAmoSt rl y d as0 vs0 e1 ∧ Dr d) ∧ src0 e0 < tsOf e1)
    (fun _ e1 e2 => isLd x n as1 e2 ∧ (noCmo M → ¬ writesIn M x (src0 e2) (tsOf e1)))

/-- **Rows 10, 11** (CoreLitA `amoRel_glue`, on the split pair): the reader `r`'s AMO read `cy ≠ 0` at `y`, which only
the writer `w`'s AMO writes there (data in `Dw`; the reader's own, data in `Dr`, does not write `cy` at `y`), above
`w`'s store to `x` (`qSA`); the reader's load of `x` is above its own AMO's write (`qAR`), so it cannot read the
image's 0. -/
theorem amoRel_glue (hpart : PartOk run M)
    (hwf : run.traceWf M) (hnc : noCmo M) {w r : Nat} {x y : Int} {n : Nat} {aq rl aq' rl' : Bool}
    {dx : List (BitVec 8)} {Dw Dr : List (BitVec 8) → Prop} {as0 vs0 as1 vs1 bs0 ws0 bs1 : List Dsrc}
    {cy : BitVec 8} {v : Nat} (hn : 0 < n) (hy : run.cfg.pcImg y = some 0) (hcy : cy ≠ 0)
    (hdx : ∀ m : PMsg, m.pa = x → m.data = dx →
      (m.byteAt x).isSome ∧ m.byteAt x ≠ some 0 ∧ m.byteAt y = none)
    (hDw : ∀ d (m : PMsg), Dw d → m.pa = y → m.data = d → m.byteAt x = none)
    (hDr : ∀ d (m : PMsg), Dr d → m.pa = y → m.data = d → m.byteAt y ≠ some cy ∧ m.byteAt x = none)
    (hQw : qSA x y n aq rl dx Dw as0 vs0 as1 vs1 (memEvS (run.trace w)))
    (hQr : qAR M y x n aq' rl' Dr bs0 ws0 bs1 (memEvS (run.trace r)))
    (hnot : ∀ h, h ≠ w → h ≠ r → memEvS (run.trace h) = []) (hv : cy.toNat = v % 256) :
    ¬ (run.obsLoad r 0 = some v ∧ run.obsLoad r 1 = some 0) := by
  rintro ⟨ho0, ho1⟩
  rw [obsLoad_memEvS] at ho0 ho1
  rcases q3_cases hQr with hev | ⟨e0, hev, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, hev, ⟨_, rfl, _⟩, ⟨⟨_, ⟨_, _, rfl⟩, _⟩, _⟩⟩ |
      ⟨e0, e1, e2, hev, hP0, ⟨⟨d1, ⟨t1, _, rfl⟩, hd1⟩, hsrc⟩, hP2, hord⟩
  · rw [hev] at ho0; simp [loadsOf] at ho0
  · rw [hev] at ho1; simp [loadsOf, PF.loadLikeTvs] at ho1
  · rw [hev] at ho1; simp [loadsOf, PF.loadLikeTvs] at ho1
  obtain ⟨u0, w0, r0, rfl, _⟩ := isAmoLd_cons hP0 hn
  obtain ⟨u1, w1, r1, rfl, _⟩ := isLd_cons hP2 hn
  have hm0 := mem_of_memEvS (τ := run.trace r) (e := (LAmoLd aq' y ((u0, w0) :: r0) bs0, none)) (by rw [hev]; simp)
  have hm1 := mem_of_memEvS (τ := run.trace r) (e := (LLoad false false x ((u1, w1) :: r1) bs1, none))
    (by rw [hev]; simp)
  rw [hev] at ho0 ho1
  simp only [loadsOf, List.filterMap_cons, PF.loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.map_some, Option.some.injEq] at ho0 ho1
  have ew0 : w0 = cy := BitVec.eq_of_toNat_eq (by rw [obsOf_b0 ho0, hv])
  have ew1 : w1 = 0 := BitVec.eq_of_toNat_eq (by rw [obsOf_b0 ho1]; rfl)
  subst ew0 ew1
  have hrd : ∀ e ∈ memEvS (run.trace r), ∀ t, e.2 = some t → e = (LAmoSt rl' y d1 bs0 ws0, some t) := by
    intro e he t ht
    rw [hev] at he
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl <;> cases ht; rfl
  -- the reader's AMO read `w`'s AMO, which is above `w`'s store to `x`
  obtain ⟨k, m, rfl, hm, hb⟩ := src_of_val (kit_read hwf hm0 rfl).1 hy hcy
  obtain ⟨tx, htx, hinx, hxk⟩ : ∃ tx, 0 < tx ∧
      (LStore false false x dx as0 vs0, some tx) ∈ memEvS (run.trace w) ∧ tx < k + 1 := by
    obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
    by_cases hhw : h = w
    · subst hhw
      rcases qSA_writer hQw he het with rfl | ⟨d, rfl, hd, t0, h0, hin, hlt⟩
      · obtain ⟨hpa, hda⟩ := PF.lw_st hlw; rw [(hdx m hpa hda).2.2] at hb; cases hb
      · exact ⟨t0, h0, hin, hlt⟩
    by_cases hhr : h = r
    · subst hhr
      obtain rfl := hrd e he _ het
      obtain ⟨hpa, hda⟩ := PF.lw_amoSt hlw
      exact absurd hb (hDr d1 m hd1 hpa hda).1
    · rw [hnot h hhw hhr] at he; cases he
  -- the reader's load of `x` read the image (no message holds 0 at `x`)
  have hu1 : u1 = 0 := by
    cases u1 with
    | zero => rfl
    | succ k1 =>
      exfalso
      obtain ⟨m1, hm1, hb1⟩ := memByte_succ (kit_read hwf hm1 rfl).1
      obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm1
      by_cases hhw : h = w
      · subst hhw
        rcases qSA_writer hQw he het with rfl | ⟨d, rfl, hd, _⟩
        · obtain ⟨hpa, hda⟩ := PF.lw_st hlw; exact (hdx m1 hpa hda).2.1 hb1
        · obtain ⟨hpa, hda⟩ := PF.lw_amoSt hlw; rw [hDw d m1 hd hpa hda] at hb1; cases hb1
      by_cases hhr : h = r
      · subst hhr
        obtain rfl := hrd e he _ het
        obtain ⟨hpa, hda⟩ := PF.lw_amoSt hlw; rw [(hDr d1 m1 hd1 hpa hda).2] at hb1; cases hb1
      · rw [hnot h hhw hhr] at he; cases he
  subst hu1
  have hs : k + 1 < t1 := hsrc
  obtain ⟨mx, hmx, hpax, hdx'⟩ := write_msg hwf (mem_of_memEvS hinx) rfl rfl
  have hw : writesIn M x 0 t1 := PF.writesIn_of (k := tx - 1) hmx (hdx mx hpax hdx').1 (by omega) (by omega)
  exact hord hnc hw

/-- The LB+lrsc writer's memory entries (CoreLitBase `ΨLS`, over `memEvS`): every timestamped entry is an `n`-byte
store at `z` or an `n`-byte exclusive store at `y`; its first load-like entry is an `n`-byte load at `x`, whose
byte-0 source is below every store at `z` writing 0 at byte 0 (no CMO ⇒; the successful SC's data dependency, M4;
after a failed SC `rd = 1`). -/
def qLS (M : List PMsg) (x y z : Int) (n : Nat) (ev : Trace) : Prop :=
  (∀ e ∈ ev, ∀ t, e.2 = some t → (∃ d sa sv, e.1 = LStore false false z d sa sv ∧ d.length = n) ∨
    ∃ d sa sv, e.1 = LExStore false false y d sa sv ∧ d.length = n) ∧
  ∀ tvs, (loadsOf ev).head? = some tvs → tvs.length = n ∧ ∃ sa, (LLoad false false x tvs sa, none) ∈ ev ∧
    (noCmo M → ∀ d as' vs' t, (LStore false false z d as' vs', some t) ∈ ev → d[0]? = some 0 →
      src0 (LLoad false false x tvs sa, none) < t)

/-- **THE LB+lrsc CONTRADICTION** (row lbLrsc, CoreLitBase `lrsc_contra`): hart `i` (`qLS`: `ld x; lr y; sc y; sd z`)
and hart `j` (`qLD`: `ld z; sd x`), the image non-zero at `x` and `z`, no other hart with a memory entry.  If both
first loads return 0: `i`'s read `j`'s store to `x` (`s0 = tj`), `j`'s read `i`'s store to `z` with byte 0 = 0
(`s1 = tz`); `s0 < tz` (`qLS`) and `s1 < tj` (`qLD`). -/
theorem lrsc_contra (hpart : PartOk run M)
    (hwf : run.traceWf M) (hnc : noCmo M) {i j : Nat} {x y z : Int} {n : Nat} {bs0 bs1 ws1 : List Dsrc}
    {bx bz : BitVec 8} (hn : 0 < n) (hx : run.cfg.pcImg x = some bx) (hbx : bx ≠ 0)
    (hz : run.cfg.pcImg z = some bz) (hbz : bz ≠ 0)
    (hYX : ∀ m : PMsg, m.pa = y → m.data.length = n → m.byteAt x = none)
    (hZX : ∀ m : PMsg, m.pa = z → m.data.length = n → m.byteAt x = none)
    (hXZ : ∀ m : PMsg, m.pa = x → m.data.length = n → m.byteAt z = none)
    (hYZ : ∀ m : PMsg, m.pa = y → m.data.length = n → m.byteAt z = none)
    (hZZ : ∀ m : PMsg, m.pa = z → m.byteAt z = m.data[0]?)
    (hQi : qLS M x y z n (memEvS (run.trace i))) (hQj : qLD M z x n bs0 bs1 ws1 (memEvS (run.trace j)))
    (hnot : ∀ h, h ≠ i → h ≠ j → memEvS (run.trace h) = []) :
    ¬ (run.obsLoad i 0 = some 0 ∧ run.obsLoad j 0 = some 0) := by
  rintro ⟨ho0, ho1⟩
  rw [obsLoad_memEvS] at ho0 ho1
  obtain ⟨tvs0, hh0, hv0⟩ : ∃ tvs, (loadsOf (memEvS (run.trace i))).head? = some tvs ∧ obsOf tvs = 0 := by
    cases hq : loadsOf (memEvS (run.trace i)) with
    | nil => rw [hq] at ho0; cases ho0
    | cons t rest => rw [hq] at ho0; simp at ho0; exact ⟨t, rfl, ho0⟩
  obtain ⟨hl0, sa, hin0, hQ3⟩ := hQi.2 tvs0 hh0
  obtain ⟨s0, b0, r0, rfl⟩ := tvs_cons hl0 hn
  obtain rfl : b0 = 0 := BitVec.eq_of_toNat_eq (by rw [obsOf_b0 hv0]; rfl)
  -- the writer of a message, by its author
  have hW : ∀ k (m : PMsg), M[k]? = some m → ((m.pa = z ∧ ∃ d sa sv, m.data = d ∧ d.length = n ∧
      (LStore false false z d sa sv, some (k + 1)) ∈ memEvS (run.trace i)) ∨ (m.pa = y ∧ m.data.length = n)) ∨
      ∃ d, d.length = n ∧ m.pa = x ∧ m.data = d ∧
        (LStore false false x d bs1 ws1, some (k + 1)) ∈ memEvS (run.trace j) := by
    intro k m hm
    obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
    by_cases hhi : h = i
    · subst hhi
      left
      rcases hQi.1 e he _ het with ⟨d, as', vs', hl, hd⟩ | ⟨d, as', vs', hl, hd⟩ <;> rw [hl] at hlw
      · obtain ⟨hpa, hda⟩ := PF.lw_st hlw
        refine .inl ⟨hpa, d, as', vs', hda, hd, ?_⟩
        rw [show (LStore false false z d as' vs', some (k + 1)) = e by rw [← hl, ← het]]; exact he
      · obtain ⟨hpa, hda⟩ := PF.lw_sc hlw; exact .inr ⟨hpa, by rw [hda, hd]⟩
    by_cases hhj : h = j
    · subst hhj
      obtain ⟨d, hd, rfl⟩ := PF.qLD_writer hQj he het
      obtain ⟨hpa, hda⟩ := PF.lw_st hlw
      exact .inr ⟨d, hd, hpa, hda, he⟩
    · rw [hnot h hhi hhj] at he; cases he
  -- `i`'s load read `j`'s store to `x` at `s0`
  obtain ⟨k0, m0, rfl, hm0, hmb0⟩ := src_of_val (kit_read hwf (mem_of_memEvS hin0) rfl).1 hx (Ne.symm hbx)
  obtain ⟨dj, hdj, -, -, hinj⟩ : ∃ d, d.length = n ∧ m0.pa = x ∧ m0.data = d ∧
      (LStore false false x d bs1 ws1, some (k0 + 1)) ∈ memEvS (run.trace j) := by
    rcases hW k0 m0 hm0 with (⟨hpa, d, _, _, hda, hd, _⟩ | ⟨hpa, hd⟩) | h
    · rw [hZX m0 hpa (by rw [hda, hd])] at hmb0; cases hmb0
    · rw [hYX m0 hpa hd] at hmb0; cases hmb0
    · exact h
  -- `j`'s entries: its load at `z`, then that store, above every source of the load
  rcases PF.q2_cases hQj with hev | ⟨e0, hev, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, hev, ⟨tvs1, rfl, hl1⟩, ⟨d1, _, ⟨t1, _, rfl⟩, hord⟩⟩
  · rw [hev] at hinj; cases hinj
  · rw [hev, List.mem_singleton] at hinj; cases hinj
  have ht1 : t1 = k0 + 1 := by
    rw [hev] at hinj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hinj
    rcases hinj with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · exact (Option.some.inj h2).symm
  obtain ⟨s1, b1, r1, rfl⟩ := tvs_cons hl1 hn
  rw [hev] at ho1
  simp only [loadsOf, List.filterMap_cons, PF.loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq] at ho1
  obtain rfl : b1 = 0 := BitVec.eq_of_toNat_eq (by rw [obsOf_b0 ho1]; rfl)
  have hm1 := mem_of_memEvS (τ := run.trace j) (e := (LLoad false false z ((s1, 0) :: r1) bs0, none))
    (by rw [hev]; simp)
  -- `j`'s load read `i`'s store to `z` with byte 0 = 0, above `i`'s load
  obtain ⟨k1, m1, rfl, hm1', hmb1⟩ := src_of_val (kit_read hwf hm1 rfl).1 hz (Ne.symm hbz)
  have hlt0 : k0 + 1 < k1 + 1 := by
    rcases hW k1 m1 hm1' with (⟨hpa, d, as', vs', hda, _, hin⟩ | ⟨hpa, hd⟩) | ⟨d, hd, hpa, hda, _⟩
    · exact hQ3 hnc d as' vs' _ hin (by rw [← hda, ← hZZ m1 hpa, hmb1])
    · rw [hYZ m1 hpa hd] at hmb1; cases hmb1
    · rw [hXZ m1 hpa (by rw [hda, hd])] at hmb1; cases hmb1
  have h3 : k1 + 1 < t1 := hord hnc (k1 + 1, 0) (List.mem_cons_self ..)
  omega

/-- An AMO hart's memory entries (CoreLitPI `qPI`, on the split pair): its AMO at `a` (data in `Da` of the answers),
the read's byte-0 source below the write and no other hart's write to byte `a` in between (`exclOk`). -/
def qPI (M : List PMsg) (h : Nat) (a : Int) (n : Nat) (Da : List (Nat × BitVec 8) → List (BitVec 8) → Prop)
    (asrc vsrc : List Dsrc) : Trace → Prop :=
  q2 (isAmoLd false a n asrc) (fun e0 e1 => (∃ d, isAmoSt false a d asrc vsrc e1 ∧ Da (tvsOf e0) d) ∧
    src0 e0 < tsOf e1 ∧ ¬ writesInBy M (fun tid => tid ≠ some h) a (src0 e0) (tsOf e1 - 1))

/-- **THE WRITER OF A MESSAGE among AMO harts** (CoreLitPI `pi_writer`, on the split pair): its author `h < N`, whose
AMO pair wrote it, with the read's facts (`qPI`). -/
theorem pi_writer (hpart : PartOk run M)
    (hwf : run.traceWf M) {N : Nat} {a : Int} {n : Nat} {Da : List (Nat × BitVec 8) → List (BitVec 8) → Prop}
    {asrc vsrc : List Dsrc} (hQ : ∀ h, h < N → qPI M h a n Da asrc vsrc (memEvS (run.trace h)))
    (hout : ∀ h, N ≤ h → memEvS (run.trace h) = []) {k : Nat} {m : PMsg} (hm : M[k]? = some m) :
    ∃ h, h < N ∧ m.tid = some h ∧ ∃ tvs, (LAmoLd false a tvs asrc, none) ∈ memEvS (run.trace h) ∧
      (LAmoSt false a m.data asrc vsrc, some (k + 1)) ∈ memEvS (run.trace h) ∧ tvs.length = n ∧ m.pa = a ∧
      Da tvs m.data ∧ src0 (LAmoLd false a tvs asrc, none) < k + 1 ∧
      ¬ writesInBy M (fun tid => tid ≠ some h) a (src0 (LAmoLd false a tvs asrc, none)) k := by
  have hkl : k < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨h, ⟨hin, -⟩, -⟩ := hpart (k + 1) (by omega) (by omega)
  unfold PFRun.fulfils fulfilsOf at hin
  obtain ⟨e, he, het⟩ := List.mem_filterMap.1 hin
  have hx := (hwf h e he).2
  rw [het] at hx
  rcases hlw : labelWrite e.1 with _ | ⟨b, d⟩
  · simp only [hlw] at hx
  simp only [hlw] at hx
  obtain ⟨m', hm', hpa, hdata, htid'⟩ := hx
  simp only [Nat.add_sub_cancel] at hm'; rw [hm] at hm'; cases hm'
  have hme : e ∈ memEvS (run.trace h) := List.mem_filter.2 ⟨he, isMemL_wr (by rw [hlw]; rfl)⟩
  have hh : h < N := Nat.lt_of_not_le fun hN => by rw [hout h hN] at hme; cases hme
  rcases q2_cases (hQ h hh) with hev | ⟨e0, hev, ⟨_, rfl, _⟩⟩ |
      ⟨e0, e1, hev, ⟨tvs, rfl, hl⟩, ⟨⟨d', ⟨t1, _, rfl⟩, hd⟩, hsrc, hex⟩⟩
  · rw [hev] at hme; cases hme
  · rw [hev, List.mem_singleton] at hme; subst hme; cases het
  · rw [hev] at hme
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hme
    rcases hme with rfl | rfl
    · cases het
    · cases het
      simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      obtain ⟨rfl, rfl⟩ := hlw
      refine ⟨h, hh, htid', tvs, by rw [hev]; simp, by rw [hdata, hev]; simp, hl, hpa, by rw [hdata]; exact hd,
        hsrc, by simpa [tsOf] using hex⟩

end glue

end Weak.Prom.SailL
