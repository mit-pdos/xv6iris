/-
Weak/Prom: **THE WALK AND THE PROGRAM HALF'S RUNS** (plan of record rev 2 §1.2 "Program cover", §2 lane A1b;
decisions Rev 3 delta 3).

The walker `wkX` (SailS0WalkX.lean) follows emission v2 node by node; this file states the correspondence for the
program half ALONE (`progRun (PF.anyFab (pstepV2P P)) ()`: any answers, any fabric, every platform `P`):
* `walk_inv_step` — **one emission step from a node whose walk succeeds (for every SC outcome and stream) IS one walk
  step**: the next state is the walk's successor, the label an instance of the walk's templates (the SC outcome moved
  by `gs`, the stream by `g`).  A fetch is faithful to the walk's image (`fetchOk F`).  `SailL.wp_walk` is this lemma
  plus one `wpH_lift` per step (SailLWalk.lean).
* `walk_inv_park` — the exception (lane A6): a barrier with a PARKED half (FENCE.TSO's `rw,w`, `parkedNode`) steps
  to the parked state, whose only step is the half (`pstepV2P_park`); the two labels instantiate the walk's next
  templates (`wkX`'s barrier arm, `parkTm`).
* `progRun_walk` — every program-half run from such a node, with faithful fetches, is a template PREFIX of the walk
  at some SC outcome and stream, and then does not sit at a Sail error node (`¬ HL.sailErr`), or it COMPLETES the
  walk's templates and continues from the walk's end (`.pure ()`, the walk's file and channel).
* `walk_run` — the converse: a walk at `(sc, la)` and any complete instance of its templates that shows Emit's LR/SC
  guards (`ExOkL`: lane C3's A-EXAL, which the walker does not check — merge note, lane C4) is a program-half run from
  the node to the walk's end (its non-silent labels are the instance).
* the boundary: `bndOk` (clean, or only the SC's end-of-instruction `LExFail` pending), `pstepV2P_bndClean` (the
  only step is `LInstr` to the next cycle `riscvStepP P tick`), `pstepV2P_bndSC`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0WalkX

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image Dsrc depsCtrl depsAddr depsVsrc eregNum ebarPark ibOfBvn paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL
open PLabel

/-! ## 1. One emission step at a node is one walk step -/

/-- At a node (not a boundary) with no parked fence half, the step at platform `P` is the step at the model's own
predicate: the predicate is read only at the boundary. -/
theorem pstepV2_of_P {P : BitVec 64 → Bool} {cpu : CPU} {call : _} {k : _} {rs : RegFile} {ix : Ix}
    {d d' : DevStates} {l : PLabel} {s' : HState}
    (h : pstepV2P P ⟨cpu, (FreeM.impure call k : SailM Unit), rs, none, ix⟩ d l s' d') :
    pstepV2 ⟨cpu, FreeM.impure call k, rs, none, ix⟩ d l s' d' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, h3⟩
  cases call with
  | error e => exact h2
  | ok o => cases o <;> exact h2

/-- The converse of `pstepV2_of_P`. -/
theorem pstepV2P_of {P : BitVec 64 → Bool} {cpu : CPU} {call : _} {k : _} {rs : RegFile} {ix : Ix}
    {d d' : DevStates} {l : PLabel} {s' : HState}
    (h : pstepV2 ⟨cpu, (FreeM.impure call k : SailM Unit), rs, none, ix⟩ d l s' d') :
    pstepV2P P ⟨cpu, FreeM.impure call k, rs, none, ix⟩ d l s' d' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, h3⟩
  cases call with
  | error e => exact h2
  | ok o => cases o <;> exact h2

/-- A barrier node with a parked half (FENCE.TSO's, `ebarPark`): its step parks the half (`walk_inv_park`). -/
def parkedNode : SailM Unit → Bool
  | .impure (.ok (.barrier b)) _ => (ebarPark b).isSome
  | _ => false

/-- **ONE EMISSION STEP IS ONE WALK STEP**: from a node whose walk succeeds for every SC outcome and stream (no
parked-half barrier: `walk_inv_park`), a step with a faithful fetch lands at the continuation `k a` with the walk's
next file and channel, its label instantiates the walk's next templates `ts`, and the walk at the node is
`xwrap ts wr rd` of the walk at the successor (the SC outcome moved by `gs`, the stream by `g`). -/
theorem walk_inv_step {F : Image} {cpu : CPU} {call : _} {k : _} {rs : RegFile} {ix : Ix} {wd : List Register}
    {d d' : DevStates} {l : PLabel} {s' : HState}
    (hw0 : ∀ sc la, ∃ res, wkX F la sc rs ix wd (FreeM.impure call k : SailM Unit) = some res)
    (hp : pstepV2 ⟨cpu, FreeM.impure call k, rs, none, ix⟩ d l s' d') (hf : fetchOk F l)
    (hnp : parkedNode (FreeM.impure call k) = false) :
    ∃ (a : Sail.ArchSem.Effect.ret call) (rs' : RegFile) (ix' : Ix) (wd' : List Register) (ts : List Tm)
      (wr rd : List Register) (gs : Bool → Bool) (g : LAns → LAns),
      s' = ⟨cpu, k a, rs', none, ix'⟩ ∧ okL ts (labL l) ∧
      ∀ sc la, wkX F (g la) (gs sc) rs ix wd (FreeM.impure call k) = xwrap ts wr rd (wkX F la sc rs' ix' wd' (k a)) := by
  have nope : ∀ {X : Prop}, (∀ la, wkX F la false rs ix wd (FreeM.impure call k : SailM Unit) = none) → X :=
    fun hn => by obtain ⟨res, h⟩ := hw0 false (fun _ _ => 0); rw [hn] at h; cases h
  -- a silent event with an unchanged channel
  have sil : ∀ (a : Sail.ArchSem.Effect.ret call) (ix' : Ix), s' = ⟨cpu, k a, rs, none, ix'⟩ → l = LSilent →
      (∀ sc la, wkX F la sc rs ix wd (FreeM.impure call k) = wkX F la sc rs ix' wd (k a)) →
      ∃ (a : Sail.ArchSem.Effect.ret call) (rs' : RegFile) (ix' : Ix) (wd' : List Register) (ts : List Tm)
        (wr rd : List Register) (gs : Bool → Bool) (g : LAns → LAns),
        s' = ⟨cpu, k a, rs', none, ix'⟩ ∧ okL ts (labL l) ∧
        ∀ sc la, wkX F (g la) (gs sc) rs ix wd (FreeM.impure call k) =
          xwrap ts wr rd (wkX F la sc rs' ix' wd' (k a)) :=
    fun a ix' hs hl hw => ⟨a, rs, ix', wd, [], [], [], id, id, hs, by subst hl; trivial,
      fun sc la => by rw [xwrap_nil]; exact hw sc la⟩
  cases call with
  | error e => exact nope (fun la => rfl)
  | ok o =>
    cases o with
    | regRead r =>
      obtain ⟨rfl, rfl⟩ := pstepV2_regRead hp
      exact ⟨rs r, rs, rdIx ix r, wd, _, [], _, id, id, rfl, okL_labTm _, fun sc la => rfl⟩
    | regWrite r v =>
      obtain ⟨rfl, rfl⟩ := pstepV2_regWrite hp
      exact ⟨PUnit.unit, rs.set r v, wrIx ix r, r :: wd, _, [r], [], id, id, rfl, okL_labTm _, fun sc la => rfl⟩
    | instrAnnounce n v =>
      obtain ⟨rfl, rfl⟩ := pstepV2_instrAnnounce hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | branchAnnounce n a =>
      obtain ⟨rfl, rfl⟩ := pstepV2_branchAnnounce hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | cycleCount =>
      obtain ⟨rfl, rfl⟩ := pstepV2_cycleCount hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | message str =>
      obtain ⟨rfl, rfl⟩ := pstepV2_message hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | cacheOp c =>
      obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | tlbi c =>
      obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | translationStart c =>
      obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | translationEnd c =>
      obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | returnException c =>
      obtain ⟨rfl, rfl⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
      exact sil () _ rfl rfl (fun sc la => rfl)
    | takeException c =>
      obtain ⟨_, h⟩ := pstepV2_node hp
      simp only [hnodeStep] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact sil () _ rfl rfl (fun sc la => rfl)
    | getCycleCount => exact nope (fun la => rfl)
    | choose c => exact nope (fun la => rfl)
    | readRam a b c => exact nope (fun la => rfl)
    | writeRam a b c v => exact nope (fun la => rfl)
    | barrier b =>
      cases hb : ebarPark b with
      | some f => simp [parkedNode, hb] at hnp
      | none =>
        cases hq : amoBusy ix with
        | true => exact nope (fun la => by simp only [wkX, hq, ↓reduceIte])
        | false =>
        obtain ⟨rfl, hp'⟩ := pstepV2_barrier hp
        rw [hb] at hp'
        subst hp'
        exact ⟨(), rs, ix, wd, _, [], [], id, id, rfl, okL_labTm _,
          fun sc la => by
            (simp only [wkX, hb, hq, parkTm_none, List.append_nil, Bool.false_eq_true, ↓reduceIte]) <;> rfl⟩
    | memRead n va req =>
      cases hdev : devAddr req.pa with
      | true => exact nope (fun la => by simp only [wkX, hdev, ↓reduceIte])
      | false =>
      obtain ⟨_, hr⟩ := inv_memRead hdev hp
      unfold ramRead at hr
      obtain ⟨httw, hr⟩ := hr
      cases hq : amoBusy ix with
      | true => exact nope (fun la => by simp only [wkX, hdev, httw, hq, Bool.false_eq_true, ↓reduceIte])
      | false =>
      cases hif : akIfetch req.access_kind with
      | true =>
        rw [if_pos hif] at hr
        obtain ⟨wv, tvs, hans, rfl, rfl⟩ := hr
        cases hiw : imgWord F (paZ req.pa) n with
        | none => exact nope (fun la => by
            simp only [wkX, hdev, httw, hq, hif, hiw, Bool.false_eq_true, ↓reduceIte])
        | some wF =>
          have hww : wv = wF := by
            apply bv_eq_of_nthByte
            intro j hj
            have hFj := nthByte_imgWord F _ n wF hiw j hj
            have hjl : j < tvs.length := by rw [hans.1]; exact hj
            have := hf j hjl (by rw [hFj]; rfl)
            rw [hFj] at this
            rw [← answers_nthByte hans j hj]
            exact (Option.some.inj this).symm
          subst hww
          exact ⟨.Ok (wv, none), rs, ix, wd, [.rd n wv (fun tvs => LIFetch (paZ req.pa) tvs)], [], [], id, id, rfl,
            by rw [labL_ns rfl]; exact ⟨⟨tvs, hans, rfl⟩, trivial⟩,
            fun sc la => by simp only [wkX, hdev, httw, hq, hif, hiw, Bool.false_eq_true, ↓reduceIte]; rfl⟩
      | false =>
        rw [if_neg (by rw [hif]; simp)] at hr
        cases hex : akExcl req.access_kind with
        | true =>
          -- the exclusive read: an LR's `LExLoad`, or an AMO's read half `LAmoLd`
          rw [if_pos hex] at hr
          obtain ⟨wv, tvs, hans, hm', hcpu', hrs', hfn', hr⟩ := hr
          obtain ⟨cpu', m', rs', fn', ix'⟩ := s'
          simp only at hm' hcpu' hrs' hfn' hr
          subst cpu' m' rs' fn'
          cases hlr : isLR ix.bits with
          | true =>
            rw [if_pos hlr] at hr
            obtain ⟨-, -, rfl, hix⟩ := hr
            subst ix'
            exact ⟨.Ok (wv, none), rs, ix, wd, [.rd n wv (fun tvs => LExLoad (akAcq req.access_kind)
              (akStrong req.access_kind) (paZ req.pa) tvs (depsAddr (v2Roles ix.bits)))], [], [], id,
              LAns.cons (fun j => nthByte wv j), rfl,
              by rw [labL_ns rfl]; exact ⟨⟨tvs, hans, rfl⟩, trivial⟩,
              fun sc la => by
                simp only [wkX, hdev, httw, hq, hif, hex, hlr, Bool.false_eq_true, ↓reduceIte, LAns.cons_zero,
                  LAns.tl_cons, wordOf_nthByte]
                rfl⟩
          | false =>
            rw [if_neg (by rw [hlr]; simp)] at hr
            obtain ⟨hrn, hwn, rfl, hix⟩ := hr
            subst ix'
            have hfr : (ix.amoRd.isNone && !ix.amoWr) = true := by simp [hrn, hwn]
            exact ⟨.Ok (wv, none), rs, _, wd, [.rd n wv (fun tvs => LAmoLd (akAcq req.access_kind) (paZ req.pa) tvs
              (depsAddr (v2Roles ix.bits)))], [], [], id, LAns.cons (fun j => nthByte wv j), rfl,
              by rw [labL_ns rfl]; exact ⟨⟨tvs, hans, rfl⟩, trivial⟩,
              fun sc la => by
                rw [answers_snd hans]
                simp only [wkX, hdev, httw, hq, hif, hex, hlr, hfr, Bool.false_eq_true, ↓reduceIte,
                  LAns.cons_zero, LAns.tl_cons, wordOf_nthByte]
                rfl⟩
        | false =>
        rw [if_neg (by rw [hex]; simp)] at hr
        cases hspl : splittable ix.bits n with
        | true => exact nope (fun la => by
            simp only [wkX, hdev, httw, hq, hif, hex, hspl, Bool.false_eq_true, ↓reduceIte])
        | false =>
        by_cases hn0 : n = 0
        · exact nope (fun la => by
            simp only [wkX, hdev, httw, hq, hif, hex, hspl, Bool.false_eq_true, ↓reduceIte, if_pos hn0])
        cases hra : ix.racc.isEmpty with
        | false => exact nope (fun la => by
            simp only [wkX, hdev, httw, hq, hif, hex, hspl, hn0, hra, Bool.false_eq_true, ↓reduceIte])
        | true =>
        have hrn : ix.racc = [] := List.isEmpty_iff.1 hra
        obtain ⟨tvs, _, _, hsp, rfl, hr2⟩ := hr
        have htl : tvs.length = n := hsp.resolve_left (by rw [hspl]; simp)
        rw [hrn, List.length_nil, Nat.zero_add, if_pos htl] at hr2
        obtain ⟨wv, hans, rfl⟩ := hr2
        rw [List.map_nil, List.nil_append] at hans
        exact ⟨.Ok (wv, none), rs, _, wd, [.rd n wv (fun tvs => LLoad (akAcq req.access_kind)
          (akStrong req.access_kind) (paZ req.pa + ix.racc.length) tvs (depsAddr (v2Roles ix.bits)))], [], [], id,
          LAns.cons (fun j => nthByte wv j), rfl,
          by rw [labL_ns rfl, hrn]; exact ⟨⟨tvs, hans, rfl⟩, trivial⟩,
          fun sc la => by
            simp only [wkX, hdev, httw, hq, hif, hex, hspl, hn0, hra, Bool.false_eq_true, ↓reduceIte, LAns.cons_zero,
              LAns.tl_cons, wordOf_nthByte]
            try rfl⟩
    | memWrite n va req =>
      cases hv : req.value with
      | none => exact nope (fun la => by simp only [wkX, hv])
      | some v =>
      cases hdev : devAddr req.pa with
      | true => exact nope (fun la => by simp only [wkX, hv, hdev, ↓reduceIte])
      | false =>
      obtain ⟨_, hr⟩ := inv_memWrite hv hdev hp
      simp only [ramWrite] at hr
      obtain ⟨hn0, hr⟩ := hr
      cases hex : akExcl req.access_kind with
      | true =>
        rw [if_pos hex] at hr
        cases hsc : isSC ix.bits with
        | true =>
          -- the SC write: the walk at the outcome the machine took
          rw [if_pos hsc] at hr
          obtain ⟨-, hwf, hr⟩ := hr
          cases hq : amoBusy ix with
          | true => exact nope (fun la => by
              simp only [wkX, hv, hdev, hn0, hex, hsc, hq, Bool.or_true, Bool.false_eq_true, ↓reduceIte])
          | false =>
          have hfr : (ix.amoWr || amoBusy ix) = false := by simp [hwf, hq]
          rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨.Ok (some true), rs, _, wd, [.lab (LExStore (akStrong req.access_kind) (akRel req.access_kind)
              (paZ req.pa) (Weak.WeakInterpProj.wbytes n v) (depsAddr (v2Roles ix.bits))
              (depsVsrc (v2Roles ix.bits)))], [], [], (fun _ => true), id, rfl,
              by rw [labL_ns rfl]; exact ⟨rfl, trivial⟩,
              fun sc la => by
                simp only [wkX, hv, hdev, hn0, hex, hsc, hfr, Bool.false_eq_true, ↓reduceIte, id]
                rw [wkX_sc_irrel F _ _ true sc _ _ _ rfl]
                try rfl⟩
          · exact ⟨.Err (), rs, _, wd, [.lab LExFail], [], [], (fun _ => false), id, rfl,
              by rw [labL_ns rfl]; exact ⟨rfl, trivial⟩,
              fun sc la => by
                simp only [wkX, hv, hdev, hn0, hex, hsc, hfr, Bool.false_eq_true, ↓reduceIte, id]
                rw [wkX_sc_irrel F _ _ false sc _ _ _ rfl]
                try rfl⟩
        | false =>
          -- the AMO write half (A-AMO)
          rw [if_neg (by rw [hsc]; simp)] at hr
          obtain ⟨⟨old, ho, hl⟩, hwf, rfl, rfl⟩ := hr
          exact ⟨.Ok (some true), rs, _, wd, [.lab (LAmoSt (akAcq req.access_kind) (paZ req.pa)
            (Weak.WeakInterpProj.wbytes n v) (depsAddr (v2Roles ix.bits)) (depsVsrc (v2Roles ix.bits)))], [], [],
            id, id, rfl, by rw [labL_ns rfl]; exact ⟨rfl, trivial⟩,
            fun sc la => by
              simp only [wkX, hv, hdev, hn0, hex, hsc, ho, hl, hwf, _root_.and_self, Bool.false_eq_true,
                ↓reduceIte, id]
              try rfl⟩
      | false =>
      rw [if_neg (by rw [hex]; simp)] at hr
      cases hq : amoBusy ix with
      | true => exact nope (fun la => by
          simp only [wkX, hv, hdev, hn0, hex, hq, Bool.false_eq_true, ↓reduceIte])
      | false =>
      cases hspl : splittable ix.bits n with
      | true => exact nope (fun la => by
          simp only [wkX, hv, hdev, hn0, hex, hq, hspl, Bool.false_eq_true, ↓reduceIte])
      | false =>
      by_cases hwo : ix.woff = 0
      · obtain ⟨c, _, _, hsp, rfl, hr2⟩ := hr
        have hc : c = n := hsp.resolve_left (by rw [hspl]; simp)
        subst hc
        rw [if_pos (by omega)] at hr2
        subst hr2
        exact ⟨.Ok (some true), rs, _, wd, [.lab (LStore (akStrong req.access_kind) (akRel req.access_kind)
          (paZ req.pa + ix.woff) (((Weak.WeakInterpProj.wbytes c v).drop ix.woff).take c)
          (depsAddr (v2Roles ix.bits)) (depsVsrc (v2Roles ix.bits)))], [], [], id, id, rfl,
          by rw [labL_ns rfl]; exact ⟨rfl, trivial⟩,
          fun sc la => by simp only [wkX, hv, hdev, hn0, hex, hq, hspl, hwo, Bool.false_eq_true, ↓reduceIte]; rfl⟩
      · exact nope (fun la => by
          simp only [wkX, hv, hdev, hn0, hex, hq, hspl, hwo, Bool.false_eq_true, ↓reduceIte])

/-- **THE PARKED HALF IS PART OF THE WALK STEP** (lane A6): from a node whose walk succeeds, a barrier with a parked
half (FENCE.TSO) steps to the parked state; its label and then the parked half's (the parked state's only step,
`pstepV2P_park`) instantiate the walk's next templates `ts`. -/
theorem walk_inv_park {F : Image} {cpu : CPU} {call : _} {k : _} {rs : RegFile} {ix : Ix} {wd : List Register}
    {d d' : DevStates} {l : PLabel} {s' : HState}
    (hw0 : ∀ sc la, ∃ res, wkX F la sc rs ix wd (FreeM.impure call k : SailM Unit) = some res)
    (hp : pstepV2 ⟨cpu, FreeM.impure call k, rs, none, ix⟩ d l s' d')
    (hpk : parkedNode (FreeM.impure call k) = true) :
    ∃ (a : Sail.ArchSem.Effect.ret call) (pr pw sr sw : Bool) (ts : List Tm),
      s' = ⟨cpu, k a, rs, some (pr, pw, sr, sw), ix⟩ ∧ okL ts (labL l ++ [LFence pr pw sr sw]) ∧
      ∀ sc la, wkX F la sc rs ix wd (FreeM.impure call k) = xwrap ts [] [] (wkX F la sc rs ix wd (k a)) := by
  cases call with
  | error e => simp [parkedNode] at hpk
  | ok o =>
    cases o
    case barrier b =>
      obtain ⟨rfl, rfl⟩ := pstepV2_barrier hp
      cases hb : ebarPark b with
      | none => simp [parkedNode, hb] at hpk
      | some p =>
        obtain ⟨pr, pw, sr, sw⟩ := p
        cases hq : amoBusy ix with
        | true =>
          obtain ⟨res, e⟩ := hw0 false (fun _ _ => 0)
          simp only [wkX, hq, ↓reduceIte, reduceCtorEq] at e
        | false =>
        exact ⟨(), pr, pw, sr, sw, labTm (barLabel b) ++ parkTm (some (pr, pw, sr, sw)), rfl,
          okL_append (okL_labTm _) ⟨rfl, trivial⟩,
          fun sc la => by simp only [wkX, hb, hq, Bool.false_eq_true, ↓reduceIte]⟩
    all_goals first | cases hpk | simp [parkedNode] at hpk

/-- THE PARKED HALF at platform `P` (Emit `hstep`'s parked arm, PInv `pstepV2_park`): the only step. -/
theorem pstepV2P_park {P : BitVec 64 → Bool} {cpu : CPU} {m : SailM Unit} {rs : RegFile} {ix : Ix}
    {pr pw sr sw : Bool} {d d' : DevStates} {l : PLabel} {h' : HState}
    (h : pstepV2P P ⟨cpu, m, rs, some (pr, pw, sr, sw), ix⟩ d l h' d') :
    l = LFence pr pw sr sw ∧ h' = ⟨cpu, m, rs, none, ix⟩ := by
  obtain ⟨_, h1, _, h3⟩ := h
  exact ⟨h1, h3⟩

/-- A prefix of a complete instance is a prefix instance. -/
theorem pfxL_of_okL : ∀ {ts : List Tm} {A B : List PLabel} (X : List Tm), okL ts (A ++ B) → pfxL (ts ++ X) A
  | _, [], _, _, _ => pfxL_nil _
  | _ :: _, _ :: _, _, X, h => ⟨h.1, pfxL_of_okL X h.2⟩
  | [], _ :: _, _, _, h => h.elim

/-! ## 2. Program-half runs from a node -/

/-- The non-silent labels of a label stream. -/
def nsL (L : List PLabel) : List PLabel := L.flatMap labL

@[simp] theorem nsL_nil : nsL [] = [] := rfl

@[simp] theorem nsL_cons (l : PLabel) (L : List PLabel) : nsL (l :: L) = labL l ++ nsL L := List.flatMap_cons ..

theorem nsL_append (L1 L2 : List PLabel) : nsL (L1 ++ L2) = nsL L1 ++ nsL L2 := List.flatMap_append ..

/-- A label of a prefix instance is an instance of one of the templates. -/
theorem pfxL_mem : ∀ {ts : List Tm} {ls : List PLabel}, pfxL ts ls → ∀ {l : PLabel}, l ∈ ls → ∃ T ∈ ts, T.ok l
  | _, [], _, _, hl => by cases hl
  | T :: ts, l :: ls, h, l', hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨T, List.mem_cons_self .., h.1⟩
    · obtain ⟨T', hT', h'⟩ := pfxL_mem h.2 hl
      exact ⟨T', List.mem_cons_of_mem _ hT', h'⟩
  | [], _ :: _, h, _, _ => h.elim

/-- A label of a complete instance is an instance of one of the templates. -/
theorem okL_mem : ∀ {ts : List Tm} {ls : List PLabel}, okL ts ls → ∀ {l : PLabel}, l ∈ ls → ∃ T ∈ ts, T.ok l
  | _, [], _, _, hl => by cases hl
  | T :: ts, l :: ls, h, l', hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨T, List.mem_cons_self .., h.1⟩
    · obtain ⟨T', hT', h'⟩ := okL_mem h.2 hl
      exact ⟨T', List.mem_cons_of_mem _ hT', h'⟩
  | [], _ :: _, h, _, _ => h.elim

/-- A node whose walk succeeds is no Sail error node (the walker refuses `.error`). -/
theorem not_sailErr_of_walk {F : Image} {la : LAns} {sc : Bool} {rs : RegFile} {ix : Ix} {wd : List Register}
    {m : SailM Unit} (h : ∃ res, wkX F la sc rs ix wd m = some res) (s : HState) (hm : s.m = m) :
    ¬ HL.sailErr s := by
  rintro ⟨e, k, he⟩
  rw [hm] at he
  subst he
  obtain ⟨res, h⟩ := h
  cases h

/-- **`progRun_walk`** (plan rev 2 §1.2): every program-half run (any answers, any fabric, platform `P`) from a node
whose walk succeeds for every SC outcome and stream, with faithful fetches, is a template PREFIX of the walk at some
SC outcome and stream and does not end at a Sail error node, or it COMPLETES the walk's templates (`okL`) and then runs
on from the walk's end (`.pure ()` at the walk's file and channel). -/
theorem progRun_walk {P : BitVec 64 → Bool} {F : Image} {cpu : CPU} :
    ∀ (L : List PLabel) (m : SailM Unit) (rs : RegFile) (ix : Ix) (wd : List Register) (q : HState),
    (∀ sc la, ∃ res, wkX F la sc rs ix wd m = some res) →
    progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, m, rs, none, ix⟩ L q → (∀ l ∈ L, fetchOk F l) →
    ∃ sc la res, wkX F la sc rs ix wd m = some res ∧
      ((pfxL res.2.1 (nsL L) ∧ ¬ HL.sailErr q) ∨
       ∃ L1 L2, L = L1 ++ L2 ∧ okL res.2.1 (nsL L1) ∧
         progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩ L2 q)
  | [], m, rs, ix, wd, q, hw0, hr, _ => by
    obtain rfl := progRun.nil_iff.1 hr
    obtain ⟨res, e⟩ := hw0 false (fun _ _ => 0)
    exact ⟨false, fun _ _ => 0, res, e, Or.inl ⟨pfxL_nil _, not_sailErr_of_walk ⟨res, e⟩ _ rfl⟩⟩
  | l :: L, m, rs, ix, wd, q, hw0, hr, hf => by
    obtain ⟨s1, ⟨d, d', hs⟩, hr1⟩ := progRun.cons_iff.1 hr
    cases m with
    | pure u =>
      exact ⟨false, fun _ _ => 0, (u, [], rs, ix, [], [], fun _ _ => 0), rfl,
        Or.inr ⟨[], l :: L, rfl, trivial, by cases u; exact hr⟩⟩
    | impure call k =>
      cases hpk : parkedNode (FreeM.impure call k) with
      | true =>
        -- a barrier with a parked half: the parked state's only step is the half (lane A6)
        obtain ⟨a, pr, pw, sr, sw, ts, rfl, hok, hw⟩ := walk_inv_park hw0 (pstepV2_of_P hs) hpk
        have hw0' : ∀ sc la, ∃ res, wkX F la sc rs ix wd (k a) = some res := by
          intro sc la
          obtain ⟨res, e⟩ := hw0 sc la
          rw [hw] at e
          obtain ⟨x, t, f, i, w', r, l', h1, _⟩ := xwrap_eq_some e
          exact ⟨_, h1⟩
        have hroot : ∀ sc la (res : XRes Unit), wkX F la sc rs ix wd (k a) = some res →
            wkX F la sc rs ix wd (FreeM.impure call k) = some (res.1, ts ++ res.2.1, res.2.2.1, res.2.2.2.1,
              [] ++ res.2.2.2.2.1, [] ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) := fun sc la res e => by
          rw [hw, e]; exact xwrap_some ..
        cases L with
        | nil =>
          obtain rfl := progRun.nil_iff.1 hr1
          obtain ⟨res, e⟩ := hw0' false (fun _ _ => 0)
          refine ⟨false, fun _ _ => 0, _, hroot _ _ _ e, Or.inl ⟨?_, not_sailErr_of_walk ⟨res, e⟩ _ rfl⟩⟩
          rw [nsL_cons, nsL_nil, List.append_nil]
          exact pfxL_of_okL _ hok
        | cons l2 L2 =>
          obtain ⟨s2, ⟨d2, d2', hs2⟩, hr2⟩ := progRun.cons_iff.1 hr1
          obtain ⟨rfl, rfl⟩ := pstepV2P_park hs2
          obtain ⟨sc, la, res, e, hc⟩ := progRun_walk L2 (k a) rs ix wd q hw0' hr2
            (fun l' h' => hf l' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))
          refine ⟨sc, la, _, hroot _ _ _ e, ?_⟩
          have hns : ∀ L', nsL (l :: LFence pr pw sr sw :: L') = (labL l ++ [LFence pr pw sr sw]) ++ nsL L' :=
            fun L' => by rw [nsL_cons, nsL_cons, labL_ns (l := LFence pr pw sr sw) rfl, List.append_assoc]
          rcases hc with ⟨hp, hn⟩ | ⟨L1, L3, rfl, hok1, hr3⟩
          · exact Or.inl ⟨by rw [hns]; exact pfxL_append hok hp, hn⟩
          · exact Or.inr ⟨l :: LFence pr pw sr sw :: L1, L3, rfl, by rw [hns]; exact okL_append hok hok1, hr3⟩
      | false =>
      obtain ⟨a, rs', ix', wd', ts, wr, rd, gs, g, rfl, hok, hw⟩ :=
        walk_inv_step hw0 (pstepV2_of_P hs) (hf l (List.mem_cons_self ..)) hpk
      have hw0' : ∀ sc la, ∃ res, wkX F la sc rs' ix' wd' (k a) = some res := by
        intro sc la
        obtain ⟨res, e⟩ := hw0 (gs sc) (g la)
        rw [hw] at e
        obtain ⟨x, t, f, i, w', r, l', h1, _⟩ := xwrap_eq_some e
        exact ⟨_, h1⟩
      obtain ⟨sc, la, res, e, hc⟩ :=
        progRun_walk L (k a) rs' ix' wd' q hw0' hr1 (fun l' h' => hf l' (List.mem_cons_of_mem _ h'))
      have e' : wkX F (g la) (gs sc) rs ix wd (FreeM.impure call k) = some (res.1, ts ++ res.2.1, res.2.2.1,
          res.2.2.2.1, wr ++ res.2.2.2.2.1, rd ++ res.2.2.2.2.2.1, res.2.2.2.2.2.2) := by
        rw [hw, e]; exact xwrap_some ..
      refine ⟨gs sc, g la, _, e', ?_⟩
      rcases hc with ⟨hp, hn⟩ | ⟨L1, L2, rfl, hok1, hr2⟩
      · exact Or.inl ⟨by rw [nsL_cons]; exact pfxL_append hok hp, hn⟩
      · exact Or.inr ⟨l :: L1, L2, rfl, by rw [nsL_cons]; exact okL_append hok hok1, hr2⟩

/-! ## 3. The boundary -/

/-- AT A CLEAN BOUNDARY the only step (platform `P`) is `LInstr` to the next cycle `riscvStepP P tick`. -/
theorem pstepV2P_bndClean {P : BitVec 64 → Bool} {cpu : CPU} {u : Unit} {rs : RegFile} {ix : Ix}
    {d d' : DevStates} {l : PLabel} {h' : HState} (hc : bndClean ix)
    (h : pstepV2P P ⟨cpu, .pure u, rs, none, ix⟩ d l h' d') :
    l = LInstr ∧ ∃ tick : Bool, h' = ⟨cpu, riscvStepP P tick, rs, none, ixNone⟩ := by
  obtain ⟨_, h, -⟩ := h
  simp only [hnodeStepP] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨c1, c2, c3⟩ := hc
  unfold bndStepP at h
  rcases h with ⟨h1, h2, h3, _⟩ | ⟨b, old, h1, h2, h3, h4, h5, _⟩ | ⟨kk, w, h1, h2, h3, h4, _⟩ | ⟨tick, _, _, h1, h2⟩
  · simp only at h1 h2 h3
    rcases c1 with c | c | c <;> simp_all
  · simp only at h1 h2 h3 h4 h5
    rcases c3 with c | c | c | c | c <;> simp_all
  · simp only at h1 h2 h3 h4
    rcases c2 with c | c | c <;> simp_all
  · exact ⟨h1, tick, h2⟩

/-- AT AN SC'S END (not trapped, its `LExFail` not yet emitted, nothing else pending) the only step is `LExFail`. -/
theorem pstepV2P_bndSC {P : BitVec 64 → Bool} {cpu : CPU} {u : Unit} {rs : RegFile} {ix : Ix}
    {d d' : DevStates} {l : PLabel} {h' : HState} (hs : isSC ix.bits = true) (ht : ix.trapped = false)
    (he : ix.scEnd = false) (hc : bndClean { ix with scEnd := true })
    (h : pstepV2P P ⟨cpu, .pure u, rs, none, ix⟩ d l h' d') :
    l = LExFail ∧ h' = ⟨cpu, .pure u, rs, none, { ix with scEnd := true }⟩ := by
  obtain ⟨_, h, -⟩ := h
  simp only [hnodeStepP] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨-, c2, c3⟩ := hc
  unfold bndStepP at h
  rcases h with ⟨_, _, _, h1, h2⟩ | ⟨b, old, h1, h2, h3, h4, h5, _⟩ | ⟨kk, w, h1, h2, h3, h4, _⟩ | ⟨tick, h0, _, _, _⟩
  · exact ⟨h1, h2⟩
  · simp only at h1 h2 h3 h4 h5
    rcases c3 with c | c | c | c | c <;> simp_all
  · simp only at h1 h2 h3 h4
    rcases c2 with c | c | c <;> simp_all
  · simp only at h0
    rcases h0 with c | c | c <;> simp_all

/-! ## 4. The converse: a walk is a run -/

theorem okL_split : ∀ {ts1 ts2 : List Tm} {ls : List PLabel}, okL (ts1 ++ ts2) ls →
    ∃ ls1 ls2, ls = ls1 ++ ls2 ∧ okL ts1 ls1 ∧ okL ts2 ls2
  | [], _, ls, h => ⟨[], ls, rfl, trivial, h⟩
  | _ :: ts1, ts2, l :: ls, h => by
    obtain ⟨ls1, ls2, rfl, h1, h2⟩ := okL_split h.2
    exact ⟨l :: ls1, ls2, rfl, ⟨h.1, h1⟩, h2⟩
  | _ :: _, _, [], h => h.elim

theorem okL_labTm_inv {l : PLabel} {ls : List PLabel} (h : okL (labTm l) ls) : ls = labL l := by
  unfold labTm at h; unfold labL
  split at h
  · rename_i hs; rw [if_pos hs]; cases ls with
    | nil => rfl
    | cons => exact h.elim
  · rename_i hs; rw [if_neg hs]; cases ls with
    | nil => exact h.elim
    | cons l' ls => cases ls with
      | nil => rw [h.1]
      | cons => exact h.2.elim

theorem okL_one {T : Tm} {ls : List PLabel} (h : okL [T] ls) : ∃ l, ls = [l] ∧ T.ok l := by
  match ls, h with
  | [l], h => exact ⟨l, rfl, h.1⟩

/-- No AMO read pending: A-AMO-adj lets every label through. -/
theorem amoAdj_of_free {ix : Ix} (h : amoBusy ix = false) (l : PLabel) : amoAdj ix l := by
  unfold amoBusy at h; unfold amoAdj
  cases ha : ix.amoRd with
  | none => exact .inl rfl
  | some p => cases hw : ix.amoWr <;> simp_all

/-- A quiet label passes A-AMO-adj. -/
theorem amoAdj_of_quiet {ix : Ix} {l : PLabel} (h : amoQuiet l = true) : amoAdj ix l := .inr (.inr h)

theorem rdLab_quiet (ix : Ix) (r : Register) : amoQuiet (rdLab ix r) = true := by
  unfold rdLab; split <;> rfl

theorem wrLab_quiet (ix : Ix) (r : Register) : amoQuiet (wrLab ix r) = true := by
  unfold wrLab; split
  · rfl
  · split <;> rfl

/-- The bytes an AMO read banks are the answered ones. -/
theorem answers_snd_wordOf {n : Nat} {f : Nat → BitVec 8} {tvs : List (Nat × BitVec 8)}
    (h : answers n (wordOf f n) tvs) : tvs.map Prod.snd = (List.range n).map f := by
  rw [answers_snd h]
  apply List.map_congr_left
  intro j hj
  exact nthByte_wordOf f n j (List.mem_range.1 hj)

theorem hnode_memRead {cpu : CPU} {n va : Nat} {req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak}
    {k : Result ((BitVec (8 * n)) × Option Bool) Unit → SailM Unit} {rs : RegFile} {ix : Ix} {d : DevStates}
    {l : PLabel} {h' : HState} (hd : devAddr req.pa = false)
    (h : ramRead ⟨cpu, FreeM.impure (.ok (.memRead n va req)) k, rs, none, ix⟩ n req.pa req.access_kind k l h') :
    hnodeStep ⟨cpu, FreeM.impure (.ok (.memRead n va req)) k, rs, none, ix⟩ d l h' d := by
  simp only [hnodeStep, hd, Bool.false_eq_true, ↓reduceIte]
  first | exact h | exact ⟨rfl, h⟩ | exact ⟨trivial, h⟩

theorem hnode_memWrite {cpu : CPU} {n va : Nat} {req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak}
    {k : Result (Option Bool) Unit → SailM Unit} {v : BitVec (8 * n)} {rs : RegFile} {ix : Ix} {d : DevStates}
    {l : PLabel} {h' : HState} (hv : req.value = some v) (hd : devAddr req.pa = false)
    (h : ramWrite ⟨cpu, FreeM.impure (.ok (.memWrite n va req)) k, rs, none, ix⟩ n req.pa req.access_kind v k l h') :
    hnodeStep ⟨cpu, FreeM.impure (.ok (.memWrite n va req)) k, rs, none, ix⟩ d l h' d := by
  simp only [hnodeStep, hv, hd, Bool.false_eq_true, ↓reduceIte]
  first | exact h | exact ⟨rfl, h⟩ | exact ⟨trivial, h⟩

/-- The exclusive writes (they set `amoWr`): `LExStore`, `LExFail`, `LAmoSt`. -/
def exW : PLabel → Bool
  | LExStore .. | LExFail | LAmoSt .. => true
  | _ => false

/-- **What `walk_run` needs of a label beyond the walk** (merge note, lane C4): Emit's LR/SC arms carry lane C3's
A-EXAL guards, which the walker `wkX` does not check, so the instance must show them: an LR (`LExLoad`) aligned to its
width and before its window's exclusive write (`w`: an exclusive write already happened); an SC write (`LExStore`)
aligned; no memory-level SC failure (`LExFail`: its label does not carry the address). -/
def exOk (w : Bool) : PLabel → Prop
  | LExLoad _ _ x tvs _ => w = false ∧ x.toNat % tvs.length = 0
  | LExStore _ _ x d _ _ => x.toNat % d.length = 0
  | LExFail => False
  | _ => True

/-- `exOk` along a stream, the exclusive-write flag threaded. -/
def ExOkL : Bool → List PLabel → Prop
  | _, [] => True
  | w, l :: ls => exOk w l ∧ ExOkL (w || exW l) ls

theorem exOk_mono {w w' : Bool} (hw : w' = true → w = true) {l : PLabel} (h : exOk w l) : exOk w' l := by
  cases l with
  | LExLoad aq rl x tvs a =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, h2⟩
    cases w' with
    | false => rfl
    | true => rw [hw rfl] at h1; cases h1
  | _ => exact h

theorem ExOkL.mono : ∀ {w w' : Bool} {ls : List PLabel}, ExOkL w ls → (w' = true → w = true) → ExOkL w' ls
  | _, _, [], _, _ => trivial
  | w, w', l :: ls, h, hw => ⟨exOk_mono hw h.1, ExOkL.mono h.2 (fun e => by
      cases hx : exW l
      · simp only [hx, Bool.or_false] at e ⊢; exact hw e
      · simp)⟩

/-- The rest of the stream after one step's labels (`labL l0`), at the step's new flag. -/
theorem ExOkL.tail {w : Bool} {l0 : PLabel} {ls2 : List PLabel} (h : ExOkL w (labL l0 ++ ls2)) (w' : Bool)
    (hw : w' = true → (w || exW l0) = true) : ExOkL w' ls2 := by
  unfold labL at h
  split at h
  · next hs =>
    have : exW l0 = false := by cases l0 <;> first | rfl | cases hs
    rw [this, Bool.or_false] at hw
    exact h.mono hw
  · exact h.2.mono hw

theorem ExOkL.head {w : Bool} {l0 : PLabel} {ls : List PLabel} (h : ExOkL w (l0 :: ls)) : exOk w l0 := h.1

/-- One step of the converse: an emission step at platform `P` from a node, the rest run from the successor. -/
theorem walk_run_cons {P : BitVec 64 → Bool} {cpu : CPU} {call : _} {k : _} {rs rs' : RegFile} {ix ix' : Ix}
    {l : PLabel} {a : Sail.ArchSem.Effect.ret call} {L : List PLabel} {q : HState} (d : DevStates)
    (hs : pstepV2 ⟨cpu, (FreeM.impure call k : SailM Unit), rs, none, ix⟩ d l ⟨cpu, k a, rs', none, ix'⟩ d)
    (hr : progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, k a, rs', none, ix'⟩ L q) :
    progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, FreeM.impure call k, rs, none, ix⟩ (l :: L) q :=
  .cons _ _ _ _ _ ⟨d, d, pstepV2P_of hs⟩ hr

/-- **`walk_run`** (plan rev 2 §1.2, the converse of `progRun_walk`): a walk at SC outcome `sc` and stream `la`, and
any complete instance `ls` of its templates that shows Emit's LR/SC guards (`ExOkL`, lane C3's A-EXAL), is a
program-half run at every platform `P` (any fabric) from the node to the walk's end, whose non-silent labels are
`ls`. -/
theorem walk_run {P : BitVec 64 → Bool} {F : Image} {cpu : CPU} (d : DevStates) :
    ∀ (m : SailM Unit) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (res : XRes Unit),
    wkX F la sc rs ix wd m = some res → ∀ ls, okL res.2.1 ls → ExOkL ix.amoWr ls →
    ∃ L, progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, m, rs, none, ix⟩ L ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩ ∧
      nsL L = ls := by
  intro m
  induction m with
  | pure x =>
    intro la sc rs ix wd res h ls hok _
    simp only [wkX, Option.some.injEq] at h
    subst h
    cases x
    match ls, hok with
    | [], _ => exact ⟨[], .nil _, rfl⟩
  | impure call k ih =>
    intro la sc rs ix wd res h ls hok hx
    -- the common shape of an arm: `xwrap ts wr rd` of the walk at the successor, one step with label `l0`
    have arm : ∀ (a : Sail.ArchSem.Effect.ret call) (la' : LAns) (rs' : RegFile) (ix' : Ix) (wd' : List Register)
        (ts : List Tm) (wr rd : List Register) (l0 : PLabel),
        xwrap ts wr rd (wkX F la' sc rs' ix' wd' (k a)) = some res →
        (∀ ls1, okL ts ls1 → ls1 = labL l0) → (ix'.amoWr = true → (ix.amoWr || exW l0) = true) →
        pstepV2 ⟨cpu, FreeM.impure call k, rs, none, ix⟩ d l0 ⟨cpu, k a, rs', none, ix'⟩ d →
        ∃ L, progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, FreeM.impure call k, rs, none, ix⟩ L
          ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩ ∧ nsL L = ls := by
      intro a la' rs' ix' wd' ts wr rd l0 hw hts hwr hst
      obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some hw
      obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
      rw [hts ls1 hok1] at hx
      obtain ⟨L, hr, hL⟩ := ih a la' sc rs' ix' wd' _ h1 ls2 hok2 (hx.tail _ hwr)
      exact ⟨l0 :: L, walk_run_cons d hst hr, by rw [nsL_cons, hL, hts ls1 hok1]⟩
    -- a silent arm
    have sil : ∀ (a : Sail.ArchSem.Effect.ret call) (ix' : Ix), wkX F la sc rs ix' wd (k a) = some res →
        ix'.amoWr = ix.amoWr →
        pstepV2 ⟨cpu, FreeM.impure call k, rs, none, ix⟩ d LSilent ⟨cpu, k a, rs, none, ix'⟩ d →
        ∃ L, progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, FreeM.impure call k, rs, none, ix⟩ L
          ⟨cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩ ∧ nsL L = ls :=
      fun a ix' hw hwr hst => arm a la rs ix' wd [] [] [] LSilent (by rw [xwrap_nil]; exact hw)
        (fun ls1 h => by cases ls1 with | nil => rfl | cons => exact h.elim)
        (fun e => by rw [hwr] at e; simp [e]) hst
    cases call with
    | error e => cases h
    | ok o =>
      cases o with
      | regRead r =>
        refine arm (rs r) la rs (rdIx ix r) wd _ [] _ (rdLab ix r) h (fun _ h => okL_labTm_inv h)
          (fun e => by rw [rdIx_amoWr] at e; simp [e]) ⟨rfl, ?_, amoAdj_of_quiet (rdLab_quiet ix r)⟩
        refine ⟨rfl, ?_⟩
        dsimp only
        unfold rdLab rdIx
        cases csrCapture ix r <;> exact ⟨rfl, rfl⟩
      | regWrite r v =>
        refine arm PUnit.unit la (rs.set r v) (wrIx ix r) (r :: wd) _ [r] [] (wrLab ix r) h
          (fun _ h => okL_labTm_inv h) (fun e => by rw [wrIx_amoWr] at e; simp [e])
          ⟨rfl, ?_, amoAdj_of_quiet (wrLab_quiet ix r)⟩
        refine ⟨rfl, ?_⟩
        unfold regWriteStep wrLab
        dsimp only
        refine ⟨rfl, ?_⟩
        by_cases hr : r = .nextPC
        · rw [if_pos hr, if_pos hr]
        · rw [if_neg hr, if_neg hr]
          cases Weak.eregNum r <;> rfl
      | instrAnnounce n v => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | branchAnnounce n v => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | cycleCount => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | message str => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | cacheOp c => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | tlbi c => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | translationStart c => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | translationEnd c => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | takeException c => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | returnException c => exact sil () _ h rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, .inr (.inr rfl)⟩
      | getCycleCount => cases h
      | choose c => cases h
      | readRam a b c => cases h
      | writeRam a b c v => cases h
      | barrier b =>
        simp only [wkX] at h
        cases hq : amoBusy ix with
        | true => simp only [hq, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
        have hs1 : pstepV2 ⟨cpu, FreeM.impure (.ok (.barrier b)) k, rs, none, ix⟩ d (barLabel b)
            ⟨cpu, k (), rs, ebarPark b, ix⟩ d := ⟨rfl, ⟨rfl, rfl, rfl⟩, amoAdj_of_free hq _⟩
        cases hb : ebarPark b with
        | none =>
          rw [hb, parkTm_none, List.append_nil] at h
          rw [hb] at hs1
          exact arm () la rs ix wd _ [] [] (barLabel b) h (fun _ h => okL_labTm_inv h) (fun e => by simp [e]) hs1
        | some p =>
          -- the parked half (FENCE.TSO, lane A6): the barrier's step, then the parked state's only step
          obtain ⟨pr, pw, sr, sw⟩ := p
          rw [hb] at h hs1
          obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some h
          obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
          obtain ⟨lsA, lsB, rfl, hA, hB⟩ := okL_split hok1
          obtain ⟨l2, rfl, rfl⟩ := okL_one (T := .lab (LFence pr pw sr sw)) hB
          have hbw : exW (barLabel b) = false := by cases b <;> rfl
          rw [okL_labTm_inv hA, List.append_assoc] at hx
          have hx2 := hx.tail ix.amoWr (fun e => by simp [e])
          obtain ⟨L, hr, hL⟩ := ih () la sc rs ix wd _ h1 ls2 hok2
            (hx2.tail (l0 := LFence pr pw sr sw) ix.amoWr (fun e => by simp [e]))
          refine ⟨barLabel b :: LFence pr pw sr sw :: L, .cons _ _ _ _ _ ⟨d, d, pstepV2P_of hs1⟩
            (.cons _ _ ⟨cpu, k (), rs, none, ix⟩ _ _ ⟨d, d, rfl, rfl, rfl, rfl⟩ hr), ?_⟩
          rw [nsL_cons, nsL_cons, hL, okL_labTm_inv hA, labL_ns (l := LFence pr pw sr sw) rfl, List.append_assoc]
      | memRead n va req =>
        simp only [wkX] at h
        cases hdev : devAddr req.pa with
        | true => simp only [hdev, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [hdev, Bool.false_eq_true, ↓reduceIte] at h
        cases httw : isTtw req.access_kind with
        | true => simp only [httw, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [httw, Bool.false_eq_true, ↓reduceIte] at h
        cases hq : amoBusy ix with
        | true => simp only [hq, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
        cases hif : akIfetch req.access_kind with
        | true =>
          simp only [hif, ↓reduceIte] at h
          cases hiw : imgWord F (paZ req.pa) n with
          | none => rw [hiw] at h; cases h
          | some wF =>
            rw [hiw] at h
            obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some h
            obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
            obtain ⟨l0, rfl, tvs, hans, rfl⟩ := okL_one hok1
            obtain ⟨L, hr, hL⟩ := ih _ la sc rs ix wd _ h1 ls2 hok2 (hx.2.mono (fun e => by simp [e]))
            refine ⟨LIFetch (paZ req.pa) tvs :: L, walk_run_cons d ⟨rfl, hnode_memRead hdev ⟨httw, ?_⟩,
              amoAdj_of_free hq _⟩ hr, by rw [nsL_cons, hL]; rfl⟩
            rw [if_pos hif]
            exact ⟨wF, tvs, hans, rfl, rfl⟩
        | false =>
        simp only [hif, Bool.false_eq_true, ↓reduceIte] at h
        cases hex : akExcl req.access_kind with
        | true =>
          simp only [hex, ↓reduceIte] at h
          cases hlr : isLR ix.bits with
          | true =>
            simp only [hlr, ↓reduceIte] at h
            obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some h
            obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
            obtain ⟨l0, rfl, tvs, hans, rfl⟩ := okL_one hok1
            -- an LR: A-EXAL (aligned, before the window's exclusive write) from the instance (`exOk`)
            obtain ⟨hwf, hal⟩ := hx.head
            obtain ⟨L, hr, hL⟩ := ih _ la.tl sc rs ix wd _ h1 ls2 hok2 (hx.2.mono (fun e => by simp [e]))
            refine ⟨LExLoad (akAcq req.access_kind) (akStrong req.access_kind) (paZ req.pa) tvs
              (depsAddr (v2Roles ix.bits)) :: L, walk_run_cons d ⟨rfl, hnode_memRead hdev ⟨httw, ?_⟩,
              amoAdj_of_free hq _⟩ hr, by rw [nsL_cons, hL]; rfl⟩
            rw [if_neg (by rw [hif]; simp), if_pos hex]
            refine ⟨_, tvs, hans, rfl, rfl, rfl, rfl, ?_⟩
            rw [if_pos hlr]
            exact ⟨by rw [hans.1] at hal; exact hal, hwf, rfl, rfl⟩
          | false =>
            simp only [hlr, Bool.false_eq_true, ↓reduceIte] at h
            cases hfr : (ix.amoRd.isNone && !ix.amoWr) with
            | false => simp only [hfr, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
            | true =>
            simp only [hfr, ↓reduceIte] at h
            obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some h
            obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
            obtain ⟨l0, rfl, tvs, hans, rfl⟩ := okL_one hok1
            obtain ⟨L, hr, hL⟩ := ih _ la.tl sc rs _ wd _ h1 ls2 hok2 (hx.2.mono (fun e => by simp at e; simp [e]))
            refine ⟨LAmoLd (akAcq req.access_kind) (paZ req.pa) tvs (depsAddr (v2Roles ix.bits)) :: L,
              walk_run_cons d ⟨rfl, hnode_memRead hdev ⟨httw, ?_⟩, amoAdj_of_free hq _⟩ hr,
              by rw [nsL_cons, hL]; rfl⟩
            rw [if_neg (by rw [hif]; simp), if_pos hex]
            have hrn : ix.amoRd = none := by
              cases e : ix.amoRd <;> simp_all
            have hwn : ix.amoWr = false := by
              cases e : ix.amoWr <;> simp_all
            refine ⟨_, tvs, hans, rfl, rfl, rfl, rfl, ?_⟩
            rw [if_neg (by rw [hlr]; simp)]
            exact ⟨hrn, hwn, rfl, by simp only [answers_snd_wordOf hans]⟩
        | false =>
        simp only [hex, Bool.false_eq_true, ↓reduceIte] at h
        cases hspl : splittable ix.bits n with
        | true => simp only [hspl, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [hspl, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, reduceCtorEq] at h
        simp only [hn0, ↓reduceIte] at h
        cases hra : ix.racc.isEmpty with
        | false => simp only [hra, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
        | true =>
        simp only [hra, ↓reduceIte] at h
        have hrn : ix.racc = [] := List.isEmpty_iff.1 hra
        obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some h
        obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
        obtain ⟨l0, rfl, tvs, hans, rfl⟩ := okL_one hok1
        obtain ⟨L, hr, hL⟩ := ih _ la.tl sc rs _ wd _ h1 ls2 hok2 (hx.2.mono (fun e => by simp at e; simp [e]))
        refine ⟨LLoad (akAcq req.access_kind) (akStrong req.access_kind) (paZ req.pa + ix.racc.length) tvs
          (depsAddr (v2Roles ix.bits)) :: L, walk_run_cons d ⟨rfl, hnode_memRead hdev ⟨httw, ?_⟩,
          amoAdj_of_free hq _⟩ hr, by rw [nsL_cons, hL]; rfl⟩
        rw [if_neg (by rw [hif]; simp), if_neg (by rw [hex]; simp)]
        have hl : tvs.length = n := hans.1
        refine ⟨tvs, ?_, ?_, .inr hl, rfl, ?_⟩
        · intro e; rw [e] at hl; exact hn0 hl.symm
        · rw [hrn]; simp [hl]
        · rw [hrn, List.length_nil, Nat.zero_add, if_pos hl]
          exact ⟨_, by simpa using hans, rfl⟩
      | memWrite n va req =>
        simp only [wkX] at h
        cases hv : req.value with
        | none => rw [hv] at h; cases h
        | some v =>
        rw [hv] at h
        cases hdev : devAddr req.pa with
        | true => simp only [hdev, ↓reduceIte, reduceCtorEq] at h
        | false =>
        simp only [hdev, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, reduceCtorEq] at h
        simp only [hn0, ↓reduceIte] at h
        have one : ∀ (l : PLabel) (ls1 : List PLabel), isSil l = false → okL [.lab l] ls1 → ls1 = labL l :=
          fun l ls1 hs h => by obtain ⟨l1, rfl, e⟩ := okL_one h; subst e; rw [labL_ns hs]
        cases hex : akExcl req.access_kind with
        | true =>
          simp only [hex, ↓reduceIte] at h
          cases hsc : isSC ix.bits with
          | true =>
            simp only [hsc, ↓reduceIte] at h
            cases hfr : (ix.amoWr || amoBusy ix) with
            | true => simp only [hfr, ↓reduceIte, reduceCtorEq] at h
            | false =>
            simp only [hfr, Bool.false_eq_true, ↓reduceIte] at h
            have hwf : ix.amoWr = false := by cases e : ix.amoWr <;> simp_all
            have hq : amoBusy ix = false := by cases e : amoBusy ix <;> simp_all
            cases sc with
            | true =>
              -- the SC's write: A-EXAL (aligned) from the instance (`exOk`)
              simp only [↓reduceIte] at h
              have hal : (paZ req.pa).toNat % n = 0 := by
                obtain ⟨x, t, f, i, w, r, l', h1, hres⟩ := xwrap_eq_some h
                rw [hres] at hok
                obtain ⟨ls1, ls2, hls, hok1, -⟩ := okL_split hok
                obtain ⟨l1, rfl, e1⟩ := okL_one hok1
                simp only [Tm.ok] at e1
                subst e1 hls
                have := hx.head
                simp only [exOk, Weak.wbytesLength] at this
                exact this
              refine arm (.Ok (some true)) la rs _ wd _ [] [] _ h (one _ · rfl) (fun _ => by simp [exW])
                ⟨rfl, ?_, amoAdj_of_free hq _⟩
              refine hnode_memWrite hv hdev ⟨hn0, ?_⟩
              rw [if_pos hex, if_pos hsc]
              exact ⟨hal, hwf, .inl ⟨rfl, rfl⟩⟩
            | false =>
              -- a memory-level SC failure (`LExFail`) is excluded (`exOk`)
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨x, t, f, i, w, r, l', h1, rfl⟩ := xwrap_eq_some h
              obtain ⟨ls1, ls2, rfl, hok1, hok2⟩ := okL_split hok
              obtain ⟨l1, rfl, e1⟩ := okL_one hok1
              simp only [Tm.ok] at e1
              subst e1
              exact absurd hx.head id
          | false =>
            simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
            rcases ho : ix.amoRd with _ | ⟨b, old⟩
            · simp only [ho, reduceCtorEq] at h
            simp only [ho] at h
            by_cases cc : b = paZ req.pa ∧ old.length = n ∧ ix.amoWr = false
            · rw [if_pos cc] at h
              obtain ⟨rfl, hl, hwf⟩ := cc
              refine arm (.Ok (some true)) la rs _ wd _ [] [] _ h (one _ · rfl) (fun _ => by simp [exW])
                ⟨rfl, ?_, amoAdj_of_quiet rfl⟩
              refine hnode_memWrite hv hdev ⟨hn0, ?_⟩
              rw [if_pos hex, if_neg (by rw [hsc]; simp)]
              exact ⟨⟨old, ho, hl⟩, hwf, rfl, by simp [ho]⟩
            · rw [if_neg cc] at h; cases h
        | false =>
          simp only [hex, Bool.false_eq_true, ↓reduceIte] at h
          cases hq : amoBusy ix with
          | true => simp only [hq, ↓reduceIte, reduceCtorEq] at h
          | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
          cases hspl : splittable ix.bits n with
          | true => simp only [hspl, ↓reduceIte, reduceCtorEq] at h
          | false =>
          simp only [hspl, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hwo : ix.woff = 0
          · simp only [hwo, ↓reduceIte] at h
            refine arm (.Ok (some true)) la rs _ wd _ [] [] _ h (one _ · rfl) (fun e => by simp at e; simp [e])
              ⟨rfl, ?_, amoAdj_of_free hq _⟩
            refine hnode_memWrite hv hdev ⟨hn0, ?_⟩
            rw [if_neg (by rw [hex]; simp)]
            refine ⟨n, Nat.pos_of_ne_zero hn0, by rw [hwo]; omega, .inr rfl, by rw [hwo], ?_⟩
            rw [if_pos (by rw [hwo]; omega)]
          · simp only [hwo, ↓reduceIte, reduceCtorEq] at h

end Weak.Prom.SailS0
