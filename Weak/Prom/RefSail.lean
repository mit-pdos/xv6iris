/-
Weak/Prom: **the RVWMO spec of a Sail program's runs** (plan of record rev 2, series U, §1.4 `RefSail.lean`, §1.5
`pstepV2_shape`; decisions Rev 3 deltas 2, 4–7; lane C0b).

RefStream.lean gives the spec over label streams with no ISA: `execOf img Ls g`, `shapeOk`, `StreamOk`.  This file
ties it to emission v2, the program half of the Sail line (Emit.lean `pstepV2P P`, `pstepV2`):
* `atBoundary s` — a hart at an instruction boundary: the channel reset, no FENCE.TSO half parked.  It is the notion
  `Prog.start_atBoundary` (SProg.lean) proves of every start state, `s.ix = ixNone ∧ s.fn = none`, so that lemma
  discharges `∀ s ∈ P.start, atBoundary s` as it stands.
* **`pstepV2P_shape` / `pstepV2_shape`** (plan §1.5; decisions Rev 3 delta 6) — every stream of the program half run
  from a boundary (any answers, any fabric: `progRun (PF.anyFab (pstepV2P P)) ()`) is in EMISSION SHAPE
  (`Ref.shapeE`; with `InScope`'s `amoSrcOk` it is `Ref.shapeOk`).  The
  proof is the one EmitProps.lean's header sketches: the shape scanner's state is related to Emit's exclusive slot
  (`ShRel`: `amo = amoPend t.ix`, `sc = true → exSeen t.ix = true`, `ExInv t`), the relation holds at a boundary
  (`ExInv.of_ixNone`), and one step of `pstepV2P P` keeps it while the scanner accepts the label (`shStep_pstepV2P`,
  closing each scanner clause with `pstepV2P_amoPend_some`/`_none`, `pstepV2P_exSeen`, `pstepV2P_labOk`,
  `pstepV2P_lrFresh`).  So the shape rests on the emission assumptions A-AMO, A-AMO-rd, A-AMO-wb, A-AMO-adj, A-SC and
  (lane C3: LR/SC aligned, an LR before its window's exclusive write) A-EXAL (Emit.lean header, TRUSTED).
* **`RvwmoExecP P` / `RvwmoExec`** (plan §1.4) — THE SPEC OF A PROGRAM'S RUNS: one stream per hart, each a run of the
  program half from the hart's start state whose fetches answer the image (`SailS0.fetchOk`, THE fetch predicate,
  decisions Rev 3 delta 7), and a global memory order under which `execOf img Ls g` obeys `rvwmoRef`.  `RvwmoExecP P`
  is at reservation predicate `P` (used by the LR/SC non-vacuity witnesses at their chosen predicates); `RvwmoExec`
  is the model's own (`pstepV2`), the form every `ref_<row>` verdict uses (the LR/SC rows' included: lifting them to
  `∀ P`, decisions Rev 3 delta 2, is U-final.md §8's follow-up), and
  `rvwmoExecP_opaque : RvwmoExecP xv6_resv_matches = RvwmoExec`.
* **`InScope`** (plan §1.4) — the completeness scope of streams: every label `cmpOk` (no FENCE.I, devices, Zicbom
  CMOs; `cbo.zero`'s plain store chunks and AMOCAS labels ARE `cmpOk`),
  NA-6 single size (`Cmp.singleSize`), and (lane C3) `amoSrcOk`: no AMO write's address depends on its own read.  The
  emission shape is NOT part of it: it is derived (`pstepV2P_shape`).  `amoSrcOk` is not an emission fact (Emit lets
  `LRegW` through between an AMO's halves; on Sail a failed `amocas` with `rd = rs1` writes `rd` before the optional
  write-back, whose label carries `[DReg rs1]`), and machine v2 is STRONGER than `rvwmoRef` on a stream violating
  it, so it is a scope condition, discharged per program (`amoSrcB_of_noAmoSt` for AMO-free streams).
* **THE BRIDGE** `RvwmoExecP.streamOk` / `RvwmoExec.streamOk`: from boundary start states, `RvwmoExec ∧ InScope` gives
  `StreamOk img L` for every stream (the `hok` premise of the generic completeness theorem, plan §1.5), and
  `RvwmoExecP.runs` / `RvwmoExec.runs` give its `hrun` premise at any fixed fabric value `d0` (the in-scope steps are
  fabric-free, `pstepV2P_fab`; `progRun_fabFix`); `InScope.fabFix` (item 1) does the same for ANY run of one stream,
  keeping its end state.
* **ERASURE** — none of these depends on answer timestamps: `rvwmoExecP_erase`, `rvwmoExec_erase`, `inScope_erase`
  (for streams equal up to `PLabel.erase`, the form of `execOf_erase`); with RefStream.lean's `shapeOk_erase`,
  `streamOk_erase`, `execOf_erase`.  They rest on `pstepV2P_tsBlind` (`TsBlind.anyFab`) and `fetchOk_erase`.

SCOPE (decisions Q2): no FENCE.I, fetch-image-only, NA-6 single-size, no devices, no CMOs; (lane C3) no AMO write
whose address depends on its own read.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.RefStream
import Weak.Prom.EmitProps
import Weak.Prom.CplBase

namespace Weak.Prom

/-- **A hart at an instruction boundary**: the channel is reset and no FENCE.TSO half is parked (the notion of
`Prog.start_atBoundary`, SProg.lean, which proves it of every start state; `hartInit` is one). -/
def atBoundary (s : HState) : Prop := s.ix = ixNone ∧ s.fn = none

theorem atBoundary_hartInit (cpu : MachCSL.CPU) (rs : MachCSL.RegFile) : atBoundary (hartInit cpu rs) :=
  ⟨rfl, rfl⟩

/-- A timestamp-blind program half stays timestamp-blind with the fabric forgotten. -/
theorem TsBlind.anyFab {P D : Type} {pstep : P → D → PLabel → P → D → Prop} (hb : TsBlind pstep) :
    TsBlind (PF.anyFab pstep) :=
  fun _ _ _ _ _ _ he ⟨d, d', H⟩ => ⟨d, d', hb _ _ _ _ _ _ he H⟩

end Weak.Prom

namespace Weak.Prom.Ref

open Weak.Prom Weak.Prom.EmitP
open PLabel

/-! ## 1. The shape of an emitted stream -/

/-- **The shape scanner tracks Emit's exclusive slot**: its pending AMO read is Emit's (`amoPend`), its exclusive
write flag is set only when Emit's window has had an exclusive write (`exSeen`), and Emit's state is reachable
(`ExInv`). -/
structure ShRel (sc : ShSt) (t : HState) : Prop where
  inv : ExInv t
  amo : sc.amo = amoPend t.ix
  sc : sc.sc = true → exSeen t.ix = true

/-- The relation holds for the scanner's start state at any reachable state with no AMO read pending (a boundary). -/
theorem ShRel.reset {t : HState} (I : ExInv t) (h : amoPend t.ix = none) : ShRel {} t :=
  ⟨I, h.symm, fun h' => by cases h'⟩

/-- The labels allowed between an AMO's halves keep the scanner state. -/
theorem shStep_silL {s : ShSt} {l : PLabel} (h : silL l = true) : shStep s l = some s := by
  cases l <;> first | rfl | simp [silL] at h

/-- With no AMO read pending, a label of Emit outside the exclusive slot (`exL`) keeps the scanner state (an LR:
when its window has had no exclusive write label). -/
theorem shStep_plain {s : ShSt} {l : PLabel} (ha : s.amo = none) (hok : labOk l) (hx : exL l = false)
    (hlr : ∀ aq rl x tvs a, l = .LExLoad aq rl x tvs a → s.sc = false) : shStep s l = some s := by
  cases l
  case LExLoad aq rl x tvs a =>
    have h0 := hlr aq rl x tvs a rfl
    simp only [labOk] at hok
    simp [shStep, ha, hok, h0]
  all_goals simp_all [shStep, labOk, exL]

/-- **ONE STEP OF EMISSION V2 IS IN SHAPE**: from related states the scanner accepts the step's label, and the states
after it are related.  Each scanner clause is one Emit fact: `pstepV2P_amoPend_some` (A-AMO, A-AMO-wb, A-AMO-adj:
while a read is pending only `LSilent`/`LRegW`/`LCtrl`, the boundary, or the write at the read's base and width,
nonempty), `pstepV2P_amoPend_none` (A-AMO-rd: no write without a pending read; a read becomes pending),
`pstepV2P_exSeen` (A-SC: an `LExStore` is the window's first exclusive write), `pstepV2P_labOk` (bases ≥ 0, data
nonempty, A-EXAL: LR/SC aligned), `pstepV2P_lrFresh` (A-EXAL: an LR before the window's exclusive write). -/
theorem shStep_pstepV2P {P : BitVec 64 → Bool} {sc : ShSt} {t t' : HState} {d d' : MachCSL.DevStates} {l : PLabel}
    (R : ShRel sc t) (H : pstepV2P P t d l t' d') : ∃ sc', shStep sc l = some sc' ∧ ShRel sc' t' := by
  have I' := R.inv.step H
  have hok := pstepV2P_labOk H
  obtain ⟨hst, hw, -, hkeep⟩ := pstepV2P_exSeen R.inv H
  cases hp : amoPend t.ix with
  | some p =>
    obtain ⟨x, n⟩ := p
    have ha : sc.amo = some (x, n) := R.amo.trans hp
    rcases pstepV2P_amoPend_some R.inv H hp with ⟨hl, hp'⟩ | ⟨rfl, hp'⟩ | ⟨rl, dd, a, v, rfl, hn, hne, hp'⟩
    · exact ⟨sc, shStep_silL hl,
        ⟨I', ha.trans hp'.symm, fun h => hkeep (by rintro rfl; simp [silL] at hl) (R.sc h)⟩⟩
    · exact ⟨{}, rfl, .reset I' hp'⟩
    · refine ⟨{ sc with amo := none }, ?_, ⟨I', hp'.symm, fun h => hkeep (fun e => by cases e) (R.sc h)⟩⟩
      simp [shStep, ha, hn, hne]
  | none =>
    have ha : sc.amo = none := R.amo.trans hp
    rcases pstepV2P_amoPend_none R.inv H hp with ⟨aq, x, tvs, a, rfl, hp'⟩ | ⟨hnl, hns, hp'⟩
    · refine ⟨{ sc with amo := some (x, tvs.length) }, ?_,
        ⟨I', hp'.symm, fun h => hkeep (fun e => by cases e) (R.sc h)⟩⟩
      simp only [labOk] at hok
      simp [shStep, ha, hok]
    · have ha' : sc.amo = amoPend t'.ix := ha.trans hp'.symm
      have hlr : ∀ aq rl x tvs a, l = .LExLoad aq rl x tvs a → sc.sc = false := by
        rintro aq rl x tvs a rfl
        cases h : sc.sc
        · rfl
        · have := R.sc h; rw [pstepV2P_lrFresh R.inv H] at this; cases this
      cases hx : exL l with
      | false =>
        exact ⟨sc, shStep_plain ha hok hx hlr,
          ⟨I', ha', fun h => hkeep (by rintro rfl; simp [exL] at hx) (R.sc h)⟩⟩
      | true =>
        cases l
        case LInstr => exact ⟨{}, rfl, .reset I' hp'⟩
        case LAmoLd aq x tvs a => exact absurd rfl (hnl aq x tvs a)
        case LAmoSt rl x dd a v => exact absurd rfl (hns rl x dd a v)
        case LExStore aq rl x dd a v =>
          have h0 : sc.sc = false := by
            cases h : sc.sc
            · rfl
            · have := R.sc h
              rw [hst aq rl x dd a v rfl] at this
              cases this
          refine ⟨{ sc with sc := true }, ?_, ⟨I', ha', fun _ => hw rfl⟩⟩
          simp only [labOk] at hok
          simp [shStep, ha, hok, h0]
        case LExFail => exact ⟨{ sc with sc := true }, by simp [shStep, ha], ⟨I', ha', fun _ => hw rfl⟩⟩
        all_goals simp [exL] at hx

/-- The scanner accepts every stream of a run of the program half from related states. -/
theorem shRun_progRun {P : BitVec 64 → Bool} {L : List PLabel} :
    ∀ {sc : ShSt} {t q : HState}, ShRel sc t → progRun (PF.anyFab (pstepV2P P)) () t L q →
      (shRun sc L).isSome = true := by
  induction L with
  | nil => intro _ _ _ _ _; rfl
  | cons l L ih =>
    intro sc t q R hr
    obtain ⟨t', ⟨d, d', H⟩, hr'⟩ := progRun.cons_iff.1 hr
    obtain ⟨sc', h1, R'⟩ := shStep_pstepV2P R H
    show ((shStep sc l).bind (shRun · L)).isSome = true
    rw [h1]
    exact ih R' hr'

/-- **A run of the program half from a reachable state with no AMO read pending is in emission shape.** -/
theorem progRun_shapeOk {P : BitVec 64 → Bool} {s q : HState} {L : List PLabel}
    (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (I : ExInv s) (h0 : amoPend s.ix = none) : shapeE L :=
  shRun_progRun (.reset I h0) hr

end Weak.Prom.Ref

namespace Weak.Prom

/-- **EVERY STREAM OF EMISSION V2 FROM A BOUNDARY IS IN EMISSION SHAPE** (plan §1.5 `pstepV2_shape`; decisions Rev 3
delta 6; lane C3: with A-EXAL's alignment and LR clauses), at every reservation predicate: any answers, any fabric.
The AMO address condition `amoSrcOk`, the rest of `shapeOk`, is not an emission fact; it is in `InScope`. -/
theorem pstepV2P_shape {P : BitVec 64 → Bool} {s q : HState} {L : List PLabel}
    (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (hs : atBoundary s) : Ref.shapeE L :=
  Ref.progRun_shapeOk hr (EmitP.ExInv.of_ixNone hs.1) (by rw [hs.1]; rfl)

/-- **EVERY STREAM OF EMISSION V2 FROM A BOUNDARY IS IN EMISSION SHAPE** (plan §1.5), at the model's own predicate. -/
theorem pstepV2_shape {s q : HState} {L : List PLabel} (hr : progRun (PF.anyFab pstepV2) () s L q)
    (hs : atBoundary s) : Ref.shapeE L := by
  rw [anyFab_pstepV2P_opaque] at hr
  exact pstepV2P_shape hr hs

/-- A run of the program half whose labels are all in the completeness scope is a run at every fixed fabric value
(`pstepV2P_fab`). -/
theorem progRun_fabFix {P : BitVec 64 → Bool} {s q : HState} {L : List PLabel}
    (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) :
    (∀ l ∈ L, l.cmpOk = true) → ∀ d0 : MachCSL.DevStates, progRun (pstepV2P P) d0 s L q := by
  induction hr with
  | nil => intro _ _; exact .nil _
  | cons s l s' L q hs _ ih =>
    intro hc d0
    obtain ⟨d, d', H⟩ := hs
    exact .cons _ _ _ _ _ ((pstepV2P_fab H (hc l (List.mem_cons_self ..))).2 d0)
      (ih (fun l' h => hc l' (List.mem_cons_of_mem _ h)) d0)

end Weak.Prom

namespace Weak.Prom.Ref

open Weak.Prom

/-! ## 2. The spec of a program's runs -/

/-- **THE RVWMO EXECUTIONS OF A PROGRAM at reservation predicate `P`** (plan §1.4): one stream per hart, each a run of
the program half `pstepV2P P` from the hart's start state (any answers, any fabric) whose fetches answer the image,
and the global memory order `g` under which their execution obeys RVWMO. -/
def RvwmoExecP (P : BitVec 64 → Bool) (img : Image) (ps : List HState) (Ls : List (List PLabel)) (g : List EvId) :
    Prop :=
  Ls.length = ps.length ∧
  (∀ (h : Nat) s L, ps[h]? = some s → Ls[h]? = some L →
    (∃ q, progRun (PF.anyFab (pstepV2P P)) () s L q) ∧ ∀ l ∈ L, SailS0.fetchOk img l) ∧
  rvwmoRef (execOf img Ls g)

/-- **THE RVWMO EXECUTIONS OF A PROGRAM** (plan §1.4), at the model's own reservation predicate (`pstepV2`). -/
def RvwmoExec (img : Image) (ps : List HState) (Ls : List (List PLabel)) (g : List EvId) : Prop :=
  Ls.length = ps.length ∧
  (∀ (h : Nat) s L, ps[h]? = some s → Ls[h]? = some L →
    (∃ q, progRun (PF.anyFab pstepV2) () s L q) ∧ ∀ l ∈ L, SailS0.fetchOk img l) ∧
  rvwmoRef (execOf img Ls g)

/-- The spec at the model's own predicate is the parametrised spec there. -/
theorem rvwmoExecP_opaque : RvwmoExecP LeanRV64D.Functions.xv6_resv_matches = RvwmoExec := by
  funext img ps Ls g
  unfold RvwmoExecP RvwmoExec
  rw [anyFab_pstepV2P_opaque]

/-- **THE COMPLETENESS SCOPE of a family of streams** (plan §1.4): every label in scope (no FENCE.I, devices, CMOs),
NA-6 single size, and (lane C3) no AMO write whose address depends on its own read (`amoSrcOk`: RefStream.lean
header; on Sail streams only a failed `amocas` with `rd = rs1` and the optional write-back violates it, and there
machine v2 is STRONGER than `rvwmoRef`).  The emission shape is derived (`pstepV2P_shape`), not assumed. -/
def InScope (img : Image) (Ls : List (List PLabel)) (g : List EvId) : Prop :=
  (∀ L ∈ Ls, ∀ l ∈ L, l.cmpOk = true) ∧ Cmp.singleSize (execOf img Ls g) ∧ ∀ L ∈ Ls, amoSrcOk L

/-! ## 3. The bridge to the generic completeness theorem -/

/-- **THE BRIDGE** (plan §1.5 `rvwmo_complete_sail`'s `hok`): from boundary start states, every stream of an in-scope
RVWMO execution of the program is in the completeness scope (`StreamOk`: scope, image fetches, shape). -/
theorem RvwmoExecP.streamOk {P : BitVec 64 → Bool} {img : Image} {ps : List HState} {Ls : List (List PLabel)}
    {g : List EvId} (hps : ∀ s ∈ ps, atBoundary s) (hE : RvwmoExecP P img ps Ls g) (hin : InScope img Ls g) :
    ∀ L ∈ Ls, StreamOk img L := by
  intro L hL
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hL
  have hlt : i < ps.length := hE.1 ▸ (List.getElem?_eq_some_iff.1 hi).1
  have hs : ps[i]? = some ps[i] := List.getElem?_eq_getElem hlt
  obtain ⟨⟨q, hr⟩, hf⟩ := hE.2.1 i ps[i] L hs hi
  exact ⟨fun l hl => ⟨hin.1 L hL l hl, hf l hl⟩, pstepV2P_shape hr (hps _ (List.mem_of_getElem? hs)), hin.2.2 L hL⟩

theorem RvwmoExec.streamOk {img : Image} {ps : List HState} {Ls : List (List PLabel)} {g : List EvId}
    (hps : ∀ s ∈ ps, atBoundary s) (hE : RvwmoExec img ps Ls g) (hin : InScope img Ls g) :
    ∀ L ∈ Ls, StreamOk img L := by
  rw [← rvwmoExecP_opaque] at hE
  exact hE.streamOk hps hin

/-- The runs of an in-scope RVWMO execution at a fixed fabric value (plan §1.5 `rvwmo_complete_sail`'s `hrun`). -/
theorem RvwmoExecP.runs {P : BitVec 64 → Bool} {img : Image} {ps : List HState} {Ls : List (List PLabel)}
    {g : List EvId} (hE : RvwmoExecP P img ps Ls g) (hin : InScope img Ls g) (d0 : MachCSL.DevStates) :
    ∀ (h : Nat) p L, ps[h]? = some p → Ls[h]? = some L → ∃ q, progRun (pstepV2P P) d0 p L q := by
  intro h p L hp hL
  obtain ⟨⟨q, hr⟩, -⟩ := hE.2.1 h p L hp hL
  exact ⟨q, progRun_fabFix hr (hin.1 L (List.mem_of_getElem? hL)) d0⟩

theorem RvwmoExec.runs {img : Image} {ps : List HState} {Ls : List (List PLabel)} {g : List EvId}
    (hE : RvwmoExec img ps Ls g) (hin : InScope img Ls g) (d0 : MachCSL.DevStates) :
    ∀ (h : Nat) p L, ps[h]? = some p → Ls[h]? = some L → ∃ q, progRun pstepV2 d0 p L q := by
  rw [← rvwmoExecP_opaque] at hE
  rw [← pstepV2P_opaque]
  exact hE.runs hin d0

/-- A run of the program half whose stream is one of an in-scope family is a run at every fixed fabric value, with
the SAME end state (item 1: the spec's havoc half, `rvwmo_noHavoc_of_sail`, keeps the end state of EVERY run). -/
theorem InScope.fabFix {img : Image} {Ls : List (List PLabel)} {g : List EvId} (hin : InScope img Ls g)
    {L : List PLabel} (hL : L ∈ Ls) {s q : HState} (hr : progRun (PF.anyFab pstepV2) () s L q)
    (d0 : MachCSL.DevStates) : progRun pstepV2 d0 s L q := by
  rw [anyFab_pstepV2P_opaque] at hr; rw [← pstepV2P_opaque]; exact progRun_fabFix hr (hin.1 L hL) d0

/-! ## 4. Answer timestamps do not matter -/

/-- A label of a stream equal to `L` up to `erase` erases like a label of `L`. -/
theorem mem_erase_eq {L L' : List PLabel} (h : L.map PLabel.erase = L'.map PLabel.erase) {l : PLabel}
    (hl : l ∈ L') : ∃ l0 ∈ L, l0.erase = l.erase := by
  have : l.erase ∈ L.map PLabel.erase := by rw [h]; exact List.mem_map.2 ⟨l, hl, rfl⟩
  exact List.mem_map.1 this

/-- A stream of a family equal to `Ls` up to `erase` is a stream of `Ls` up to `erase`, at the same index. -/
theorem getElem?_erase_eq {Ls Ls' : List (List PLabel)}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) {i : Nat} {L' : List PLabel}
    (hi : Ls'[i]? = some L') : ∃ L, Ls[i]? = some L ∧ L.map PLabel.erase = L'.map PLabel.erase := by
  have := congrArg (fun M => M[i]?) h
  simp only [List.getElem?_map, hi, Option.map_some] at this
  cases hL : Ls[i]? with
  | none => rw [hL] at this; cases this
  | some L => rw [hL] at this; exact ⟨L, rfl, Option.some.inj this⟩

/-- A stream of a family equal to `Ls` up to `erase` is a stream of `Ls` up to `erase`. -/
theorem stream_erase_eq {Ls Ls' : List (List PLabel)}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) {L' : List PLabel} (hL' : L' ∈ Ls') :
    ∃ L ∈ Ls, L.map PLabel.erase = L'.map PLabel.erase := by
  have : L'.map PLabel.erase ∈ Ls.map (·.map PLabel.erase) := by rw [h]; exact List.mem_map.2 ⟨L', hL', rfl⟩
  exact List.mem_map.1 this

private theorem rvwmoExecP_erase_mp {P : BitVec 64 → Bool} {img : Image} {ps : List HState}
    {Ls Ls' : List (List PLabel)} {g : List EvId}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) (hE : RvwmoExecP P img ps Ls g) :
    RvwmoExecP P img ps Ls' g := by
  obtain ⟨hlen, hrun, hX⟩ := hE
  refine ⟨?_, fun i s L' hs hL' => ?_, by rwa [← execOf_erase h g]⟩
  · rw [← hlen]; simpa using (congrArg List.length h).symm
  · obtain ⟨L, hL, he⟩ := getElem?_erase_eq h hL'
    obtain ⟨⟨q, hr⟩, hf⟩ := hrun i s L hs hL
    refine ⟨⟨q, progRun.tsBlind (pstepV2P_tsBlind P).anyFab hr he.symm⟩, fun l hl => ?_⟩
    obtain ⟨l0, hl0, he0⟩ := mem_erase_eq he hl
    have : SailS0.fetchOk img l.erase := by rw [← he0]; exact (fetchOk_erase img l0).2 (hf l0 hl0)
    exact (fetchOk_erase img l).1 this

/-- **The spec of a program's runs does not depend on answer timestamps.** -/
theorem rvwmoExecP_erase {P : BitVec 64 → Bool} {img : Image} {ps : List HState} {Ls Ls' : List (List PLabel)}
    {g : List EvId} (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) :
    RvwmoExecP P img ps Ls g ↔ RvwmoExecP P img ps Ls' g :=
  ⟨rvwmoExecP_erase_mp h, rvwmoExecP_erase_mp h.symm⟩

theorem rvwmoExec_erase {img : Image} {ps : List HState} {Ls Ls' : List (List PLabel)} {g : List EvId}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) :
    RvwmoExec img ps Ls g ↔ RvwmoExec img ps Ls' g := by
  rw [← rvwmoExecP_opaque]
  exact rvwmoExecP_erase h

private theorem inScope_erase_mp {img : Image} {Ls Ls' : List (List PLabel)} {g : List EvId}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) (hin : InScope img Ls g) :
    InScope img Ls' g := by
  refine ⟨fun L' hL' l hl => ?_, by rw [← execOf_erase h g]; exact hin.2.1, fun L' hL' => ?_⟩
  case refine_2 =>
    obtain ⟨L, hL, he⟩ := stream_erase_eq h hL'
    show amoSrcB {} L' = true
    rw [← amoSrcB_erase, ← he, amoSrcB_erase]; exact hin.2.2 L hL
  obtain ⟨L, hL, he⟩ := stream_erase_eq h hL'
  obtain ⟨l0, hl0, he0⟩ := mem_erase_eq he hl
  have hc := congrArg PLabel.cmpOk he0
  simp only [PLabel.cmpOk_erase] at hc
  rw [← hc]
  exact hin.1 L hL l0 hl0

/-- **The completeness scope does not depend on answer timestamps.** -/
theorem inScope_erase {img : Image} {Ls Ls' : List (List PLabel)} {g : List EvId}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) : InScope img Ls g ↔ InScope img Ls' g :=
  ⟨inScope_erase_mp h, inScope_erase_mp h.symm⟩

end Weak.Prom.Ref
