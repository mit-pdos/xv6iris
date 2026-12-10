/-
Weak/Complete: **THE GENERIC COMPLETENESS THEOREM** `Complete.rvwmo_complete`.  Sail-free: its cone has no `LeanRV64D`
constant (the CI cone check, `tools/ci/cone_weak.sh`).

    Complete.rvwmo_complete (hblind : TsBlind pstep) (himg : ∀ a, (img a).isSome)
      (hlen : Ls.length = ps.length) (hrun : ∀ h p L, ps[h]? = some p → Ls[h]? = some L → ∃ q, progRun pstep d0 p L q)
      (hok : ∀ L ∈ Ls, StreamOk img L) (hX : rvwmoRef (execOf img Ls g)) (hss : singleSize (execOf img Ls g)) :
      ∃ run, PromiseMach.validRun pstep img d0 ps (memOf (execOf img Ls g)) run ∧
        ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase

EVERY RVWMO EXECUTION OF ANY TIMESTAMP-BLIND PROGRAM HALF IS A RUN OF MACHINE V2.  Given per-hart label streams `Ls`
that the program half `pstep` runs from the start states `ps` at the fixed fabric `d0` (any answers), that are in
the completeness scope and in shape (`StreamOk`: Spec/Streams.lean), and a global memory order `g` under which their
execution `execOf img Ls g` obeys `rvwmoRef` and is single-size (NA-6), there is a VALID RUN of the promise machine over the
same program half whose final memory is the execution's stores in gmo order (`memOf`), in which every hart's trace
is its stream, label for label, up to answer timestamps (`PLabel.erase`).  The program half is used only through
`hrun` and `hblind`: the machine may answer a load at another timestamp than the stream's (the stream's are
arbitrary), and a timestamp-blind program half takes the same step with the machine's label.

The proof is that of **`Complete.rvwmo_complete_ends`**, the same theorem for GIVEN end states `qs h` of the
harts' runs (`hrun` there: `∃ q, qs h = some q ∧ progRun pstep d0 p L q`), which also exports that the valid run leaves
every hart `h` with `qs h = some q` at exactly `q` with no promise left; `rvwmo_complete` is its corollary at the end
states the runs of its own `hrun` choose.  One skeleton, so the cone check of `rvwmo_complete` covers both.

That proof is the promises-first normal form of Pulte's AtoP:
* THE PROMISE PHASE (`promsRun`, PromiseMach/PromisesFirst.lean): every message of `memOf X`, by its author, in log order; each is
  promisable (`memOf_msgOk`: a store event writes a byte, Spec/Streams.lean `evsOf_wdat_ne`; its hart exists);
* THE PER-HART SOLO RUN (`soloRun`): from `ginv_init` (Complete/Inv.lean; the promise set is every own message of
  `memOf X`), each label of the hart's stream is simulated by ONE simulation (`simLab`, the dispatcher: Complete.Inv's
  `simAmoLd`/`simAmoSt`/`simExStore`, Complete.SimW's `simStore`/`simExFail`, Complete.SimR's `simReadLab` for the rest), the
  program half takes the machine's label by `hblind`, and at the end of the stream no promise is left (`ginv_done`);
* THE STATE PHASE (`statePhase`, Complete/Assembly.lean): the solo runs, hart after hart, lifted into the machine.
The stream facts the simulations need beyond the basic shape (their `hsa`, `hal`, `hsc`) are clauses of
`StreamOk` (`shape_amoSrc`, `shape_scAl`, `shape_lr`).  `simLab` excludes `LDev`/`LCmo`/`LFenceI` by
`cmpOk`.

SCOPE: no FENCE.I, fetch-image-only, NA-6 single-size (`hss`), no devices, no CMOs; no AMO write whose
address depends on its own read (`StreamOk`'s `amoSrcOk`).  No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Complete.SimR
import Weak.Complete.SimW

namespace Weak.Complete

open Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.PromiseMach (Image Dsrc)
open Weak.Spec
open PLabel

section ctx

variable {img : Image} {Ls : List (List PLabel)} {g : List EvId} {h : Nat} {L : List PLabel}

set_option hygiene false in
/-- The execution of the streams (in this section's statements and proofs). -/
local notation "𝕏" => Weak.Spec.execOf img Ls g

/-! ## 1. The label dispatcher -/

/-- **EVERY LABEL OF A STREAM IN SCOPE IS SIMULATED**: one simulation per label, its stream hypotheses from the
shape (`Weak.Spec.StreamOk`). -/
theorem simLab (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat} (hinv : GInv 𝕏 h L k ws prom)
    {l : PLabel} (hk : L[k]? = some l) : GStep img Ls g h L k ws prom l := by
  have hc : l.cmpOk = true := (c.ok.1 l (List.mem_of_getElem? hk)).1
  cases l
  case LStore => exact simStore c hinv hk
  case LExStore => exact simExStore c hinv hk (shape_scAl c.ok.2 hk)
  case LExFail => exact simExFail c hinv hk
  case LAmoLd => exact simAmoLd c hinv hk
  case LAmoSt => exact simAmoSt c hinv hk (shape_amoSrc c.ok.2 hk)
  case LDev | LCmo | LFenceI => cases hc
  case LExLoad => exact simReadLab c hinv hk rfl (fun _ _ _ _ _ he => by cases he; exact shape_lr c.ok.2 hk)
  all_goals exact simReadLab c hinv hk rfl (fun _ _ _ _ _ he => by cases he)

/-! ## 2. One hart's solo run -/

/-- **THE SOLO RUN OF HART `h`** from label `k` of its stream: from the invariant at `k`, the machine runs the rest of
the stream against the final memory, with the program half's steps (at the machine's labels, `hblind`), and ends with
no promise; its trace is the rest of the stream up to answer timestamps. -/
theorem soloRun {P D : Type} {pstep : P → D → PLabel → P → D → Prop} (hblind : TsBlind pstep) {d0 : D}
    (c : GCtx img Ls g h L) :
    ∀ (n k : Nat) (p q : P) (ws : PState) (prom : GSet Nat), k + n = L.length → GInv 𝕏 h L k ws prom →
      progRun pstep d0 p (L.drop k) q →
      ∃ tr ws', soloSteps (fun p _ l p' _ => pstep p d0 l p' d0) img (memOf 𝕏) h (p, ws, prom) tr (q, ws', ∅) ∧
        tr.map (·.1.erase) = (L.drop k).map PLabel.erase
  | 0, k, p, q, ws, prom, hkn, hinv, hr => by
    have hk : k = L.length := by omega
    subst hk
    rw [List.drop_length] at hr ⊢
    cases hr
    obtain rfl := ginv_done c hinv
    exact ⟨[], ws, .refl _, rfl⟩
  | n + 1, k, p, q, ws, prom, hkn, hinv, hr => by
    have hlt : k < L.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hr ⊢
    obtain ⟨p', hs, hr'⟩ := progRun.cons_iff.1 hr
    obtain ⟨l', ots, ws1, prom1, he, hm, hinv1⟩ := simLab c hinv (List.getElem?_eq_getElem hlt)
    obtain ⟨tr, ws', hsolo, htr⟩ := soloRun hblind c n (k + 1) p' q ws1 prom1 (by omega) hinv1 hr'
    refine ⟨(l', ots) :: tr, ws', .step _ _ _ _ _ _ _ _ (hblind _ _ _ _ _ _ he hs) hm hsolo, ?_⟩
    simp only [List.map_cons, htr, he]

/-! ## 3. Every message of the final memory is promisable -/

/-- **EVERY MESSAGE OF `memOf X` IS PROMISABLE** by its author (`msgOk`): it writes a byte (a store event of a stream
in shape, `evsOf_wdat_ne`) and its hart is one of the `n ≥ |Ls|` agents. -/
theorem memOf_msgOk (hX : rvwmoRef 𝕏) (hok : ∀ L ∈ Ls, StreamOk img L) {n : Nat} (hn : Ls.length ≤ n) :
    ∀ m ∈ memOf 𝕏, msgOk n m := by
  intro m hm
  unfold memOf memG at hm
  obtain ⟨⟨w1, w2⟩, hw, rfl⟩ := List.mem_map.1 hm
  obtain ⟨hwg, hws⟩ := List.mem_filter.1 hw
  obtain ⟨L, hL, hi⟩ := mem_execOf_ids.1 (ids_of_gmo hwg hX)
  have he : (evsOf L)[w2]? = some (evsOf L)[w2] := List.getElem?_eq_getElem hi
  have hev : (𝕏).ev (w1, w2) = (evsOf L)[w2] := by rw [execOf_ev img Ls g w1 w2 L hL, he]; rfl
  have hst : ((evsOf L)[w2]).sk.kind.isStore = true := by
    have : ((𝕏).ev (w1, w2)).sk.kind.isStore = true := hws
    rwa [hev] at this
  refine ⟨.inl fun h0 => ?_, w1, rfl, ?_⟩
  · simp only [msgOf, hev, List.map_eq_nil_iff] at h0
    exact evsOf_wdat_ne (hok L (List.mem_of_getElem? hL)).2 he hst h0
  · have := (List.getElem?_eq_some_iff.1 hL).1; omega

end ctx

end Weak.Complete

namespace Weak.Complete

open Weak.PromiseMach Weak.Spec

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.PromiseMach (Image Dsrc)
open PLabel

/-! ## 4. THE THEOREM -/

/-- **(T-cmp) WITH THE HARTS' ENDS** (Sail-free): as `rvwmo_complete`, for GIVEN end states `qs h` of the
harts' program-half runs (`hrun` names, for every hart, a run of its stream that ends at `qs h`); the valid run leaves
every hart `h` with `qs h = some q` exactly at `q`, with no promise left.  `rvwmo_complete` is its corollary (one
proof skeleton, so `tools/ci/cone_weak.sh`'s check of `rvwmo_complete` covers this theorem's proof too). -/
theorem rvwmo_complete_ends {P D : Type} {pstep : P → D → PLabel → P → D → Prop} (hblind : TsBlind pstep)
    {img : Image} (himg : ∀ a, (img a).isSome) {d0 : D} {ps : List P} {Ls : List (List PLabel)} {g : List EvId}
    (hlen : Ls.length = ps.length) (qs : Nat → Option P)
    (hrun : ∀ (h : Nat) p L, ps[h]? = some p → Ls[h]? = some L → ∃ q, qs h = some q ∧ progRun pstep d0 p L q)
    (hok : ∀ L ∈ Ls, StreamOk img L) (hX : rvwmoRef (execOf img Ls g)) (hss : Complete.singleSize (execOf img Ls g)) :
    ∃ run : PromiseMach.PFRun P D, PromiseMach.validRun pstep img d0 ps (Complete.memOf (execOf img Ls g)) run ∧
      (∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase) ∧
      ∀ (h : Nat) (q : P), h < ps.length → qs h = some q → ∃ ws : PState, run.cfg.pcAgs[h]? = some ⟨q, ws, ∅⟩ := by
  -- the promise phase: every message of the final memory, by its author, in log order
  obtain ⟨c0, hps, himg0, hlog0, hdev0, hlen0, hags0⟩ := promsRun (pstep := pstep) (memOf (execOf img Ls g))
    (pmInit img d0 ps) (memOf_msgOk hX hok (by simp [pmInit, hlen]))
  have hlog0' : c0.pcLog = memOf (execOf img Ls g) := by rw [hlog0]; rfl
  have hlen0' : c0.pcAgs.length = ps.length := by rw [hlen0]; simp [pmInit]
  let PS : Nat → GSet Nat := fun i => match c0.pcAgs[i]? with | some ag => ag.paProm | none => ∅
  have hag : ∀ i p, ps[i]? = some p → c0.pcAgs[i]? = some ⟨p, psInit, PS i⟩ ∧
      ∀ t, t ∈ PS i ↔ 0 < t ∧ ownTs (memOf (execOf img Ls g)) i t := by
    intro i p hp
    have hi0 : (pmInit img d0 ps).pcAgs[i]? = some ⟨p, psInit, ∅⟩ := by simp [pmInit, hp]
    obtain ⟨ag', h1, h2, h3, h4⟩ := hags0 i _ hi0
    have hP : PS i = ag'.paProm := by simp only [PS, h1]
    refine ⟨by rw [h1, hP]; cases ag'; simp only at h2 h3; rw [h2, h3], fun t => ?_⟩
    rw [hP, h4 t]
    simp only [pmInit, List.length_nil, List.nil_append]
    exact ⟨fun h => h.resolve_left notElemOfEmpty, .inr⟩
  -- every hart's solo run
  let G : Nat → PromiseMach.Trace → P → PState → Prop := fun i tr p' _ =>
    tr.map (·.1.erase) = (Ls.getD i []).map PLabel.erase ∧ ∀ q, qs i = some q → p' = q
  have hsolo : ∀ i p, ps[i]? = some p → ∃ tr p' ws', soloSteps (fun p _ l p' _ => pstep p d0 l p' d0) img
      (memOf (execOf img Ls g)) i (p, psInit, PS i) tr (p', ws', ∅) ∧ G i tr p' ws' := by
    intro i p hp
    have hi : i < Ls.length := hlen ▸ (List.getElem?_eq_some_iff.1 hp).1
    have hL : Ls[i]? = some Ls[i] := List.getElem?_eq_getElem hi
    obtain ⟨q, hq, hr⟩ := hrun i p Ls[i] hp hL
    have c : GCtx img Ls g i Ls[i] := ⟨hL, himg, hX, hss, hok _ (List.getElem_mem hi)⟩
    obtain ⟨tr, ws', hs, htr⟩ := soloRun hblind c Ls[i].length 0 p q psInit (PS i) (by omega)
      (ginv_init c (PS i) (hag i p hp).2) (by simpa using hr)
    refine ⟨tr, q, ws', hs, ?_, fun q' hq' => Option.some.inj (hq.symm.trans hq')⟩
    show tr.map (·.1.erase) = (Ls.getD i []).map PLabel.erase
    rw [List.getD_eq_getElem?_getD, hL]
    simpa using htr
  -- the state phase, hart after hart
  obtain ⟨evs, cfg, hs, -, hlog, -, hlenc, hdone, -, htr, -⟩ :
      ∃ evs cfg, pmSteps pstep c0 evs cfg ∧ cfg.pcImg = img ∧ cfg.pcLog = memOf (execOf img Ls g) ∧
        cfg.pcDev = d0 ∧ cfg.pcAgs.length = ps.length ∧
        (∀ i, i < ps.length → ∃ p' ws', cfg.pcAgs[i]? = some ⟨p', ws', ∅⟩ ∧ G i (traceOf i evs) p' ws') ∧
        (∀ i, ps.length ≤ i → cfg.pcAgs[i]? = c0.pcAgs[i]?) ∧ (∀ i, ps.length ≤ i → traceOf i evs = []) ∧
        (∀ e ∈ evs, e.isSt = true) := by
    cases ps with
    | nil => exact ⟨[], c0, .refl _, himg0, hlog0', hdev0, hlen0', fun i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ => rfl, fun _ _ => rfl, fun e he => absurd he List.not_mem_nil⟩
    | cons p0 ps' =>
      have hget : ∀ i, i < (p0 :: ps').length → (p0 :: ps')[i]? = some ((p0 :: ps').getD i p0) := by
        intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      exact statePhase G PS (fun i => (p0 :: ps').getD i p0) c0 himg0 hlog0' hdev0 hlen0'
        (fun i hi => (hag i _ (hget i hi)).1) (fun i hi => hsolo i _ (hget i hi)) _ (Nat.le_refl _)
  -- the run: the promises, then the state events
  have htrace : ∀ h, traceOf h ((memOf (execOf img Ls g)).map promEv ++ evs) = traceOf h evs := by
    intro h; rw [traceOf_append, traceOf_proms, List.nil_append]
  refine ⟨⟨(memOf (execOf img Ls g)).map promEv ++ evs, cfg⟩, ⟨⟨pmSteps_append hps hs, fun i ag hi => ?_⟩, hlog⟩,
    fun h => ?_, fun h q hlt hq => ?_⟩
  · have hil : i < ps.length := by rw [← hlenc]; exact (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨p', ws', h1, -⟩ := hdone i hil
    rw [h1] at hi; cases hi; rfl
  · show (traceOf h ((memOf (execOf img Ls g)).map promEv ++ evs)).map (·.1.erase) = _
    rw [htrace]
    by_cases hh : h < ps.length
    · exact (hdone h hh).choose_spec.choose_spec.2.1
    · rw [htr h (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · obtain ⟨p', ws', h1, -, h2⟩ := hdone h hlt
    obtain rfl := h2 q hq
    exact ⟨ws', h1⟩

/-- **(T-cmp) REFERENCE ⊆ MACHINE V2, GENERIC** (file header): every RVWMO execution of streams that a
timestamp-blind program half runs (`hrun`), in scope and in shape (`StreamOk`; no FENCE.I, fetch-image-only, no
devices/CMOs, no AMO write whose address depends on its own read) and single-size (NA-6, `hss`), is a valid run of
the promise machine over that program half, with final memory `memOf X` and every hart's trace its stream up to answer
timestamps.  Sail-free: the Sail instance is Complete/Sail.lean's `rvwmo_complete_sail`.  The corollary of
`rvwmo_complete_ends` at the end states the runs of `hrun` choose. -/
theorem rvwmo_complete {P D : Type} {pstep : P → D → PLabel → P → D → Prop} (hblind : TsBlind pstep)
    {img : Image} (himg : ∀ a, (img a).isSome) {d0 : D} {ps : List P} {Ls : List (List PLabel)} {g : List EvId}
    (hlen : Ls.length = ps.length)
    (hrun : ∀ (h : Nat) p L, ps[h]? = some p → Ls[h]? = some L → ∃ q, progRun pstep d0 p L q)
    (hok : ∀ L ∈ Ls, StreamOk img L) (hX : rvwmoRef (execOf img Ls g)) (hss : Complete.singleSize (execOf img Ls g)) :
    ∃ run : PromiseMach.PFRun P D, PromiseMach.validRun pstep img d0 ps (Complete.memOf (execOf img Ls g)) run ∧
      ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase := by
  classical
  let qs : Nat → Option P := fun h =>
    if hx : ∃ q, ∃ p L, ps[h]? = some p ∧ Ls[h]? = some L ∧ progRun pstep d0 p L q then some hx.choose else none
  obtain ⟨run, hv, hT, -⟩ := rvwmo_complete_ends hblind himg hlen qs (fun h p L hp hL => by
    obtain ⟨q, hq⟩ := hrun h p L hp hL
    have hx : ∃ q, ∃ p L, ps[h]? = some p ∧ Ls[h]? = some L ∧ progRun pstep d0 p L q := ⟨q, p, L, hp, hL, hq⟩
    obtain ⟨p', L', hp', hL', hr⟩ := hx.choose_spec
    rw [hp] at hp'; cases hp'; rw [hL] at hL'; cases hL'
    exact ⟨hx.choose, dif_pos hx, hr⟩) hok hX hss
  exact ⟨run, hv, hT⟩

end Weak.Complete
