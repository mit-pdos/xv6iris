/-
Weak/PromiseMach: **hart separation for the promise machine**.

After the promise phase of the promises-first normal form (PromiseMach/PromisesFirst.lean) the log is the final memory `M` and no
step changes it, and a state step of agent `i` reads only the log and `i`'s own state.  So each hart's events form
a SOLO RUN against `M` (`soloSteps`: the program half and `memStep` against `M`, one hart), from its initial
program state, `psInit` and the promise set "every own message of `M`", to its final agent state.

* `validRun_statePhase` — the state phase of a valid run: from the configuration after all promises, the state
  events reach the final configuration (PromiseMach/Run.lean's `sepD`/`validRun_soloD` project it to each hart's solo run);
* `solo_fulfil` — a promise that is gone at the end of a solo run was fulfilled by one of its steps.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.PromiseMach.PromisesFirst

namespace Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open PLabel

section solo

variable {P : Type} (pstep : P → Unit → PLabel → P → Unit → Prop) (img : Image) (M : List PMsg) (i : Nat)

/-- A SOLO RUN of agent `i` against the fixed memory `M`: program state, `PState`, promise set; labelled by the
trace (label, fulfil timestamp). -/
inductive soloSteps : P × PState × GSet Nat → List (PLabel × Option Nat) → P × PState × GSet Nat → Prop
  | refl (x : P × PState × GSet Nat) : soloSteps x [] x
  | step (x : P × PState × GSet Nat) (l : PLabel) (ots : Option Nat) (p' : P) (ws' : PState) (prom' : GSet Nat)
      (tr : List (PLabel × Option Nat)) (y : P × PState × GSet Nat) :
      pstep x.1 () l p' () → memStep img M i x.2.2 x.2.1 l ots ws' prom' →
      soloSteps (p', ws', prom') tr y → soloSteps x ((l, ots) :: tr) y

end solo

/-- The STATE PHASE of the promises-first normal form: from the configuration after all promises (log = the final
memory, each agent at its initial program state, `psInit`, every own message promised), the state events reach
the final configuration. -/
theorem validRun_statePhase {P D : Type} {pstep : P → D → PLabel → P → D → Prop} {img : Image} {d0 : D}
    {ps : List P} {evs : List PEvt} {cfg : PCfg P D} (h : validSteps pstep img d0 ps evs cfg) :
    ∃ c0 : PCfg P D, c0.pcImg = img ∧ c0.pcLog = cfg.pcLog ∧ c0.pcDev = d0 ∧
      (∀ i p, ps[i]? = some p → ∃ ag, c0.pcAgs[i]? = some ag ∧ ag.paSt = p ∧ ag.paWs = psInit ∧
        ∀ t, t ∈ ag.paProm ↔ 0 < t ∧ ownTs cfg.pcLog i t) ∧
      pmSteps pstep c0 (evs.filter PEvt.isSt) cfg := by
  obtain ⟨hrun, hno⟩ := h
  have hwf := pmSteps_wf hrun (pmInit_wf img d0 ps)
  have hlen := pmSteps_len hrun
  obtain ⟨c0', hp, himg, hlog, hdev, hlen', hags⟩ := promsRun (pstep := pstep) cfg.pcLog
    (pmInit img d0 ps) (fun m hm => by rw [← hlen]; exact hwf.2 m hm)
  have hfr : FRel cfg.pcLog (pmInit img d0 ps) c0' := by
    refine ⟨himg, by rw [hlog]; rfl, hdev, List.nil_prefix, hlen', fun i ag hi => ?_⟩
    obtain ⟨ag', h1, h2, h3, h4⟩ := hags i ag hi
    exact ⟨ag', h1, h2, h3, fun t => by rw [h4 t]; rfl⟩
  obtain ⟨c'', hs, hfr''⟩ := sim hrun (pmInit_wf img d0 ps) rfl hfr
  have he := FRel_final hfr'' rfl
  subst he
  refine ⟨c0', himg, by rw [hlog]; rfl, hdev, fun i p hpi => ?_, hs⟩
  have hi : (pmInit img d0 ps).pcAgs[i]? = some ⟨p, psInit, ∅⟩ := by
    simp only [pmInit, List.getElem?_map, hpi, Option.map_some]
  obtain ⟨ag', h1, h2, h3, h4⟩ := hags i _ hi
  refine ⟨ag', h1, h2, h3, fun t => ?_⟩
  rw [h4 t]
  simp only [pmInit, List.length_nil, List.nil_append]
  constructor
  · rintro (h | h)
    · exact absurd h notElemOfEmpty
    · exact h
  · exact .inr

theorem filter_isSt (evs : List PEvt) : ∀ e ∈ evs.filter PEvt.isSt, e.isSt = true := by
  intro e he
  exact (List.mem_filter.1 he).2

/-! ## Promise bookkeeping along a solo run -/

/-- A state step's promise set is unchanged, or loses exactly its fulfil timestamp. -/
theorem memStep_prom {img : Image} {log : List PMsg} {i : Nat} {prom : GSet Nat} {ws : PState} {l : PLabel}
    {ots : Option Nat} {ws' : PState} {prom' : GSet Nat} (h : memStep img log i prom ws l ots ws' prom') :
    (ots = none ∧ prom' = prom) ∨ (∃ ts, ots = some ts ∧ ts ∈ prom ∧ prom' = prom \ {ts}) := by
  cases h with
  | store _ _ _ _ _ _ ts hts => exact .inr ⟨ts, rfl, hts, rfl⟩
  | amoSt _ _ _ _ _ ts _ _ _ _ hts => exact .inr ⟨ts, rfl, hts, rfl⟩
  | sc _ _ _ _ _ _ ts _ _ hts => exact .inr ⟨ts, rfl, hts, rfl⟩
  | cmo _ _ _ _ ts hts => exact .inr ⟨ts, rfl, hts, rfl⟩
  | _ => exact .inl ⟨rfl, rfl⟩

/-- A FULFILLED PROMISE has its step: if `θ` is promised at the start of a solo run and not at the end, some step
of the run fulfils `θ`. -/
theorem solo_fulfil {P : Type} {pstep : P → Unit → PLabel → P → Unit → Prop} {img : Image} {M : List PMsg}
    {i : Nat} {θ : Nat} : ∀ {x y : P × PState × GSet Nat} {tr : List (PLabel × Option Nat)},
      soloSteps pstep img M i x tr y → θ ∈ x.2.2 → θ ∉ y.2.2 →
      ∃ (z : P × PState × GSet Nat) (tr1 : List (PLabel × Option Nat)) (l : PLabel) (p' : P) (ws' : PState)
        (prom' : GSet Nat), soloSteps pstep img M i x tr1 z ∧ pstep z.1 () l p' () ∧
        memStep img M i z.2.2 z.2.1 l (some θ) ws' prom' := by
  intro x y tr h
  induction h with
  | refl => intro h1 h2; exact absurd h1 h2
  | step x l ots p' ws' prom' tr y hp hm hrest ih =>
    intro h1 h2
    rcases memStep_prom hm with ⟨_, he⟩ | ⟨ts, hts, _, he⟩
    · subst he
      obtain ⟨z, tr1, l', p'', ws'', prom'', k1, k2, k3⟩ := ih h1 h2
      exact ⟨z, (l, ots) :: tr1, l', p'', ws'', prom'', .step _ _ _ _ _ _ _ _ hp hm k1, k2, k3⟩
    · by_cases e : θ = ts
      · subst e hts
        exact ⟨x, [], l, p', ws', prom', .refl _, hp, hm⟩
      · have : θ ∈ prom' := by rw [he]; exact elemOfDifference.2 ⟨h1, by rw [elemOfSingleton]; exact e⟩
        obtain ⟨z, tr1, l', p'', ws'', prom'', k1, k2, k3⟩ := ih this h2
        exact ⟨z, (l, ots) :: tr1, l', p'', ws'', prom'', .step _ _ _ _ _ _ _ _ hp hm k1, k2, k3⟩

end Weak.PromiseMach
