# From `MachCSL/Liveness/FairnessTheory.lean` to `Lantana/Temporal`: the map of names

Every declaration of MachCSL's fairness theory has its place in Lantana or is listed here as
absent.  The map was made on 2026-11-29 by reading both sources: xv6iris-lean at `050cf0808`
(`lean-lantana`) and Lantana at `f831221` (`fairness`).  Nothing in it was compiled; the two
terms marked "not compiled" are sketches.  `HANDBACK-integrator.md` beside this file says what
the map is for.

MachCSL's names are under `Fairness.`, with the line of `FairnessTheory.lean` in parentheses.
Lantana's are under `Lantana.Fairness.` unless a namespace is written; files are relative to
`Lantana/Temporal/`, and `F/` is `Fairness/`.

## 1. The one translation that explains most rows

MachCSL has no type of runs.  A run is `σ : Nat → Cfg`, a property is a predicate on positions,
and "infinitely often" is `MissHit.InfOften`.  Lantana has a trace, a position in a sequence,
and a trace property is read at that position (`Trace.lean:23–90`):

```lean
structure Trace (C : Type) where
  pos : Nat
  seq : Nat → C
abbrev TrProp (C : Type) := Trace C → Prop
def atomic (P : C → Prop) : TrProp C := fun τ => P τ.now
def step (R : C → C → Prop) : TrProp C := fun τ => R τ.now τ.next.now
def atPos (f : Nat → Prop) : TrProp C := fun τ => f τ.pos
```

| MachCSL | Lantana |
|---|---|
| the run `σ` | the trace `⟨0, σ⟩` |
| position `n` of `σ` | `{ τ with pos := n }` |
| `A (σ n)` | `TrProp.atomic A` |
| `G (σ n) (σ (n + 1))` | `TrProp.step G` |
| a fact about `n`, such as `sched n = i` | `TrProp.atPos` |
| `MissHit.InfOften p` | `(□ₜ ◇ₜ P) τ` |
| "from some `N` on" | `(◇ₜ □ₜ P) τ` |

The bridge between the two readings is `always_eventually_iff_infOften`
(`F/MissHit.lean:313`): `(□ₜ ◇ₜ P) τ ↔ MissHit.InfOften (TrProp.Along P τ)`.

Four things to know when porting.

- A property under `□ₜ` constrains the positions from `τ.pos` on: `isCounter`, `certain`,
  `isBehavior`, `schedule`, `persists`, `convex`, `schedCounters`.  To use a counter rule at a
  later position `m`, shift first with `isCounter.mono`.  The fairness properties are
  *absolute*, the same at every position (`fair_absolute`, `strongFair_absolute`,
  `holds_absolute`, `fairScheduling_absolute`).  A statement of MachCSL about the whole run is
  Lantana's at `⟨0, σ⟩`.
- A run-level lemma is an entailment `R ⊆ S`, which is `∀ τ, R τ → S τ`, with its premises
  joined by `∧ₜ`.  Apply it as `thm τ ⟨h₁, h₂⟩`.
- `◇ₜ` is defined through `Uₜ`, so it does not unfold to `∃`.  Use `TrProp.eventually_iff`,
  `always_eventually_iff` and `eventually_always_iff` (`TracePropRules.lean:255–264`).
- The notations are scoped: `open scoped Lantana.TrProp`.

## 2. Two name traps

`Action` is a structure in Lantana, with fields `enabled : C → Prop` and `grant : C → C → Prop`.
So Lantana's `Action.enabled` and `Action.grant` are MachCSL's loose arguments `A` and `G`.
MachCSL's `Action.enabled A σ n` and `Action.grant G σ n`, the facts at a position, are
Lantana's trace properties `a.enabledNow` and `a.granted`.

`ThreadSystem.active i : C → Prop` is the class field.  `Lantana.active i : TrProp C` is the
trace property that reads it at the current position.

## 3. The pool, and activity

```lean
class Pool (Cfg : Type) where                -- MachCSL (734)
  Step : Nat → Cfg → Cfg → Prop
class ThreadSystem (C : Type) where          -- Lantana, ThreadSystem.lean:25
  step   : ThreadId → C → C → Prop
  active : ThreadId → C → Prop
```

Neither class has laws.  The difference is activity.  In MachCSL it is an argument of
`Sched.SF`, of the fair-labelling construction and of `exists_fair_schedule`.  In Lantana the
instance fixes it.  Lantana's instance for its own configurations is `⟨TraceStep, Cfg.Active⟩`
(`Lantana/ProgramLogic/Configuration.lean:221`): the step of a thread or its stutter as a
value or when stuck, and a thread in the pool that is not a value and not crashed.

| MachCSL | Lantana | |
|---|---|---|
| `Pool.Step` (736) | `ThreadSystem.step` | same |
| `Steps i σ n` (743) | `stepOf i`, `ThreadSystem.lean:38` | same |
| `PoolRun σ` (746) | `isBehavior`, `:48` | same, from `τ.pos` on |
| `StepsInfOften i σ` (750) | `stepOfInfOften i`, `:51` | same |
| `Schedule σ sched` (904) | `schedule sched`, `:59`, with `schedule_iff` `:79` | same |
| `AttemptGrant.OwnStep` (768), `AttemptGrant.counter_stay_of_other` (773) | absent in general; for the recipe `own` only: `Action.own_counterMove_stay_of_other`, `F/OwnView.lean:62` | |

## 4. Layer 0, the attempt–grant pair

The engine `MissHit` is carried over unchanged, name for name (`F/MissHit.lean`); its four
lemmas on least witnesses moved to `Lantana.Nat` (`Lantana/Prelude/Nat.lean`).  The pair itself
is over two trace properties in place of two position predicates (`F/AttemptGrant.lean`).

| MachCSL `AttemptGrant.*` | Lantana `AttemptGrant.*` | |
|---|---|---|
| `hit`, `miss` (435, 438) | `hit`, `miss`, `:33`, `:36` | same |
| `Fair` (442) | `fair`, `:40` | same |
| `IsCounter` (447) | `isCounter`, `:45` | same; the three rules are under `□ₜ` |
| `Certain` (451) | `certain`, `:51` | same |
| `hit_miss_exclusive`, `attempt_iff`, `fair_iff_attempt` | same names, `:58`, `:62`, `:71` | same |
| `fair_iff_counter`, `counter_of_fair`, `fair_of_counter` | same names, `:96`, `:116`, `:120` | same |
| `counter_reset`, `counter_drop`, `counter_stay`, `isCounter_iff` | same names, `:129`–`:144` | same, at `τ.pos` |
| `counter_pos_of_miss`, `grant_of_attempt_of_counter_zero`, `counter_bounds_misses` | same names, `:157`–`:169` | same |
| `fair_mono` (582) | `fair_mono`, `:201`; also `fair_mono_of_subset`, `:213` | an entailment |
| `fair_of_certain`, `counter_zero_of_certain` | same names, `:220`, `:226` | same |
| `fair_of_response` (485) | absent | |

## 5. Layer 1, the action

Lantana adds a layer that MachCSL does not have, the notion a language declares
(`F/FairnessAssumption.lean:29`):

```lean
structure FairnessAssumption (C : Type) where
  attempt : C → C → Prop
  grant : C → C → Prop
```

Its attempts and grants are decided by the transition alone.  That is what lets the program
logic follow the counter step by step, through `a.counterMove c c'`, which is `reset` at a
granted attempt, `drop` at a refused one and `stay` elsewhere.  An action becomes an assumption
by a recipe: `a.strong := ⟨fun c _ => a.enabled c, a.grant⟩`, `a.weak`, and `a.own i` (§6).

| MachCSL `Action.*` | Lantana | |
|---|---|---|
| `SF A G σ` (666) | `(⟨A, G⟩ : Action Cfg).strongFair ⟨0, σ⟩`, `F/Action.lean:46` | same |
| `WF A G σ` (676) | `weakFair`, `:50` | same |
| `hit`, `miss`, `IsCounter`, `Certain` | `a.strong.hit`, `.miss`, `.isCounter δ`, `.certain` | through the recipe |
| `sf_iff_fair` (685) | `holds_strong : a.strong.holds τ ↔ a.strongFair τ`, `:75` | same |
| `sf_iff_counter` (689) | `strongFair_iff_counter`, `:78` | same |
| `counter_of_sf`, `sf_of_counter` | absent; use the two directions of `strongFair_iff_counter` | |
| `wf_of_sf` (712) | `weakFair_of_strongFair`, `:110` | an entailment |
| `Convex` (879) | `convex`, `:54` | same idea, written with `□ₜ` and `◇ₜ` |
| `eventually_always_of_infOften_of_convex` | same name, `:116` | an entailment |
| `sf_iff_wf_of_convex` (891) | `strongFair_iff_weakFair_of_convex`, `:124` | same |
| `Response`, `sf_of_response`, `response_of_certain` | absent | |
| `sf_of_certain` (721) | absent; compose `FairnessAssumption.holds_of_certain` with `holds_strong` | |

Moving a hypothesis across, not compiled:

```lean
example (hsf : (∀ n, ∃ m ≥ n, A (σ m)) → ∀ n, ∃ m ≥ n, A (σ m) ∧ G (σ m) (σ (m + 1))) :
    (⟨A, G⟩ : Action Cfg).strongFair ⟨0, σ⟩ :=
  fun h => always_eventually_iff_infOften.2 (hsf (always_eventually_iff_infOften.1 h))
```

The counter of an assumption and its rules by the move are in `F/FairnessAssumption.lean`:
`counter_of_holds` (`:143`), `counter_reset`, `counter_drop`, `counter_stay` (`:156`–`:168`),
`isCounter_iff_counterMove`, and `isCounter.counterMove_rel` (`:189`).

## 6. Layer 2, the thread's view

MachCSL's `Thread.*` over `i A G σ` is Lantana's recipe
`a.own i := ⟨fun c c' => ThreadSystem.step i c c' ∧ a.enabled c, a.grant⟩`
(`F/OwnView.lean:35`).

| MachCSL `Thread.*` | Lantana | |
|---|---|---|
| `attempt`, `hit`, `miss`, `IsCounter`, `Certain` | `(a.own i).attempted`, `.hit`, `.miss`, `.isCounter δ`, `.certain` | through the recipe |
| `AttemptGrant i A G σ` (983) | `(a.own i).holds` | same |
| `OwnGrant i G` (999) | `Action.OwnGrant a i`, `:39` | same; the action comes first |
| `Stable i A` (1003) | `Action.Stable a i`, `:43` | same |
| `Persists i A σ` (1009) | `Action.persists a i`, `:48` | same |
| `attemptGrant_iff_attempt` (1034) | `Action.own_holds_iff`, `:56` | same |
| `attemptGrant_of_sf` (1043) | `Action.own_holds_of_strongFair`, `:69` | an entailment |
| `counter_of_sf` (1054) | absent; `counter_of_holds (own_holds_of_strongFair hown τ hsf)` | |
| `counter_stay_of_other` (1059) | `Action.own_counterMove_stay_of_other`, `:62`, then `FairnessAssumption.counter_stay` | through the move |
| `persists_of_stable` (1071) | `Action.persists_of_stable`, `:77` | an entailment |
| `sf_of_attemptGrant` (1101) | `Action.strongFair_of_own_holds`, `:87` | an entailment |
| `sf_iff_attemptGrant` (1138) | `Action.strongFair_iff_own_holds`, `:124` | same |
| `attemptGrant_of_certain`, `counter_zero_of_certain` | `FairnessAssumption.holds_of_certain`, `.counter_zero_of_certain`, `F/FairnessAssumption.lean:200`, `:203` | for any assumption |
| `ownStep`, `miss_iff`, `hit_iff_steps_action_hit`, `miss_iff_steps_action_miss`, `attempt_pending`, `attemptGrant_of_response`, `wf_of_certain`, `sf_of_certain` | absent | |

## 7. Scheduling and the schedule

```lean
def action (i : ThreadId) : Action C := ⟨ThreadSystem.active i, ThreadSystem.step i⟩   -- Sched
abbrev strongFair (i : ThreadId) : TrProp C := (action i).strongFair
def fairScheduling : TrProp C := ∀ₜ i : ThreadId, Fairness.Sched.strongFair i
```

| MachCSL | Lantana | |
|---|---|---|
| `Sched.SF active i σ` (829) | `Sched.strongFair i`, `F/Scheduling.lean:34` | activity is the instance's |
| `∀ i, Sched.SF active i σ` | `fairScheduling`, `:56` | |
| `Sched.stepsInfOften_of_sf` (849) | `Sched.stepOfInfOften_of_strongFair`, `:46` | an entailment |
| `exists_fair_schedule` (1355) | `exists_fair_schedule`, `F/FairLabel.lean:164` | same |
| `Sched.exists_counter_of_fair_schedule` (1368) | same name, `:181` | same |
| the `FairLabel` construction | `FairLabel.*`, same names; `claim` and `takes` are `Claim` and `Takes` | positions from `τ.pos` on |
| `Sched.attempt`, `AG`, `ownGrant`, `certain`, `ag`, `counter_zero` | absent | |
| `SoleOwner`, `labelledView`, `labelledView_of_sf` | absent | |

Lantana adds the counters its adequacy proof uses: `schedCounters sched γ` (`:69`) and
`exists_fair_schedule_schedCounters` (`F/FairLabel.lean:205`), which gives a schedule and the
counters from `isBehavior τ` and `fairScheduling τ`.

Lantana's adequacy does not use labelled views, so it has no sole owners.  The program logic
uses the same fact in another place: a step rule must say which assumptions its step can
grant, and MachCSL's `X.soleOwner` lemmas (`Cycle.lean` 3.6) are what proves it
(`HANDBACK-integrator.md` §5).  If a labelled view is wanted over Lantana's traces, this is the
shape, not compiled:

```lean
-- AttemptGrant.fair (scheduled sched i ∧ₜ a.enabledNow) a.granted τ, from
-- hso : ∀ c c', a.enabled c ∧ a.grant c c' → ∀ j, ThreadSystem.step j c c' → j = i
AttemptGrant.fair_mono τ ⟨fun _ _ h => h.2,
  fun m hm ⟨hA, hg⟩ => ⟨hso _ _ ⟨hA, hg⟩ _ (schedule_iff.1 hsch m hm), hA⟩,
  Action.holds_strong.2 hsf⟩
```

## 8. What Lantana has that MachCSL's theory lacks

The temporal logic itself (`Trace.lean`, `TracePropRules.lean`); `FairnessAssumption` with
`CounterMove`, `counterMove` and the rules by the move; the recipes `strong`, `weak` and `own`
as values; `fairScheduling` and `schedCounters`; and, in `Lantana/ProgramLogic/Fairness.lean`,
the class by which a language declares a family of assumptions, with `hold`, `exists_counters`,
`move`, `Ungranted` and `NeverGranted`.
