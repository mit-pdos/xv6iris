# L1: the fate of each declaration of the old `Fairness.lean`

Every declaration of `MachCSL/Liveness/Fairness.lean` at `e05287966` is listed below.  xv6's own
facts (eras, memory, shapes, enabling conditions, grants) are kept; the pool, `Step` and
`liveAt` are replaced by Lantana's notions; the `SF` and `AG` forms and every lemma that is one
application of a lemma of Lantana are dropped.  The new file adds the instance `instCrash`,
`Era.active_iff`, one `action` per family, and `Dev.exists_devOpStep` and `Dev.reducible`.

Words used in the table.  A *real step* of thread `i` is `∃ es, Lantana.ThreadStep i c es c'`,
which replaces the old `Step i c c'`.  A *behaviour* is a trace `τ : Lantana.Trace (Lantana.Cfg
Expr GState)` with `Lantana.isBehavior τ`, which replaces `PoolRun σ`; a run-level fact about
positions now takes `τ.pos ≤ n` and reads `τ.seq n` for `σ n`.  "Active" is
`Lantana.Cfg.Active i c` under `instCrash`, which replaces `Era.liveAt`.  `Action` is
`Lantana.Fairness.Action`, `own` its thread's view, `FA` is `Lantana.Fairness.FairnessAssumption`.
Lantana's own lemmas are named without the prefix `Lantana.Fairness.`.

The fates are: *kept* (same name, same statement up to the words above), *renamed*, *restated*
(the statement's form changed, said how), *replaced* (a Lantana notion stands for it), *dropped*
(with the term that replaces a use).

## Section 1, the pool

| old | fate |
|---|---|
| `Fairness.Cfg` | replaced: `Lantana.Cfg Expr GState` |
| `Fairness.Step` | replaced: a real step, `∃ es, Lantana.ThreadStep i c es c'` |
| instance `Pool Cfg` | replaced: Lantana's `ThreadSystem (Lantana.Cfg Expr GState)` (step: a trace step with some events; activity: `Cfg.Active`), given the new `instCrash` |
| `step_get?_ne` | dropped: `Lantana.ThreadStep.get?_ne hs hji he` (and `TraceStep.get?_ne` for a trace step) |
| `soleOwner_of_changes` | dropped, absent from Lantana by design: the law `grant_changes` of `Fairness.OwnedActions` takes its place (L2); the fact under it is `ThreadStep.get?_ne` |

## Section 2, `Era`

| old | fate |
|---|---|
| `Era.liveAt` | replaced: `c.Active i`; the characterisation is the new `Era.active_iff` |
| `Era.StableExceptPower` | kept, over real steps (`ThreadStep j c es c'`, any `es`) |
| `Era.StableExceptPowerUnder` | kept, over real steps |
| `Era.stableExceptPowerUnder_of_stable` | kept |
| `Era.genPow_of_step` | kept, on `ThreadStep` |
| `Era.threadLive_of_step` | kept, on `ThreadStep` |
| `Era.gen_mono` | kept, on `ThreadStep` |
| `Era.Expr.gen?` | kept |
| `Era.genAt` | kept |
| `Era.genAt_step` | kept, on `ThreadStep` |
| `Era.gen_mono_run` | restated: along a behaviour, from `τ.pos`; a stutter keeps the generation |
| `Era.genAt_run` | restated: along a behaviour, from `τ.pos` |
| `Era.liveAt_gen` | renamed `Era.active_gen`; hypothesis `c.Active i` |
| `Era.power_kills` | kept, on `ThreadStep`; hypothesis `c.Active i` |
| `Era.persists_of_liveStableUnder` | restated: for an action `a`, `(hlive : ∀ c, a.enabled c → c.Active i) (hstab : StableExceptPowerUnder i P a.enabled) : (isBehavior ∧ₜ □ₜ TrProp.step P) ⊆ a.persists i`; the proof has a stutter case |
| `Era.persists_of_liveStable` | restated: `isBehavior ⊆ a.persists i` |
| `Era.rank` | kept |
| `Era.threadLive_iff_rank` | kept |
| `Era.rank_mono` | kept, on `ThreadStep` |
| `Era.rank_mono_run` | restated: along a behaviour, from `τ.pos` |
| `Era.liveAt_of_genAt` | renamed `Era.active_of_genAt` |
| `Era.liveAt_between` | renamed `Era.active_between`; along a behaviour, with `τ.pos ≤ n` |
| `Era.dead_forever` | restated: along a behaviour, with `τ.pos ≤ n` |

## Section 3, `Mem`

| old | fate |
|---|---|
| `Mem.dropWindow_log`, `evStep_top`, `blockedStep_top`, `hartStep_top`, `devOpStep_top`, `devStep_top` | kept (about `MState`) |
| `Mem.top_mono` | kept, on `ThreadStep` |
| `Mem.cohLe`, `cohLe_refl`, `dropWindow_hr`, `cohLe_of_hr`, `cohLe_updCpu`, `evStep_coh`, `blockedStep_coh`, `hartStep_coh`, `devOpStep_coh`, `devStep_coh` | kept (about `MState`) |
| `Mem.coh_mono` | kept, on `ThreadStep` |

## Section 4, the shapes

| old | fate |
|---|---|
| `hartAt`, `taskAt` | kept |
| `hartAt_live`, `taskAt_live` | kept; conclusion `c.Active i` |
| `hartAt_stable`, `taskAt_stable` | kept, on `ThreadStep` |

## Section 5, the actions

Each family `X` of `Tick`, `Arm`, `Fresh`, `Hart`, `Dev`, `Dma` gains `X.action`, the
`Action (Lantana.Cfg Expr GState)` of its `enabled` and `grant`.  In the rows, `a` is that
action and `i` its thread.

| old | fate |
|---|---|
| `X.enabled` (all six), `Tick.restart`, `Arm.at?`, `Arm.answer`, `Fresh.atLoad`, `Hart.pending`, `Hart.blocked`, `Dev.isDma`, `Dma.atWrite`, `Dma.pending`, `Dma.blocked` | kept; `restart` and `answer` contain a real step |
| `X.grant` (all six) | kept; the thread's step in it is a real step |
| `X.ownGrant` (all six) | restated: `(X.action …).OwnGrant i`, Lantana's own grant (every grant is a trace step of `i`) |
| `X.SF` (all six) | dropped: `a.strongFair` |
| `X.AG` (all six) | dropped: `(a.own i).holds` |
| `Dev.WF` | dropped: `a.weakFair` |
| `X.live` (all six) | kept; conclusion `c.Active i` |
| `X.stable` (`Tick`, `Arm`, `Fresh`, `Hart`) | kept |
| `X.persists` (`Tick`, `Arm`, `Fresh`, `Hart`) | restated: `isBehavior ⊆ a.persists i` |
| `X.sf_iff` (`Tick`, `Arm`, `Fresh`, `Hart`) | dropped: `Action.strongFair_iff_own_holds X.ownGrant hsched (X.persists τ hrun)` |
| `Dma.sf_iff` | dropped: `Action.strongFair_iff_own_holds Dma.ownGrant hsched hper` |
| `X.counter_of_sf` (`Tick`, `Arm`, `Fresh`, `Hart`, `Dma`) | dropped: `FA.counter_of_holds (Action.own_holds_of_strongFair X.ownGrant τ hsf)` |
| `Hart.ProgressAxiom` | restated: `(Hart.action i).response`, a trace property; `Action.response` is in `ForLantana.lean` |
| `Hart.pending_unique` | kept |
| `Hart.ag_of_progressAxiom` | dropped (no later file and not the audit's list uses it): `Action.own_holds_of_strongFair Hart.ownGrant τ` applied to the strong fairness that the response form gives.  `Cycle.lean` needs that step too (`Action.sf_of_response`), so L2 adds it to `ForLantana.lean` |
| `Dev.answered` | kept, on `ThreadStep` |
| `Dev.certain` | restated: `((Dev.action i d tid).own i).certain τ` for every trace `τ`; the attempts now include the task's stutters, and the new `Dev.reducible` shows there are none where the action is enabled |
| `Dev.ag` | dropped: `FA.holds_of_certain τ (Dev.certain τ)` |
| `Dev.counter_zero` | dropped: `FA.counter_zero_of_certain (Dev.certain τ)` |
| `Dev.wf` | renamed `Dev.weakFair_of_stepOfInfOften`: `stepOfInfOften i τ → a.weakFair τ`, by `Action.weakFair_of_own_certain` of `ForLantana.lean` |
| `Dev.sf_of_persists` | renamed `Dev.strongFair_of_persists`: `stepOfInfOften i τ → a.persists i τ → a.strongFair τ` |
| `Sched.not_liveAt_power` | renamed `Sched.not_active_power` |
| `Sched.stable` | kept: `StableExceptPower i (fun c => c.Active i)` |
| `Sched.persists` | restated: `isBehavior ⊆ (Lantana.Fairness.Sched.action i).persists i` |
| `Sched.convex` | restated: `isBehavior ⊆ (Lantana.Fairness.Sched.action i).convex`, Lantana's convexity |
| `Sched.sf_iff_wf` | dropped: `Action.strongFair_iff_weakFair_of_convex (Sched.convex τ hrun)` |

## New declarations

| new | what it is |
|---|---|
| `Fairness.instCrash` | MachCSL's crashed threads: a hart or a device thread whose generation is not live, the power thread always |
| `Era.active_iff` | active iff a hart or a device thread of a live generation |
| `X.action` (six) | the family's `Action` |
| `Dev.exists_devOpStep` | a device primitive that is not blocked has an answer |
| `Dev.reducible` | a task where `Dev.enabled` holds can step |

## Statements whose content changed

1. The thread's view (`Action.own`) counts a trace step as an attempt, so a stutter of a stuck
   thread where the action is enabled is a refused attempt of `Tick`, `Arm`, `Fresh`, `Hart` and
   `Dma`, whose grants need a real step.  The old view counted real steps only.
2. Lantana's persistence counts a stutter of the owner as its step.  The old `Persists` asked
   for a real step.  The conclusion of every `persists` is therefore weaker in that case; the
   proofs needed no new hypothesis.
3. Fair scheduling is Lantana's: its grant is a trace step, so a stuck active thread meets it by
   stuttering.  The old `Sched.grant` was a real step.
4. `Dev.certain` holds as before, but now needs the machine fact that an enabled task is not
   stuck (`Dev.reducible`, from `Dev.exists_devOpStep`: a `dmaRead` always has an answer, by
   `exists_bv_of_bytes`).
