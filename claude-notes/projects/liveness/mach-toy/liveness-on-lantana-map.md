# `MachCSL/Liveness/` against Lantana's theory

About a sixth of `MachCSL/Liveness/` duplicates Lantana, an eighth instantiates the
duplicated theory and must be restated with Lantana's names, and two thirds are xv6's own
facts, which change only their vocabulary for runs and steps.  Lantana lacks four small
general things that xv6 uses.

Written 2026-12-01 from a read of both trees: xv6iris-lean at `050cf0808`, Lantana at
`d5b9b18`.  Every `file:line` was read; the "same shape" verdicts compare definitions by hand
and nothing was compiled.  Line counts come from section ranges.  Short names: `FT` is
`MachCSL/Liveness/FairnessTheory.lean`; Lantana's files are under `Lantana/Temporal/` unless
a path says otherwise, with `Conf` for `Lantana/ProgramLogic/Configuration.lean`.

## The sizes

| class | lines | where |
|---|---|---|
| duplicate of Lantana | about 1,520 | all of `FairnessTheory.lean` (1,375); `Spec.lean` §1 (60); the sole-owner lemmas of `Cycle.lean` 3.6 (50); parts of `Fairness.lean` §1 and §5.7 (30) |
| instantiation, restated with Lantana's names | about 1,270 | `Fairness.lean` §5 (520); `Spec.lean` §3, §6, §7, §8 (320); the gate and persistence items of `Gates.lean` (250); `Cycle.lean` §5 and the hit and miss lemmas (185) |
| xv6's own facts | about 6,260 | `DiskProtocol.lean` (2,313); `Gates.lean` (1,930); `Cycle.lean` (980); `Fairness.lean` §2 to §4 (590); `Spec.lean` §2, §4, §5, §9 (440) |
| file headers | about 350 | |

## What Lantana lacks

1. The response forms.  `Action.Response`, `fair_of_response`, `sf_of_response`,
   `response_of_certain` and `attemptGrant_of_response` have no counterpart.  xv6 uses them
   for the Progress Axiom (`Fairness.lean:970`, `:1010`; `Cycle.lean:1280`).
2. `Thread.wf_of_certain` (`FT:1162`): weak fairness from fair scheduling alone.  `Dev.wf`
   uses it (`Fairness.lean:1098`).
3. A lemma that carries `fairScheduling τ` from a run with events to its configurations,
   `τ.map EventCfg.cfg`.  Only `EventCfg.isBehavior_map` exists (`Conf:287`).
4. A module that declares `Fairness.OwnedActions` without the lifting lemmas.  The class and
   its pure lemmas (`ProgramLogic/OwnedActions.lean:36-107`) need only
   `ProgramLogic/Fairness.lean`, but the file imports `Lifting`, and so the weakest
   precondition, the obligation forest and the base logic's model.

Two absences are by design.  Sole owners and labelled views (`SoleOwner`, `labelledView`,
`labelledView_of_sf`) are replaced by the law `grant_changes` of `OwnedActions`
(`OwnedActions.lean:45`) and by `grantsOnly_move` (`:96`); xv6's `X.changes` lemmas of
`Cycle.lean` 3.6 supply the law.

## The one real mismatch: a stuck thread

In Lantana a stuck thread stutters and the run goes on: `TraceStep` is a `ThreadStep`, or a
stutter of a finished or a stuck thread (`Conf:56`).  xv6's runs take a real step at every
position: `PoolRun σ := ∀ n, ∃ j, Pool.Step j (σ n) (σ (n+1))` (`FT:746`).  A hart can be
stuck: `hartStep` at a Sail error is `False` (`MachCSL/Lang.lean:639`), and so is a choice
among zero answers.  So a fact such as `Cycle.boundary_or_dead_or_retry` is false for a
stuck live hart in Lantana's runs.

Each run-level fact of xv6 is restated in one of two ways: with the hypothesis that no
thread is stuck (`Cfg.NotStuck`, `Lantana/Trace/Adequacy/RunStep.lean:32`, as
`ToyMach/SpecNoStuck.lean` does), or with a stutter case, where the configuration does not
change.  The plan to "remove the stutters" in `Spec.lean:14-17` is stale, and so is the
sentence of Lantana's fairness hand-back that nothing in MachCSL is stuck.

## `FairnessTheory.lean`, section by section

| xv6 (lines) | Lantana | what is absent or shaped differently |
|---|---|---|
| `MissHit` 130-428 | `Fairness/MissHit.lean`, same names; the minimum lemmas are `Nat.*` in `Prelude/Nat.lean:23-43` | nothing |
| `AttemptGrant` 430-605 | `Fairness/AttemptGrant.lean`: `fair`, `isCounter`, `certain`, over `TrProp` | `fair_of_response` |
| `Action` 607-723 | `Fairness/Action.lean`: `strongFair` :47, `weakFair` :51, `strongFair_iff_counter` :79 | the response forms; `sf_of_certain` by composition |
| `Pool` 725-777 | `ThreadSystem` (`ThreadSystem.lean:25`), `stepOf` :38, `isBehavior` :48 | Lantana's class carries the threads' activity; `OwnStep` is absent |
| `Sched` 779-933 | `Fairness/Scheduling.lean`: `Sched.action` :31, `Sched.strongFair` :34, `fairScheduling` :56 | xv6 passes activity as an argument, Lantana takes it from the instance; `Convex` is over three positions, `convex` is a formula; the labelled views are absent |
| `Thread` 935-1174 | `Fairness/OwnView.lean`: `own` :35, `OwnGrant` :39, `persists` :48, `strongFair_iff_own_holds` :124 | `wf_of_certain`, `attemptGrant_of_response`; `miss_iff` and `hit_iff_*` are unfoldings |
| `FairLabel` 1176-1375 | `Fairness/FairLabel.lean`: `exists_fair_schedule` :164 | no activity argument |

## The vocabulary to bridge

| xv6 | Lantana | verdict |
|---|---|---|
| `σ : Nat → Cfg`, `Cfg := List Expr × GState` (`Fairness.lean:92`) | `Trace C` (`Trace.lean:24`), `EventCfg := Cfg × List Event` (`Conf:136`) | the same configurations; xv6's `σ` is `(τ.map EventCfg.cfg).seq` with `τ.pos = 0` |
| `Step i c c'` (`Fairness.lean:95`) | `ThreadStep` (`Conf:40`) | `Step` is `∃ es, ThreadStep`; one bridge lemma |
| `liveAt i c` (`Fairness.lean:139`) | `Cfg.Active i ρ` (`Conf:213`) under a `Crash` instance (`ProgramLogic/Language.lean:29`) | declare a hart or a device thread crashed when its generation is not live, the power thread always; one lemma `Cfg.Active i c ↔ liveAt i c` |
| `Action.SF A G σ` (`FT:666`) | `(⟨A, G⟩ : Action C).strongFair` (`Action.lean:47`) | the same at position 0 |
| `Thread.AttemptGrant`, `IsCounter`, `Certain`, `OwnGrant`, `Persists` | `(a.own i).holds`, `.isCounter δ`, `.certain`, `Action.OwnGrant a i`, `Action.persists` | the same shapes |
| `Sched.SF liveAt i σ` (`FT:829`) | `Sched.strongFair i`, `fairScheduling` | needs the `Crash` instance; the grant is a `TraceStep`, so going back to a real step needs "not stuck" |
| `Always`, `Eventually`, `LeadsTo` (`Spec.lean:95-101`) | `□ₜ`, `◇ₜ`, `⇝ₜ` (`LeadsTo.lean:30`) | the same at position 0 |
| `EraLive T B` (`Spec.lean:111`) | `T ⇝ₜ (B ∨ₜ X)`, with `leadsTo_or_trans` :108, `leadsTo_or_mono` :116 | the same shape |
| `EvAlwaysOn`, `live_of_eraLive` (`Spec.lean:114`, `:159`) | `◇ₜ □ₜ ¬ₜ X`, `eventually_leadsTo_of_leadsTo_or` :129 | the same shape |

xv6's root namespace is `Fairness`, with `Fairness.Sched` and `Fairness.Action`.  It may
clash with `Lantana.Fairness` once `Lantana` is opened.

## Who uses `MachCSL/Liveness/`

`MachCSL.lean:256-261` imports the six files, and nothing in `Xv6/` or elsewhere in
`MachCSL/` does.  `tools/audit/liveness.txt` lists 132 names that the audit requires to
exist; 18 of them belong to `FairnessTheory.lean`, and renamed items change it too.
`tools/ci/toolchain_check.sh` checks every git dependency of the main lakefile against the
manifest, whatever its name, so a new requirement needs no change to it.

## What the dependent files hold

| file | xv6's own | restated | duplicate |
|---|---|---|---|
| `Fairness.lean` | §2 eras and generations, §3 the store order and the floors, §4 the threads' shapes | the persistence lemmas of §2; §5, the actions with their `SF`, `AG`, `ownGrant`, `persists`, `sf_iff`, `counter_of_sf` | §1 the pool; 5.7 convexity of liveness against `Cfg.sched_strongFair_iff_weakFair` (`Conf:381`) |
| `Cycle.lean` | §1 to §4: what each step does, cycles, `X.changes` | the hit and miss lemmas; §5 | the six sole-owner lemmas |
| `Gates.lean` | step effects, programs, the disk's guards and latch | the gates' `SF`, `certain`, `*_persists` | none |
| `DiskProtocol.lean` | all of it; 21 theorems take `PoolRun σ` | none | none |
| `Spec.lean` | boot, the declared arms, the MMIO discipline, the first target | §3 fair scheduling, §6 the bundle `Hyps`, §7 era-locality, §8 the shapes | §1 the temporal vocabulary |
