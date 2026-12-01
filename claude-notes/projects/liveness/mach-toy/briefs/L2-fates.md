# L2: the fate of each declaration of the old `Cycle.lean`, and what is new

Every declaration of `MachCSL/Liveness/Cycle.lean` at `ab017fbc5` is listed below.  xv6's own
facts are kept: what each step does, finite cycles, the hit and the miss, the machine closure of
the choices, `ramHist`, and the `X.changes` lemmas.  The six sole-owner lemmas are dropped for
Lantana's law `grant_changes`.  Section 4 of `Spec.lean` moved to the new `Arms.lean`, and the
new `Owned.lean` declares MachCSL's assumptions to Lantana as actions owned by threads.

The task's hypothesis held.  The two laws of `Lantana.Fairness.OwnedActions` follow from facts
that `Cycle.lean` already proved: `ownGrant` is each family's `ownGrant`, and `grant_changes` is
each family's `changes`.  No law needed a new fact about the machine.

The words of `L1-fates.md` are kept: a real step, a behaviour, active, `Action`, `own`.  A
*stutter* is a trace step that is not a real step: in MachCSL, which has no values, it is the
stutter of a stuck thread (`Lantana.ThreadStuck`), and the new `Cycle.traceStep_cases` says so.
The fates are *kept*, *renamed*, *restated*, *moved*, *dropped* and *new*, as in `L1-fates.md`.

## One import rule, and what it cost

A file on Lantana cannot import Iris-Lean's weakest precondition: both declare
`Iris.Stuckness.MaybeReducible`.  The old `Cycle.lean` imported `MachCSL.Resources` and
`MachCSL.UWait`, which both import it.  Three things follow.

1. Four facts of the memory model and one about `MState.dropWindow` are proved again in
   `Fairness.Mem`, with the same statements as their originals in `MachCSL/Resources.lean`:
   `devAddr_false_of_inRam`, `not_devBytes_of_ramBytes`, `devRead_pos`, `devWrite_pos`,
   `dropWindow_mem`.  They go away when the base is on Lantana.
2. `mmOk` is defined in `Resources.lean`.  `Fresh.exists_grant` and `exists_readBytes_top` take
   the parts of it that they use instead.
3. `Cycle.riscvStep_false_ne_true` walks the cycle with `MachCSL.UWait`.  It moved, unchanged and
   with its three helpers, to the new `MachCSL/Liveness/TickRestart.lean`.  That file imports
   `MachCSL.UWait` and not Lantana, so no module imports both.  It is the one file of
   `MachCSL/Liveness/` that imports the old base.  `Tick.exists_not_grant` takes the inequality
   as a hypothesis until the base is on Lantana.  If the integrator prefers no such file,
   deleting it loses only that proof.

## Section 1, finite cycles

| old | fate |
|---|---|
| `Cycle.Below`, `acc_below`, `below_wf`, `not_descends`, `below_irrefl` | kept |
| `Cycle.DevM.Below`, `DevM.acc_below`, `DevM.below_irrefl` | kept |
| `Cycle.hartStep_cases` | kept (about `hartStep`) |
| `Cycle.getElem?_set_append` | kept |
| `Cycle.step_of_primStep` | kept; conclusion `ThreadStep i c obs c'` |
| `Cycle.step_hart` | kept, on `ThreadStep` |
| `Cycle.liveAt_hart_iff` | renamed `Cycle.active_hart_iff` |
| `Cycle.retry` | kept; its step is a real step |
| `Cycle.retry_iff`, `Cycle.step_descends` | kept, on `ThreadStep` |
| `Cycle.next_own` | restated: along a behaviour from `τ.pos ≤ n`; the thread's next step is a trace step |
| `Cycle.boundary_or_dead_or_retry` | restated: along a behaviour; a fourth case, the hart stutters stuck |
| `Cycle.boundary_or_dead`, `Cycle.boundary_of_live` | restated: along a behaviour; a new hypothesis, no stuck stutter from `n` on |

## Section 2, a pending access's step

| old | fate |
|---|---|
| `Hart.served`, `evStep_of_served`, `not_ifetch_of_excl`, `not_plain_of_excl`, `ramAccess`, `served_of_evStep` | kept (about `evStep`) |
| `Hart.served_of_unblocked`, `pending_of_blocked`, `enabled_of_blocked_step` | kept, on `ThreadStep` |
| `Hart.othersReserve_updCpu`, `othersReserve_blockedStep` | kept; the second's proof unfolds `dropWindow` |
| `Hart.hit_iff` | restated: `((action i).enabledNow ∧ₜ (action i).granted) τ`, by definition |
| `Hart.miss_iff` | restated: `((action i).own i).miss τ`; a second case, the hart stutters stuck at a pending access |

## Section 3, the machine closure

| old | fate |
|---|---|
| `ramHist`, `hist_of_ramHist`, `exists_topBytes` | kept |
| `exists_readBytes_top` | restated: the first part of `mmOk` in place of `mmOk` |
| `Cycle.riscvStep_impure` | kept |
| `Cycle.tickFoot`, `runRW_bind_none_of`, `runRW_tick_clock`, `riscvStep_false_ne_true` | moved to `TickRestart.lean`, unchanged |
| `Tick.exists_restart`, `Tick.exists_grant` | kept; the step is `∃ es, ThreadStep` |
| `Tick.exists_not_grant` | restated: takes `∀ ew ew', riscvStep false ew ≠ riscvStep true ew'` |
| `Arm.exists_answer`, `Arm.exists_grant` | kept |
| `Fresh.exists_grant` | restated: the first two parts of `mmOk` in place of `mmOk` |
| `Hart.exists_served` | kept |
| `Dma.served_of_unblocked` | kept, on `ThreadStep` |
| `Dma.hit_iff`, `Dma.miss_iff` | restated as `Hart.hit_iff` and `Hart.miss_iff` |

## Subsection 3.6, the grants change the thread's entry

| old | fate |
|---|---|
| `Cycle.hart_ne_of_below`, `Cycle.dev_ne_of_below` | kept |
| `Tick.changes`, `Arm.changes`, `Fresh.changes`, `Hart.changes`, `Dev.changes`, `Dma.changes` | kept; Lantana's law `grant_changes` (`Owned.lean`, `Idx.grant_changes`) |
| `Tick.soleOwner`, `Arm.soleOwner`, `Fresh.soleOwner`, `Hart.soleOwner`, `Dev.soleOwner`, `Dma.soleOwner` | dropped: `grant_changes` with `Lantana.Fairness.OwnedActions.grantsOnly_move` |

## Section 4, `ramHist` along a run

| old | fate |
|---|---|
| `memMove`, `ramHist_push`, `ramHist_writeBytes`, `ramHist_of_memMove`, `ramHist_boot` | kept |
| `evStep_mem`, `blockedStep_mem`, `hartStep_mem`, `devOpStep_mem`, `devStep_mem` | kept (`dropWindow_mem` is `Mem`'s copy) |
| `ramHist_step` | kept, on `ThreadStep` |
| `ramHist_run` | restated: along a behaviour from `τ.pos ≤ n`; a stutter changes nothing |

## Section 5, harts progress in response form

| old | fate |
|---|---|
| `Era.not_power_of_live` | kept, on `ThreadStep`; hypotheses `Active` |
| `Hart.ProgressOrCut` | restated: a trace property, `enabledNow ⇝ₜ (hit ∨ₜ inactive i)` |
| `Hart.enabled_until_hit` | restated: along a behaviour from `τ.pos ≤ n`; the proof has a stutter case |
| `Hart.progressOrCut_of_sf` | renamed `progressOrCut_of_strongFair` |
| `Hart.sf_of_progressOrCut` | renamed `strongFair_of_progressOrCut` |
| `Hart.sf_iff_progressOrCut` | renamed `strongFair_iff_progressOrCut` |
| `Hart.sf_of_dead` | renamed `strongFair_of_dead`; `τ.pos ≤ n` |
| `Hart.not_progressAxiom_of_cut` | kept; `τ.pos ≤ n` |
| `Hart.response_of_sf` | renamed `response_of_strongFair`; `hstay` from `τ.pos` on |
| `Hart.sf_iff_response` | renamed `strongFair_iff_response`; its converse is `Action.strongFair_of_response` |

## Run-level facts and the stuck hart

Each fact about a run is now true of Lantana's behaviours.  Every one takes the stutter as a
case.  None takes `Lantana.Cfg.NotStuck`, which lives in Lantana's adequacy files.

| fact | how the stutter is handled |
|---|---|
| `next_own` | the next step it finds is a trace step, which may be a stutter |
| `boundary_or_dead_or_retry` | a fourth case in the conclusion: `ThreadStuck i (τ.seq k) (τ.seq (k+1))` |
| `boundary_or_dead`, `boundary_of_live` | a hypothesis: no stuck stutter from `n` on |
| `ramHist_run`, `enabled_until_hit` | a stutter leaves the configuration, so the statement is unchanged |
| the rest of section 5 | unchanged; they rest on `enabled_until_hit` and on `Era`'s convexity |
| `Hart.miss_iff`, `Dma.miss_iff` | a second case in the miss: the stutter at a pending access |

## `Spec.lean` section 4, moved to `Arms.lean`

`ArmDecl`, `Plic.srcNode`, `Plic.cpuNode`, `Plic.mmNode`, `declaredArms`, `at?_chooseLt`,
`at?_chooseBool`, `ArmDecl.Classes`, `classes_chooseLt`, `classes_chooseBool`,
`declaredArms_classes` and the eleven `example`s moved unchanged, in namespace `Fairness.Spec`.
`ArmFair` and `armFair_iff` speak of runs and stay in `Spec.lean`.  `Spec.lean` is unchanged, so
it still holds its own copies.  Task L3 deletes them when it rewrites `Spec.lean` to import
`Arms.lean`; until then the two files must not be imported together.

## New declarations

| new | file | what it is |
|---|---|---|
| `Cycle.traceStep_cases` | `Cycle.lean` | a trace step is a real step or the stutter of a stuck thread |
| `Mem.devAddr_false_of_inRam`, `not_devBytes_of_ramBytes`, `devRead_pos`, `devWrite_pos`, `dropWindow_mem` | `Cycle.lean` | copies of `Resources.lean`'s lemmas |
| `Action.strongFair_of_response` | `ForLantana.lean` | the response form gives strong fairness; belongs in Lantana's `Action.lean` |
| `Arm.declared` | `Owned.lean` | the action of the `k`-th declared arm; never enabled past the list's end |
| `Arm.declared_of_get?`, `not_enabled_declared_of_get?`, `declared_ownGrant`, `declared_changes`, `declared_live`, `declared_entry` | `Owned.lean` | the declared arm's action and its laws |
| `Idx.action`, `Idx.ownGrant`, `Idx.grant_changes`, `Idx.live` | `Owned.lean` | the action of an index, the two laws, and activity |
| `instOwnedActions` | `Owned.lean` | the instance `Lantana.Fairness.OwnedActions Idx Expr GState` |
| `owner_eq`, `action_eq` | `Owned.lean` | the instance's owner and action are `Idx.owner` and `Idx.action`, by `rfl` |
| `hold_of_strongFair` | `Owned.lean` | where every action is strongly fair, the declared assumptions hold |
| `Tick.entry`, `Fresh.entry`, `Hart.entry`, `Dma.entry`, `Dma.pending_unique` | `Owned.lean` | the owner's entry where an assumption is enabled |
| `Attempts`, `grantsOnly_attempts_move`, `ungranted_of_not_attempts` | `Owned.lean` | the assumptions a thread attempts; a step grants only those |
| `ungranted_of_not_active`, `ungranted_of_crashed`, `ungranted_power`, `ungranted_hart`, `ungranted_dev` | `Owned.lean` | the steps that grant nothing |
| `SoleMoves`, `boundaryMoves_move` | `Owned.lean` | the boundary attempts `tick` alone, granted when the restart ticks |
| `LoadMoves`, `plainLoad_step`, `loadMoves_move` | `Owned.lean` | a plain load grants `fresh` up to the view it reads at and refuses it above |
| `accessMoves_move`, `dmaMoves_move` | `Owned.lean` | a store or an exclusive read attempts `hart` alone, a pending DMA write `dma` alone; granted when not blocked |
| `ChooseMoves`, `chooseMoves_move` | `Owned.lean` | a root's `choose` attempts the declared arms at its node |

## Statements whose content changed

1. `boundary_or_dead_or_retry` has a fourth case: the hart stutters stuck.  `boundary_or_dead`
   and `boundary_of_live` need a new hypothesis that it does not, from `n` on.  A live hart is
   stuck at a Sail error, at a choice among no answers, and at an event with no answer that is
   not blocked.
2. `Hart.miss_iff` and `Dma.miss_iff` have a second case: the thread stutters stuck at a pending
   access.  This is L1's first change seen from the miss.
3. `next_own` finds the thread's next trace step, which may be a stutter.  The old one found a
   real step.
4. `Fresh.exists_grant` and `exists_readBytes_top` take parts of `mmOk` in place of `mmOk`: the
   statements are stronger.
5. `Tick.exists_not_grant` takes the inequality of the two restarts as a hypothesis.  Its proof,
   `riscvStep_false_ne_true`, is in `TickRestart.lean`.

## For task L3 and the audit's list

The list `tools/audit/liveness.txt` names `Fairness.Hart.sf_iff_progressOrCut` and
`Fairness.Hart.sf_iff_response`, now `strongFair_iff_progressOrCut` and
`strongFair_iff_response`.  It names the six `X.soleOwner` and `Fairness.soleOwner_of_changes`,
which are dropped.  `Fairness.Cycle.riscvStep_false_ne_true` keeps its name but is in
`TickRestart.lean`, which imports the old base.  The audit's tool cannot import that file
together with a file on Lantana.
