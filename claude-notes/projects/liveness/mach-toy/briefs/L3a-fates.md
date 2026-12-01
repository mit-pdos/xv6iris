# L3a: the fate of each declaration of the old `Gates.lean` and `DiskProtocol.lean`

Every declaration of `MachCSL/Liveness/Gates.lean` and `MachCSL/Liveness/DiskProtocol.lean` at
`0a6c9ba3c` is listed below.  xv6's own facts (the step effects, the programs, the disk's
guards, fields and latch, the protocol invariants) are kept, up to the vocabulary for steps and
runs.  The gates' `SF` and every persistence and strong fairness of one gate are dropped: each
is one application of a lemma, and no later file uses it.  The new `Gates.lean` adds
`Gate.threadStep_inv` and `Gate.action`.  Nothing was added to `ForLantana.lean`.

The words are those of `L1-fates.md`.  A *real step* of thread `j` is
`∃ es, Lantana.ThreadStep j c es c'`; a step-level lemma takes `(hs : ThreadStep j c es c')`
where the old one took `Step j c c'`.  A *behaviour* is a trace `τ` with `Lantana.isBehavior τ`;
it replaces `PoolRun σ`.  A run-level fact reads `τ.seq n` for `σ n`, takes `τ.pos ≤ n`, and starts
from `τ.now` where the old one started from `σ 0`.  "Active" is `c.Active i`, which replaces
`liveAt i c`.  `Action` is `Lantana.Fairness.Action`.  In the replacement terms, `hrun`,
`hprog`, `hR`, `hW`, `hC`, `hK` are the old hypotheses in the new form (`hprog : ∀ n, τ.pos ≤ n →
progs (τ.seq n)`, `hK : ∀ n, τ.pos ≤ n → …`); every replacement term was compiled.

The fates are: *kept* (same name, same statement up to the words above), *restated* (the
statement's form changed, said how), *renamed*, *dropped* (with the term that replaces a use).

## `Gates.lean`, section `Gate`

| old | fate |
|---|---|
| `PrimsIn`, `PrimsIn.bind`, `PrimsIn.pure`, `PrimsIn.lift`, `modifyG`, `guardG`, the two `example`s | kept |
| `dropWindow_devs`, `dropWindow_devrt`, `devRead_some`, `devWrite_some`, `hartStep_devs`, `hartStep_devrt`, `devStep_devs`, `devStep_done` | kept (about `MState` and the step functions) |
| `done_mono`, `devSt_step`, `get?_of_step`, `progs_step` | kept, on `ThreadStep` |
| `Progs`, `devStep_prims`, `devStep_efs` | kept |
| `progs_run` | restated: `isBehavior τ → Progs d P τ.now → ∀ n, τ.pos ≤ n → Progs d P (τ.seq n)`; the proof has a stutter case |
| `taskAt`, `enabled`, `dev_enabled`, `dmaAt`, `dma_enabled` | kept |
| `SF` | dropped: `(Gate.action i d tid o).strongFair` |
| `stepBy` | kept; the closer's step is a real step |
| `taskAt_live`, `live`, `dmaAt_live` | kept; conclusion `c.Active i` |
| `taskAt_stable` | kept, over real steps |
| `certain` | restated: `((Gate.action i d tid o).own i).certain τ` for every trace `τ`; the attempts now include the task's stutters, and the proof shows there are none where the gate is open (`Dev.exists_devOpStep`) |
| `sf_of_persists` | renamed `strongFair_of_persists`: `stepOfInfOften i τ → (Gate.action i d tid o).persists i τ → (Gate.action i d tid o).strongFair τ` |
| `sf_of_stableUnder` | dropped: `Gate.strongFair_of_persists hsched (Era.persists_of_liveStableUnder (a := Gate.action i d tid o) (fun _ => Gate.live) hstab τ ⟨hrun, hP⟩)` |
| `neverBlocks`, `neverBlocks_get`, `_choose`, `_dmaRead`, `_sample`, `_setPin`, `_fork`, `_step`, `_modify`, `_modify_plic`, `_modify_virtio`, `enabled_iff_of_neverBlocks` | kept |
| `stable_of_neverBlocks` | kept, over real steps |
| `persists_of_neverBlocks` | dropped: `Era.persists_of_liveStable (a := Gate.action i d tid o) (fun _ => Gate.live) (Gate.stable_of_neverBlocks hnb) τ hrun` |
| `sf_of_neverBlocks` | dropped: `Gate.strongFair_of_persists hsched` of the term above |
| `enabled_join_iff` | kept |
| `stable_join` | kept, over real steps |
| `persists_join` | dropped: `Era.persists_of_liveStable (a := Gate.action i d tid (.join t)) (fun _ => Gate.live) Gate.stable_join τ hrun` |
| `sf_join` | dropped: `Gate.strongFair_of_persists hsched` of the term above |

## `Gates.lean`, sections `Port` and `Disk`

| old | fate |
|---|---|
| `Port.txArm_faithful`, `rxArm_faithful`, `neverBlocks_txArm`, `neverBlocks_rxArm` | kept |
| the guards `captureGuard`, `pushGuard`, `popGuard`, `captureMove`, `drainMove`, `stallG`, `reqGuard`, `elemGuard`, `idxGuard`, and the nine `example`s | kept |
| `Prim`, the macro `prims_step`, `prims_stall`, `_dma16`, `_chooseLt`, `_fetch`, `_fill`, `_capture`, `_serve`, `_body`, `_task` | kept |
| `disk`, `progs` | kept |
| `progs_step` | kept, on `ThreadStep` |
| `progs_run` | restated: `isBehavior τ → progs τ.now → ∀ n, τ.pos ≤ n → progs (τ.seq n)` |
| `find?_filter_of`, the five `alistGet_*` lemmas | kept |
| `phase_setPhase_self`, `phase_setPhase_ne`, `pushOk_setPhase`, `pushOk_del`, `drain_eq`, `captureMove_eq`, `readN_state`, `castW_eq_zero`, `ite_some`, `write_cases`, `writeN_cases`, `moves`, `moves_modify`, `moves_guard` | kept |
| `step_cases` | kept, on `ThreadStep` |
| `captureGuard_some`, `pushOpen`, `pushGuard_some`, `popGuard_some`, `reqGuard_some`, `snapOk`, `elemGuard_some`, `idxGuard_some`, `stall_never`, `notBlocked_guard` | kept |
| `stable_of` | kept; its MMIO hypothesis is over real steps |
| `persists_of` | dropped (no use): `Era.persists_of_liveStableUnder (fun _ h => Gate.taskAt_live h.1) (stable_of htask hmmio)`, at an action whose enabling condition is the gate's |
| `latchOp`, `pushOp`, `popOp`, `isLatch`, `isCapture`, `isPush`, `isUsedIdx`, `completes`, `servesHead`, `pushesHead`, `popsHead` | kept |
| `latch_move`, `latch_writeN`, `captureGuard_isSome`, `enabled_latch_iff` | kept |
| `latch_stable`, `pop_stable`, `push_stable`, `req_stable`, `snap_stable` | kept, over real steps |
| `latch_persists` | dropped: `Era.persists_of_liveStableUnder (a := Gate.action i .virtio tid (latchOp h)) (fun _ => Gate.live) latch_stable τ ⟨hrun, fun n hn => ⟨hprog n hn, hK n hn⟩⟩` |
| `latch_sf`, `pop_sf`, `push_sf` | dropped: `Gate.strongFair_of_persists hsched` of the gate's persistence term |
| `busyReset`, `busyStore`, `kernelStores`, `writeN_cfg_notify_ack` | kept |
| `noBusyReset`, `noWceOff`, `noConfigWrite` | kept; they speak of the real steps from `c` to `c'` |
| `NoBusyReset`, `NoWceOff`, `NoConfigWrite` | restated: trace properties, `□ₜ TrProp.step noBusyReset` and so on, from the current position |
| `mmio_cases`, `store_step` | kept, on `ThreadStep` |
| `noConfigWrite_of_kernelStores`, `noWceOff_of_kernelStores`, `noBusyReset_of_kernelStores` | kept |
| `inflight_ne_nil`, `phase_isSome_of_reqOf`, `phase_isSome_setPhase`, `phase_complete_ne`, `reqOf_of_phase` | kept |
| `popGuard_isSome`, `enabled_pop_iff`, `pop_move`, `pop_writeN` | kept |
| `pop_persists` | dropped: as `latch_persists`, with `popOp h` and `pop_stable` |
| `completeOk_mono`, `reqCached_del`, `isEmpty_del`, `push_move`, `pushGuard_isSome`, `enabled_push_iff` | kept |
| `push_persists` | dropped: as `latch_persists`, with `pushOp h r`, `push_stable` and `⟨hprog n hn, ⟨hR n hn, hW n hn⟩, hK n hn⟩` |
| `req_move`, `usedIdx_cfg_move`, `snap_move`, `reqGuard_isSome`, `elemGuard_isSome`, `idxGuard_isSome`, `dmaAt_iff` | kept |
| `req_persists` | dropped: `Era.persists_of_liveStableUnder (a := ⟨Gate.dmaAt i .virtio tid (reqGuard h r) pa n w, Dma.grant i .virtio tid⟩) (fun _ => Gate.dmaAt_live) req_stable τ ⟨hrun, fun m hm => ⟨hprog m hm, hR m hm, hK m hm⟩⟩` |
| `req_sf_iff` | dropped: `Action.strongFair_iff_own_holds Dma.ownGrant hsched hper`, with `hper` the term above |
| `snap_persists`, `snap_sf_iff` | dropped: as `req_persists` and `req_sf_iff`, with `snap_stable hg` and `⟨hprog m hm, ⟨hR m hm, hC m hm⟩, hK m hm⟩` |

## `DiskProtocol.lean`

Every run-level fact below handles a stutter in its proof: a stutter leaves the configuration as
it is, so an invariant holds across it, and in `bounded_run` a stutter is no move.  None takes
`Lantana.Cfg.NotStuck`.

| old | fate |
|---|---|
| `get?_step`, `genOk_step`, `next_mono`, `dev_origin`, `power_step`, `nextOk_step`, `rootsOk_step`, `boundedAt_step`, `dev_step_at`, `dev_succ`, `tasksOk_step`, `phase_step`, `ownsAt_back`, `not_ownsAt_power`, `ownersOk_step`, `latchOk_step` | kept, on `ThreadStep` |
| `primStep_dev_succ`, `genOk`, `devStep_efs_gen`, `genOk_boot`, `devStep_fork`, `devStep_next`, `nextOk`, `next_powerOn`, `nextOk_boot`, `fork_ne_root`, `isRootAt`, `rootsOk`, `devIdx`, `powerFork_dev`, `rootsOk_boot` | kept |
| `genOk_run`, `nextOk_run`, `tasksOk_run` | restated: along a behaviour from `τ.now.1 = [Expr.power]`, `∀ n, τ.pos ≤ n → …`; stutter case |
| `oneRoot` | restated: `∀ n, τ.pos ≤ n → ∀ d i i', …`; stutter case |
| `Bounded` and its lemmas `mono`, `bind`, `eq_pure`, `cont`, `lift`, `bind_pure_eq`, the macro `bounded_step`, `bounded_fetch`, `bounded_serve`, `bounded_arm`, `cont_ne`, `boundedAt`, `moved_of_answer`, `atEnd` | kept |
| `ownMoves` | restated: counts along a trace, `ownMoves i τ n k`, reading `τ.seq` |
| `bounded_run`, `pure_within`, `forked_moves_le`, `serve_within`, `arm_within` | restated: on a behaviour, with `(hn : τ.pos ≤ n)` added; in `bounded_run` a change of the thread rules out a stutter |
| `BoundedInflight` | restated: a trace property, `□ₜ TrProp.atomic fun c => (disk c).inflight.length ≤ k` |
| `noBusyReset_of_busyStores`, `noWceOff_of_busyStores`, `noConfigWrite_of_busyStores` | restated: hypothesis `∀ n, τ.pos ≤ n → (disk (τ.seq n)).inflight ≠ [] → kernelStores (τ.seq n)`, conclusion `NoBusyReset τ` and so on |
| `HFOp`, `Inert`, `ServePrim`, `idxOp`, `SProg`, `RootPrim`, `RootProg`, `IsRead`, `reads_fetch`, `SProg.bind_reads`, the macros `sprog_step` and `rootprog_step`, `sprog_serve`, `rootProg_body` | kept |
| `SNode`, `SProg.nodes`, `probe0`, `wceCfg`, `probePush`, `probeReq`, `head_of_single`, `stepHead`, `dmaHead`, `pushGuard_probe`, `reqOf_probe`, `snode_head`, `sprog_head` | kept |
| `SProg.cont`, `RootProg.cont`, `RootProg.some_eq`, `RootProg.not_fork`, `RootProg.none_some`, `RootProg.some_inj`, `tasksOk`, `tasksOk_boot`, `progs_boot` | kept |
| `servingAt`, `forkingAt`, `ownsAt`, `ownersOk`, `disk_of_setDev`, `servePrim_phase`, `ownersOk_boot` | kept |
| `ownersOk_run` | restated: on a behaviour with `NoBusyReset τ`; stutter case |
| `oneServer`, `inflight_of_serving` | restated: `∀ n, τ.pos ≤ n → …`, from `ownersOk_run` |
| `RootOp`, `Closer`, the macro `probe_contra`, `rootOp_not_closer`, `hfOp_not_closer`, `not_inert_of_op`, `closer_serving`, `servingAt_of_node`, `latch_not_hf`, `push_not_hf`, `dma_not_hf`, `not_root_of_node` | kept |
| `PostLatch`, `ServePrimNL`, `SProgL`, `SProgL.bind_reads`, the macro `postlatch_step`, `sprogL_serve`, `PostLatch.sprog`, `PostLatch.not_inert`, `latchedAt`, `servingAt_of_latched`, `latchOk`, `latchOk_boot` | kept |
| `latchHolder_unique` | restated: `∀ n, τ.pos ≤ n → …` |
| `latch_inflight` | restated: hypothesis `(disk τ.now).taken = none`, `∀ n, τ.pos ≤ n → …`; stutter case |
| `mem_keys_of_phase`, `three_le_length`, `competitor_unique_at` | kept |
| `competitor_unique` | restated: `BoundedInflight 2 τ`, `∀ n, τ.pos ≤ n → …` |
| `serving_within` | restated: `(hn : τ.pos ≤ n)` added, `ownMoves j τ n k` |
| `atNode`, `pop_not_hf`, `servingAt_of_pop`, `not_root_of_dma`, `latch_closers`, `push_closers`, `pop_closers`, `req_closers`, `snap_closers` | kept |
| `latch_hK`, `push_hK`, `pop_hK`, `req_hK`, `snap_hK` | restated: hypotheses and conclusion `∀ n, τ.pos ≤ n → …`; each is now the side condition of the gate's stable lemma, the persistence lemmas being dropped |

## New declarations

| new | what it is |
|---|---|
| `Gate.threadStep_inv` | the parts of a real step: the thread's expression, MachCSL's primitive step and the new pool.  Lantana's `ThreadStep.inv` is the same inversion, in `Lantana/Trace/Adequacy/RunStep.lean`, which imports Lantana's adequacy proof and is not imported here |
| `Gate.action` | the gate of one node as an `Action`: enabled where the gate is open, granted at the task's real step (`Dev.grant`) |

## Statements whose content changed

1. `Gate.certain`.  The thread's view counts a trace step as an attempt, so a stutter of the
   task where the gate is open would be an attempt the grant refuses.  The statement holds as
   before, but its proof now needs the machine fact that an open primitive has an answer
   (`Dev.exists_devOpStep`), so the task is not stuck there.  This is the change L1 made to
   `Dev.certain`.
2. `Gate.strongFair_of_persists` takes Lantana's persistence, which counts a stutter of the owner
   as its step (L1's second point).  No proof needed a new hypothesis.

Every other change is one of vocabulary.  A behaviour's facts start from its current position
`τ.pos` instead of position `0`, and each stutter case is proved, not assumed away.

## The audit's list

`tools/audit/liveness.txt` names seven declarations that are gone: `Fairness.Gate.sf_of_neverBlocks`,
`Fairness.Gate.sf_join`, `Fairness.Disk.latch_sf`, `Fairness.Disk.pop_sf`, `Fairness.Disk.push_sf`,
`Fairness.Disk.req_sf_iff` and `Fairness.Disk.snap_sf_iff`.  Each is one application of
`Gate.strongFair_of_persists` or of Lantana's `Action.strongFair_iff_own_holds`.
`Fairness.Gate.strongFair_of_persists` can replace them in the list.
