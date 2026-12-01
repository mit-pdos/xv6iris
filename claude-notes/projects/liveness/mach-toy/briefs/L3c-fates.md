# L3c: the fate of each declaration of the old `Spec.lean`

Every declaration of `MachCSL/Liveness/Spec.lean` at `2562fc215` is listed below.  The new file
states xv6's liveness theorem on Lantana's traces.  Its temporal vocabulary is Lantana's, its
declared arms are in `Arms.lean`, and xv6's bundle is the machine's bundle `Fairness.Hyps`
extended by the disk image and the kernel's discipline on the disk's registers.  The first
target's trigger reads memory: the power is on and the hart has not seen the stored flag.  Its
predicates are stated for any boot spin (`BootSpin`), and xv6's spin on `started` and the toy's
spin are two instances.

The task's hypothesis held: no definition of a general notion of fairness or trace properties is
left in the file.  Two general facts are proved inline in era-locality, each for MachCSL's
assumptions and activity only; they are listed at the end as candidates for Lantana.

The words are those of `L1-fates.md`.  A *run with events* is a `Lantana.Trace` of
`EventCfg Expr GState Obs`, called `ρ` below; its configurations are `ρ.map EventCfg.cfg`.  A
*behaviour* is a trace with `Lantana.isBehavior`.  "Active" is `c.Active i`, which replaces
`liveAt i c`.  In the replacement terms `h` is the new bundle `Spec.Hyps img ρ`, `hrun` a
behaviour, `hsched` fair scheduling, and `hl` an activity hypothesis; every replacement term was
compiled against the new file.  Lantana's lemmas are named without the prefix `Lantana.`.

The fates are: *kept* (same name, same statement up to the words above), *restated* (the
statement's form changed, said how), *renamed*, *moved*, *replaced* (a Lantana notion stands for
it), *dropped* (with the term that replaces a use).

## Section 1, the temporal vocabulary

| old | fate |
|---|---|
| `Always P` | replaced: `□ₜ P` |
| `Eventually P σ n` | replaced: `◇ₜ P` at position `n` (`TrProp.eventually_iff`) |
| `LeadsTo T B` | replaced: `T ⇝ₜ B` |
| `powerOn`, `off` | replaced: the state atoms `TrProp.state fun σ _ => σ.pow = true` and `… = false` |
| `EraLive T B` | renamed `eraForm T B`: an abbreviation for `T ⇝ₜ (B ∨ₜ TrProp.state fun σ _ => σ.pow = false)`; the toy's `eraForm` is gone and the toy uses this one |
| `EvAlwaysOn` | replaced: `◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false` |
| `InputQuiet` | restated: a trace property on positions, `◇ₜ □ₜ TrProp.step` of "the UART's received list does not grow" |
| `off_iff_not_powerOn` | dropped: no use; a case split on the Boolean |
| `infOften_iff` | dropped: `TrProp.always_eventually_iff` |
| `LeadsTo.trans` | dropped: `TrProp.leadsTo_trans` |
| `LeadsTo.mono` | dropped: `TrProp.leadsTo_mono (TrProp.subset_refl _) h` |
| `LeadsTo.eraLive` | dropped: `TrProp.leadsTo_or_of_leadsTo` |
| `EraLive.mono` | dropped: `TrProp.leadsTo_or_mono h (TrProp.subset_refl _)` |
| `EraLive.trans` | dropped: `TrProp.leadsTo_or_trans` |
| `live_of_eraLive` | dropped: `TrProp.eventually_leadsTo_of_leadsTo_or` |

## Section 2, the initial configuration

| old | fate |
|---|---|
| `boot img c` | replaced: `Fairness.Initial c` (`Hyps.lean`) and the new field `Hyps.disk`, the image at position 0 |
| `step_of_boot` | moved in L3b: `Fairness.step_of_initial` (`Hyps.lean`), on `ThreadStep`; it says the step emits the power-on, and no longer that the thread is at position 0 |
| `progs_of_boot` | renamed `progs_of_initial`; hypothesis `Initial c` |

## Section 3, fair scheduling

| old | fate |
|---|---|
| `EventuallyLive i σ` | replaced: `(◇ₜ □ₜ Lantana.active i) τ` |
| `EventuallyDead i σ` | replaced: `(◇ₜ □ₜ Lantana.inactive i) τ` |
| `stepsInfOften_of_sched` | dropped: `Sched.stepOfInfOften_of_strongFair τ ⟨hsched i, hl⟩` |
| `liveAt_from_of_infOften` | dropped: `Era.active_between` at a later active position, which `TrProp.always_eventually_iff.mp hl` gives |
| `eventuallyLive_of_infOften` | dropped: `Fairness.Action.eventually_always_of_infOften_of_convex τ ⟨Sched.convex τ hrun, hl⟩` |
| `eventuallyDead_of_dead` | dropped: `Era.dead_forever` |
| `live_or_dead` | renamed `eventually_active_or_inactive`: on a behaviour, `(◇ₜ □ₜ active i) τ ∨ (◇ₜ □ₜ inactive i) τ` |
| `stepsInfOften_of_eventuallyLive` | dropped: `Sched.stepOfInfOften_of_strongFair τ ⟨hsched i, TrProp.eventually_always_subset τ hl⟩` |

## Section 4, the declared arms

| old | fate |
|---|---|
| `ArmDecl`, `Plic.srcNode`, `Plic.cpuNode`, `Plic.mmNode`, `declaredArms`, `at?_chooseLt`, `at?_chooseBool`, `ArmDecl.Classes`, `classes_chooseLt`, `classes_chooseBool`, `declaredArms_classes`, the eleven `example`s | moved in L2 to `Arms.lean`, same names; the copies here are deleted |
| `ArmFair` | restated: `∀ a ∈ declaredArms, (Arm.action i a.d a.node a.m a.b).strongFair τ`, on a trace of configurations |
| `armFair_iff` | restated: the same conjunction with `strongFair` |

## Section 5, the kernel's discipline on the disk's registers

| old | fate |
|---|---|
| `KernelStores` | restated: a trace property on configurations, `□ₜ TrProp.atomic fun c => (Disk.disk c).inflight ≠ [] → Disk.kernelStores c`; it is the hypothesis form of `DiskProtocol.lean`'s `*_of_busyStores` |
| `kernelStores_of_always` | dropped: `fun m hm _ => hk m hm`, from `(□ₜ TrProp.atomic Disk.kernelStores) τ` |
| `noBusyReset_of_kernelStores`, `noWceOff_of_kernelStores`, `noConfigWrite_of_kernelStores` | dropped: `Disk.noBusyReset_of_busyStores h` and its two siblings (`DiskProtocol.lean`, L3a) |

## Section 6, the bundle

| old | fate |
|---|---|
| `Hyps img σ` | restated: `structure Hyps (img) (τ : Trace Pos) extends Fairness.Hyps τ` with two fields, `disk` and `stores`; the table below maps the old fields |
| `Hyps.progs_all` | kept: `∀ n, Disk.progs (ρ.seq n).cfg` |
| `Hyps.noBusyReset`, `noWceOff`, `noConfigWrite` | kept, on `ρ.map EventCfg.cfg` |
| `Hyps.first_step` | moved in L3b: `Fairness.Hyps.first_step`, which allows the power thread to stutter at the start |
| `Hyps.ramHist` | moved in L3b: `Fairness.Hyps.ramHist`, once the run has left its start |
| `Hyps.ramHist_of_liveAt` | moved in L3b: `Fairness.Hyps.ramHist_of_active`; `h.ramHist_of_active hl` |
| `Hyps.stepsInfOften` | dropped: `Sched.stepOfInfOften_of_strongFair ρ ⟨h.sched i, hl⟩` |

| old field | new field |
|---|---|
| `run : PoolRun σ` | `run : isBehavior ρ` (of `Fairness.Hyps`) |
| `boot : boot img (σ 0)` | `init : ρ.pos = 0 ∧ Initial (ρ.seq 0).cfg` (of `Fairness.Hyps`) and `disk : diskOf (ρ.seq 0).cfg.2.m.devs = img` |
| `sched : ∀ i, Sched.SF liveAt i σ` | `sched : fairScheduling ρ` (of `Fairness.Hyps`) |
| `tick`, `arm`, `fresh`, `hart`, `dma` | `fair : ∀ f : Idx, f.action.strongFair (ρ.map EventCfg.cfg)` (of `Fairness.Hyps`); the arms are `armFair_of_hyps` |
| `stores : KernelStores σ` | `stores : KernelStores (ρ.map EventCfg.cfg)` |

## Section 7, era-locality

| old | fate |
|---|---|
| `Action.sf_of_dead_from` | restated as `strongFair_of_eventually_inactive (f : Idx)`: a declared assumption whose owner is inactive from some position on is strongly fair |
| `Tick.sf_of_dead_from`, `Arm.…`, `Fresh.…`, `Hart.…`, `Dma.…` | dropped: `strongFair_of_eventually_inactive` at the index |
| `Action.sf_iff_ag` | dropped: no use.  Where the owner is eventually active, `Action.strongFair_iff_own_holds (Idx.ownGrant f) (Sched.stepOfInfOften_of_strongFair τ ⟨hsched f.owner, TrProp.eventually_always_subset τ hl⟩) hper`; where it is eventually inactive, both sides hold, by `strongFair_of_eventually_inactive` and `Action.own_holds_of_strongFair` |
| `Tick.sf_iff_ag`, `Arm.…`, `Fresh.…`, `Hart.…`, `Dma.…` | dropped: as `Action.sf_iff_ag`, with the family's `persists` (`Dma` keeps it a hypothesis) |
| `Tick.ag_of_hyps`, `Arm.…`, `Fresh.…`, `Hart.…`, `Dma.…` | dropped: `Action.own_holds_of_strongFair (Idx.ownGrant f) _ (h.fair f)`; all at once, `Fairness.Hyps.adequacy` gives the declared assumptions in the form Lantana's adequacy takes |
| `Hart.progressOrCut_of_hyps` | dropped: `Hart.progressOrCut_of_strongFair (Lantana.EventCfg.isBehavior_map h.run) (h.fair (.hart i))` |

## Section 8, the shapes of the theorem

| old | fate |
|---|---|
| `Component` | restated: two trace properties on positions |
| `xv6EraLive` | restated: `Hyps img ρ → ∀ c ∈ comps, eraForm c.T c.B ρ` |
| `xv6Live` | restated: under `◇ₜ □ₜ ¬ₜ` "the power is off", `◇ₜ` of "every component in the plain form" |
| `xv6Live_of_xv6EraLive` | restated: by `TrProp.leadsTo_of_leadsTo_or` |
| the `example` | kept |

## Section 9, the first target

| old | fate |
|---|---|
| `startedAddr`, `afterSpinPC`, `primary`, `startedSet`, `startedClear` | kept |
| `spinLoadPC` | dropped: the trigger no longer names the load; the address stays in the section's prose |
| `pcOf` | dropped: `BootSpin.pastSpin` reads `σ.m.regs x .PC`, and its docstring keeps the note on the cycle |
| `atSpinLoad` | replaced: the trigger `(spin.leaves x).T`, "the power is on and `x` has not seen the stored flag" |
| `pastSpin` | replaced: `BootSpin.pastSpin` at `spin` |
| `T1` | restated: `spin.leaves x` |
| `components` | kept |
| `flagStored t c` | replaced: `BootSpin.flagStoredAt` at `spin`; it adds `0 < t` |
| `PrimaryStores` | restated: `spin.writerStores`, a trace property |
| `OnceAt` | kept, on a `GState` |
| `StartedOnce` | restated: `□ₜ TrProp.state fun σ _ => σ.pow = true → OnceAt σ` |
| `startedAddr_ram`, `hist_of_bootFacts`, `onceAt_of_bootFacts` | kept |
| `not_flagStored_of_bootFacts` | restated for every boot spin: `BootSpin.not_flagStored_of_bootFacts` |
| `flagStored_pos` | dropped: the position's positivity is part of `flagStoredAt` |
| `atSpinLoad_live`, `atSpinLoad_atLoad`, `fresh_enabled_of_stored`, `pastSpin_not_atSpinLoad` | dropped: they were about the old trigger.  What ties the new trigger to the visibility assumption is `BootSpin.seen_of_le_coh`: the grant of `Fresh` at the flag bounds the coherence floor, and so `seen` |
| `xv6EraLive_of_target1` | restated: takes `Statement img`, the per-hart statement over all runs |
| the `example` | kept |

## New declarations

| new | what it is |
|---|---|
| `Pos` | a position of a run with events, `EventCfg Expr GState Obs` |
| `eraForm` | the era form, an abbreviation on Lantana's leads-to |
| `Hyps.disk`, `Hyps.stores` | xv6's two own hypotheses, the fields that extend `Fairness.Hyps` |
| `armFair_of_hyps` | the machine's bundle gives `ArmFair i` for every thread: the `k`-th declared arm is `Idx.arm i k` |
| `BootSpin` | a boot spin: the flag's address, the writer, the stored byte, the address after the loop |
| `loadFloor` | a hart's floor of an address, the larger of its view and its coherence floor (moved from the toy) |
| `BootSpin.flagStoredAt`, `flagStored`, `seen`, `pastSpin` | the spin's state predicates (generalised from the toy) |
| `BootSpin.writerStores`, `leaves`, `leavesSpin` | the spin's two items, and one hart's component |
| `BootSpin.not_flagStored_of_bootFacts`, `not_seen_of_bootFacts`, `triggers_of_bootShape`, `triggers_of_powerOn` | the facts at a power-on, for every spin (generalised from the toy) |
| `BootSpin.seen_of_le_coh` | a coherence floor at or past a store of the flag gives `seen` |
| `Target1.spin` | xv6's spin: `startedAddr`, `primary`, `nthByte startedSet 0`, `afterSpinPC` |
| `Target1.Statement` | the first target as a proposition |

In `toy/MachToy/Spec.lean`: `spin` is new, `eraForm` is gone, and `flagStoredAt`, `flagStored`,
`loadFloor`, `seen` and `pastSpin` are abbreviations for the predicates at `spin`, with their
docstrings.  `primaryStores` is `spin.writerStores`, and `leavesSpin` is
`∀ x, x ≠ primary → spin.leavesSpin x`.  Every vacuity lemma keeps its name and statement; the
four facts at a power-on are proved by the generic ones.

## Statements whose content changed

1. The first target's trigger.  It was "hart `x` is at the plain load of `started`, with the
   load's program counter".  It is now "the power is on and `x` has not seen the stored flag", the
   owner's decision of 2026-12-01 (`../trigger-kinds.md`).  The new trigger holds from the
   power-on until the load that reads the flag.  So it holds at every position where the hart is
   at the load before it has seen the store, and at the positions between.  The goal is unchanged.
2. `flagStoredAt` requires a positive position.  The old `flagStored` did not, and
   `flagStored_pos` derived it under `StartedOnce`.
3. `xv6Live` gives one position from which every component holds in the plain form.  The old one
   gave a position per component; the new statement is stronger.
4. The bundle is the machine's bundle on a run with events, so L1 to L3b's changes apply: a stuck
   thread stutters, fair scheduling is Lantana's, and the first step may be a stutter of the power
   thread (`L3b`).

## General notions

None is defined.  `eraForm` is an abbreviation on Lantana's `⇝ₜ` with MachCSL's power-off as the
exception; `Component`, `xv6EraLive` and `xv6Live` are the shapes of xv6's theorem.  Two general
facts are proved inline, each specialised to MachCSL, and belong in
`Lantana/Temporal/Fairness/Action.lean`:

1. An action whose enabling condition holds at finitely many positions is strongly fair.
   `strongFair_of_eventually_inactive` proves it for the declared assumptions, through `Idx.live`.
2. A convex enabling condition holds eventually always or eventually never.
   `eventually_active_or_inactive` proves it for activity, through `Sched.convex`.

## For the audit's list

`tools/audit/liveness.txt` is updated from the four fates files.  The tool imports the roots `Xv6`
and `MachCSL` into one environment.  Neither root imports a liveness file on Lantana, and no module
can import both, so the tool cannot see 118 of the 119 names.  To check them now it needs a second
environment that imports `MachCSL.Liveness.Spec` alone: that module imports every other liveness
file on Lantana.  The one remaining name, `Fairness.Cycle.riscvStep_false_ne_true`, is in
`TickRestart.lean`, which is on the old base and loads beside the roots; the first environment needs
`MachCSL.Liveness.TickRestart` among its imports.  All 119 names were checked this way by hand:
each exists, and each rests on Lean's three axioms and, for the last, one `bv_decide` certificate.
