# The four strong assumptions: their formulas and their counters

> **2026-11-29.**  The formulas and counters stand.  In Lantana the counter is followed by counting
> grants, and each assumption is declared as the thread's own view
> (`../lantana-fairness/HANDBACK-integrator.md`, sections 2 and 3).

Written 2026-11-04 at the owner's request, after the owner fixed the design: every fairness assumption
must come with a counter that resets, drops or stays at each step, the counter may stay while the
assumption's condition is off, and the waiting thread's induction is then nested, the outer on the
counter, the inner on the witness of whatever will re-enable the condition.  This document pins down,
for harts progress, the tick, the arms and visibility, the exact hit and miss predicates on MachCSL's
step relation, the temporal formula, its relation to strong fairness of the action, the counter with its
three equations, and the obligation the thread waits on while the condition is off.  Device-task
progress, which is weak, is left aside as asked.  The generic theorems are those of `miss-hit-form.md`,
machine-checked in `LantanaTest/GhostToy/MissHit.lean`; the MachCSL definitions and the facts about them
are typechecked in the probe `MachCSL/Liveness/Fairness.lean` (the former `probes/Fairness.lean`, promoted 2026-11-05) (status in §8).

**The result.**  All four assumptions have the form `□◇ miss → □◇ hit`, with hit and miss steps of the
thread itself, and all four counters are the same counter, `Count.budget hit miss`: zero at a hit,
down by one at a miss, unchanged at every other position, those of other threads and those where the
thread steps while the condition is off.  The three choice assumptions differ from strong fairness of
their action only in where the misses are counted, and coincide with it under fair scheduling.  Harts
progress is not strong fairness of any action: its misses are the retries blocked by other harts'
reservations, it is the Progress Axiom, and its counter drops at exactly those retries.  All four are
instances of the general form `AttemptGrant i A G` of `fairness-base.md` §3 (2026-11-04), an attempt predicate
`A` and a grant relation `G` per assumption; the probe states them that way.  Since the re-layering of
2026-11-06 that section's general formula is the state form `Action.SF A G` (layer 1), and
`Thread.AttemptGrant i A G` is the thread's view of it (layer 2).

## 1. The common frame

A behaviour is `σ : Nat → Cfg`, a configuration a thread pool and a global state.  Thread `i` steps at
`n` when `Steps i σ n := Step i (σ n) (σ (n+1))`, with `Step` MachCSL's `primStep` at position `i`
(`fairness-formulas.md` §1).  Fair scheduling is an assumption of the same model, stated in §6 (since
2026-11-08; before, it was the base, `FairSched σ := ∀ i ≠ 0, □ (live i → ◇ Steps i)`):

```
Sched.SF liveAt i σ :=  □◇ liveAt i (σ n) → □◇ (liveAt i (σ n) ∧ Steps i σ n)
```

Each assumption is a pair of step predicates `hit`, `miss` of one thread, exclusive, and the formula

```
MH hit miss :=  □◇ miss → □◇ hit
```

Its counter is `δ := Count.budget hit miss`, the number of misses before the next hit, and the three
equations it satisfies are (`IsCounter`, `MissHit.fair_iff_counter`):

```
hit n                →  δ n = 0                 reset: the next value is the distance to the following hit
miss n               →  δ n = δ (n+1) + 1       drop
¬ hit n ∧ ¬ miss n   →  δ n = δ (n+1)           stay
```

The stay case covers every step of another thread, since hits and misses are the thread's own steps,
and every own step at which the condition is off.  Every condition includes `threadLive`: a corpse
self-loops at whatever expression it died with, and without the liveness conjunct a hart that died at its
boundary would count infinitely many tickless restarts and falsify the assumption on every cut era.  The counter exists exactly when the formula holds.
In Lantana's model this counter is the bound of the thread's fairness witness, whose credits the
environment pays, one per miss, in the progress round of the thread's own step; at other threads' steps
nothing happens to it.  That is the cheap path, available because each of the four grants is the
thread's own transition (own grant).  On the general path (layer 1 of `FairnessTheory.lean`, which Lantana
implements; revised 2026-11-06), the witness's bound is the counter of the action's `SF`.  That counter
is updated at any thread's step where the condition holds, and the logic tells the waiting thread of
each update.  While the condition is off, the thread's own steps burn its obligations' fuel, so the lap
to the next attempt must be bounded and funded, the scheduling counter pays for others' steps, and the
end of the off phase is an obligation someone holds; that is the inner induction.

For the three choice assumptions, `miss` is the frustrated attempt, `Steps i ∧ Enabled ∧ ¬ hit`, and
`sf_iff_mh_frustrated` gives `MH hit miss ↔ SF A` whenever the thread steps infinitely often and no other
thread's step disables `A`, which is checked for each below.  "Disabled own steps" are then not misses:
the counter stays, as the owner's design requires.

## 2. Tick: the clock of hart `i` advances

```
atBoundary i c  :=  ∃ e x,     c.1[i] = hart e x (pure ()) ∧ threadLive c.2 e
TickHit  i σ n  :=  Steps i σ n ∧ ∃ e x ew, (σ n).1[i] = hart e x (pure ()) ∧ (σ (n+1)).1[i] = hart e x (riscvStep true ew)
TickMiss i σ n  :=  Steps i σ n ∧ atBoundary i (σ n) ∧ ¬ TickHit i σ n

Tick i σ  :=  MissHit.Fair (TickHit i σ) (TickMiss i σ)
```

In words: if hart `i` restarts its cycle without the tick infinitely often, it restarts with the tick
infinitely often.  The condition is `Tick.enabled`; it is the thread's own, since another thread's step
changes only its own slot of the pool (`Tick.stable`), and a hart at its boundary always has a
step (`hartStep`'s `pure` arm).  So `Tick i σ ↔ SF (Tick i) σ` under fair scheduling, within an era.

Counter: zero at a ticking restart; down by one at a tickless restart; unchanged at every other
position, including the hart's own steps inside its cycle.  Off phase: the hart is inside its cycle.
Re-enabler: the hart itself; the inner induction is on the cycle's bounded length (`FreeM` is
inductive), which the hart's obligations must hold fuel for, plus its harts-progress credits for any
blocked retries inside the cycle.

## 3. Arms: the root of device `d` at node `node` takes class `b` of `m`

```
at? : DevM S T α → Nat → Option (DevM S T α)     -- the continuation of a choose node at answer v
atNode i d node c  :=  ∃ e,  c.1[i] = dev e d rootTask node ∧ threadLive c.2 e
ArmHit  i d node m b σ n  :=  Steps i σ n ∧ ∃ e v, v % m = b ∧ (σ n).1[i] = dev e d rootTask node
                                              ∧ (σ (n+1)).1[i] = (node.at? v).map (dev e d rootTask)
ArmMiss i d node m b σ n  :=  Steps i σ n ∧ atNode i d node (σ n) ∧ ¬ ArmHit i d node m b σ n

Arm i d node m b σ  :=  MissHit.Fair (ArmHit …) (ArmMiss …)
```

In words: if the root chooses at this node infinitely often, it chooses class `b` infinitely often.
`chooseLt m` answers `k % m` and `chooseBool` answers `k % 2 = 1`, so a class is a residue; the
instances xv6 needs are the list of `fairness-formulas.md` §3.4.  The condition `Arm.enabled` is the root's
own (`Arm.stable`) and a choice always answers, so `Arm … σ ↔ SF (Arm …) σ` under fair scheduling,
within an era.

Counter: zero when the root takes class `b` at the node; down by one when it takes another class
there; unchanged elsewhere, including the root's own steps inside an arm body.  Off phase: the root is
inside an arm body or at another node.  Re-enabler: the root itself, the arm body being a bounded lap; device
roots never block (the machine lemma of task 5).

## 4. Visibility: hart `i` sees store `t` at byte `a`

```
Fresh.atLoad i a c     :=  ∃ x req k,  hartAt i c x (impure (inl (ok (memRead req))) k)
                            ∧ akPlain req.accessKind ∧ ramBytes req.pa req.size ∧ ∃ j < req.size, a = req.pa + j
FreshEnabled i t a c   :=  Fresh.atLoad i a c ∧ t ≤ c.2.m.top                   (Fresh.enabled)
FreshHit  i t a σ n    :=  FreshEnabled i t a (σ n) ∧ Fresh.grant i t a (σ n) (σ (n+1))
Fresh.grant i t a c c' :=  Step i c c' ∧ ∀ x m, hartAt i c x m → t ≤ (c'.2.m.hr x).coh a
                           the hart's own step, after which its floor of a is at or past t
FreshMiss i t a σ n    :=  Steps i σ n ∧ FreshEnabled i t a (σ n) ∧ ¬ FreshHit i t a σ n

Fresh i t a σ  :=  MissHit.Fair (FreshHit …) (FreshMiss …)
```

In words: if hart `i`, once store `t` exists, loads byte `a` at a view below `t` infinitely often, it
loads it at a view including `t` infinitely often; the view is read off the post-state as the new
coherence floor.  The grant states the value chosen where the model records it, in the floor after the
step; that the step takes the load is no longer part of the grant (revised 2026-11-08, lane
`fairness-shape`).  The condition has two parts.  `Fresh.atLoad` is the hart's own (`hartAt_stable`).
`t ≤ top` is set by another thread's store and never unset within an era, since `top` is the length of
the store order and every non-power step keeps or extends it (`Mem.top_mono`); and a load at the top
view is admissible whenever the hart's floors are below the top (`evStep`'s plain-read arm,
`MachCSL/Lang.lean:463`), which the memory invariant keeps on every behaviour from boot, so the hart at
an enabled load always has a step that is a hit or a miss.  Hence `Fresh i t a σ ↔ SF (Fresh i t a) σ`
under fair scheduling, within an era.

Counter: zero at a load of `a` that sees `t`; down by one at a load of `a` below `t` while `t ≤ top`;
unchanged elsewhere, including the hart's loads of `a` *before* store `t` exists.  This is the case the
owner described: the condition is off through no fault of the loading hart, the counter stays, and the
re-enabler is the thread that will issue store `t`, whose obligation the loading hart waits on with the
ordinary witness induction; once the store is issued the condition is on for the rest of the era and the
outer induction on the visibility counter takes over.  While the hart is elsewhere in its loop, its own
fuel and harts-progress credits pay.

## 5. Harts progress: a blocked access of hart `i` is served

```
Hart.pending i c x pa n  :=  ∃ o k,  hartAt i c x (impure (inl (ok o)) k) ∧ ramBytes pa n ∧
                             o is a RAM store, or an exclusive RAM read, with footprint (pa, n)
Hart.enabled i c         :=  ∃ x pa n, Hart.pending i c x pa n       a pending access, blocked or not
Hart.blocked m x pa n    :=  othersReserve m.resv x pa n            another hart's blocking reservation
                             covers the footprint (since 2026-11-04 an LR's reservation blocks nobody)
Hart.grant i c c'        :=  Step i c c' ∧ ∀ x pa n, Hart.pending i c x pa n → ¬ Hart.blocked c.2.m x pa n
                             the hart's own step, at which its pending access is not blocked (2026-11-08)
HartHit  i σ n           :=  Hart.enabled i (σ n) ∧ Hart.grant i (σ n) (σ (n+1))
                          =  Steps i σ n ∧ Hart.enabled i (σ n) ∧ ∀ x pa n', pending … → ¬ blocked …   (Hart.hit_iff)
HartMiss i σ n           :=  Steps i σ n ∧ ∃ x pa n', Hart.pending i (σ n) x pa n' ∧ Hart.blocked (σ n).2.m x pa n'
                                                                                            (Hart.miss_iff)

Hart.SF i σ   :=  □◇ Hart.enabled i (σ n) → □◇ HartHit i σ n                    the trusted form
Hart.AG i σ   :=  □◇ HartMiss i σ n → □◇ HartHit i σ n                          the proof form
              =  Thread.AttemptGrant i (Hart.enabled i) (Hart.grant i) σ
```

In words: if the live hart `i` infinitely often retries a RAM access blocked by another hart's
reservation, it is infinitely often served; since a blocked hart's only step is the retry until the
access is served, this says every blocked access is eventually served.  The attempt is the hart at a RAM
store or exclusive read (`Hart.pending`), and the grant is the hart's own step at which the access is
not blocked, a condition on the state before the step (revised 2026-11-08, lane `fairness-shape`; from
2026-11-06 the grant was the step that moves on to the continuation, and before that `¬ blocked i c`,
which repeated the thread's shape).  Such a step is served (`Hart.served_of_unblocked`, `Cycle.lean`),
and a step at a blocked access is a blocked retry that leaves it pending and blocked
(`Hart.pending_of_blocked`).  Hit and miss are exclusive by construction.  The generic form, `Action.SF`
(layer 1), is "a hart with a pending access infinitely often steps with it unblocked infinitely often",
the Progress Axiom in the model's terms; the two coincide under fair scheduling (`Hart.sf_iff`).
Revised 2026-11-04 at the owner's suggestion from the earlier pair (hit: any step changing the
configuration; miss: a blocked retry changing nothing), which was inherited from the `SF`-era real step:
the two are equivalent under fair scheduling, but the earlier one counted a retry that drops the hart's
own reservation as a hit and discharged the witness mid-wait, and it needed the real-step notion.  With
this pair a blocked phase is one run of misses ending in the served step, and `threadLive` says in the
definition that a corpse attempts nothing (`Hart.hit_iff`, `Hart.miss_iff`, in `Cycle.lean` since
2026-11-06).

This is not strong fairness of any action.  `miss-hit-form.md` §4 proves that no own-step miss
predicate is equivalent to `SF (HartProg i)`, and §5 that `SF (HartProg i)` is weaker than hardware: it
admits the split-coverage schedule, in which a wide store is covered at every configuration by alternating
atomics on its halves while every window closes, and asks nothing because the store is never enabled.
`HartProg i σ` is the Progress Axiom in the model's terms: it bounds retries, not windows, and
`WinBounded`, `OneGranule` and the split-coverage lemma are not needed for liveness under it.  Compared
with `SF (HartProg i)` it is stronger: it forbids the split-coverage starvation that hardware forbids.
Since lane `lr-nonblock` landed (2026-11-04, `8ce1d17f5`, merged `133d7967c`; policy decision (22)),
an LR's reservation blocks nobody, so every reservation that blocks is an AMO's or the walker's
window, which its holder closes within its instruction by steps nothing can block (one corner of
the generic model excepted, found by the audit of 2026-11-04: a walker reservation left dangling by
`PTE_Update_Done none` inside an SC whose conditional write is then blocked; it needs a page table
writable at the SC's privilege, which xv6 never has, and the kernel has no SC; the repair is future work,
`lrsc-future.md` §6).  For xv6 the assumption
is therefore machine-closed relative to "no hart is stuck" with no exclusion: from any finite
prefix, schedule each holder to its write, then serve the blocked hart.  Before the change the miss had
to exclude retries blocked by an LR reservation, which the model could hold for ever; that history is in
`assumptions-audit.md` §7 and `lr-tradeoffs.md`.

Counter: zero at every real step of the hart; down by one at every blocked retry; unchanged at other
threads' steps and at a corpse's self-loops (a corpse is not `threadLive`).  Off phase, in the owner's
sense: none; the blocked retries are themselves the misses and need no re-enabler.

## 6. Fair scheduling: a live thread `i` steps

```
liveAt i c           :=  the thread at i is a hart or device task of a live generation      (Era.liveAt)
Sched.grant i c c'   :=  Step i c c'                                                         the thread's step
Sched.SF liveAt i σ  :=  □◇ liveAt i (σ n) → □◇ (liveAt i (σ n) ∧ Steps i σ n)               the trusted form
SchedHit  i σ n      :=  liveAt i (σ n) ∧ Steps i σ n
SchedMiss i σ n      :=  liveAt i (σ n) ∧ ¬ Steps i σ n            a position whose transition is not a step of the thread
```

In words: a thread live infinitely often steps infinitely often (`Sched.stepsInfOften_of_sf`).
Liveness is convex along a run: a thread is live from its birth to its cut and never again
(`Sched.convex`, from `Era.liveAt_between`).  So "live infinitely often" is "live from some point on",
and the assumption is the usual justice requirement, weak fairness of the thread's step
(`Sched.sf_iff_wf`).  The power thread is never live (`Sched.not_liveAt_power`), and a corpse is not
live, so neither is demanded a step, although corpses take self-loop steps in the pool.  The assumption
is `Spec.Hyps.sched : ∀ i, Sched.SF liveAt i σ` (since 2026-11-08, lane `fairness-sched`).  It replaces
`FairSched`, which also demanded a step of a thread that dies before stepping, so it is weaker.

Counter: zero at the thread's step while live; down by one at every position where the thread is live
and the transition is not a step of the thread; unchanged while the thread is not live.  Lantana's
scheduling counter, the distance to the thread's next turn, is its counterpart under the schedule the
adequacy proof chooses (`Sched.exists_counter_of_fair_schedule`): that one resets only where the schedule
names the thread, this one at every position whose transition is a step of the thread, shared no-op
steps included.  It is the labelled one that makes an obligation's measure `ω·fuel ⊕ counter` drop
at other threads' steps.  This counter moves at other threads' steps, so it is consumed on the general
path.  The thread's own-step counter is zero: every step of the thread while live is a grant, so its
view has no misses (`Sched.certain`, `Sched.counter_zero`) and tells the thread nothing.  Off phase:
none while the thread lives; after its cut the thread is not live and the counter stays.

## 7. Summary

| assumption | hit | miss | formula vs `SF` of the action | counter stays while |
|---|---|---|---|---|
| tick | ticking restart | tickless restart | equal under fair scheduling (`sf_iff_mh_frustrated`) | the hart is inside its cycle; others step |
| arms | class `b` chosen at the node | another class chosen there | equal | the root is in an arm body or elsewhere; others step |
| visibility | load of `a` sees `t` (`t ≤ top`) | load of `a` below `t` (`t ≤ top`) | equal | store `t` not yet issued; the hart is elsewhere; others step |
| harts progress | the served access (a step at a pending RAM access, not blocked) | a blocked retry | the `SF` of the access in state form is its generic twin; the Progress Axiom, stronger than `SF (HartProg)` (it forbids split-coverage starvation) | others step; corpse loops (no attempt) |

In every row the counter is `MissHit.budget hit miss` and exists by `MissHit.fair_iff_counter` because
the formula holds; the existence theorems of the thread's counters are `Tick.counter_of_sf`,
`Arm.counter_of_sf`, `Fresh.counter_of_sf` and `Hart.counter_of_sf` (by `Thread.counter_of_sf`, under
own grant), and the layer-1 counter of each action is `Action.counter_of_sf` (2026-11-06).
The whole hypothesis is `(∀ i, Sched.SF liveAt i σ) ∧ ∀ i, HartProg i σ ∧ ∀ i, Tick i σ ∧ ∀ i …,
Arm … σ ∧ ∀ i t a, Fresh i t a σ` (§6 for the first conjunct, `FairSched σ` until 2026-11-08),
plus `Dma.SF` for the disk's DMA writes (kept, owner 2026-11-05; revisit when the
hypothesis list must shrink); `WF (DevProg i)` was removed on 2026-11-05 (`fairness-base.md` §5).

## 8. Status

Typechecked.  `MachCSL/Liveness/Fairness.lean` was written on 2026-11-04 as the probe
`probes/Fairness.lean` by an Opus 5.5 prover and reviewed, and the integrator revised it the same day
into the general form of `fairness-base.md`.  It was renamed, restructured and promoted into the tree on
2026-11-05.  On 2026-11-06 it was revised on `agent/sf-agnostic`, where `SF` stopped naming a thread,
re-layered on `agent/fairness-layers`, and split on `agent/fairness-split`: the general theory moved to
`MachCSL/Liveness/FairnessTheory.lean`, and `Fairness.lean` kept MachCSL's pool, eras and six actions;
later that day (`agent/fairness-ag`) the theory's layer 0 became the attempt–grant pair, three layers in all.
It first compiled against the tree at `33f88f527` with `lake build MachCSL.Liveness.Fairness` from the
tree root, every theorem on the standard axioms only.  The exclusivity, own-step and counter facts are
layer 0's (`AttemptGrant`, in `FairnessTheory.lean`), stated once and applied to `Action` and `Thread`
(layers 1 and 2), once for all pairs.  Per pair, `Fairness.lean` checks that the grant is the thread's
own transition (`X.ownGrant`), and that the attempt predicate is a live thread's (`X.live`) and stable
under the other non-power threads' steps (`Tick.stable`, `Arm.stable`, `Fresh.stable`, `Hart.stable`).
