# The fairness assumptions of xv6's liveness: the design as of 2026-11-04

> **2026-11-29.**  The assumptions, their realism and their machine closure stand.  §4, how the logic
> consumes them, describes the design before the Lantana lane; Lantana counts the grants of an
> assumption, and pays a credit only to the thread that takes a refused attempt
> (`../lantana-fairness/HANDBACK-integrator.md`, sections 2 and 3).  Where this report says "the general
> path, which Lantana implements", read the thread's own view, which is what every xv6 assumption uses.

This report consolidates the discussion of 2026-10-24 to 2026-11-04 into one statement of the design,
revised after lane `lr-nonblock` landed and was audited the same day.  It supersedes
`fairness-framework.md` (2026-10-29) and the action-form statements of `fairness-formulas.md` §3 as the
current description of the assumptions; those documents stay as the record of how the design was
reached, and `fairness-formulas.md` §4 and §7 remain the statement of the hypotheses that are not
fairness and of eras.  The machine-checked facts are in `LantanaTest/GhostToy/MissHit.lean` and
`Counter.lean` on branch `agent/ghost-toy` of the Lantana worktree, and here in
`MachCSL/Liveness/FairnessTheory.lean` (the general theory) and `MachCSL/Liveness/Fairness.lean`
(MachCSL's instance), the former `probes/Fairness.lean`, promoted 2026-11-05 and split 2026-11-06.
Everything else is design, marked as judgment where it is a choice.

**Basis (2026-11-04).**  `fairness-base.md` is now the basis of the design: the account of how a thread
consumes a fairness assumption (§4 below) promoted to the base, the general formula `AttemptGrant i A G` every
strong assumption instantiates (since the re-layering of 2026-11-06 the general formula is the state form
`Action.SF A G`, layer 1, and `Thread.AttemptGrant i A G` is the thread's view of it, layer 2), with
its counter and its reset, drop and stay rules as theorems, the
validation of the four assumptions as instances, and the Lantana extension specified against the
formula.  This report keeps the framework, the realism and machine-closure arguments and the status;
where the two differ in wording, the base is current.

**The design in one paragraph.**  Fair scheduling pays for every step of another thread; since
2026-11-08 it is an action of the model like the others (`Sched.SF liveAt i σ`).  Each strong assumption
is a compassion requirement in Manna and Pnueli's sense.  Since 2026-11-06 its trusted form is the
strong fairness `SF` of an action in state form, which names no thread (layer 1 of
`MachCSL/Liveness/FairnessTheory.lean`).  Its counter, the number of refusals before the next grant,
moves at any thread's step where the action is enabled.  On this general path, which Lantana implements,
the logic tells the waiting thread of each update.  When the grant is the thread's own transition (own
grant), the thread can take the cheap path: a pair of step predicates of its own, a *miss* and a *hit*,
with the meaning that infinitely many misses force infinitely many hits.  Its counter, the number of
misses before the next hit, is zero at a hit, drops by one at a miss, and stays at every other position,
other threads' steps included.  In Lantana the counter is the bound of a fairness witness whose credits
the hypothesis pays, one per miss, and a thread consumes the assumption by induction on that witness, as
it consumes another thread's obligation; while the assumption's condition is off, the thread waits on
the obligation that will turn it back on, which is the inner induction.  The obligation model of Lantana
does not change.  Three of the four strong assumptions, the tick, the arms and visibility, are equal to
strong fairness of their action under fair scheduling.  The fourth, harts progress, is not strong
fairness of any action; it is the memory model's Progress Axiom, and the stronger reading is the one
hardware honours.  Every assumption passes two tests: hardware guarantees it, and it is machine-closed,
so it assumes nothing about safety.

## 1. The framework

Manna and Pnueli's fair transition systems have two kinds of fairness requirement.  A *justice*
requirement, weak fairness, says that a transition continuously enabled from some point on is taken
infinitely often.  A *compassion* requirement, strong fairness, is a pair of assertions `⟨p, q⟩`: a
computation with infinitely many `p`-positions has infinitely many `q`-positions.  In automata theory the
same pair is a Streett pair.  The usual instance of compassion is `p` = "the transition is enabled",
`q` = "the transition is taken", which is TLA's `SF`; the definition allows any pair.

Our pairs are chosen so that both predicates are steps of the thread the assumption is about: a *hit* is
a step at which the thread gets what the assumption promises, a *miss* a step at which it attempted and
did not.  The formula is

```
MH hit miss  :=  □◇ miss → □◇ hit
```

and its counter is `Count.budget hit miss`, the number of misses before the next hit, with the three
equations (`IsCounter`; existence `MissHit.fair_iff_counter`, both directions):

```
hit n              →  δ n = 0              reset
miss n             →  δ n = δ (n+1) + 1    drop
¬hit n ∧ ¬miss n   →  δ n = δ (n+1)        stay
```

Because hits and misses are the thread's own steps, the counter is constant at every other thread's step
(`mhCounter_const_of_not_step`); a counter of `SF` in state form must drop at other threads' steps while
the action is enabled (`sfCounter_drops_at_others`).  This was the reason for the own-step form: in
Lantana a thread's proof is consulted only at its own steps, and a counter that moves only there can be
handed to the thread as credits.  Since 2026-11-06 the own-step form is the cheap path, available when
the grant is the thread's own transition (own grant).  The base is the state form `SF` (layer 1), whose
counter moves at any thread's step; on that general path, which Lantana implements, the logic tells the
waiting thread of each update (`fairness-base.md` §3 and §6).

When does the own-step form say the same as strong fairness of the action?  Exactly when no other
thread's step can disable the action (`sf_iff_mh_frustrated`, under fair scheduling): the miss is then the
*frustrated attempt*, the thread's step while the action is enabled that does not take it, and this is
classical strong fairness of a choice (impartiality of the alternatives, Lehmann, Pnueli and Stavi 1981;
Francez 1986).  When other threads can disable the action, no own-step miss predicate is equivalent to
`SF` (`no_mh_separates`, with a two-flag instance); `SF` then lies strictly between `MH(frustrated)` and
`MH(all attempts)`, and the gap is "a thread attempting while disabled is eventually served"
(`sf_iff_decomp`, `sf_iff_mh_attempt`).  `miss-hit-form.md` has the proofs.

Fair scheduling is a justice requirement on each thread's scheduling: since a live thread can always
step (blocking is a retry), it says every live thread steps infinitely often.  Its counter is Lantana's
existing scheduling counter, the distance to the thread's next turn, and it is what makes an
obligation's measure `ω·fuel ⊕ counter` drop at other threads' steps.  Since 2026-11-08 (lane
`fairness-sched`) it is an action of the model like the others, `Sched.SF liveAt i σ`: enabled where the
thread is live, granted at its step.  The power thread is never live (`Sched.not_liveAt_power`), and a
corpse is not live, so neither is demanded a step; liveness is convex along a run, so the strong form
equals the weak one (`Sched.sf_iff_wf`).  Fair scheduling of every live thread is true of the hardware
and is what the owner's design rests on.

**Two tests for every assumption.**  The first is realism: the hardware guarantees it, with a named
source (§2 gives one for each).  The second is machine closure, in Abadi and Lamport's sense: every finite
run of the model that the safety proof allows can be continued to an infinite run that satisfies the
assumption.  An assumption that fails this test forbids reaching some configuration, which is a safety
claim in a fairness hypothesis's clothing; a liveness proof under it is vacuous on the runs it forbids,
and nothing in the logic can repair that, since the hypothesis is false there.  So where an assumption is
machine-closed only relative to a safety property, that property has to be proved of the program or the
model has to change.  For the three assumptions equal to `SF`, closure is immediate: at every boundary,
node and load the model offers both outcomes (§2.2–§2.4).  For harts progress it is an argument about the
model's reservations, with one corner (§2.1).

## 2. The hypothesis, assumption by assumption

The whole hypothesis of the liveness theorem is fair scheduling of every live thread
(`Sched.SF liveAt i σ`, the field `sched` of `Spec.Hyps`; `FairSched` until 2026-11-08), the four
compassion requirements below for every instance (stated for the theorem in their generic
forms, the Progress Axiom as a response property and `SF` of the tick, arm and fresh-load transitions,
which imply the per-thread forms: `attempt-grant.md`, "The generic hypotheses"), `Dma.SF` for the disk's DMA writes (kept by the owner's decision of 2026-11-05, to be revisited when
the hypothesis list must shrink), and the hypotheses of `fairness-formulas.md` §4 that are not fairness.  The weak assumption on device tasks, `WF (DevProg i)`,
was removed on 2026-11-05 (§3).  Every
condition below includes that the thread is live (`threadLive`); a corpse self-loops at the expression it
died with, and without the conjunct a hart that died at its boundary would count infinitely many tickless
restarts.  The predicates are over MachCSL's `primStep` at a thread position `i` of a configuration
`c = (pool, state)`; `Steps i σ n` is a step of thread `i` from position `n`.

| assumption | kind | hit | miss | equals `SF` of the action? | the counter stays while |
|---|---|---|---|---|---|
| fair scheduling, `Sched.SF liveAt i σ` | justice | the thread steps while live | (none: its own view is certain) | it is `SF` of the thread step, equal to its `WF` (`Sched.sf_iff_wf`) | the thread is not live: the power thread, a corpse |
| harts progress | compassion | the served access: a step at a pending RAM access that is not blocked | a blocked retry | no: the Progress Axiom | others step; the hart's non-memory steps; corpse loops |
| tick | compassion | restart of the cycle with the tick | restart without it | yes | the hart is inside its cycle |
| arms | compassion | class `b` chosen at the node | another class chosen there | yes | the root is in an arm body |
| visibility | compassion | load of `a` sees store `t`, given `t ≤ top` | load of `a` below `t`, given `t ≤ top` | yes | store `t` not yet issued; the hart elsewhere |
| device-task progress | none at a gate (`Dev`, grant certain); compassion for a DMA write under a reservation (`Dma`) | the primitive answered; the DMA write served | (none); a blocked DMA retry | derived from fair scheduling; the Progress Axiom for the DMA agent (§3) | always; the task's other steps, others' steps |

### 2.1 Harts progress

```
Hart.pending i c x pa n :=  the live hart x at i has a RAM store or an exclusive RAM read with footprint (pa, n) at its head
Hart.enabled i c        :=  ∃ x pa n, Hart.pending i c x pa n                  a pending access, blocked or not
Hart.blocked m x pa n   :=  othersReserve m.resv x pa n         another hart's blocking reservation covers the footprint
Hart.grant i c c'       :=  Step i c c' ∧ ∀ x pa n, Hart.pending i c x pa n → ¬ Hart.blocked c.2.m x pa n
                            the hart's own step, at which its pending access is not blocked
HartHit  i σ n          :=  Hart.enabled i (σ n) ∧ Hart.grant i (σ n) (σ (n+1))   a step at an unblocked access, served
HartMiss i σ n          :=  Steps i σ n ∧ ∃ x pa n', Hart.pending i (σ n) x pa n' ∧ Hart.blocked (σ n).2.m x pa n'
                            a step at a blocked access, a blocked retry (Hart.miss_iff, Cycle.lean)
Hart.AG i σ             :=  □◇ HartMiss → □◇ HartHit   =  Thread.AttemptGrant i (Hart.enabled i) (Hart.grant i) σ
Hart.SF i σ             :=  □◇ Hart.enabled i (σ n) → □◇ HartHit i σ n   the trusted form, naming no thread
```

A blocking reservation is an AMO's or the page walker's; an LR's reservation is recorded but blocks
nobody (policy decision (22), 2026-11-04).

In words: a live hart that infinitely often steps at a blocked access infinitely often steps at an
unblocked one, and such a step is served (`Hart.served_of_unblocked`, `Cycle.lean`).  A step at a
blocked access is a blocked retry that leaves the access pending and blocked (`Hart.pending_of_blocked`),
so a blocked hart retries until it is served, and every blocked access is eventually served.  The
attempt is the hart at a pending RAM access; the grant is the hart's own step plus the condition that
decides it, the access not blocked in the state before the step (revised 2026-11-08, lane
`fairness-shape`; from 2026-11-06 the grant was the step that moves on to the continuation, and before
that `¬ blocked i c`).  Its generic form, `Action.SF` (layer 1, naming no thread), reads "a hart with a
pending access infinitely often steps with it unblocked infinitely often", the Progress Axiom, and the
two coincide under fair scheduling (`Hart.sf_iff`).  (Revised 2026-11-04 from the pair "any
configuration-changing step" against "a blocked retry changing nothing", equivalent under fair
scheduling but inherited from the `SF`-era real step and discharging the witness when a retry merely
dropped the hart's own reservation; `fairness-base.md` §4.4.)

Realism.  This is RVWMO's Progress Axiom, "no memory operation may be preceded in the global memory
order by an infinite sequence of other memory operations" (`unpriv/rvwmo.adoc:347-351`): a store
competing with other harts' atomics is one operation among finitely many and is eventually performed.
The number of preemptions is finite in each run with no bound fixed in advance, which is why the counter
is the environment's and not a fuel the program could choose.  Strong fairness of the hart's real step,
the earlier statement, asked less than hardware: it admitted the split-coverage schedule in which a wide
store is covered at every configuration by atomics alternating on its halves, and asked nothing because
the store was never enabled.  The Progress Axiom forbids that schedule, and so does this assumption.

Machine closure.  A blocking reservation is held by a hart inside an AMO or a page-table update.  The
holder's remaining steps nothing blocks: its write holds its own reservation on the footprint and no
other blocking reservation overlaps it (`resvInv`), so the write is served and releases the reservation
within the instruction; a reservation that outlived its operation dies at the holder's cycle boundary or
at its next blocked plain store (the drop of 2026-10-24).  So from any finite run, schedule each holder to
its write, then serve the blocked hart: the assumption is machine-closed relative to the safety fact that
no hart is stuck, which adequacy gives.  One corner of the generic model escapes this argument, found by
the lane's audit.  A page-table update abandoned because another hart set the bits first leaves its
reservation standing until the boundary, and a blocked conditional write keeps whatever the hart holds;
so an SC whose translation left such a reservation, and whose own write is then blocked by another
hart's window, holds a blocking reservation while it is itself blocked.  Two harts in that state, each
SC-ing into the page-table bytes the other reserves, never move again, and the assumption is false on
that run.  In the generic model the assumption is therefore machine-closed only relative to one more
safety property: no blocked SC holds a dangling walker reservation that another blocked access needs.  A
liveness obligation cannot stand in for it, since neither hart can step.  For xv6 the property holds
outright and is no proof obligation: the kernel executes no SC; a user SC's page table is walked by one
hart at a time, since a process runs on one hart; and no page-table page is mapped writable for user
code.  The repair that removes the corner for every program, a blocked conditional write releasing a
non-LR reservation as a blocked plain store does, is future work (`lrsc-future.md` §6).  Before the LR
lane the assumption also had to exclude retries blocked by an LR reservation, which the model could hold
for ever, and the kernel proof would have carried an invariant on where LR reservations lie; both are
gone (`assumptions-audit.md` §7, `lr-tradeoffs.md`).

Counter.  Zero at every real step of the hart; down by one at every blocked retry; unchanged at other
threads' steps and at a corpse's self-loops.  There is no off phase: the blocked retries are the misses.

### 2.2 Tick

```
atBoundary i c  :=  ∃ e x, c.1[i] = hart e x (pure ()) ∧ threadLive c.2 e
TickHit  i σ n  :=  Steps i σ n ∧ ∃ e x ew, (σ n).1[i] = hart e x (pure ()) ∧ (σ (n+1)).1[i] = hart e x (riscvStep true ew)
TickMiss i σ n  :=  Steps i σ n ∧ atBoundary i (σ n) ∧ ¬ TickHit i σ n
Tick i σ        :=  MH (TickHit i σ) (TickMiss i σ)
```

In words: if hart `i` restarts its cycle without the tick infinitely often, it restarts with the tick
infinitely often.  Realism: the timer is a clock; the Sail model ticks it once every fixed number of
instructions and MachCSL replaced that counter by a free choice at each boundary, so hardware ticks at
least once in every such number of consecutive cycles, far more than the assumption asks.  Machine
closure: both choices are available at every boundary.  Equal to `SF (Tick i)` under fair scheduling
within an era, since only the hart leaves its boundary (`Tick.stable`).  Counter: zero at a ticking
restart, down by one at a tickless one, unchanged elsewhere.  Off phase: the hart inside its cycle;
re-enabler: the hart itself, the cycle being a bounded lap its obligations must hold fuel for, with
harts-progress credits for the blocked retries inside it.

### 2.3 Arms

```
atNode i d node c  :=  ∃ e, c.1[i] = dev e d rootTask node ∧ threadLive c.2 e
ArmHit  i d node m b σ n  :=  Steps i σ n ∧ ∃ e v, v % m = b ∧ (σ n).1[i] = dev e d rootTask node
                                              ∧ (σ (n+1)).1[i] = (at? node v).map (dev e d rootTask)
ArmMiss i d node m b σ n  :=  Steps i σ n ∧ atNode i d node (σ n) ∧ ¬ ArmHit i d node m b σ n
Arm … σ                   :=  MH (ArmHit …) (ArmMiss …)
```

for the nodes and classes of `fairness-formulas.md` §3.4: the UART's transmit arm, the PLIC's gateway and
wire arms and its sampling of each wired source, and the disk's poll and drain arms.  In words: if the
root chooses at this node infinitely often, it chooses class `b` infinitely often.  Realism: the devices'
choices stand for state machines that sample, transmit and poll continuously, which is periodic and so
more than "infinitely often"; the disk's two arms are the one hypothesis no specification promises and
the owner accepted on 2026-10-24.  Machine closure: every class is available at every visit of the node.
Equal to `SF (Arm …)` under fair scheduling within an era (`Arm.stable`).  Counter: zero when class
`b` is chosen at the node, down by one when another class is, unchanged elsewhere.  Off phase: the root
in an arm body; re-enabler: the root itself, the arm body being a bounded lap, since roots never block.

### 2.4 Visibility

```
Fresh.atLoad i a c     :=  ∃ x req k, hartAt i c x (impure (inl (ok (memRead req))) k)
                            ∧ akPlain req.accessKind ∧ ramBytes req.pa req.size ∧ ∃ j < req.size, a = req.pa + j
FreshEnabled i t a c   :=  Fresh.atLoad i a c ∧ t ≤ c.2.m.top                   (Fresh.enabled)
FreshHit  i t a σ n    :=  FreshEnabled i t a (σ n) ∧ Fresh.grant i t a (σ n) (σ (n+1))
Fresh.grant i t a c c' :=  Step i c c' ∧ ∀ x m, hartAt i c x m → t ≤ (c'.2.m.hr x).coh a
                           the hart's own step, after which its floor of a is at or past t
FreshMiss i t a σ n  :=  Steps i σ n ∧ FreshEnabled i t a (σ n) ∧ ¬ FreshHit i t a σ n
Fresh i t a σ        :=  MH (FreshHit …) (FreshMiss …)
```

In words: once store `t` exists, if hart `i` loads byte `a` at a view below `t` infinitely often, it loads it
at a view that includes `t` infinitely often; the view is read off the post-state as the new coherence
floor.  Realism: a store propagates to every hart in bounded time, the *memory fairness* of Lahav,
Namakonov, Oberhauser, Podkopaev and Vafeiadis (OOPSLA 2021).  Machine closure: in the model the top
view is admissible whenever the floors are below the top, which every run from boot keeps.  Once seen,
the floor keeps `t` visible, so "infinitely often" is "eventually".  Equal to `SF (Fresh i t a)` under
fair scheduling within an era (`hartAt_stable`, `Mem.top_mono`).  Counter: zero at a load of `a` that sees
`t`, down by one at a load below `t` while `t ≤ top`, unchanged elsewhere, including the hart's loads of
`a` before store `t` exists.  Off phases: the store not yet issued, with the storing thread's obligation
as the re-enabler; and the hart elsewhere in its loop, a bounded lap.

### 2.5 Eras and cuts

Every component of the specification is stated for an era, `□(T → ◇(B ∨ off))`, and the full theorem
follows under `◇□ powerOn` (`fairness-formulas.md` §7).  A cut disables every action of the era at once
and resets `top`; afterwards the era's threads are corpses that attempt nothing, so every assumption is
vacuous for them, which is right.  Fair scheduling exempts them too: a corpse is not live, so
`Sched.SF liveAt i σ` demands no step of it (until lane `fairness-sched`, `FairSched` demanded a step
of a thread that dies before stepping).  What a cut does to the era's live obligations in Lantana is a
separate design item (`lwp-counters.md` §5, `lantana-actions-model.md` §9).  The cut also fixes the
form of harts progress: strong fairness is the Progress Axiom relativised to the era, "served or the
hart dies" (`Hart.sf_iff_progressOrCut`, `MachCSL/Liveness/Cycle.lean`), and the plain response form only
where the hart stays live.

## 3. Device-task progress, resolved (2026-11-05)

The weak assumption `WF (DevProg i)` is not an assumption under the base.  With every thread but the
power thread fairly scheduled, a device task's weak fairness follows from fair scheduling wherever its
grant is certain, and a device primitive blocks in only three ways (`devBlocked`).  At a *gate*, a guard
that does not answer or a join on an unfinished task, the step through is certain once the gate is open
(`Dev.certain`), so the action has no misses, its counter is zero and the task's wait is on the
opener's obligation.  The stable-gate lemma (task 5) is proved (`MachCSL/Liveness/Gates.lean`,
2026-11-05) and shows the disk's gates are closable by other disk tasks, not only by the status reset
(`fairness-base.md` §5); the owner decided (2026-11-05) for the obligation wait on the closer with bounded competition; the
per-gate `SF` theorems stay as machine facts, and the protocol facts the wait rests on are in
`MachCSL/Liveness/DiskProtocol.lean` (`fairness-base.md` §5).  A *DMA write under a blocking reservation* is memory
arbitration and an instance of the model like harts progress (`Dma`: miss a blocked retry, `SF` the
Progress Axiom for the DMA agent), needed only if no safety fact rules the block out.  An *unfaithful
guard move* never happens.  `fairness-base.md` §5 and `attempt-grant.md` have the statements and the
checked theorems.

## 4. How the logic consumes the assumptions

Promoted to the base on 2026-11-04: `fairness-base.md` §1 states it in full, §2 derives what it demands
of an assumption, §6 specifies the Lantana extension against the general formula.  In summary, from
`lantana-actions-model.md` §9: a thread that starts waiting allocates a fairness witness; the
environment gives it the current counter as bound and holds credits above it, as `owit` does for
obligation witnesses.  At each miss of the thread the step rule hands it one credit; a hit discharges
the witness.  That is the cheap path, available under own grant.  On the general path (layer 1), which
Lantana implements, the counter also moves at other threads' steps, and the logic tells the waiting
thread of each update (revised 2026-11-06).  The thread holds a `Wit.fuels` package on it and turns each
credit into fuel for its obligations' next steps.  While the condition is off it waits on the
re-enabling obligation with the same package mechanism, the nested induction.  The additions to Lantana
are a second witness kind with a copy of the `owit` credit machinery and its lower bound, allocation of
fairness witnesses in user rounds, in the progress round the environment's duty to drop or discharge the
bounds of the witnesses on every action enabled at the step, whichever thread takes it (on the cheap
path, only the stepping thread's missed and succeeded assumptions), the step rule returning those
credits, fair scheduling as a declared action whose activity the language supplies, with the schedule
chosen inside adequacy (`Sched.exists_fair_schedule`), and the trace-side counters.  The obligation
record, the forest, the rounds and the measure are untouched.

## 5. What is checked, what is judged, what is open

Machine-checked, standard axioms only: the counter equivalences for `SF`, `WF` and `MH` (`Counter.lean`,
`MissHit.lean`); the equivalence with strong fairness where others cannot disable the action, the
decomposition, the impossibility with its two-flag instance (`MissHit.lean`, T0–T7); the four hit and
miss pairs over MachCSL as instances of the state form `Action.SF` (layer 1) and of the thread's view
`Thread.AttemptGrant i A G` (layer 2), both instances of the attempt–grant pair (layer 0), whose
exclusivity, own-step facts, counters and reset, drop and stay rules are proved once, with the
per-instance own-grant, liveness and stability facts (`MachCSL/Liveness/Fairness.lean`, the former
`probes/Fairness.lean`, promoted 2026-11-05, renamed and restructured 2026-11-05, against `33f88f527`;
re-layered 2026-11-06, lane `fairness-layers`; its layers moved the same day to
`MachCSL/Liveness/FairnessTheory.lean`, lane `fairness-split`); the earlier results of the ghost-thread
prototype and the stable-form conversions, which are not the chosen design but stand as proofs.

Judgment: every realism argument of §2; the machine-closure arguments, the harts-progress one with its
corner; the estimates.

Open for this design: the cut's treatment of live obligations (§2.5); the
rewrite of the Lantana design document around the general formula and the witness kind of
`fairness-base.md` §3 and §6, which is next.

Recorded as future work, not needed by this design: the write-answer change and the watch model
(`lrsc-future.md` §1–§5), and the dangling-walker repair (`lrsc-future.md` §6).

Done on 2026-11-04: lane `lr-nonblock` landed (`8ce1d17f5`, merged `133d7967c`); the LR qualifier left
the hart's miss here, in `four-assumptions.md` and in the probe; the independent audit found nothing
blocking (`../lr-fix/audit-2026-11-04.md`), and its record fixes are merged (`33f88f527`).

## 6. The documents and their status

`fairness-base.md`: the basis (2026-11-04), the general form, the instances, the extension.
`fairness-formulas.md`: §1 (the combinators, the corrected real step), §4 (non-fairness hypotheses), §7
(eras, the rule, the counter explanation) current; §3 action forms superseded by this report for the four
strong assumptions; §8 counters superseded by `four-assumptions.md`.  `four-assumptions.md`: current, the
exact predicates and counters, without the LR qualifier since M8.  `assumptions-audit.md`: current, the
realism audit, the reservation problem with its dated notes, the names.  `miss-hit-form.md`: current, the
theorems.  `lr-tradeoffs.md`, `lrsc-future.md`, `../lr-fix/` (plan, log, report, hand-back, audit): the
LR decision, its execution and its audit.  `lantana-actions-model.md`: §9 current, §2–§8 superseded.
`lwp-counters.md`: §7 current (busy waits, fair scheduling), §2–§5 superseded.  `fairness-framework.md`,
`fairness-and-ghosts.md`, `ghost-toy*.md`, `minimal-upgrade.md`, `stable-forms.md`, `conversions.md`,
`conversion-assessment.md`: the record of the earlier designs; `conversion-assessment.md`'s side
conditions `WinBounded`, `OneGranule`, the split-coverage lemma and the LR obligation are no longer
liveness burdens under the Progress Axiom and the LR fix.
