# Lane `lantana-fairness`: hand-back to the integrator session (liveness with Lantana)

Lantana now has what xv6's liveness needs from it: a fairness theory over runs of any
configuration type, threads that a language declares crashed, and fairness witnesses by which a
thread waits for a grant of its environment.  Three of its choices differ from what the plans in
`../liveness/` assumed, and each changes the integration.  A thread consumes a fairness
assumption by counting its grants.  A refused attempt pays only the thread that takes it.  A
power cut must hand in the obligations of the threads it kills.  Sections 2 to 4 say what each
means for MachCSL; section 8 is the order of work I recommend.

Written 2026-11-29 by the lane's session (Claude, Fable 5.2, as integrator over Opus 5.5 prover
subagents).  Lantana is `/work/lantana`, branch `fairness`; `main` is untouched at `effc218`;
nothing is pushed.  The tip is `d39eb27`, and the gate is green on it.  xv6iris-lean was read
at `lean-lantana` = `050cf0808` and is not changed by this lane.  Lean names below are relative
to `Lantana/` in the Lantana repository unless a path starts with `MachCSL/`.  Re-verify any
`file:line` you rely on.

## 0. What changed in Lantana

Since `effc218` the branch `fairness` has 199 commits over 189 files.  The gate is
`lake build --wfail`, `lake test`, `scripts/audit.sh`, `scripts/check-imports.sh` and
`scripts/naming/lint.sh`; there is no `sorry` and no axiom beyond the standard three.

| merged | what |
|---|---|
| `0d10f1d` to `d222d97`, 2026-11-08 to 11-10 | `Lantana/Temporal`: traces of any configuration type, trace properties, thread systems, the attempt–grant theory, fair scheduling as an action, fair labelling.  Traces carry no thread label. |
| `3b50f85`, 2026-11-14 | Lantana uses Iris-Lean's language classes directly: `Language Expr State Obs Val` and `EvContext Expr Ectx`.  Its own forks are deleted. |
| `67d20b5` to `894db8b`, 2026-11-14 to 11-16 | Crashed threads: the class `Crash`, the crash map in the model, the thread node in three pieces, the rules that discharge a forest of obligations in one step. |
| `32c2b30`, 2026-11-16 | The owner's renaming to Iris-Lean's conventions (`docs/naming.md`), with a lint. |
| `6b89584`, 2026-11-29 | Declared fairness assumptions and fairness witnesses, in the count form; HeapLang's fair choices; the example `Examples/Coin.lean`. |
| `f831221`, 2026-11-29 | The per-declaration record of Rocq names is removed; `docs/rocq.md` compares the two developments. |

The documents to read are in Lantana's `docs/`: `temporal.md`, `activity.md`, `fairness.md`,
then `program-logic.md` and `adequacy.md` for the step and the proof.  The lane's own record is
`LOG.md` beside this file, with the designs in `DESIGN-activity-eras.md` and
`DESIGN-fair-witness.md`.

## 1. The plan's milestones against what was built

`PLAN.md` beside this file asked for seven milestones.

| milestone | asked | built |
|---|---|---|
| M1, the trace theory | a copy of `FairnessTheory.lean` over Lantana's traces | done, reshaped over trace properties and renamed; `MAP-fairness-theory.md` maps every name |
| M2, the design | `docs/fairness/DESIGN.md` | `DESIGN-fair-witness.md` here, and `docs/fairness.md` in Lantana |
| M3, the counters in adequacy | one counter per declared action | done: `Fairness.Assumptions.exists_counters`, followed step by step through the move of each step |
| M4, the witness kind | a witness discharged at the grant, on a general and a cheap path | replaced by the count form (section 2) |
| M5, adequacy | the hypotheses are the strong fairness of every declared action, scheduling among them | done, with fair scheduling built in and the declared assumptions as a second hypothesis |
| M6, the example | a thread looping on a coin | `Examples/Coin.lean`: a writer waits twice for a fair coin, end to end |
| M7, the hand-back | the interface an instance provides; the stopgap retired | this document; the stopgap is retired by the integration, not by this lane |

Two things were built that the plan did not ask for, both because MachCSL needs them: crashed
threads (the owner's design rounds of 2026-11-11 to 11-14) and Iris-Lean's language classes.

## 2. A thread consumes an assumption by counting its grants

The plans describe a fairness witness whose hidden bound is the counter, which gets a credit at
each refusal and is discharged at the grant with the grant as a fact (`fairness-base.md` §1 and
§6).  That design does not let the thread claim its credit.  At a refused attempt it gets a
credit or the fact that the witness was already granted, and nothing it holds rules the second
out.  Lantana counts the grants instead, and the exclusive count is what rules it out.

| resource | meaning |
|---|---|
| `Fair.count f e` | exclusive: the assumption `f` has been granted exactly `e` times |
| `Fair.granted f e` | persistent: `f` has been granted at least `e` times |
| `Fair.wit k f e` | persistent: `k` is a witness of `f` made after `e` grants |
| `Fair.cred k a` | credits of the witness `k` |

The time between two grants of `f` is a round, and a witness belongs to one round.  A thread
that holds the count makes a witness at that count, hands in the count and names the witness at
each attempt, and gets back one of two things.  At a granted attempt the count comes back one
higher.  At a refused attempt it comes back unchanged with a credit for the witness.  The
credit refills the fuel of the thread's obligations for the next lap, by the same induction as
on an obligation's witness.  After a grant the next wait starts with a new witness at the new
count.

Three consequences for xv6.

Every step that can be a granted attempt hands in the count, whether or not anybody waits.
A hart's ticking restart is a grant of its tick assumption on every run.  So the counts enter
MachCSL's base lemmas at the switch to Lantana, not at the first liveness proof (section 5).

The grant is a fact of the language's step rule, not of the witness.  HeapLang's rule for a
fair choice returns "the result is granted and the count is one higher, or it is not and the
witness has a credit" (`HeapLang/PrimitiveLaws.lean`, `lwp_chooseNat_fair`).  MachCSL's rules
for the boundary, the device node, the load and the served access will read the same way.

A grant that another thread's step makes is read through an invariant.  The count then
sits in an invariant of the user with whatever the grant establishes, and a waiter that learns
`Fair.granted f (e + 1)` opens it (`docs/fairness.md` §6).  xv6 does not need this: every one
of its grants is the waiting thread's own step.

## 3. A refused attempt pays the thread that takes it, and scheduling is built in

The plans decided on 2026-11-06 that Lantana implements the general path: the counter of an
action moves at any thread's step, and "the logic tells the waiting thread of each update".
How the waiter is told was left open.  The owner settled it during the lane: the thread that
takes the step and names the witness gets the outcome.  At a refused attempt that is another
thread's step, the bound of every witness still drops, and nobody gets the credit.

So the general path is sound in Lantana and useful only where the waiter's own steps are the
attempts.  That is the plans' cheap path, and it is a recipe.  For an action `a`, an enabling
condition with a grant relation, a language declares one of

| recipe | attempts | use |
|---|---|---|
| `a.strong` | every position where `a` is enabled, whoever steps | the textbook strong fairness; `a.strong.holds ↔ a.strongFair` |
| `a.own i` | the steps of thread `i` from a configuration where `a` is enabled | the thread's view; follows from `a.strongFair` when every grant is a step of `i` (`own_holds_of_strongFair`) |
| `a.weak` | every position | weak fairness; sound, not practical: every step from a disabled configuration is a granted attempt and would hand in the count |

Judgment: MachCSL declares the own view of each of its five families.  Every grant of
`Fairness.lean` contains the thread's step, so `OwnGrant` is the first conjunct, and the
counter then stays at other threads' steps, as `four-assumptions.md` describes.

Fair scheduling is not a declared assumption.  It is the first hypothesis of the adequacy
theorems, `fairScheduling := ∀ₜ i, Sched.strongFair i`, the strong fairness of each thread's
scheduling action, enabled where the thread is active and granted at its step.  The measure of
an obligation pays for other threads' steps through the scheduling counters, as before.  The
adequacy proof chooses the schedule by fair labelling; no hypothesis names a stepping thread.
Lantana has no labelled views and no sole owners, because its declared assumptions are decided
by the transition alone.  The reason a declared assumption cannot be consumed the way
scheduling is: a thread pays fuel at its own step, which is the grant of its scheduling, and a
declared assumption has no such payer (`docs/fairness.md` §7).

Weak fairness of device tasks is not needed, as `fairness-base.md` §5 already found: a gate's
grant is certain, so under fair scheduling it is a theorem of MachCSL's own files.

## 4. A power cut hands in the nodes of the threads it kills

A language declares its crashed threads (`ProgramLogic/Language.lean:29`):

```lean
class Crash (Expr State : Type) (Obs Val : outParam Type) [Language Expr State Obs Val] where
  crashed : Expr → State → Prop
  crashed_not_val {e : Expr} {σ : State} : crashed e σ → toVal e = none
```

A thread is active when it is in the pool, not a value and not crashed.  Fair scheduling is
required of active threads only, and a crashed thread steps for free.  For MachCSL the
declaration is forced by the statement `Spec.Hyps` already has: a hart or a device thread is
crashed when its generation is not live, and the power thread is crashed always.  Then
Lantana's activity is `liveAt`, and Lantana's `fairScheduling` is the field `sched`.  One kind
of thread needs care: a forked device task that has finished is still live in MachCSL and
self-loops.  It stays an active thread, so it must finish with an empty bill.

The price is in the model.  A crashed thread owns no obligation, and the model enforces it:
a step that crashes a thread must hand in that thread's node, open and with no children.  The
power thread's cut crashes every hart and every device task of the era at once.  So the proof
of the cut step must, for each of them, discharge every obligation below its node or move it
under a thread that stays active, and then hand the node in.  It does so in the update inside
the step, after the cut, where "the generation is dead" already holds.

R4 planned the opposite: each corpse sweeps its own obligations at its first step after the
cut ("one corpse step suffices").  That no longer works, because nothing requires a corpse to
step.  What the cut needs:

- The node of every thread of the era where the power thread can reach it: its running handle
  `thActive j` and its children `thKids j K`.  R4's ledger in the state interpretation is the
  natural place.
- For every obligation below those nodes, what a discharge needs: the whole assignment or the
  whole until, the obligation's own children, and a proof that its formula holds once the
  generation is dead.  R4's convention "every era promise is `Q ∨ genDead gen`" gives the last.
  The first two must be shared, so no fraction of an era promise may rest in a hart's private
  proof state across a step.
- Invariants that hold them are opened before the cut step and closed after it, because the
  update inside the step runs at the empty mask.

Lantana supplies the rules, which discharge a forest of any size and shape in one update:
`Obl.discharge_forest`, `untilIGuar_acc_assigned_set`, `untilIGuar_discharge_opened_forest`
and their forms for thread roots (`docs/adequacy.md` §4).  The shared store is not in Lantana.
`DESIGN-activity-eras.md` §12 calls it the registry: a shared structure over a changing set of
obligations, each entry with its formula and the proof that the era's end gives it.  It is
MachCSL's to build, and it is the largest new item of the integration.  The worked example is
`LantanaTest/Crash/`: a worker with a chain of obligations, a killer that discharges the chain
and hands the worker's node in at the kill step, and a reviver.

## 5. What MachCSL supplies, and what a step must say

| Lantana needs | where it is defined | MachCSL today | to write |
|---|---|---|---|
| a language, `Language Expr State Obs Val` of Iris-Lean | Iris-Lean | `MachCSL/Lang.lean:753–764` | nothing |
| evaluation contexts, `EvContext Expr Ectx` | Iris-Lean | none | the trivial instance at `Ectx := Unit`, as `LantanaTest/Crash/Lang.lean:69` |
| crashed threads, `Crash` | `ProgramLogic/Language.lean:29` | `threadLive`, `liveAt` | section 4's declaration, and `Cfg.Active i c ↔ liveAt i c` |
| declared assumptions, `Fairness.Assumptions Idx Expr State` | `ProgramLogic/Fairness.lean:29` | the families `Tick`, `Arm`, `Fresh`, `Hart`, `Dma` and `Spec.Hyps` | an index type for the five families, `get`, and the law below |
| a thread system | instance for `Cfg Expr State`, `ProgramLogic/Configuration.lean:221` | `Pool Cfg` with `Step` | one lemma: Lantana's trace step of `i` is `Step i`, since nothing in MachCSL is a value or stuck |
| the state interpretation and ghost state | `StateInterp`, `LantanaGS`, `TemporalGpreS Idx Expr State GF` | `memModelAt`, the worlds | R4 I2, with section 6's corrections |

Both repositories pin Iris-Lean at `439abbbb` and Lean `v4.34.1`.  Lantana's configurations
are `List Expr × State`, as MachCSL's are.

The class of declared assumptions has one law, `stutter_ungranted`: a transition from a
configuration to itself is not a granted attempt.  MachCSL's corpses self-loop, so its runs
have such transitions.  The law follows from the `X.changes` lemmas of `Cycle.lean` 3.6, which
say that a grant changes the thread's entry of the pool.

The hypotheses of `lwp_adequacy_temporal` (`Trace/Adequacy/Temporal.lean:184`) are a behaviour,
`fairScheduling τ`, and `Fairness.Assumptions.hold τ`, at the trace `τ := ⟨0, σ⟩`.  From
`Spec.Hyps img σ` they are the fields `run`, `sched`, and `tick`, `arm`, `fresh`, `hart`, `dma`
together.  Its premise hands the initial threads their bills, the nodes of those that are not
crashed, and the counts of every declared assumption at zero, `Fair.counts fun _ => some 0`.

Lantana's step asks two things of every step of every thread.

**Whether the step changes who is crashed.**  The usual lifting lemmas take `KeepsCrashed i e₁`:
no step of the redex changes any thread's status.  A hart's and a device task's steps keep the
generation and the power bit, so this is one lemma each.  The power thread's two steps change
the statuses, and go through the general lemma `lwp_lift_step_gen_si`
(`ProgramLogic/Lifting.lean:394`), which takes the nodes of the newly crashed threads.

**Which assumptions the step grants.**  The lemmas without counts ask that the step grant
nothing (`Fairness.Assumptions.Ungranted`).  The general lemma takes a bundle of counts
`Fair.counts c` and the fact that every assumption the step grants has its count in `c`, and
returns the bundle with the grants of the step added.  The bundle is indexed by a function, so
it holds the counts of an infinite family, such as `Fresh i t a` for every store `t`.

Judgment, a recipe that keeps this out of the leaves: each thread's ledger entry holds the
bundle of the assumptions that only its steps can grant, with the counts existentially
quantified.  The fact the base lemma owes is then the same at every step, "a step of thread
`i` grants only assumptions of thread `i`", and it is the `X.soleOwner` lemmas of `Cycle.lean`
3.6.  A proof that waits on one assumption takes that count out of the bundle
(`Fair.counts_take`) for the wait, and its attempting leaf hands it in.  A single plain load is
a granted attempt of `Fresh i t a` for every `t` up to the new floor, which is why the load's
rule works on a bundle.  The power thread keeps the counts of the threads of later eras and
passes each new thread its share at the power-on fork (`Fair.counts_union`).

`docs/fairness.md` §4 has the step rule; the proof of `lwp_chooseNat_fair` is the pattern for
one count and one witness; `lwp_chooseNat_gen` is the pattern for a rule proved from
`lwp_lift_step_gen_si`.

## 6. What changes in R4's design

The thread token is three resources now (`docs/activity.md` §2).

| piece | meaning | needed to |
|---|---|---|
| `thKids i K` | the children of `i` are exactly `K` | create, move or discharge a child |
| `thCarriers i B` | the bill: `B` contains the children of `i` | take a step, which burns one unit of fuel of each obligation of `B` |
| `thActive i` | the node of `i` is open | end the thread, hand the node in |

R4's ledger entry, `thKids i G` with the fuel of `G`, becomes the bill `thCarriers i B` with
the fuel of `B`, plus the children and the running handle for the cut, plus the bundle of
counts.  A step needs only the bill.  Other threads can share a thread's children and remove
from them, which is what the power thread does at a cut.

The power thread is crashed from the start, so adequacy gives it only an empty bill, and its
node stays with the model.  R4's `lWP₀` for the power thread is not needed.

R4's post-step payment is not a Lantana lemma, and it is derivable.  The step of `lWP` runs
the progress round after the step is known (`ProgramLogic/WeakestPre.lean:58`), and the rules
`step_progress` and `mprog_step_fair` take the fuel there.  The lifting lemmas that Lantana
ships present the bill and its fuel before the step.

A hart's blocked retry no longer needs a payment of its own.  It is a refused attempt of harts
progress, so the hart's step rule gets a credit for it, which is the stall round the plans
wanted (`lantana-upgrade.md`, F6).  The seven blocked-arm leaves of R4 §4 are where that credit
arrives.

Lantana's ghost state for a world is slots 0 to 15 as before, the bill map of the forest, and
two slots indexed by the family of assumptions, the records of the fairness witnesses and the
counts (`Examples/World.lean`, slots 23 to 25).  R4 I2 counted twelve model and temporal slots;
there are fifteen.

## 7. What Lantana does not have

The lane was not asked for these, and R4 I1 or `lantana-upgrade.md` expected them from Lantana.
Each can be written in xv6's tree against Lantana's interface, or in a small Lantana lane.

- The credit bridge.  Lantana's credits are `£ₒ α`, with no instance of Iris-Lean's
  `BILaterCredits` or `BIFUpdLaterCredits` (`BaseLogic/FUpd.lean`, header).
  `probes/Bridge.lean` was written against `effc218` and must be redone.
- The copy of cancellable invariants.
- `lwp_lift_step_si_later`, the obligation-free `lwp₀_lift_step`, and the post-step lemma
  `lwp_lift_step_si_post`.
- `guar_state_except0` and `guar_imp_state`, and a leads-to calculus on trace properties.
- The canary modules in `LantanaTest`.
- Response forms of an action, sole owners and labelled views (`MAP-fairness-theory.md` §5 to
  §7).  MachCSL's files keep theirs.
- A feasibility toolkit, the oracle twin, and obligations owned by events (`lantana-upgrade.md`
  F5, F7, F10).  The design went another way; none is planned.
- The registry of section 4.

Three limits are the design's, and the owner accepted them for now.  A granted attempt must be
a step that some thread's proof takes.  A thread gets a credit only at its own steps.  Fair
scheduling cannot be dropped or weakened by a declaration.

## 8. The order of work I recommend

`../liveness/HANDOFF.md` §6 is revised to this order; the reasons are here.

1. **The dependency.**  xv6 pins Lantana's `fairness` by commit in `lakefile.toml`.  The probes
   of `../liveness/probes/` that import Lantana are re-typechecked against it first; they were
   written against `effc218`, and the names they use have changed (section 9).
2. **The trace vocabulary.**  `MachCSL/Liveness/FairnessTheory.lean` duplicates
   `Lantana/Temporal`.  Either the five dependent files are restated over `Trace Cfg`, or they
   stay over `σ : Nat → Cfg` and one bridge file states the hypotheses and the conclusions at
   `⟨0, σ⟩` (`MAP-fairness-theory.md` §1).  This is the owner's to decide (section 10).
3. **The instance.**  The rows of section 5's table, and `Spec.Hyps` giving Lantana's three
   hypotheses.  None of it needs the proof tower, so it can run beside R4 I0.
4. **The switch**, R4 I2, with the ledger of section 6 and the counts in it from the start.
   The base lemmas say that hart and device steps keep the crash statuses and grant only their
   own thread's assumptions.
5. **Era death.**  The registry and the proof of the cut step.  It is needed before the first
   obligation exists under a hart, so before the first liveness target.
6. **The first target, T1**, a secondary hart leaving its boot spin.  It waits on the primary's
   store by an obligation and then on visibility by a fairness witness, which exercises the
   whole path once.

## 9. Names the plans use that have changed

| in the plans, at `effc218` | now |
|---|---|
| `Oid`, `Oids`, `OidMap` | `OblId`, `OblIds`, `OblMap` |
| `oblFuels G 1`, `witLayers R`, `witCreds R` | `Obl.fuels G 1`, `Wit.layers R`, `Wit.creds R` |
| `thKids i G`, the one thread token | `thKids`, `thCarriers`, `thActive` (section 6); `Th.done i` for a finished thread |
| `Trace` with a thread label, `TraceState`, `TraceState.turn` | `Trace C`, a position in a sequence of configurations |
| `Lantana/ProgramLogic/Trace.lean`, `Lantana/Trace/FairScheduling.lean` | `Lantana/Temporal/` |
| `BehFscnt τ γ`, `fscntNextRel`, `turnDist` | `schedCounters sched γ`, `exists_fair_schedule_schedCounters` |
| Lantana's own `Language` | Iris-Lean's `Language Expr State Obs Val`, with `EvContext` |
| `ModelGS GF` | `ModelGS Idx GF`, the index type of the declared assumptions an `outParam` |
| `lwp_lift_step_si` | same name; takes `KeepsCrashed i e₁` and, per step, that the step grants nothing |
| `step_progress` | takes counts and fairness witnesses; `step_progress_ungranted` has the old shape |
| `@[lantana_alias]`, `RocqLantana.*`, `docs/rocq-correspondence.md` | removed; Lantana's commit `6b89584` is the last with them |
| the gate `lake build --wfail`, `lake test`, `lake lint` | section 0's five commands |

Still there under the same names: `Obl.fuel_embed`, `Obl.move`, `Wit.layer_ind`,
`alwaysIGuar_register`, `guar_always_finally`, `guar_state`, `guar_imp`, `StateFact`,
`mupd_intro`, `mupd_of_base`, `lwp_unfold`, `fairMeasure`.  `MAP-fairness-theory.md` has the
names of the fairness theory.

## 10. Decisions for the owner

1. **The trace vocabulary of MachCSL's liveness files.**  Restating `Fairness.lean`,
   `Cycle.lean`, `Gates.lean`, `DiskProtocol.lean` and `Spec.lean` over Lantana's traces
   removes the duplicate theory and touches about 8,000 lines of proofs written over `σ n`.
   A bridge file keeps them and leaves two vocabularies.  Judgment: bridge for the first
   target, restate when the files are next reworked.
2. **Where the lemmas of section 7 live**: in xv6's tree, or in a Lantana lane.  The owner
   said on 2026-11-29 that Lantana's extensions are done for now, so I have assumed xv6's tree.
3. **The counts at the switch.**  Declaring the five families at the switch puts the bundle in
   the ledger once.  Switching at no assumption and adding the families later changes the base
   lemmas twice.  Judgment: at the switch.
4. **The registry.**  Its design is not started.  `DESIGN-activity-eras.md` §12 and §14 list
   what it must hold; the open parts are per-obligation formulas, which need saved
   propositions, and the bookkeeping of the children.

## 11. How to evaluate the lane

Read `docs/fairness.md` and `docs/activity.md` in Lantana, then `Examples/Coin.lean` and
`LantanaTest/Crash/`.  `LOG.md` beside this file has every merge with its gate, the owner's
decisions with their dates, and the two review rounds of 2026-11-27 and 2026-11-29.  The
plan documents of `../liveness/` that this hand-back revises carry a note dated 2026-11-29:
`HANDOFF.md` (its head, §2, §5 and §6), `README.md` (its last entry), and at their heads
`lantana-upgrade.md`, `fairness-base.md`, `fairness-report.md`, `R4-integration.md`,
`four-assumptions.md`, `attempt-grant.md` and `lantana-actions-model.md`; also `PLAN.md` beside
this file.  Nothing in xv6iris-lean's tracked tree was changed.
