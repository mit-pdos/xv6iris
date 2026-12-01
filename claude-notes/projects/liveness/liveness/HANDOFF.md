# xv6 liveness with Lantana: hand-off for a fresh session

> **Revised 2026-10-30.**  §5 and §6 now carry the owner's direction of 2026-10-29/30: the minimal
> Lantana upgrade, approach B for harts progress, and hard side conditions encoded as program-proof
> obligations and extracted at the meta level (`conversions.md`).  The rest of the hand-off is as
> written on 2026-10-29.

> **Revised 2026-11-29.**  The Lantana lane is finished (`../lantana-fairness/HANDBACK-integrator.md`).
> Lantana differs from what §4 to §6 assumed in three ways.  A thread consumes an assumption by counting
> its grants.  A refused attempt pays only the thread that takes it, and fair scheduling is built in.  A
> power cut must hand in the obligations of the threads it kills.  §2 has the entry, §5 the owner's
> decisions of the lane, and §6 the revised order of work.

> **Revised 2026-11-29, later.**  The owner and the integrator went through the hand-back.  The owner
> decided: safety and liveness are proved together, as temporal properties of runs that satisfy the
> fairness assumptions; Lantana records the events of each step in the run (Iris-Lean's observations),
> and a property about them reads the trace prefix; `Spec.Hyps` is updated to that run after the Lantana work; and a second
> Lantana lane, `../lantana-machine/` (PLAN and HANDOFF), does the remaining Lantana work and checks it
> on a toy MachCSL.  The order A to G of §6 is the xv6 side's and starts after that lane.

Written 2026-10-29 by the integrator session that ran the liveness planning from 2026-10-17 to
2026-10-28.  The tree is `/work/xv6iris-lean` on branch `lean-lantana` at `f0888bc7e`; Lantana is
`/work/lantana` at `effc218`.  Everything below was true at that state.  Re-verify any file:line you
rely on.  Read `../WRITING.md` before writing anything for a person.

## 1. The goal, in one paragraph

xv6iris-lean proves safety properties of xv6 over a RISC-V machine model, in Iris-Lean, for every finite
run.  The project is to extend it to temporal properties of every infinite run: the console drains, the
boot banner appears, a typed command is answered, runnable processes run, interrupts are handled, locks
are acquired, the clock advances, system calls return.  The proofs will use Lantana, a liveness logic
for Iris-Lean built on obligations, fuel and fair traces.  The owner has decided to first generalise
Lantana's foundations into a theory of fairness assumptions, with fair scheduling and xv6's machine
assumptions as its instances, and to integrate xv6iris with the upgraded Lantana afterwards.  This
hand-off is for whichever side of that work you are asked to take up.

## 2. Where things are

> 2026-12-01: **lane `mach-toy` opened** (`../mach-toy/plan.md`, branch `agent/mach-toy`, worktree
> `/work/wt/xv6iris-lean-mach-toy`): a kernel of 15 instructions verified on MachCSL's real machine with
> Lantana, as the probe before the switch.  The owner decided the same day that Lantana is the only theory of
> fairness and trace properties under xv6, so the lane also re-implements `MachCSL/Liveness/` on it and removes
> `FairnessTheory.lean`; and that the project's notes live in `claude-notes/projects/liveness/`, where this file
> now is.  Paths of the form `../<lane>/` below resolve there for the documents that were copied, and in
> `local-plan/` of the main checkout for the rest.
>
> 2026-11-29, later: **lane `lantana-machine` planned** (`../lantana-machine/PLAN.md`, `HANDOFF.md`), to be
> worked by another agent in a worktree of `/work/lantana`: one directory per language, events in the trace, support for proofs
> written against Iris-Lean, thread-owned assumptions, the crash registry, the statement forms of xv6's
> theorem, and a toy MachCSL verified end to end (safety and liveness, every new piece used).  Its code
> lives in Lantana; this entry is the pointer.
>
> 2026-11-29: **lane `lantana-fairness` landed in Lantana** (`/work/lantana`, branch `fairness` at
> `d39eb27`; `main` untouched at `effc218`; nothing pushed).  The hand-back is
> `../lantana-fairness/HANDBACK-integrator.md`, and `../lantana-fairness/MAP-fairness-theory.md` maps
> every name of `FairnessTheory.lean` to Lantana's.  Lantana has the fairness theory over runs of any
> configuration type (`Lantana/Temporal`), Iris-Lean's language classes, crashed threads, and fairness
> witnesses that count the grants of an assumption.  xv6iris-lean does not depend on Lantana yet, and
> `FairnessTheory.lean` is still in the tree.  Lantana's gate is five commands, listed in the
> hand-back's section 0; `lake lint` is not one of them.
>
> 2026-11-08, later: **lane `fairness-sched`** (`../fairness-sched/PLAN.md`, branch `agent/fairness-sched`
> stacked on `agent/fairness-shape`): fair scheduling is an action, `Sched.SF liveAt i σ`, the field
> `sched` of `Spec.Hyps`; `FairSched` is gone.  Runs and assumptions name no stepping thread; the
> adequacy proof chooses one by `exists_fair_schedule`, and `labelledView_of_sf` transfers each action's
> `SF` under it, given the sole owners of `Cycle.lean` 3.6.
>
> 2026-11-08: **lane `fairness-shape`** (`../fairness-shape/PLAN.md`, branch `agent/fairness-shape` from
> `lean-lantana`): at the owner's review, every grant is the thread's own step plus the condition that
> decides it (`Hart.blocked` and `Dma.blocked` now state only the reservation), and the thread's shape is
> stated once in `hartAt` and `taskAt` (`Fairness.lean` §4; the actions are §5, `Mem` §3).  What a step
> does is a lemma (`Hart.served_of_unblocked`); `Cycle.lean` lost the device-program acyclicity plumbing.
>
> 2026-11-06, after the split: **lane `fairness-ag`** (`../fairness-ag/PLAN.md`, branch
> `agent/fairness-ag` from `lean-lantana`): `FairnessTheory.lean` has three layers.  Layer 0
> (`AttemptGrant`) is the attempt–grant pair over positions, with the counter's rules stated once;
> `Action` (layer 1) and `Thread` (layer 2) are its instances, and the pool sits between them.  `Pair`,
> R1 and the bridge lemmas are gone; every `Action.*` and `Thread.*` name the dependents use is unchanged.
>
> 2026-11-06, later: **lane `fairness-split`** (`../fairness-split/PLAN.md`, branch `agent/fairness-split`
> on top of `agent/fairness-layers`): the general theory, layers 0–3, moved to
> `MachCSL/Liveness/FairnessTheory.lean`, generic over a class `Pool` and free of MachCSL; Lantana's M7
> deletes it.  `Fairness.lean` keeps MachCSL's pool as the instance (§1), `Era` (§2) and the six actions,
> five of them assumptions (§3.1–§3.6).  Namespaces and theorem names are unchanged.
>
> 2026-11-06, later: **lane `fairness-layers`** (`../fairness-layers/PLAN.md`, branch `agent/fairness-layers`
> on top of `agent/sf-agnostic`; merging it into `lean-lantana` merges both): at the owner's review
> `Fairness.lean` is re-layered with the state form as the base.  Layer 0 `MissHit`; layer 1 `Action`, the
> thread-free `SF` with its counter, which moves at every step; layer 2 `Pair`, a thread's abstract pair;
> layer 3 `Thread`, the thread's view, sound under own grant and complete under persistence and fair
> scheduling, whose stay at others' steps is a consequence.  Owner's decisions: Lantana implements the
> general path (one layer-1 counter per declared action), and the abstract pair stays a layer for the
> witness kind.  `attempt-grant.md`, `fairness-base.md` §3, §6–§7 and `../lantana-fairness/PLAN.md` revised.
>
> 2026-11-06: **lane `sf-agnostic`** (`../sf-agnostic/PLAN.md`, branch `agent/sf-agnostic`, awaiting the owner's
> merge): at the owner's request `Action.SF` names no thread (`SF A G σ := □◇ A → □◇ (A ∧ G)`); the thread
> enters through the own-grant requirement `OwnGrant i G` (the grant is one of its transitions, needed for
> `hitsAttempt` and the stay rule at others' steps, not for the bridges; reversed by the `fairness-layers`
> entry above, where soundness needs own grant and R1 and the stay rule hold for every action) and through
> the attempts.
> `Hart.grant`, `Fresh.grant` and `Dma.grant` are restated as the thread's own transitions (the served
> access, the load taken with the view past `t`, the served DMA write); `Hart.hit_iff`, `Hart.miss_iff`,
> `Dma.miss_iff` moved to `Cycle.lean`.  `Spec.Hyps` unchanged in shape.  `attempt-grant.md`,
> `fairness-base.md`, `fairness-report.md`, `four-assumptions.md` and `../lantana-fairness/PLAN.md` M1
> updated; Lantana's M1 ports the thread-free form.
>
> 2026-11-05, later: **third lane, landed** (merged `ed3b75440`; audit `../xv6-liveness-spec/audit-2026-11-05.md`),
> `../xv6-liveness-spec/` (PLAN + HANDOFF): the liveness
> statements over MachCSL runs (`Spec.lean`), the disk's protocol facts for the obligation wait
> (`DiskProtocol.lean`), the first target T1, the secondary harts' boot spin on `started`, and a CI
> axiom check for the `Liveness` modules; its decisions D1–D6 made by the owner as recommended (2026-11-05).  Owner's decisions of 2026-11-05: obligation wait for the disk
> gates; `Dma.SF` kept; policy decision (23) (`agent/policy-interp`, `0e3f7f32f`, awaiting merge).
>
> 2026-11-05: **two lanes planned** from the attempt–grant model: `../lantana-fairness/` (Lantana's
> fairness-witness extension, PLAN + HANDOFF) and `../xv6-liveness-now/` (the xv6-side lemmas that need no
> Lantana).  **`xv6-liveness-now` landed the same day**: four commits (`e0119dfa6`, `2bb950d98`,
> `a861c5476`, `1bd839a6e`), merged `9b71f6d58`; hand-back `../xv6-liveness-now/HANDBACK-integrator.md`;
> the theory now lives in `MachCSL/Liveness/Fairness.lean`, with `Cycle.lean` and `Gates.lean` beside it.
> Sections 1–4 of `Fairness.lean` (the language-independent theory) are a stopgap until Lantana's
> extension lands: the instantiation step then deletes them and imports Lantana's, and retargets sections
> 5–6, `Gates.lean` and `Cycle.lean` (MachCSL's instances and facts, which stay) to Lantana's trace type.
> Its finding: the disk's gates are closable by other disk tasks; decided 2026-11-05: the obligation wait on
> the closer (`fairness-base.md` §5).  `Dma.SF` kept.  Audit record `../xv6-liveness-now/audit-2026-11-05.md`;
> fixes merged `455e9b018`.
>
> 2026-11-04, later: **`fairness-base.md` is the basis**: the consumption model as the base, the general
> formula `AttemptGrant i A G` (trusted twin `SF`), the four assumptions validated as its instances
> (`MachCSL/Liveness/Fairness.lean` (the former `probes/Fairness.lean`, promoted 2026-11-05), renamed 2026-11-05: sections 3–4 general, 5 MachCSL, 6 instances), the Lantana
> extension specified against it.  Read it after the report.
>
> 2026-11-04: **`fairness-report.md` is the current statement of the fairness design** (framework,
> assumptions, justifications, formulas, counters, status); read it before the items below, which it
> supersedes where they differ.

All planning lives in `local-plan/liveness/`, which git ignores.  Read in this order.

1. `README.md` — the roadmap: the state of the tree, the four reports, what is Lean-checked versus
   judged, who owns each shared item, the phased order of work, the open decisions.
2. `clean-formulation.md` — **the current formulation of the fairness assumptions** (§1–§5) and the
   era-liveness resolution of the power-cut problem (§7).  This supersedes the earlier formulation
   documents where they differ.
3. `fairness-framework.md` — **the five assumptions in one framework** (2026-10-29): behaviours,
   actions, WF/SF, the machine-closure theorem, every environment choice of the step relation and
   its treatment, each assumption with meaning, formula and definitions, the non-fairness
   hypotheses, and two corrections to `clean-formulation.md` (the PLIC pin; the fetch view).
4. `fairness-and-ghosts.md` — the human-readable account (2026-10-29): what the five assumptions say
   in words, the ghost-thread proof method, and the bridge that connects them.
5. `minimal-upgrade.md` and `stable-forms.md` — the owner's current direction (2026-10-29): the minimal
   Lantana upgrade with approach B for harts progress, and the conversions from action form to stable form
   with the facts each needs and where MachCSL has them.
6. `conversions.md` — the formal statement of the direction (2026-10-30): for each assumption the action
   form, the stable form, the side condition and where it comes from, the extraction theorems, the
   conversion theorems and the order of proofs.  `conversion-assessment.md` sizes the work.
7. `liveness-sketch.md` — one complete liveness argument, a typed command line being answered, as a
   chain of steps naming the assumption each uses.  The best way to see how the assumptions are
   consumed.
8. `lantana-upgrade.md` — what the Lantana upgrade should support: the theory in one page, features
   F1–F17 with the xv6 requirement each answers, the examples it should ship, the acceptance criteria,
   and the phased plan.  Its feature list was written before `clean-formulation.md` and §6 of that
   document says which features it reshapes.
9. The four reports: `R2-machine-model.md` (the machine: what it is, what liveness needs from it),
   `R3-xv6-spec-and-kernel.md` (the specification component by component; the kernel changes), `R4-
   integration.md` (the proof-tower switch to Lantana's base logic), `R1-lantana-fair-events.md` (the
   earlier design for fair events; now input to the upgrade).  Each has a status note at its top.
10. The supporting analyses, when you need the detail: `state-and-trace.md` (the machine state field by
   field; what state and trace are), `fairness-honesty.md` (why each assumption is feasible and
   realistic), `aux-data-options.md` (why no auxiliary state is needed), `lang-drop-justification.md`
   (why the reservation drop matches hardware), `formulation.md` and `fairness-assumptions.md` (earlier
   formulations, kept for the reasoning they contain).
11. `reviews/` — the five reviews of the reports with every finding's disposition, the model-bump
   catch-up note, and the decision record of 2026-10-24.
12. `probes/` — compiled Lean checks.  `LiveSketch.lean` no longer compiles; §6 task 4 replaces it with
    the statements over MachCSL.
13. `archive/` — the raw investigations; evidence only.
14. `lwp-counters.md` (2026-11-01) — how Lantana's witness measure `ω·fuel ⊕ counter` generalises to one
    counter per action: who pays in the reset, drop and stay cases, the wait-for edge and the lexicographic
    measure, the weak-counter difference, the Lantana changes, and the spike to run first.
15. `lantana-actions-model.md` (2026-11-04) — the design of the obligation model itself: record, three
    invariants, measure, rounds indexed by the configuration, rules, Lemma 1 (the measure drops across a
    step) and Lemma 2 (witnesses exist after a user round) with proofs, weak actions, file-by-file changes.
    §9 (2026-11-04) is the owner's design, fairness witnesses, which supersedes §2–§8.
16. `miss-hit-form.md` (2026-11-04) — strong fairness of an action against the miss–hit form: equal under
    fair scheduling when others cannot disable the action (tick, arms, visibility), provably inequivalent
    otherwise, with the hart's upper form `MH(Attempt)` being the Progress Axiom; machine-checked
    theorems T0–T7 in `LantanaTest/GhostToy/MissHit.lean`.
17. `four-assumptions.md` (2026-11-04) — the four strong assumptions pinned down: hit and miss predicates on
    MachCSL's step relation, the formula `□◇ miss → □◇ hit`, its relation to strong fairness of the action,
    the counter with its reset/drop/stay equations and existence, and what the thread waits on while the
    condition is off; typechecked in `MachCSL/Liveness/Fairness.lean` (the former `probes/Fairness.lean`, promoted 2026-11-05).
18. `assumptions-audit.md` (2026-11-04) — are the four realistic: hardware guarantee and model closure for
    each; the hart's reservation problem explained (what a reservation is, why an LR's differs, what the
    logic proves, the general rule: machine-released blocks are fairness, program-released blocks are
    obligations); the names in the literature (compassion, Streett pair, impartiality, Progress Axiom,
    memory fairness).
19. `lr-tradeoffs.md` (2026-11-04) — keep the LR exception, stop LR reservations from blocking (one M3
    change, one to three days), or build the watch model (a fork edit, two to four weeks): what each does to
    Lantana (nothing), to the xv6 liveness proofs and to the safety proofs; recommendation: stop the blocking.
20. `lrsc-future.md` (2026-11-04) — future work after the fix: the write-answer change in lean-sail, the
    one-line `write_ram` change, and the watch model in MachCSL, with the ghost question to decide first.
21. `../lr-fix/PLAN.md` and `../lr-fix/HANDOFF.md` (2026-11-04) — lane `lr-nonblock`: an LR's reservation
    blocks nobody; decisions, milestones M0–M8 with green checks, records with drafts, and the hand-off a
    fresh session starts from.
22. `fairness-base.md` (2026-11-04) — the basis: how a thread consumes a fairness assumption (the fairness
    witness, credits per refusal, discharge at the grant, nested induction), what that demands of an
    assumption (D1–D7), the general formula `AttemptGrant i A G` with its counter and reset/drop/stay rules as
    theorems, the four assumptions as instances with liveness and stability checked, the Lantana extension
    against the formula; the weak assumption resolved on 2026-11-05 (§5: a gate's grant is certain, no
    assumption; a DMA write under a reservation an instance like harts progress).  `attempt-grant.md`
    (2026-11-04): the mathematics,
    layers 0–2 with every theorem's Lean name, for the owner's review.

Outside this directory: `../WRITING.md` (the writing guide), `../lang-drop/HANDOFF-integrator.md` (the
reservation drop as implemented), `../tcb-content/HANDOFF-integrator.md` (the trusted-base content pin
and its procedure), `notes/model-policy.md` (the machine-model policy; decisions (1)–(21) in its §8),
`notes/model-diffs.md` (the deviation register), `notes/design-rulings.md`.

## 3. What the machine is

Two trusted halves, pinned separately.  *The model* is the generated Sail RISC-V specification in
`model/Lean_RV64D/`: a library of functions in a free monad describing what one hart does in one
instruction step, with every register and memory access a request to the environment.  It has no
state, no memory and no other harts.  *MachCSL's semantics*, the trusted modules `MachCSL/Lang.lean`,
`TsoMem.lean`, `Dev/*`, `ArchReset`, `BootImage`, `Platform`, turns it into a transition system: a
configuration is a thread pool and a global state, and one step consumes one request of one hart and
answers it against the state, or steps a device program, or the power thread.  The pool holds the
power thread, eight harts per era and the device tasks per era; a power cut starts a new era and turns
the old era's threads into silent corpses.  The global state is the era, the power bit and the machine:
per-hart register files, memory as per-byte write histories with a global store order, the TSO views,
the reservations, the device states.  `state-and-trace.md` §2 has the table.  The program logic built
on this is proved, not trusted.

## 4. The fairness assumptions: how the discussion went, and where it landed

The question the owner kept returning to was: what are the state and the trace, and how are xv6's
fairness assumptions stated over them, so that Lantana can be generalised to handle them.  The answer
moved in four steps; the last is the current one.

**Step 1: oracle streams in the state.**  Report R2 put every environment choice (the clock tick, the
device arms, the view a load reads, power cuts) into streams in a wrapper state, consumed as the
machine runs, with fairness a predicate on the streams.  Sound, machine-closed by construction, and
Lantana needed no change for the statement.  Cost: a wrapper language with cursors, a view floor and
an arbitration queue.

**Step 2: fair events with stable enabling conditions.**  `formulation.md` showed that every assumption
can be written in Lantana's own shape, "always, if enabled then eventually taken", provided the
enabling condition is chosen stable, meaning only the event itself or the era's end can falsify it:
"the hart is alive" rather than "the hart is at its choice point".  Weak fairness then coincides with
strong fairness, and the counter mechanism works.  The six families: scheduling, eventual service of
memory accesses, the tick, the device arms, visibility, the power.  `fairness-honesty.md` proved each
feasible and realistic, with a ladder of side conditions (eventual service needs the reservation drop;
the tick needs eventual service).

**Step 3: no auxiliary state at all.**  The owner asked whether the thread identifier and other
auxiliary data belong in the state.  `aux-data-options.md` answered: nothing in MachCSL's state; the
thread label in Lantana's trace is a device of its adequacy proof; a derived classifier of steps gives
the same simplicity.  It also observed that scheduling can be stated as fair progress, "a thread
eventually takes a step that changes its expression", which makes the blocked hart's self-loop a
non-progress step and folds the stall counter into the scheduling counter.

**Step 4: the current formulation (`clean-formulation.md`).**  Once the owner freed the design from
Lantana's current structures, the cleanest form is the textbook one: a behaviour is a sequence of
configurations; a fairness assumption is weak or strong fairness of an *action*, a two-state relation
that is a sub-relation of one thread's step; enabledness is derived.  Five assumptions:

| assumption | action | fairness |
|---|---|---|
| harts progress | a hart's step that changes its expression | strong |
| device tasks progress | the same for device tasks | weak |
| clocks advance | a hart restarts its cycle with the clock tick | strong |
| device arms recur | a device root takes an arm; the PLIC drives a hart's pin | strong |
| stores become visible | a hart's plain load of an address sees a given store | strong, per address |

No thread label, no era escapes, no stuck disjunct: a corpse's or a stuck hart's actions are never
enabled.  Strong fairness is used where enabledness comes and goes, and the "stable" forms of step 2
become derived lemmas.  A countable conjunction of fairness conditions on subactions excludes no finite
behaviour, so the hypotheses are machine-closed by the standard theorem (Lamport, *Specifying
Systems* §8.9.2; re-check the exact statement).  The reasoning principles are the standard WF1/SF1
rules; in an obligation logic, strong fairness becomes a lexicographic measure of the action's own
counter and the measure of whatever re-enables it.

**The power-cut problem and era liveness** (`clean-formulation.md` §7).  The owner's collaborators
observed that asymptotic fairness gives no bound on the steps a disk write needs, so an environment
that may cut the power at any step can always cut first; "the power eventually returns" does not
help.  Resolution: two theorems hold for every behaviour, crash safety (already proved) and *era
liveness*, every component in the cut-tolerant form "always, if triggered, eventually the goal or the
power is off"; the full theorem follows under the one hypothesis "eventually the power stays on",
`◇□ powerOn`, by the generalised cut-tolerance lemma, whose conclusion is "from some point on every
trigger is answered".  The sixth assumption, "the power returns", was dropped.  The five remaining are
era-local by construction, because every action names a thread position and positions belong to one
era.

Two facts about xv6 the discussion established, both to be proved: a hart's own blocked self-loop is
what makes eventual service a hardware assumption rather than a proof obligation (a test-and-set
release blocked forever by one spinner's windows is a fair run of the model); and the reservation drop
of 2026-10-24 is what makes "a blocked hart is eventually unblocked" true, so it enters the liveness
proofs as a fact, not the statements as a hypothesis.

## 5. Decisions

Taken by the owner, in order: the machine model is bumped to upstream first (2026-10-18; done); the
reservation drop, origin-keyed so that an LR's reservation is untouched, with the kind stored in the
reservation record (2026-10-24; done); the LR/SC watch model as the long-term target for LR fidelity;
the A/D preset in the kernel is optional; the disk fairness hypothesis is accepted with both arms;
Lantana's generalisation comes first and the integration afterwards; the era-liveness approach is
reasonable.  The owner's writing feedback: documents and answers must follow `../WRITING.md`.

The owner's direction of 2026-10-29/30, not yet a final commitment: the trusted statement assumes the five
action forms; Lantana gets the minimal upgrade, which consumes stable forms (`minimal-upgrade.md`); harts
progress takes approach B, its stable form derived rather than assumed; hard side conditions of the
conversions are encoded in the program proofs as safety invariants and per-thread conditions and extracted
at the meta level by the safety adequacy, never from a liveness proof, which would be circular
(`conversions.md` §3.1).  This settles C-D1 (action forms trusted) and F-D2 (no
arbitration rule H1; eventual service through the stable form and the stall round).

**2026-11-01.**  For the full upgrade the owner proposed changing `lWP`'s witness machinery so that each
action's counter, combined with fuel, gives the decreasing measure, fuel dropping where the counter resets
or stays.  `lwp-counters.md` finds this works with one refinement: in the stay case the fuel that drops is the
re-enabler's, through a wait-for edge between obligations.  The first task of the full upgrade is the
measure-lemma spike described there (§6).

**2026-11-03, a correction.**  A real step is a step of the thread that changes the configuration, not one
that changes its own expression: MachCSL's blocked retries that release the hart's reservation, and a
forked task's recording of its end, change only the state, and the old definition let the assumptions
deny them (two harts deadlocked on leftover reservations, a parent joined for ever).  The formulation
documents are corrected; `lwp-counters.md` §7 explains it and why fair scheduling can be dropped.

**2026-11-04, the model design.**  `lantana-actions-model.md` answers how the obligation forest carries the
counters.  The forest keeps its piece mechanism, reading "same action" for "same owner"; a wait-for edge
and a layer join the record; `Parked c` makes every disabled action's obligations wait on a dropping
witness; the rounds are indexed by the configuration the interface already has.  Two new facts for the
plan: a hart needs a second action `Win x` (floor 0) for its window obligations, with fairness derived from
`HartProg x`; and weak actions can only be disabled by their own thread's steps, so device-task progress
must be shown self-disabling (task 5's machine lemma on guards and MMIO writes) or made strong.  The first
task of the full upgrade is now the pure spike of that document's §8.

**2026-11-04, the owner's design.**  State each assumption about the outcomes of the thread's own attempts
(`□◇ miss → □◇ success`, both steps of that thread), keep fair scheduling as the base with the power thread
exempt, and consume each assumption by witness induction on a *fairness witness* whose credits the
hypothesis pays in adequacy, one per miss.  The obligation model is unchanged; `lantana-actions-model.md`
§2–§8 is superseded, §9 records the design and the verdict.  Fits visibility, tick, arms and harts
progress (the Progress Axiom in retry form; count only non-LR-blocked retries as misses for machine
closure).  Devices need no fairness assumption: stable gates plus waiting on the opener's obligation; the
stable-gate check is task 5.  Next: rewrite the design around fairness witnesses on the owner's go-ahead.
Before committing, the owner asked for evidence that the miss–hit form is right for strong fairness and
for its generality; `miss-hit-form.md` answers with theorems T0–T7.  The owner then fixed the design: a
counter for every assumption, allowed to stay while the condition is off, with a re-enable obligation for the
inner induction; `four-assumptions.md` gives the formulas and counters of the four strong assumptions, and
`assumptions-audit.md` audits their realism and explains the LR exclusion.

**Later on 2026-10-30** the owner began to lean towards the full upgrade instead: generalise Lantana to weak
and strong fairness of actions, consuming the action forms directly.  It removes the conversions, the
power-thread exemption and the circularity of extracting side conditions, at the price of strong fairness
inside the logic.  `fairness-formulas.md` is the exact statement of the assumptions for that design.

**2026-11-08 to 11-29, the owner's decisions in the Lantana lane.**  Lantana takes its languages from
Iris-Lean.  A language declares its crashed threads, and the thread that crashes another discharges or
moves that thread's obligations in the same step; nothing is parked or frozen.  A fairness assumption is
consumed by counting its grants: the count is exclusive, a witness belongs to one round between two
grants, and a step that is a granted attempt hands in the count.  The thread that takes a step and names
a witness gets the outcome; no credit is delivered at another thread's step.  Fair scheduling stays built
into Lantana's model, and weak fairness as a declared assumption is sound and impractical; the owner
accepted both limits for now.  The per-declaration record of Rocq names is removed from Lantana.  The
hand-back gives the reasons and the Lean names.  This settles N-D1 below: the power thread and the
corpses are crashed threads, so scheduling fairness never asks them to step.

Open, with my recommendations:

- C-D2: weak fairness for device threads (yes; the disk's gates are covered by the finite-competitors
  antecedent).
- C-D3: visibility per byte (yes).
- C-D4: drop "the power returns"; the full theorem under `◇□ powerOn` (yes).
- C-D5: state every component in the cut-tolerant form from the start (yes).
- N-D1: exempt the power thread from scheduling fairness in Lantana's hypothesis (recommended), or give
  MachCSL's power thread an idle step, a trusted change.  Settled 2026-11-29 without a trusted change:
  MachCSL declares the power thread crashed, and Lantana asks fair scheduling of active threads only.
- N-D2: the disk model's behaviour after a reset with a request in flight.  A serve task that outlives the
  reset re-inserts its head into the in-flight list (its phase updates are unguarded and `alistSet` inserts),
  which can block the root's pop guard for ever and lets the stale task write a used element into the new
  ring.  xv6 resets only during initialisation, so for xv6 it is the invariant `NoBusyReset`; for the
  model's fidelity I recommend a ruling to guard the phase updates on `reqOf`, as `capture` already does.
- N-D3: fused atomic instructions and the watch model, which would remove harts progress's side conditions
  for arbitrary programs (later; not needed for xv6).
- N-D4 (2026-11-04, revised in `lr-tradeoffs.md` §8): stop LR reservations from blocking other harts now,
  MachCSL only, no regeneration, no divergence from any faithful semantics (M3, one to three days).  Do not
  make the Sail hooks nondeterministic: it is a detour.  The faithful target is the watch decided by the
  memory through the write's answer, for which the Sail model has the slot (`write_success && s`) and
  lean-sail's wrapper the type (`Option Bool`), but interface v2 answers `Unit` and `write_ram` discards the
  option; it needs one lean-sail change upstream and a one-line `write_ram` change, then a MachCSL watch in
  the conditional-write arm (one to two weeks).  Fallback: keep
  the exception and prove the `ResvLoc` LR clause (one to three weeks).  **Decided 2026-11-04**: the owner
  chose to stop the blocking now; lane `lr-nonblock`, planned in `../lr-fix/PLAN.md`, hand-off
  `../lr-fix/HANDOFF.md`; the write-answer change and the watch model recorded in `lrsc-future.md`;
  the lane's six design decisions D1–D6 and the text of policy decision (22)
  confirmed by the owner on 2026-11-04, as recommended; the lane has no open question.  **Landed 2026-11-04**
  as `8ce1d17f5`, merged `133d7967c` (the lane's report `../lr-fix/report.md`, hand-back
  `../lr-fix/HANDBACK-integrator.md`); M8, this directory's documents and the probe, done 2026-11-04 by
  the integrator.  Independently audited 2026-11-04 (`../lr-fix/audit-2026-11-04.md`): no blocking
  finding; six record findings and eight notes, fixed by a records-only commit `529b93265`, merged by
  the owner as `33f88f527` (2026-11-04); worktree and branch removed.  The audit's one model corner, a
  walker reservation a blocked SC can keep dangling, is recorded as future work in `lrsc-future.md` §6.
- R3-D1, R3-D2: the kernel line to build the ticket lock on, and what the bump carries.  Note for the
  ticket lock: its two counters share an 8-byte block, so the kernel must access them one word at a time
  after initialisation (`OneGranule`).
- `lantana-upgrade.md`'s feature list: realign it with the minimal upgrade of §6 below rather than with
  `clean-formulation.md`.  Closed 2026-11-29: the note at its head says what became of each feature in
  the Lantana that was built.

## 6. The remaining tasks, in order

**Revised 2026-11-29.**  The Lantana work of Phase 1 is done, in another form than tasks 1 to 3 below
describe, and the integration changes with it.  This is the order now; the hand-back's section 8 gives
the reasons.  The earlier list follows, kept for its task numbers and for what it records as done.

A. *The dependency* (R4 I1, reduced).  xv6 pins Lantana's branch `fairness` by commit.  Both trees
   already pin the same Iris-Lean and the same Lean.  The probes of `probes/` that import Lantana were
   written against `effc218` and are re-typechecked first.  The lemmas R4 I1 expected from a Lantana
   lane are not in Lantana (the hand-back's section 7); the owner decides where they are written.
B. *The trace vocabulary.*  `FairnessTheory.lean` duplicates `Lantana/Temporal`.  The owner decides
   between restating the five dependent files over Lantana's traces and a bridge file that states the
   hypotheses and conclusions at the trace `⟨0, σ⟩`.
C. *The instance.*  Trivial evaluation contexts.  The crashed threads: a hart or device thread of a
   generation that is not live, and the power thread always, so that Lantana's activity is `liveAt`.
   The five families `Tick`, `Arm`, `Fresh`, `Hart`, `Dma` as one declared family, with the law that a
   stutter grants nothing, from the `X.changes` lemmas.  `Spec.Hyps` giving the three hypotheses of
   `lwp_adequacy_temporal`.  None of it needs the proof tower, so it can run beside R4 I0.
D. *The switch* (R4 I2), with three changes to R4's design.  The ledger holds the bill `thCarriers`
   with its fuel, the children and the running handle for the cut, and the thread's bundle of counts.
   The base lemmas say that a hart's or a device task's step keeps the crash statuses and grants only
   its own thread's assumptions, from the `X.soleOwner` lemmas.  The power thread's two steps go
   through Lantana's general lifting lemma.
E. *Era death.*  The shared store of the era's obligations, the registry of
   `../lantana-fairness/DESIGN-activity-eras.md` §12, and the proof of the cut step, which discharges
   the forest below every thread of the era and hands their nodes in.  It is needed before the first
   obligation exists under a hart.  It is not designed yet.
F. *The first target, T1.*  The per-hart statement that `Spec.lean`'s glue theorem takes as a
   hypothesis.  The hart waits on the primary's store by an obligation, then on visibility by a
   fairness witness.
G. R4 I3 and I4 and the targets, as in Phase 3 below, under `Spec.Hyps`.

Tasks 7 and 8 below do not depend on Lantana.  Which side conditions of task 7 the attempt–grant
design still needs is the xv6 side's to re-check.  Tasks 1 to 3, task 6 and the conversion theorem of
task 10 belong to the minimal upgrade, which the attempt–grant design replaced on 2026-11-04; Lantana
consumes the action forms directly.

The plan has three tracks in Phase 1 that can run in parallel, then the integration, then the targets.
`conversions.md` names every theorem below; `conversion-assessment.md` gives sizes.

**Phase 1, Lantana: the minimal upgrade (the owner's project).**

1. *The design note* for the minimal upgrade: stable event families with a permanent escape as a parameter
   of the trace model; one counter per event in adequacy (Lemma 2); event-owned obligations; goals that
   are future formulas (visibility); the stall round, in which a pending thread's retries are paid by its
   service counter; and scheduling fairness with exempt threads (N-D1).  No extraction of liveness facts
   from program proofs: every side condition is a safety fact (`conversions.md` §3.1).  Realign
   `lantana-upgrade.md` to it.
2. *Two toy spikes* in the ghost-toy worktree.  (a) The stall round: a blocking-resource toy proved live
   under the stable service form.  (b) Safety-only side conditions: give the toy multi-byte footprints and
   non-trivial window bodies, state `WinBounded`, `OneGranule` and `ResvLoc` over it, extract them through a
   derived machine whose steps require them, and prove the meta-level lemma `Windows` and the service
   conversion from them (`conversions.md` §3).
3. *The implementation* in Lantana per the design note, with the toys as examples and today's theorems
   as corollaries.

**Phase 1, the model: lane `lr-nonblock`** (`../lr-fix/`, decided 2026-11-04, **landed 2026-11-04** as
`8ce1d17f5`, merged `133d7967c`): an LR's reservation blocks nobody, one M3 change with its records and
pin; M8, the LR qualifier removed from this directory's documents and probe, done 2026-11-04.

**Phase 1, xv6 side, without Lantana.**

4. *Statements over MachCSL* in `MachCSL/Liveness/` (the directory lane `xv6-liveness-now` created):
   behaviours, eras, the actions, the action forms, the stable forms with escapes, the side-condition
   predicates of `conversions.md` §3.  This replaces the rewrite of `probes/LiveSketch.lean`.  **Done 2026-11-05 in the
   attempt–grant form** (lane `xv6-liveness-spec`, `MachCSL/Liveness/Spec.lean`, merged `ed3b75440`): the temporal vocabulary, `boot img`, `FairSched`, the declared arms, `KernelStores` (in the
   in-flight form), the bundle `Spec.Hyps img σ`, era-locality (`sf_of_dead_from`, `ag_of_hyps`,
   `sf_iff_ag`), the shapes `xv6EraLive`/`xv6Live`; the stable forms with escapes and the side-condition
   predicates of `conversions.md` §3 are superseded by the attempt–grant design and were not done.
5. *Machine lemmas*: era facts, frames, finite cycles, `riscvStep` is not `pure`, enabledness of each
   action, stability of each condition, monotone floors, the UART and PLIC loops never block, the disk loop
   never blocks given `NoBusyReset`, reservation disjointness along behaviours.  **Restated 2026-11-05 as
   the stable-gate lemma**: for each gate of the device programs (the disk's capture latch, completion and
   push gate and in-flight guards; the UART and PLIC arms, which never block), `Persists i (Dev.enabled i d
   tid) σ`: once the guard answers, no other thread's step (another task of the device, a hart's MMIO
   write) stops it answering before the task steps, or it never answers again.  Provable now, on the model
   and the device programs, independently of Lantana; where a hart's MMIO write could close a gate (the
   virtio status reset), the lemma takes the kernel's MMIO discipline (`NoBusyReset`) as a hypothesis.
   **Done 2026-11-05** (`MachCSL/Liveness/Gates.lean`, `Cycle.lean`, `Fairness.lean` §3, `Mem`), with the
   corrected statement: the UART and PLIC arms, every `modify` and the join have no closer; the disk's
   gates are closed by other disk tasks as well as by MMIO writes, so each is persistence under a
   hypothesis excluding its named closers, with `NoBusyReset`, `NoWceOff`, `NoConfigWrite` (all from
   `Disk.kernelStores`) for the MMIO ones; "the disk loop never blocks given `NoBusyReset`" is false as
   stated and is replaced by `pop_stable`.  Era facts, finite cycles, `riscvStep ≠ pure`, enabledness as
   existence of steps, stability, monotone floors (`coh_mono`): done.  Not done: frames, reservation
   disjointness along behaviours, the whole-task `Dev.SF`/`Dma.SF` (their position invariant is
   `DiskProtocol.lean`'s `tasksOk`).  The disk's protocol facts for the obligation wait are in
   `MachCSL/Liveness/DiskProtocol.lean` (lane `xv6-liveness-spec`): `oneRoot`, `bounded_serve` (16),
   `oneServer` and `inflight_of_serving` under `NoBusyReset`, `latchHolder_unique`, `competitor_unique`
   under `BoundedInflight 2`, `serving_within`, the `_hK` lemmas; two named gaps, `latch_excludes` and "a
   serving task's end is its completion".  The outcome for `:236-238`/`:248`:
   the disk's gates are not self-disabling; decided 2026-11-05: the obligation wait on the closer with bounded
   competition (`fairness-base.md` §5).
6. *Generic conversion theorems* with the re-enabling facts as hypotheses (`V`, `T1`, `T2`, `A1`–`A3`,
   `H1`) and the scheduling base `D`, with local copies of Lantana's trace definitions to be bridged later.
7. *The safety side conditions* in the existing Iris proofs: the invariants `ResvLoc` and `NoBusyReset`,
   extracted by strengthening the closed safety theorem (`E-state`); the per-thread conditions `OneGranule`
   and `WinBounded`, proved at the memory and window-opening rules and extracted through the derived
   machine (`E-thread`); the DMA-buffer invariant of R3 S-D alongside.  The content pins of the statements
   that quantify over the state interpretation move.  This is where the hard side conditions become
   program-proof burdens; all of it is safety and can start now, before any Lantana integration.
8. Unchanged: R4 I0; R3 S-B and S-C (the ticket lock; R3-D1/D2); R2 B3 (site labels) is optional.

**Phase 2, integration on the upgraded Lantana.**

9. R4 I1 (the dependency) and R4 I2 (the base-logic switch), with the obligation ledger in the state
   interpretation as planned; the side conditions of task 7 are already extracted and need no Lantana.
10. `H2` and the xv6 conversion theorem `C`: `XV6Fair ⊢ StableForms`, every side condition discharged.  R3
    S-A: the specification in the cut-tolerant form.

**Phase 3, the targets.**  R4 I3 and I4, then the targets in the README's order, from the console device and
the boot banner to the shell, proved under `FairSched₀ ∧ StableForms`, with the full theorem under
`◇□ powerOn` as the corollary.  Later, if a theorem over arbitrary programs is wanted: the watch model and
fused atomic instructions (N-D3).

## 7. Rules

- Every piece of liveness work is recorded in this directory, with a pointer when its code must
  compile elsewhere (`ghost-toy.md` is the first); a decision to build outside xv6iris-lean is stated to
  the owner before the first commit (lesson of 2026-10-29).
- Work in a worktree: `/work/bin/wt-new xv6iris-lean <lane> lean-lantana`, then `EnterWorktree` with
  the path; the owner merges into `lean-lantana`; never push.  Lantana work in a worktree of
  `/work/lantana`; `lake build --wfail`, `lake test`, `lake lint`.
- The machine-model policy governs every change to the model and to MachCSL's semantics: tiers, who
  decides, a register row in the same commit.  A change to a trusted definition re-baselines the content
  pin (`tools/ci/tcb.sh --update`) in the same commit, with the diff read line by line.
- `LEAN_NUM_THREADS=8`; subagents 4 each, at most three; never two lake builds in one tree.  Report every
  `sorry` and any new axiom.  Commits end with the Co-Authored-By line the session is given.
- Write for a person: `../WRITING.md`.  Lead with the result; one idea per sentence; name assumptions in
  words; no notation telegraph; no bold-label bullets; no closing summary.

## 8. Lessons from this planning period

- Say which half of the machine a change touches.  "The machine model" means the Sail part; the
  reservation drop changed MachCSL's semantics, not the model.
- Fairness assumptions are about the environment; completing an issued memory access is the hardware's
  job and is assumed, while issuing it is the program's job and is proved.  Keep that line sharp.
- A fairness hypothesis is honest only if it excludes no finite behaviour.  Subaction fairness gives
  that for free; anything stated over auxiliary data or with intermittent enabling conditions must earn
  it with a lemma.
- Asymptotic assumptions give no bounds.  Any property that needs "enough steps before the next cut"
  needs either eventually-stable power or bounded fairness for every assumption at once.
- Verify every count, name and line against the code before writing it down; three independent audits
  of other lanes each found a slip introduced by the previous round of record fixes.
