# Lane `lantana-machine`: hand-back to the integrator session

Lantana now has what a machine-level proof of xv6 needs from it.  Runs carry events.  Proofs
written against Iris-Lean's rules work.  A thread owns its fairness assumptions.  A crash
registry lets one step crash a group of threads that hold obligations.  The statement forms
of xv6's theorem exist.  A toy machine with MachCSL's kinds of thread is verified end to end
on all of it: three safety items and two liveness items in the form of `EraLive`, from one
application of adequacy.

Written on 2026-11-30 by the lane's session (Claude, Fable 5.2, as integrator over Opus 5.5
prover subagents).  It covers what is on `agent/machine` in `/work/wt/lantana-machine`:
36 merges, 197 files changed, +24270 −2148 against `fairness` at `d39eb27`.  `fairness` is
untouched and nothing is pushed; the merge waits for the owner's word.  Lean names are
relative to `Lantana/` unless a path starts with `MachCSL/`.  Re-verify any name you rely on
with a search: the names here are as built at the lane's tip.

The gate on the tip is green: `lake build --wfail`, `lake test`, `scripts/audit.sh`,
`scripts/check-imports.sh`, `scripts/naming/lint.sh`.  There is no `sorry`, no `admit`, no new
axiom and no `native_decide`.  `LOG.md` has every merge with its gate.

One option that disables a check was added, and the owner has not ruled on it:
`set_option synthInstance.checkSynthOrder false in` on the instance `intoAcc_cinv`
(`BaseLogic/CInvariants.lean`), which lets `iinv` open a cancelable invariant.  It copies
the instance `intoAcc_inv` for plain invariants (`BaseLogic/Invariants.lean`), which has
carried the same option since before the lane: the mask `E` is free in the instance's head.
Judgment: keep it; without it `iinv` does not work on cancelable invariants.

Documents to read, in Lantana's `docs/`: `toymach.md` (the toy, with the theorem in §4),
`crash-registry.md` (the registry), `adequacy.md` §7 (the pattern for response properties),
`program-logic.md` §3 (the lifting lemmas and custody), `fairness.md` (owned assumptions).
Beside this file: `FINDINGS.md` (the verdict on each layer, what to copy and to avoid),
`CHECKPOINT-M5.md` (the cut), `OWNER-QUEUE.md` (what waits for the owner).

## 1. The plan's tasks against what was built

| task | state | where |
|---|---|---|
| T0 one directory per language | done | `99b9bad` |
| T1 events in the trace | done, with the sweep of every example and test | §2 |
| T2 proofs written against Iris-Lean | done, with shapes the plan did not list | §3 |
| T3 thread-owned assumptions | done | §4 |
| T4 the crash registry | done: a library, unit tests, an end-to-end test, the toy's cut | §5 |
| T5 statement forms | done, items 1 to 5 | §6 |
| T6 the toy | done, stages S1 to S4; the optional stage S5 is not built | §7 |

## 2. Events: what a language supplies

A run is a trace of `EventCfg Expr State Event := Cfg Expr State × List Event`: each position
records the events of the step that reached it, and `Trace.events` is the events so far.
`TraceStep` is indexed by the events of the step.  The state interpretation receives them:

```lean
class StateInterp (Expr State : Type) (Event : outParam Type) (GF : BundledGFunctors) where
  stateInterp : State → List Event → ThreadPool Expr → IProp GF
```

A lifting lemma hands `stateInterp σ es tp` and asks `stateInterp σ' (es ++ es') tp'` for a
step that emits `es'`.  The atoms `TrSpec.stateEvents φ` and `TrSpec.state φ` read the state,
the events so far and the pool; their rules are `guar_stateEvents` and `guar_state`, and
under `◇` `guar_stateEvents_except0` and `guar_state_except0`.  The declared fairness
assumptions stay over configurations: adequacy asks
`Fairness.Assumptions.hold (τ.map EventCfg.cfg)`.

What MachCSL supplies: its `Language` instance with its observations as `Event`; a state
interpretation that mirrors the events so far if a property speaks of them.  The toy mirrors
them with a ghost variable in halves (`eventsVar`), the other half in a global "always"
formula, and mirrors the bytes of the open era as a monotone list (`outVar`, `outSnap`).

## 3. Proofs written against Iris-Lean

- **Credits.**  Lantana's credits are instances of Iris-Lean's credit classes, so `£ n`,
  `lc_fupd_elim_later` and the proof mode's credit handling work on `IProp GF`.  Lantana's
  three duplicate lemmas are deleted.
- **Cancelable invariants**: `Lantana.CancelableInvariant`, with Iris-Lean's statements.
- **Lifting shapes.**  With transfinite step indices a later does not distribute over `∗` or
  `∃`, so the bill is presented per step, before the step's later.  The shapes:
  `lwp_lift_step_gen_si_late` (the bill, the witnesses and the counts after the step is known;
  the state interpretation asked back late; the weakest preconditions under a model update
  that restores the mask), `lwp_lift_step_gen_later` and `lwp_lift_step_later` (Iris-Lean's
  `wp_lift_step`: a later and `£ 1`), `lwp_lift_step_or_crashed_later` (a thread that learns
  at the step whether it is crashed), each with an `_owned` form (§4).
- **Custody.**  Between steps the state interpretation is not at hand.
  `lwp_stateInterp_mupd_gen` hands it, in front of an `lWP`, to a base model update, with the
  fact that the thread runs its expression.  `mupd_of_stateInterp` does the same inside any
  model update, at a state and a pool the proof does not know.  The forest operations have
  base forms `…_mupdBase` to run there.
- **Adequacy with a ledger.**  The forms `lwp_adequacy_…_si_late` hand the initial credits,
  bills and counts before they ask for the state interpretation.
- **Two lemmas on laters** (`BaseLogic/LaterPersistent.lean`): a persistent conjunct comes
  out from under a later; an existential whose timeless part yields a persistent snapshot
  opens under `◇`.  With them a content that is not timeless opens without a credit.

## 4. Thread-owned assumptions

`Fairness.OwnedActions Idx Expr State` declares, for each assumption, its owner thread and its
action, with the fact that only the owner's steps grant it.  The lifting lemmas `…_owned`
take `Fair.countsOn S c` for any part `S` that contains the owned and enabled assumptions and
ask no fact about grants.  The counts come back as `fun f => c f + (move … f).grants`.

A thread that waits holds its counts exactly, in its weakest precondition, and allocates a
witness at its count (`Fair.wit_alloc_of_countsOn`).  A refused attempt then gives a credit
(`Fair.countsOn_outcome_drop`), which pays out the witness's package (`Fair.fuels_decr`).

## 5. The crash registry

`Trace/CrashRegistry/` (1900 lines): `Basic.lean`, `Operations.lean`, `Crash.lean`,
`Traces.lean`.  `docs/crash-registry.md` describes it.  In short:

- A *group* is the threads one step crashes together.  Its readings (`Readings`: `left`,
  `goal`, `linkSpec`, `deadSpec`) are trace formulas free of ghost state; its `Spec` extends
  them with the namespace, the layers, the link and the dead state with their guarantees.
- `registry S γ` is an "always" formula.  While the group is live it holds the members'
  nodes and, for each promise, the registry's half of the assignment, the children, the layer
  and the persistent part of the until.  It opens without a credit (`registry_acc`).
- A member makes a promise around `Obl.new` (`promise_create`, `promise_create_true`), reads
  its left side (`promise_acc`), discharges it (`promise_discharge_drop`,
  `promise_discharge`, `promise_discharge_mupd`), moves it (`promise_move`).  Members are
  added and ended with the holder's half of their exact record (`member_add`, `member_end`).
- The killer's step: `crash_open` before the step (or once the step is known to crash),
  `crash_close_si` on the whole tail of `lwp_lift_step_gen_si_late_owned`, or `crash_close`
  on the tail's model update.  It needs the killer's fact `X` with
  `∀ t, ⊢ X ⊨ₜ S.goal t`, the persistent dead state, and that every thread the step crashes
  is a member.  No credit is spent.
- On traces: `eventually_of_spec` (one group, one position) and `leadsTo_of_groups` (groups
  that succeed one another), stated on `Readings`.

Lantana also gained the rules for an until taken apart into its share and its persistent
part (`Trace/TemporalFormulaRules.lean`, "The share and the persistent part";
`docs/adequacy.md` §4.4).

Three rules of the library that a client must know:

1. The crash drops the left sides of the promises.  What must survive a crash belongs in an
   invariant that outlives the group.
2. The record of the members is exact.  A group with fixed members keeps the outer half with
   the killer; a group whose members come and go keeps it in an invariant with a branch for
   the dead group (`LantanaTest/CrashGroup/Group.lean`, `memInv`).
3. The registry's model updates are at the global temporal interpretation
   (`regTemporalInterp`).  A client lemma that uses the registry must not be generic in
   `[TemporalInterp …]`.

## 6. Statement forms

- On traces (`Temporal/LeadsTo.lean`): `P ⇝ₜ Q := □ₜ (P →ₜ ◇ₜ Q)`, its transitivity and
  weakening; `leadsTo_or_trans` for the form with a crash disjunct; `leadsTo_and_always`;
  `eventually_leadsTo_of_leadsTo_or` and its form for a family,
  `eventually_forall_leadsTo_of_forall_leadsTo_or`, which give the plain form from one
  position on when crashes stop.
- State and event atoms read their predicate under `◇`: a fact of MachCSL's shape,
  `interp ∗ ▷ P ⊢ ◇ ⌜φ⌝`, gives the guarantee of an "always" formula with content `P` by
  `guar_state_except0`.
- `guar_imp_state` and `guar_imp_stateEvents`: an implication whose antecedent is an atom.
- `lwp_adequacy_temporal_notStuck` and its `_si_late` form: the temporal property and "no
  thread is ever stuck" from one premise, for a language without values.
- The worked pattern for "whenever triggered, eventually the goal or the crash", with
  unboundedly many triggers: `docs/adequacy.md` §7.

## 7. The toy, and what MachCSL does the same way

`docs/toymach.md` describes the toy; `FINDINGS.md` §3 and §4 say what to copy and to avoid.
The theorem:

```lean
theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ
```

with `toy_theorem_of_strongFair` and `toy_corollary` (`ToyMach/Liveness.lean`).

**What MachCSL supplies, by analogy with the toy's files.**

| MachCSL supplies | the toy's version |
|---|---|
| the trace properties, over the language only | `Spec.lean`, `SpecNoStuck.lean`, `SpecBytes.lean` |
| the declared families with their owners, and the move of each kind of step | `Fairness.lean` |
| the ghost state; mirrors of the state in halves; a ledger with each thread's bill, its record and the fuel for its rank; the counts of the threads not yet forked | `Resources.lean` |
| a live and a dead base lemma for each kind of thread, at exact counts and a bill | `BaseLemmas.lean` (`wpHartAt_lift_gen`, `wpHartAt_of_eraOver`, and the device's) |
| the rules for single events, in an owned form and a form that takes a mirror from an invariant under the step's later | `Rules.lean`, `RulesAt.lean` |
| the era's group: tags, readings, link, dead state, guarantees | `EraRegistry.lean` (`eraReadings`, `eraSpec`) |
| the power-on, which starts the era's registry and makes its first promises | `wpPower_on_era`, `eraRegistry_start` |
| the cut | `wpPower_cut_era` (`EraCut.lean`) |
| facts of the machine's runs | `Runs.lean` |
| the closed world and one adequacy theorem | `World.lean` (`toy_adequacy`) |

**What each step must say.**

- A step of a live thread hands in the thread's counts and gets them back with the step's
  grants added.  It pays one unit of fuel for each obligation of the thread's bill.  The
  ledger pays when the step moves on to a program below; otherwise the thread pays a large
  unit per obligation (a hart) or one unit (the device) from its reserve.
- A step of a thread whose era is over takes the crashed branch: nothing is paid, and the
  bill comes back empty.
- The power-on gives the ledger the forked threads' bills, takes their counts out of it,
  returns the state interpretation, and then, in the model update of its tail, starts the
  registry and makes the first promises on the forked threads' bills (`bill_obl_new`).
- The cut opens the registry before its step and closes it dead in its tail, with
  "generation `g` is over" as the fact that meets every goal (`CHECKPOINT-M5.md` §4).

**Goals.**  An era-liveness goal reads "the goal, or generation `g` is over".  `EraLive`'s
form follows on runs: `leadsTo_or_powerOff_of_leadsTo_or_gen_lt` (`ToyMach/Runs.lean`).
MachCSL needs the same fact of its machine: a generation ends only by a cut.

## 8. Differences from the plan

1. **Counts.**  A forked thread's counts are in its weakest precondition, not in the ledger.
   A thread must know a count exactly to turn a refused attempt into a credit.
2. **Bills.**  A bill's record is the set of its obligations, without layers: `Layer` is in
   `Type 1` and Iris-Lean's ghost map wants its values in `Type`.  Fuel is stated with
   `Obl.fuels`, which hides each obligation's layer.
3. **The base lemmas.**  Not five.  A live and a dead lemma for a hart and for the device;
   the power thread's two lemmas are stated on the registry, in files of their own.
4. **The registry** (against R1 to R7 of the plan, all met):
   - the thread keeps its bill (R1) through a record, and the ledger holds the bill itself;
   - a member recovers its formula by holding the persistent part of its own until, not
     through saved propositions;
   - the cut needs no later credit;
   - the record of the members is exact, and leaving takes the holder's half;
   - the left sides are dropped at a crash (the owner's decision).
5. **Item 4's trigger** is "era `g` is live", which is weaker than the plan's "the power is
   on and the secondary is at its load", so the item is stronger.
6. **Item 5.**  No thread creates an obligation for a queued byte.  The device owes one
   standing promise, renewed at every pop, and the per-byte property is an induction on
   traces.
7. **Goals** read "or generation `g` is over"; "or the power is off" is derived on runs.
8. **Lantana got things the plan did not list**: the custody rules; the late lifting
   lemma's model update across the mask; the adequacy forms `…_si_late`; the two lemmas on
   laters; the until's rules on its two pieces; two rules of leads-to; `Obl.fuels_embed`,
   `Obl.fuels_large`, `Obl.fuels_singleton`; `Fair.countsOn_false`,
   `Fair.countsOn_outcome_drop`, `Fair.wit_alloc_of_countsOn`.
9. **The state and event atoms** have one reading, under `◇` (the owner's decision).
10. **Stage S5** (the tick, a forked device task) is not built.  It was optional.

## 9. Decisions of the owner, and decisions for the owner

`LOG.md` has each with its date.  The owner decided: T1's names and the layout; the registry
as a content predicate in an "always" formula, with tags and a link; the dead state as the
persistent "this generation is over"; the name `CrashRegistry`; the deletion of the duplicate
credit lemmas; the atoms read under `◇`; the toy's language; general untils in the registry
and members that end; left sides dropped at a crash.

Taken by the session, to confirm or reverse (`OWNER-QUEUE.md` §3, rows 8 to 16): the adequacy
forms `…_si_late`; the late lifting lemma's tail; the mirror of the open era's bytes; counts
in the weakest precondition; the exact record of the members; bills without layers; the first
promises made by the power thread; goals that read "or generation `g` is over"; the option on
the instance `intoAcc_cinv`.

## 10. What is not built, and loose ends

- Stage S5 of the toy.
- `Cfg.NotStuck` sits in a module of the program logic, so `SpecNoStuck.lean` imports it.
- `TrPredF` and the contractive functor of a ghost variable are repeated in each closed
  world (HeapLang's examples, the toy, two tests).  They belong beside `TemporalGpreS`.
- The proof mode does not see through the fields of a concrete `Spec`; a client writes a
  `rfl` lemma per field.
- The scratch branch `agent/sub-agent-aa12f6a5ce7bb7cf0` (the registry's prototype) is kept
  for the owner to delete.  It was never meant to be merged.

## 11. Build

Clean builds at 8 threads, on the same machine (`LOG.md` has both runs):

| | library (`lake build --wfail`) | tests (`lake test`) |
|---|---|---|
| baseline `d39eb27` | 56.8 s wall, 267 s CPU | 10.4 s wall |
| the lane's tip `d5b9b18` | 57.5 s wall, 333 s CPU, 425 jobs | 13.8 s wall, 77 s CPU |

The library's CPU time grew by a quarter for the registry (1900 lines) and the toy (8400
lines).  `Lantana.ToyMach` alone builds in 15.5 s wall at 4 threads.  The naming lint is the
slow step of the gate: four to five minutes.
