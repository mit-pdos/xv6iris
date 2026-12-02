# Task P0: the power thread on the crash registry, the design

The power thread's rule and adequacy can be stated on the crash registry with one registry per
era, and the statements typecheck in `toy/MachCSL/PowerSpec.lean`.  Of the integrator's seven
points, five hold as proposed or with small refinements; two need a correction.  The client's
group cannot be a field of the fixed record, because a group's `Spec` is read through the state
interpretation, which is built from that record: it becomes a second class over the record.  The
outer half of the record of an era's members does not need an invariant of its own: the state
interpretation holds it, tied exactly to the pool.  One addition is needed for the liveness items
later: the base keeps an "always" formula whose content holds the current era's registry, and
the power-on and the cut switch it.

Written on 2026-12-02 by the prover of task P0 (Claude, Opus 5.5), on branch
`agent/sub-agent-a5ca39fea58ad3176`, after the merge of the base so far
(`agent/sub-agent-a913cecf043fb288a`).  `cd toy && LEAN_NUM_THREADS=4 lake build
+MachCSL.PowerSpec` is green (493 jobs).  No `sorry`, `admit`, axiom, `native_decide` or
`set_option` is in the file.  Five small lemmas are proved, two of them by `rfl`, and one check:
`powerRule_of_on_cut` derives the power thread's rule from the power-on and the cut by Löb
induction.  `#print axioms` of the check shows `propext`, `Classical.choice`, `Quot.sound`.

Terms.  An *era* is the time from a power-on to the next cut; its threads share a generation.
A *promise* is an obligation with an until, made through the crash registry.  A *group* is the
set of threads one step crashes together; its *members* are the threads whose nodes its
registry holds; its *link* is a resource that ties the registered promises to the state.  The
*killer* is the power thread, whose cut crashes the group.  A *stand-in* is a definition of this
file under a primed name that replaces a definition of a file of the base this task may not
edit.

## How the file is built

The file restates the parts of the base that change, under primed names, and makes its own
state interpretation `instStateInterp'` the local instance.  So every weakest precondition and
every guarantee in the file is read at the new state interpretation; a `#print` with explicit
instances confirms it for `wpPower'` and `guar_genDead_dead`.  The device thread's weakest
precondition is a placeholder of the planned shape (`devWPAt'`, `wpDevAt'`, `wpDev'`), which
the proof task binds to task C2c's `wpDevAt` with the new certificate.  The file imports neither
Iris-Lean's weakest precondition nor `MachCSL.WpDev`, `MachCSL.Power` or `MachCSL.Adequacy`;
the helpers of `Power.lean` it needs are restated (`regCellsNoPins'`, `memCells'`,
`powerYield'`, `powerBootRes'`).

## The seven points

1. **Corrected.**  The client's group cannot be a slot of `MachFixedGS`.  `CrashRegistry.Spec`
   takes the state interpretation as an instance, because its two guarantees `⊨ₜ` read the
   history, whose last entry is the state interpretation; and MachCSL's state interpretation is
   built from `MachFixedGS`.  The nearest design is a second class over the fixed record,
   `MachGroupGS`: the type of the client's tags with the two cameras that depend on it, the
   readings, the layers, the link, and two laws (the link guarantees its reading; `genDead g`
   guarantees every goal of generation `g`).  The ambient `MachGS` carries it as a second
   instance field.  The base fixes the rest of `eraSpec g`: the namespace `eraGroupN g`, the
   dead state `genDead g` and its reading "the generation is past `g`".  The readings are a
   structure of their own (`EraReadings`), free of ghost state, so that adequacy's trace
   specification can name them.
2. **Confirmed, with one condition.**  The era's registry's names are a field of the era's
   names (`EraGS'.regNames`), and the certificate holds the registry (`genCertAt'`).  The
   condition: `MachGS` must carry `MachGroupGS`, whose laws need the state interpretation, which
   today sits 1,200 lines below `MachGS` in `Resources.lean`.  `MachGS` and its six ambient
   definitions move below the state interpretation.  The certificate comes in two parts: the
   power-on hands the first part (`genCertAt0'`) with the boot resources, and the whole only
   after the registry is registered.
3. **Corrected.**  No invariant of the members and no mirror are needed.  The state
   interpretation holds the outer half of the record of the members directly, at the list of
   the current generation's threads in the pool (`eraGroupInterp`, `eraThreads`).  Every change
   of membership is a step, and a step holds the state interpretation: a fork adds the thread
   with `member_add`, and the cut hands the half to `crash_open`.  No thread of MachCSL ends, so
   nothing else changes the membership.  The dead branch is not needed either: after the cut the
   state interpretation at the power off holds no half.  The state interpretation also gains a
   pure fact, that no thread is of a later generation than the state's (`PoolGens`), which gives
   at a power-on that the members are exactly the forked threads.
4. **Confirmed, with four refinements.**  The power-on is one step on the late lifting lemma and
   does what the point says.  First, the forked threads' ids are `n + k`, with `n` the pool's
   length, which is not fixed.  Second, the order is forced by the late lemma: the state
   interpretation is returned before the model update, so `CrashRegistry.alloc` runs in the
   update that returns it (the outer half of members goes there), and the client's promises
   and `register` run in the model update after.  Third, the client's first part runs at
   `⊤ \ ↑erasN`, because the eras' always formula stays open until the new registry exists.
   Fourth, the power thread needs a pin of the state for the cut, so the base gains a power
   mirror (`powerVar'`), half in the state interpretation and a quarter with the power thread.
5. **Confirmed.**  The cut is `crash_open` before the step and `crash_close_si` after it, with
   `genDead g` meeting every goal (`guar_genDead_eraSpec`).  The registry and the era come from
   the power thread's certificate, the outer half of members from the state interpretation, and
   the power mirror says they are the current era's.  `crash_open` runs at `⊤ \ ↑erasN`
   (`eraGroupN_subset_diff_erasN`).
6. **Confirmed.**  The hooks stay with their statements: the trace hook (`TraceHook'`), the
   crash predicate's projection and the custody swap, the trace slot's return path, the
   user-boundary hooks (`PowerHooks'`).  Only the swap changes, from `EraGS` to `EraGS'`.  The
   boot hook (`BootHook'`) gains its second half, the client's first promises.
7. **Confirmed, with an addition.**  Adequacy is one theorem from
   `lwp_adequacy_temporal_notStuck_si_late` (`PowerAdequacy`).  The client builds its records
   over the allocation's instances (`MachFixedGS.withLantana`, as the main tree's `withInv`).
   The core builds the ledger of `[Expr.power]` from the power thread's empty bill and the
   counts, and allocates the eras' always formula.  The client's global formula is handed that
   formula and the power thread's quarter of the mirror.

The addition, the eras' always formula (`erasAlways`).  A liveness item reads, at every position,
the registry of the era current there (`leadsTo_of_groups`, with "the power is off" as the escape
and "the generation is `g`" as the condition).  That needs a formula whose content switches at
the power events, which ToyMach keeps in its client (`toyContent`).  In MachCSL the power
thread's rule is the base's, so the client cannot open its formula around the power step.  The
base keeps it: the content is a quarter of the power mirror and, while the power is on, the
current era's names and registry record.  Its reading is `erasReading Rd`, free of ghost state.

## The statements

| name | what it states |
|---|---|
| `PowerOnRule` | the power-on, one step: from the eras' formula, the trace and crash invariants, the power thread's quarter of the mirror at `(g, off)`, and a continuation under the step's later that, at each power-on, makes the first promises at `⊤ \ ↑erasN` and, given the certificate, owes the forked threads' weakest preconditions and the power thread's next |
| `PowerCutRule` | the cut, one step: from the eras' formula, the trace invariant, the current era's certificate, the quarter of the mirror at `(g, on)`, and a continuation under the step's later that gets the mirror at `(g + 1, off)` and `genDead g` |
| `PowerRule` | the power thread's rule, the loop: the hooks, the trace hook and the boot hook give the power thread's weakest precondition from the quarter of the mirror at `(g, off)`; it replaces `wp_power` |
| `powerRule_of_on_cut` | proved: `PowerOnRule → PowerCutRule → PowerRule` |
| `DevForkRule` | the forking device step, a base lemma of its own: a device at a `fork t` steps, the base adds the new thread to the group, and the caller gets the new thread's children's record and owes its own and the new thread's weakest preconditions |
| `PowerAdequacy` | adequacy: on every run that satisfies `Fairness.Hyps`, the client's trace specification and "no thread is ever stuck", from the client's records and `adeqBirth'` |

The definitions they rest on: `EraGS'`, `MachFixedGS'`, `eraRegistered'`, `powerInterp'`,
`powerVar'`, `eraThreads`, `PoolGens`, `eraGroupInterp`, `instStateInterp'`; `EraReadings`,
`MachGroupGS`, `eraSpec`; `erasReading`, `erasContent`, `erasAlways`; `genCertAt0'`,
`genCertAt'`, `hartWPAt'`, `devWPAt'`, `wpPower'`, `genCert'`, `wpHartAt'`, `wpDevAt'`,
`wpDev'`; `powerBootRes'`, `forkedRecs`, `forkedWPs`; `TraceHook'`, `PowerHooks'`, `BootHook'`;
`adeqBirth'`.  Each has a docstring that says what it is and what it replaces.

Judgment, on provability.  I traced each statement's proof through the Lantana lemmas it needs
and found no gap; the docstrings of the five rules say the order.  The places I am least sure of
are in "Risks" below.  The contents opened before a power step (the eras' formula, the crash
predicate) come out after the step's later, with no later commuting past an existential, which
the transfinite indices forbid.

## The changes to the replaced files

| file | change |
|---|---|
| `Resources.lean` | `EraGS` gains `regNames : CrashRegistry.Names`; `MachGS` gains the field too, and `MachGS.era` includes it |
| `Resources.lean` | `MachGpreS` and `MachFixedGS` gain a camera `GhostVarG GF (List CrashRegistry.Member)` and the power mirror's camera `GhostVarG GF (Nat × Bool)` with its name; the era registry's camera follows `EraGS` |
| `Resources.lean` | the state interpretation gains the conjunct `eraGroupInterp g tp`; `stateInterp_eq` follows |
| `Resources.lean` | new, after the state interpretation: `EraReadings`, `MachGroupGS`, the `CrashRegistryG` instance, `eraGroupN`, `eraSpec`, `guar_genDead_dead`, `erasN`, `erasAlways`; `genCertAt` gains the registry, and `genCert` follows |
| `Resources.lean` | `MachGS` carries `[group : MachGroupGS GF]`, so it and its six ambient definitions (`MachGS.mem`, `MachGS.era`, `regName`, `genId`, `regPointsTo`, `regInterp`) move below the class; no statement of a linked file changes |
| `Wp.lean` | `lwp_hart_step`, `wp_dead`, `wpHartAt_lift_gen` frame the new conjunct: a hart's step keeps `eraThreads` and `PoolGens`.  Statements unchanged; `wpHartAt` keeps its text, with the new `genCert` |
| `Bills.lean`, `HartCustody.lean` | the model updates and custody lemmas frame the new conjunct; statements unchanged |
| `WpDev.lean` (task C2c, in flight) | `wpDevAt_lift_gen` excludes a program at a fork and hands its caller no forked node; the fork is `DevForkRule`, a base lemma of its own; the dead rules frame the new conjunct |
| `Power.lean` | replaced: `PowerOnRule`, `PowerCutRule`, `PowerRule` in place of `wp_power`; `powerBootRes` with `genCertAt0'`; `MachGS.ofEra` copies the registry's names and the group instance |
| `Adequacy.lean` | replaced: `PowerAdequacy` in place of `powerAdequacyCore`; stage 2 builds the record with the new cameras and the client's group |

`Ledger.lean` does not change.

## What the toy's client supplies

For item 1 of the toy's theorem, no promise at all:

- a `MachGroupGS` with the tag type `Empty`: readings and layers by `nomatch`, the link's
  reading `TrSpec.true`, the link `True`; `guar_link` by `guar_true`; `guar_genDead` by
  `nomatch`.  The toy's world holds the two registry cameras at `Empty`;
- the boot hook: task T1d's boot client, with the opened registry given back at no tag and the
  link `True`; the children's records dropped; each forked thread's empty bill paired with its
  weakest precondition at the empty bill, from the uniform forms;
- T1d's slots (trace predicate, crash predicate, mirror, sync slots) and their hooks, unchanged;
- adequacy at the trace specification `TrSpec.true` and the global formula `True`, with the
  power thread's weakest precondition from `PowerRule`.

Later, for the three kinds of promise of items 3 to 5:

- the tags: the primary's promise that the flag is stored, at layer 0; each secondary's promise
  that it is past the spin, at layer 1, because it waits on the first; the first UART root's
  standing promise of one more byte sent, at layer 0, discharged and made anew at each send.
  Each goal reads "... or generation `g` is over", which `genDead g` guarantees;
- the link: each secondary is past the spin or its promise is registered; while the era is
  live, a standing promise of the UART is registered at a bound of the bytes sent, not the exact
  count (`lantana-machine/FINDINGS.md` §4.2);
- the boot hook makes the nine promises under the forked threads, with `forkedRecs`;
- the global formula is `erasAlways`, read as `□ₛ erasReading Rd`; the items follow on traces
  by `eventually_of_spec` and `leadsTo_of_groups`, then
  `Era.leadsTo_or_powerOff_of_leadsTo_or_gen_lt`.

Item 2, the events well formed in every era, does not use the registry.  It needs a formula on
the events that holds at every position.  Today the client's trace predicate is an invariant,
which no guarantee reads; making `obsInv` an "always" formula with the client's reading is one
way, and is stage M3's question.

## Risks, in order

1. Task C2c, now running, builds `wpDevAt_lift_gen` so that it hands the forked threads' nodes
   to its caller.  Under this design the base gives a forked node to the registry, inside a
   fork lemma of its own, and the general lemma excludes a fork.  If C2c lands as it is, its
   device lemma changes again.
2. `MachGS` must carry the group class, which needs the state interpretation.  The reorder of
   `Resources.lean` is small (six ambient definitions), but every linked file states its rules
   at `[MachGS GF]`, so a mistake there breaks hundreds of modules at once.
3. The new conjunct of the state interpretation must be framed by every base lemma, which needs
   a lemma that a step of a hart or of a device that forks nothing keeps `eraThreads` and
   `PoolGens`, and one that a fork appends exactly the new id.  Not proved here.
4. The guarantee of the eras' formula, `erasContent ⊨ₜ erasReading`, combines a state fact
   from the power mirror's agreement with the registry's "always" guarantee, under `∨ₛ` and
   `∃`.  ToyMach's `guar_toyContent` is the model; MachCSL has not proved one yet.
5. The client's first promises run at `⊤ \ ↑erasN`, and a client formula of its own that must
   switch at a power event (item 2's, if it is an "always" formula) has no hook around the
   power step.  The boot hook would need a first part before the step, as ToyMach's power-on
   has.
6. The stand-ins can only be read, not used: the proof task must change the base files first
   and then prove the statements there, with the primes removed.
