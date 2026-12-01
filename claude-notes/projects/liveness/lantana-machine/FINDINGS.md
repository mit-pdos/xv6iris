# Findings of the toy machine

The toy's theorem is proved end to end on Lantana, with every row of the plan's feature table
used by the proof.  Every abstraction layer the plan asked about is worth keeping.  One layer
was added that the plan did not foresee: the fuel that pays a thread's bill sits in the
state interpretation, in proportion to the rank of the thread's remaining program.

Written at the lane's end (2026-11-30) from `FINDINGS-draft.md`, which has the evidence in
more detail, and from the provers' reports in `LOG.md`.  The toy is `Lantana/ToyMach/` (8400
lines in 26 files), described in `docs/toymach.md`.  The theorem is `toy_theorem` with
`toy_corollary` (`Lantana/ToyMach/Liveness.lean`).

## 1. The verdict on each layer

| layer | verdict | evidence |
|---|---|---|
| The declaration of thread-owned assumptions (T3) | keep | Every base lemma takes its counts as `Fair.countsOn (owner = i) c` and proves no fact about grants.  `GrantsOnly` appears in one toy file, where it is derived once from the declaration. |
| The extra shapes of lifting lemma (T2) | keep; one was extended | A hart and the device use `lwp_lift_step_or_crashed_later_owned`.  The power-on, the cut and the device's pop use `lwp_lift_step_gen_si_late_owned`, whose tail became a model update across the mask during the lane.  The general lemma alone would have every base lemma redo the bill's presentation. |
| The ledger in the state interpretation | keep for the bills and their fuel; the counts moved out | The rules for single instructions name no bill, node or count.  A thread must know a count exactly to turn a refused attempt into a credit, so a forked thread's counts are in its weakest precondition. |
| "The rank pays": fuel in the ledger at the rank of the remaining program | keep | The rules for instructions that move on do not mention fuel.  Cost: one term in a hart's ledger entry, two short lemmas, a three-line proof per rule.  The real cost is the reserve: a step that does not move on (a jump, a blocked store, a device's step) is paid before its credit arrives. |
| The rules for single instructions | keep, in two forms | The programs' proofs use them and unfold no weakest precondition, ledger or mirror.  The form that takes a mirror from an invariant under the step's later (`_acc`) is needed because the machine has no values, hence no atomicity rule. |
| The crash registry as a library (T4) | keep | Two clients.  The toy's cut applies two lemmas and does no mask reasoning (168 lines).  The test `LantanaTest/CrashGroup/` is 1685 lines for two workers, nested promises and members that leave, against 1595 for the hand-written test with one worker; the library replaces about 300 lines of invariant and inlined discharge, and the killer's proof is half as long.  Safer: no client invariant holds an obligation, and the crash needs no credit.  The library is 1900 lines. |
| The statement forms (T5) | keep | The theorem is one application of `toy_adequacy` to one formula; each item follows from its reading on traces without unfolding the logic.  Item 3 is read under `◇` in MachCSL's shape.  Items 4 and 5 are leads-to with a crash disjunct; the corollary is the plain form when crashes stop. |

## 2. The feature table

Every row is used by `toy_theorem` or `toy_corollary`.

| feature | where |
|---|---|
| events in a safety property, across eras | item 2, `eventsWellFormed` |
| a state fact as an "always" property, read under `◇` | item 3, `resvContent_fact` |
| several declared assumptions, three families, one infinite | `ToyMach/Fairness.lean`; all three are used below |
| threads that consume different assumptions | the secondary (`visible i 1`), the primary (`progress i`), the device (`arm i`) |
| one thread that waits on an obligation and then on a fairness witness | the secondary: `spin_wait_flagStored`, then `spin_wait_inv` |
| a refused attempt that pays a credit | a stale load, a blocked store, an arm not taken; each refills fuel through its witness's package |
| a crash of threads that hold obligations, counts and witnesses | `wpPower_cut_era`, at any step of the era |
| obligations created during an era and all discharged at the crash, through the registry | the device's promise is made anew at every pop; the cut discharges whatever is registered |
| threads forked after a crash, with their nodes and their share of the counts | `wpPower_on_era`, every era |
| a liveness property triggered unboundedly often, in the era form | items 4 and 5 |
| the plain form when crashes stop | `toy_corollary` |
| safety and liveness from one premise | `toy_start`, one `toy_adequacy` |
| base lemmas, with the rules above them free of node pieces and of counts | `BaseLemmas.lean`, `Rules.lean` |

One row changed its meaning.  The plan had "five base lemmas".  The toy has a live and a dead
lemma for a hart and for the device, and for the power thread a power-on and a cut that are
stated on the registry, in a file of their own.

## 3. What MachCSL should copy

1. **The placement of state.**  A thread's bill and the fuel for its rank: the ledger.  A
   thread's record of its bill, its counts, its reserve: its weakest precondition.  The nodes
   of an era's threads and its pending promises: the era's registry.  The other halves of the
   mirrors: invariants of the proof, and "always" formulas where a trace property reads them.
2. **One registry per era, started in the model update after the power-on's step.**  The
   power thread makes every promise that must be pending from the era's first moment, under
   the threads it forks.  A model update has custody of the state interpretation, so it can
   change another thread's bill in the ledger (`bill_obl_new`).
3. **Goals of the form "the goal, or this generation is over".**  A member discharges with a
   resource that outlives its era, and a guarantee must hold wherever its resource is owned.
   The form "or the power is off" of `EraLive` follows on runs from one fact of the machine:
   a generation ends only by a cut.
4. **Response properties without an obligation per trigger.**  A promise is pending whenever
   the trigger can hold, the registry's link says so, and the promise's until gives the goal.
   A promise that must hold again and again is discharged and made anew in one update, with
   new fuel.  `docs/adequacy.md` §7 is the pattern.
5. **The readings apart from the resources.**  State the era's readings first, free of ghost
   state; adequacy needs them before any ghost state exists.
6. **The cut's shape.**  `crash_open` before the step, `crash_close_si` on the whole tail of
   the late lifting lemma, with the machine's own closing inside.  `CHECKPOINT-M5.md` has the
   order.

## 4. What MachCSL should avoid

1. **A goal that speaks of the live era alone.**  "The flag is stored, or the power is off"
   cannot be guaranteed by a snapshot, which is still owned in the next era.
2. **A link that is too exact.**  The toy's link names the exact number of bytes emitted.
   That forced the registry's tags to change in the device's pop step itself, and a new rule
   for that step on the late lifting lemma (180 lines).  A link that names a bound would have
   let the device change the tags between steps.  Judgment: decide what the link must say
   from the trace-level proof first.
3. **Promises made by a thread at its first step.**  The link is then false between the fork
   and that step.
4. **Client lemmas that are generic in the temporal interpretation.**  The registry's model
   updates are at the global interpretation.  Keep the lemmas that use it in files of their
   own.
5. **An obligation under another thread's node during the run.**  The other thread's weakest
   precondition holds its bill record.  The toy's item 5 was redesigned to avoid it: the
   device owes one standing promise, and the per-byte property is an induction on traces.

## 5. What Lantana gained from the toy

Beyond the plan's list: the custody rule between steps, with a second mask; the late lifting
lemma's model update across the mask; four adequacy forms that ask for the state
interpretation late; two lemmas on laters that open a content that is not timeless without a
credit; rules for an until taken apart into its share and its persistent part; two rules of
leads-to; lemmas on fuel over sets of obligations.  `HANDBACK-integrator.md` lists them with
their names.

## 6. What is left open

- `Cfg.NotStuck` is defined in a module of the program logic, so the statement of "no thread
  is stuck" imports the logic, though it mentions none of it.
- The closed world of a language repeats two definitions (`TrPredF`, the contractive functor
  of a ghost variable) in HeapLang's examples, the toy and two tests.  They belong beside
  `TemporalGpreS`.
- The proof mode does not see through the fields of a concrete `Spec`; each client writes one
  `rfl` lemma per field it uses.
- The optional stage S5 of the plan (the tick, a forked device task) is not built.
