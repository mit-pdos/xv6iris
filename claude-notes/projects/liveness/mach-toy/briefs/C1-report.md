# Task C1: report

The hypothesis is confirmed.  With `Resources.lean` replaced and one new file of three names,
every linked module below `Wp.lean` builds in the overlay with no change: 59 modules build and
none fails.  Fourteen of them import `Resources.lean` and were re-checked against the new file;
the other 45 do not depend on it.  The brief's gate is green:

```
cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Ctx +MachCSL.SailFree +MachCSL.SailMem
Build completed successfully (468 jobs).
```

Written on 2026-12-01 by the prover of task C1 (Claude, Opus 5.5), on branch
`agent/sub-agent-adc967fa18140b7e1`.  The option that disables the instance order check
(`MachCSL/Resources.lean:472` in the main tree) is still needed; the section on it says why.
No `sorry`, `admit`, axiom or `native_decide` was added.

## The names in `LantanaNames.lean`

`toy/MachCSL/LantanaNames.lean` holds one line of Lean inside `namespace MachCSL`:

```lean
export Lantana (inv inv_acc inv_alloc)
```

| name | form | used by |
|---|---|---|
| `inv` | `export` | `Resources.lean` (`obsInv`, `crashInv`), `CrashPermInv.lean`, `WireInv.lean` |
| `inv_acc` | `export` | `Resources.lean` (the hart's trace permit), `CrashPermInv.lean` |
| `inv_alloc` | `export` | `CrashPermInv.lean`, `WireInv.lean` |

The export is the lightest form, and it is unambiguous.  The brief expected that an alias
might be ambiguous with Iris-Lean's declaration of the same name.  It is not, in Lean
v4.34.1.  When Lean resolves a plain name inside `namespace MachCSL`, it first looks for
`MachCSL.<name>` as a declaration or as an alias, and it consults the opened namespaces only if
that finds nothing (`Lean/ResolveName.lean` of the toolchain: `resolveQualifiedName` returns
the aliases of `ns ++ id`, and `resolveGlobalName` calls `resolveUsingNamespace` before
`resolveOpenDecls`).  An `export` inside `namespace MachCSL` creates exactly the alias
`MachCSL.<name>`.

A probe checked this with both libraries in scope.  It imported Iris-Lean's
`Iris.Instances.Lib.Invariants` beside `MachCSL.LantanaNames`, opened `Iris` inside
`namespace MachCSL`, and elaborated `inv`, `inv_acc` and `inv_alloc`: each resolved to
Lantana's declaration.  The same probe with `open Iris Lantana` outside `namespace MachCSL`
reported `Ambiguous term @inv` between `Lantana.inv` and `Iris.inv`.

In the overlay the question does not even arise below `Wp.lean`.  The environment of a file
that imports `MachCSL.WireInv`, `MachCSL.CrashPermInv` and `MachCSL.BigSepLib` contains no
`Iris.inv`, `Iris.InvGS_gen`, `Iris.uPred_fupd_instance`, `Iris.StateInterp` or
`Iris.IrisGS_gen`: Iris-Lean's invariants, fancy update and weakest precondition are not
imported at all.  The names in `LantanaNames.lean` are needed because the linked files open
only `Iris`, never `Lantana`.

Lantana's fancy update works as Iris-Lean's in the linked files.  `|={E}=>`, `£ 1`, `imod`,
`lc_fupd_elim_later` and the generic update lemmas elaborate against Lantana's instances.
The definitions of `wireInvAt`, `crashPermInv` and `obsInv` print with `Lantana.inv`.  The
proofs of `crashPerm_deposit`, `wireInvAt_alloc` and `bigSepL_fupd_thread` use
`Lantana.uPred_fupd_instance` through `Lantana.ModelGS.toInvGS`, and the first also uses
`Lantana.uPred_bi_lc`.

## The linked modules below `Wp.lean`

A module is below `Wp.lean` when its import lines do not reach `MachCSL.Wp`.  There are 61
such modules in the overlay: the replaced `Resources.lean`, the new `LantanaNames.lean`, and
59 linked ones.  One `lake build` of all 61 targets succeeded in 22 s of wall time at
`LEAN_NUM_THREADS=4`, with no warning.

"Re-checks" means that lake compiled the linked file again, against the new `Resources.lean`.
"Replayed" means that the module does not depend on `Resources.lean` and its copied build
output was still valid.  "First compiled" means that the module does not depend on
`Resources.lean` but had no build output in the overlay yet.

| module | imports `Resources` | result |
|---|---|---|
| `MachCSL.AdequacyDisk` | yes | re-checks, unchanged (1.2 s) |
| `MachCSL.ArchReset` | no | replayed |
| `MachCSL.BigSepLib` | yes | re-checks, unchanged (1.3 s) |
| `MachCSL.Boot` | yes | re-checks, unchanged (1.2 s) |
| `MachCSL.BootBoard` | no | replayed |
| `MachCSL.BootImage` | no | replayed |
| `MachCSL.BootPeel` | no | replayed |
| `MachCSL.BootRun` | no | replayed |
| `MachCSL.BvEnums` | yes | re-checks, unchanged (19 s) |
| `MachCSL.BvLemmas` | no | first compiled (1.0 s) |
| `MachCSL.ByteWordDefs` | no | first compiled (1.0 s) |
| `MachCSL.CrashPermInv` | yes | re-checks, unchanged (1.6 s) |
| `MachCSL.Ctx` | yes | re-checks, unchanged (1.0 s) |
| `MachCSL.CtxBoot` | yes | re-checks, unchanged (1.2 s) |
| `MachCSL.CtxKeyMint` | yes | re-checks, unchanged (1.4 s) |
| `MachCSL.CtxLaws` | yes | re-checks, unchanged (2.3 s) |
| `MachCSL.CtxX` | yes | re-checks, unchanged (1.3 s) |
| `MachCSL.DecInst` | no | replayed |
| `MachCSL.Dev.DevIds` | no | replayed |
| `MachCSL.Dev.DevLang` | no | replayed |
| `MachCSL.Dev.Fabric` | no | replayed |
| `MachCSL.Dev.Plic` | no | replayed |
| `MachCSL.Dev.Uart` | no | replayed |
| `MachCSL.Dev.Virtio` | no | replayed |
| `MachCSL.DiskImg` | no | replayed |
| `MachCSL.DiskOf` | no | replayed |
| `MachCSL.DiskPermit` | yes | re-checks, unchanged (1.4 s) |
| `MachCSL.FetchedDefs` | no | replayed |
| `MachCSL.FrameFilter` | no | replayed |
| `MachCSL.Hello` | no | first compiled (1.0 s) |
| `MachCSL.KApply` | no | first compiled (1.6 s) |
| `MachCSL.KMap` | yes | re-checks, unchanged (1.7 s) |
| `MachCSL.KNormCache` | no | first compiled (1.4 s) |
| `MachCSL.KernelElf` | no | replayed |
| `MachCSL.Lang` | no | replayed |
| `MachCSL.Liveness.DiskProtocol` | no | replayed |
| `MachCSL.Liveness.Fairness` | no | replayed |
| `MachCSL.Liveness.FairnessTheory` | no | replayed |
| `MachCSL.Liveness.Gates` | no | replayed |
| `MachCSL.Liveness.Idx` | no | first compiled (1.3 s) |
| `MachCSL.LogEntryDefs` | no | replayed |
| `MachCSL.ModelFacts` | no | replayed |
| `MachCSL.ObsTrace` | no | replayed |
| `MachCSL.OwnAllocSame` | no | first compiled (1.2 s) |
| `MachCSL.Platform` | no | replayed |
| `MachCSL.PlatformFacts` | no | replayed |
| `MachCSL.PmpXv6Defs` | no | replayed |
| `MachCSL.PtTree` | no | replayed |
| `MachCSL.Pte` | no | replayed |
| `MachCSL.PteClass` | no | first compiled (1.2 s) |
| `MachCSL.SailBytes` | no | replayed |
| `MachCSL.SailFree` | no | replayed |
| `MachCSL.SailHooks` | no | first compiled (1.0 s) |
| `MachCSL.SailMem` | no | replayed |
| `MachCSL.SimpAttr` | no | replayed |
| `MachCSL.SmodeMemFacts` | no | replayed |
| `MachCSL.TsoMem` | no | replayed |
| `MachCSL.WireInv` | yes | re-checks, unchanged (1.4 s) |
| `MachCSL.WordPointsTo` | yes | re-checks, unchanged (1.5 s) |
| `MachCSL.WpSmodeMem` | no | first compiled (0.2 s) |

The new imports cost a build of Lantana itself.  `Lantana.TemporalGpreS` is declared in
Lantana's adequacy module, `Lantana.Trace.Adequacy.Temporal`, and 13 modules of its imports had
no build output in the shared packages directory.  They took about 13 s at
`LEAN_NUM_THREADS=4` on the first build of `Resources.lean`.  The main tree will build them too
when it imports the replaced file.  Judgment: `TemporalGpreS` belongs beside `TemporalGS` in
`Lantana/ProgramLogic/TemporalClass.lean`; that is a note for Lantana, which this lane does not
change.

`lake build MachToy` in `toy/` and `lake build MachCSL` in the worktree's root also succeed.

## The option at the main tree's line 472

The copy keeps `set_option synthInstance.checkSynthOrder false in` on the instance
`MachGS.mem`, because the file fails without it:

```
error: MachCSL/Resources.lean:495:0: cannot find synthesization order for instance @mem with type
  {GF : BundledGFunctors} → [MachGS GF] → genHeapGS PAddr Hist GF MemF
all remaining arguments have metavariables:
  MachGS ?GF
```

The main tree's comment says the exemption dates from a former out-parameter of `MachGS`.  The
cause today is Iris-Lean's: the world `GF` is an out-parameter of `genHeapGS`
(`Iris/BI/Lib/GenHeap.lean:64`), so instance search meets `MachGS ?GF` with a metavariable.
Lantana plays no part.  The copy's comment now says this.

## The changes to `Resources.lean`

```
$ git diff --no-index --stat MachCSL/Resources.lean toy/MachCSL/Resources.lean
 {MachCSL => toy/MachCSL}/Resources.lean | 143 ++++++++++++++++++--------------
 1 file changed, 82 insertions(+), 61 deletions(-)
```

| kind | change |
|---|---|
| imports | `Iris.Instances.Lib.Invariants` and `Iris.ProgramLogic.WeakestPre` go; `MachCSL.Liveness.Idx`, `MachCSL.LantanaNames`, `Lantana.ProgramLogic.TemporalClass`, `Lantana.ProgramLogic.HistoryInterp` and `Lantana.Trace.Adequacy.Temporal` come |
| class `MachGpreS` | extends `Lantana.TemporalGpreS Fairness.Idx Expr GState Obs GF` in place of Iris-Lean's `InvGpreS GF` |
| class `MachFixedGS` | the field `invGS` goes; two fields come, `modelGS : Lantana.ModelGS Fairness.Idx GF` and `temporalGS : Lantana.TemporalGS Expr GState Obs GF`, both instances; `Lantana.InvGS GF` is found through `Lantana.ModelGS.toInvGS` |
| class `MachFixedGS` | the field `obsTotal` goes; every other field keeps its name and type |
| definition | `obsInterp g es` is `⌜obsWf es g⌝ ∗ obsAuth es`, at the events so far; the main tree's has an existential history and the tie to `obsTotal` |
| statements | `obsInterp_silent` takes the events so far `es`; `obsInterp_silent_nil` ends at `obsInterp g' (es ++ [])`; `obsInterp_close` loses its hypothesis `htot` and ends at `obsInterp g' (h ++ κ)`; `stateInterp_eq` is about `Lantana.stateInterp g es tp` |
| instances | Iris-Lean's `StateInterp GState Obs GF` and `instIrisGS` become one `instStateInterp : Lantana.StateInterp Expr GState Obs GF`, `powerInterp g ∗ obsInterp g es`, which ignores the pool |
| comments | the module docstring gains a paragraph on the overlay's copy; the docstrings of `MachGpreS`, the two new fields, the observable trace, `MachGS.mem`, `obsInterp` and the instance say what changed |

`obsAuth`, `obsHalf`, `obsFrag`, `obsHistLb`, `obsInv` and their lemmas keep their names and
statements.  `Lantana.LantanaGS` is not declared.  The diff touches nothing between the
register points-to and the observation history, nor after the state interpretation.

## What `Wp.lean` will need that is not here yet

1. An instance of `Lantana.LantanaGS Expr GState Obs Val GF`.  It needs Lantana's `Crash`
   instance for MachCSL's language, the crashed threads, which another task writes.  Its
   `toTemporalGS` should be `MachFixedGS.temporalGS` (as ToyMach's `instLantanaGS` takes
   `inferInstance`), or two instances of `TemporalGS` meet.  Its `toStateInterp` is
   `instStateInterp`, and its `forkPost` replaces the main tree's `forkPost _ := True`.
2. The ledger of the threads' bills in the state interpretation, which reads the pool.  The
   base lemmas take exact counts and a bill (`wpHartAt_lift_gen` in Lantana's ToyMach).
3. The declared fairness assumptions as Lantana's `Fairness.Assumptions Fairness.Idx Expr
   GState` and `OwnedActions`, from stage L.  `lWP` takes them as instance arguments.
4. Nothing for `TemporalInterp`: Lantana's `regTemporalInterp` (`Trace/TemporalFormula.lean:55`)
   is already imported.
5. New shapes at the call sites.  `Wp.lean` destructs `obsInterp` as `⟨%h, %htot, %hwf, Ha⟩`
   and passes `htot` to `obsInterp_close`; the new `obsInterp` has no existential and no
   `htot`.  `stateInterp_eq` takes `g es tp`.  `numLatersPerStep`, `stateInterp_mono` and
   `instIrisGS` are gone.
6. The plain name `stateInterp`.  Iris-Lean's is no longer imported, and Lantana's is
   `Lantana.stateInterp`.  `Wp.lean`, `HartCustody.lean` and `Adequacy.lean` say
   `stateInterp`.  If one of them stays linked, `export Lantana (stateInterp)` in
   `LantanaNames.lean` gives the name back.
7. For `Adequacy.lean`: the literal of `MachFixedGS` loses `invGS` and `obsTotal` and gains
   `modelGS` and `temporalGS`; `MachGpreS` no longer has a parent `InvGpreS`.

## After C2a

The hypothesis of task C2a holds.  The ledger of the threads' bills and Lantana's program-logic
instance entered `Resources.lean` without changing a statement that a linked file below
`Wp.lean` uses.  The 14 linked modules that import `Resources.lean` re-check unchanged, and
`LantanaNames.lean` needed no new name.  Nothing needed the instance of the declared fairness
assumptions.

Written on 2026-12-01 by the prover of task C2a (Claude, Opus 5.5), on branch
`agent/sub-agent-a679fddb785f28694`, after the merge of C1's branch.  The brief's gate is green:

```
cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Resources +MachCSL.Ctx +MachCSL.CtxLaws
  +MachCSL.WireInv +MachCSL.CrashPermInv +MachCSL.KMap +MachCSL.WordPointsTo
  +MachCSL.AdequacyDisk +MachCSL.Ledger
Build completed successfully (480 jobs).
```

A second build added the other seven modules that import `Resources.lean` (`BigSepLib`, `Boot`,
`BvEnums`, `CtxBoot`, `CtxKeyMint`, `CtxX`, `DiskPermit`) and `LantanaLang`; it was green too,
485 jobs, with no warning.  The overlay now has 64 modules below `Wp.lean`: 59 linked, two
replaced (`KernelElf`, `Resources`) and three new (`LantanaNames`, `LantanaLang`, `Ledger`).
`toy/tools/relink.sh` prints `288 linked, 2 replaced, 3 new`.  No `sorry`, `admit`, axiom,
`native_decide` or new option was added.  The option on `MachGS.mem` is as C1 left it.

### What changed

| where | change |
|---|---|
| imports of `Resources.lean` | `MachCSL.Liveness.Fairness`, `MachCSL.LantanaLang`, `MachCSL.Ledger` and `Lantana.ProgramLogic.WeakestPre` come; still nothing that imports Iris-Lean's weakest precondition |
| class `MachGpreS` | a field `ledger_pre : LedgerGpreS GF`, an instance |
| class `MachFixedGS` | a field `[ledgerGS : LedgerGS GF]`, an instance, so `LedgerGS GF` is found from `[MachFixedGS GF]` |
| `instStateInterp` | `powerInterp g ∗ obsInterp g es ∗ ledger tp` |
| `stateInterp_eq` | its right side gains `∗ ledger tp` |
| `instLantanaGS`, new | `Lantana.LantanaGS Expr GState Obs Val GF`: the temporal layer is `MachFixedGS.temporalGS`, the state interpretation is `instStateInterp`, and a forked thread's postcondition is `True` |
| comments | the module docstring's paragraph on the overlay's copy, and the docstrings of `MachGpreS`, the new field and the two instances |

The new file `toy/MachCSL/LantanaLang.lean` (31 lines) declares `MachCSL.instEvContext :
EvContext Expr Unit`, whose `fill` is the identity, as ToyMach's.  It imports `MachCSL.Lang`
and `Iris.ProgramLogic.EctxLanguage` only.

A probe file, checked with `lake env lean` from `toy/` and not committed, confirmed the
instances.  From `[MachFixedGS GF]`, `inferInstance` finds `LedgerGS GF` and
`Lantana.LantanaGS Expr GState Obs Val GF`.  The crashed threads it finds are
`Fairness.instCrash`, and the temporal layer of `instLantanaGS` is `MachFixedGS.temporalGS`, both
by `rfl`, so the two paths to `TemporalGS` agree.

```
$ git diff --no-index --stat MachCSL/Resources.lean toy/MachCSL/Resources.lean
 {MachCSL => toy/MachCSL}/Resources.lean | 166 ++++++++++++++++++++------------
 1 file changed, 105 insertions(+), 61 deletions(-)
```

C2a's own share of it is 41 lines added and 18 removed.

### The names in `LantanaNames.lean`

None was added.  The file holds C1's three: `inv`, `inv_acc` and `inv_alloc`.

### Statements that files above `Wp.lean` use

Below `Wp.lean` no statement changed.  Above it, two did.  `stateInterp_eq` has a third
conjunct, and `Wp.lean`, `WpDev.lean`, `HartCustody.lean` and `Power.lean` rewrite with it.
`MachGpreS` and `MachFixedGS` have a field more each, and `Adequacy.lean` builds them, as do
Xv6's adequacy files.

### What `Wp.lean` still needs

Items 1 and 2 of the list above are done: the instance `instLantanaGS` and the ledger in the
state interpretation.  Items 4, 5 and 6 stand as written.  What is left:

1. The declared fairness assumptions as Lantana's `Fairness.Assumptions Fairness.Idx Expr
   GState` and `OwnedActions` (task L2).  `lWP`, its lifting lemmas and the model update take
   them as instance arguments.
2. A thread's weakest precondition must hold its half of the record of its bill (`billIs`) and
   its counts, as ToyMach's `wpHartAt` does (`Lantana/ToyMach/BaseLemmas.lean:61`).  A step
   takes the thread's entry out of the ledger (`ledger_acc`, or `ledger_acc_power` for the power
   thread) and puts it back.  The power-on forks threads, and `ledger_append` extends the ledger
   with them; it needs their empty bills from the model update.
3. The model updates that change a bill and the ledger at the initial pool, which G1 left for
   C2.  The class `LedgerGS` as a field, the third thing G1 left, is done.
4. For `Adequacy.lean`, beside item 7: the literal of `MachFixedGS` gains `ledgerGS`, and
   `MachGpreS` gains `ledger_pre`.  `ledgerGS_alloc` allocates the records of the bills.
