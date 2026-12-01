# Task C2b: report

The hypothesis holds.  With `wpHart` uniform at the empty bill and `wpHart_lift_obs` stated as
in the main tree, every rule above the base that the overlay can build re-checks with no change.
Of the 218 linked modules above `Wp.lean` that the brief's measure names, 204 re-check
unchanged, one is replaced because it names internals of the base (`HartCustody.lean`), and 13
cannot be built in the overlay for a reason that has nothing to do with Lantana: one of them
imports a module of the `Xv6` library, and twelve import that one.  No linked file fails because
a rule's statement or proof no longer fits the new base.

Written on 2026-12-01 by the prover of task C2b (Claude, Opus 5.5), on branch
`agent/sub-agent-a913cecf043fb288a`, after the merge of `agent/sub-agent-a679fddb785f28694`
(tasks C1 and C2a).  The brief's gate is green:

```
cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Wp +MachCSL.Bills +MachCSL.WpCycle
  +MachCSL.WpMmode +MachCSL.WpMmodeBranch +MachCSL.WpStore
```

No `sorry`, `admit`, axiom, `native_decide` or `set_option` is in a new or replaced file of this
task.  `#print axioms` of `wpHartAt_lift_gen`, `wpHart_lift_obs`, `wpHart_lift`, `wp_dead`,
`wpLoop_fupd`, `bill_obl_new`, `bill_erase_discharged`, `wpHartAt_bill`, `wpHart_crash_fupd`
and the rule `swp_event_step_dep` shows `propext`, `Classical.choice` and `Quot.sound` only.
`lake build MachToy` stays red, as the brief expects: it needs `WpDev.lean`.

## What changed

| file | change |
|---|---|
| `toy/MachCSL/Wp.lean` | replaces the link; new above the heading "Sub-computation WPs", the main tree's text from it on |
| `toy/MachCSL/Bills.lean` | new: the ledger's operations and a hart's bill in front of its weakest precondition |
| `toy/MachCSL/HartCustody.lean` | replaces the link: the custody lemma on Lantana's weakest precondition |
| `toy/MachCSL/Resources.lean` | imports `MachCSL.Liveness.Owned`; one sentence in the module docstring |
| `toy/MachCSL/LantanaNames.lean` | exports Lantana's `inv_iff`, beside `inv`, `inv_acc` and `inv_alloc` |
| `toy/REPLACED` | two lines: `Wp.lean`, `HartCustody.lean` |

`toy/tools/relink.sh` prints `289 linked, 4 replaced, 6 new`.

### `Wp.lean`

From the heading "Sub-computation WPs" on, the file is byte for byte the main tree's: 2,000
lines, 91 theorems, among them `swp` and its laws.  Above it the file is new, 615 lines in place
of 324:

```
$ git diff --no-index --stat MachCSL/Wp.lean toy/MachCSL/Wp.lean
 {MachCSL => toy/MachCSL}/Wp.lean | 525 ++++++++++++++++++++++++++++++---------
 1 file changed, 408 insertions(+), 117 deletions(-)
```

| declaration | what it is |
|---|---|
| `crashed_congr`, `primStep_hart_shape`, `keepsCrashed_hart` | a hart's step keeps every thread's status under `Fairness.instCrash`, which Lantana's lifting lemma asks (`Lantana.KeepsCrashed`) |
| `eraCur_true`, `eraCur_false` | as in the main tree |
| `lwp_hart_step` | a hart's step over the state interpretation `powerInterp g ∗ obsInterp g es ∗ ledger tp`: the thread's entry comes out of the ledger at its bill, its counts are handed in and come back with the grants of the step added, and the entry goes back; from `Lantana.lwp_lift_step_or_crashed_later_owned` |
| `wp_dead` | the corpse rule, in place of the main tree's: once generation `gen` is over, a hart of it has `lWP` at any thread, any counts, any bill and any postcondition; Löb induction over `lwp_hart_step`, each step free since a dead hart is crashed |
| `memModel`, `devInterp`, `machInterp`, `eraInterp_ambient`, `machInterp_of_regs` | as in the main tree |
| `wpHartAt i c B cpu m` | `genCert -∗ Fair.countsOn (fun f => f.owner = i) c -∗ billIs i B -∗ lWP (Expr.hart genId cpu m) @ i; ⊤ {{ fun v : Val => nomatch v }}` |
| `wpHart cpu m` | `∀ i c, wpHartAt i c ∅ cpu m` |
| `wpLoop` | as in the main tree |
| `wpHartAt_dead`, `wpHart_dead` | the corpse rule at the ambient generation |
| `wpLoop_bupd`, `wpLoop_fupd` | the main tree's statements |
| `wpHartAt_lift_gen` | the general base lemma, below |
| `wpHart_lift_obs`, `wpHart_lift` | the main tree's statements; `wpHart_lift_obs` from `wpHartAt_lift_gen` at the empty bill, `wpHart_lift` with the main tree's proof |

`hartWP` is gone, and `wp_dead` has a new statement.  No name was added to `LantanaNames.lean`
for `Wp.lean`: the new part opens `Lantana` inside two sections, and the main tree's part names
nothing of Iris-Lean's weakest precondition.

The later.  The main tree's `wpHart_lift_obs` takes `▷ ∀ m' σ', …`, and Lantana's lifting lemma
asks a later per step.  The first gives the second, because a later commutes with a universal in
that direction at every step index.  The counts the step returns are framed into the later.

### The statement of `wpHartAt_lift_gen` as built

```lean
theorem wpHartAt_lift_gen (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) :
    (∀ (tp : ThreadPool Expr) (g : GState) (h : List Obs),
      ⌜tp[i]? = some (Expr.hart (genId (GF := GF)) cpu m)⌝ -∗
      ⌜obsWf h g ∧ threadLive g (genId (GF := GF))⌝ -∗
      machInterp g.m ∗ obsAuth h ={⊤,∅}=∗
      ⌜∃ m' σ', hartStep cpu m g.m m' σ'⌝ ∗
      ∀ m' σ', ⌜hartStep cpu m g.m m' σ'⌝ ={∅}=∗
        (⌜SailBelow m' m⌝ ∨ Obl.fuels B ℵ) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Lantana.Fairness.Assumptions.move (Idx := Fairness.Idx) (tp, g)
            (tp.set i (Expr.hart (genId (GF := GF)) cpu m'), { g with m := σ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (fun f : Fairness.Idx => f.owner = i) (fun f => c f + (mv f).grants) -∗
          ▷ (£ 1 ={∅,⊤}=∗ machInterp σ' ∗ obsAuth (h ++ hartObsM cpu m g.m) ∗
            Fair.countsOn (fun f : Fairness.Idx => f.owner = i)
              (fun f => c f + (mv f).grants) ∗
            wpHartAt i (fun f => c f + (mv f).grants) B cpu m'))
    ⊢@{IProp GF} wpHartAt i c B cpu m
```

It is ToyMach's shape with MachCSL's three differences: the caller shows that the hart can step,
it is handed the history `h` (which is the events so far) with its well-formedness, and it
returns the history extended by the step's observations.  The counts come in after the move and
go back beside the weakest precondition, which takes them as a premise.  The step is paid by
the ledger's entry when it lands below (`ledgerEntry_hart_step`); a dead hart's step is free and
its bill goes back empty, so the dead arm continues with `wp_dead` at the empty bill.

### `Bills.lean`

`bill_obl_new` and `bill_erase_discharged` are ToyMach's, with MachCSL's state interpretation:
a model update takes custody of it (`Lantana.mupd_of_stateInterp`), finds the thread in the pool
by its record (`ledger_lookup`), and changes its bill in the ledger.  `wpHartAt_bill` changes
the thread's own bill in front of its weakest precondition, and `wpHartAt_of_wpHart` gives the
form at one thread and its counts.  The file's section for lemmas that Lantana lacks is absent,
because none was needed.

## The measure

The brief's set is every module of the overlay whose imports reach `MachCSL.Wp` and do not reach
`MachCSL.WpDev`, `MachCSL.Power` or `MachCSL.Adequacy`.  It has 220 modules: 218 linked when the
task started, and two regular files of the overlay (`WpMmodeBranch.lean` of task R1, and the
new `Bills.lean`).  One `lake build` of all 220 took 8 minutes of wall time and 23 minutes of
CPU at `LEAN_NUM_THREADS=4`; two modules take 200 seconds each (`UMemRam`, `UMemAmoPhys`).  The
build after the fixes fails at `UMemMisPlan` alone, and a build of the other 207 targets with
the brief's gate is green (708 jobs).

| result | linked modules |
|---|---|
| re-checks unchanged | 204 |
| replaced, because it names internals of the base that changed | 1 (`HartCustody.lean`) |
| fails, for a reason other than the base | 1 (`UMemMisPlan.lean`) |
| not built, because it imports the module that fails | 12 |

Among the 204, `MachCSL.LockPayIff` re-checks once `LantanaNames.lean` exports `inv_iff`.
`MachCSL.Liveness.TickRestart` re-checks too: it imports `MachCSL.UWait`, which in the overlay
now reaches Lantana's weakest precondition and no longer Iris-Lean's.

### The failures of the first build and their kinds

| module | line | error | kind | what was done |
|---|---|---|---|---|
| `HartCustody.lean` | 44, 45, 46, 48, 70 | ``Unknown identifier `stateInterp` ``; failed instance synthesis; ``Unknown identifier `wp_unfold` ``; ``Unknown identifier `hartWP` `` | names internals of the base that changed: Iris-Lean's state interpretation and unfolding, and `hartWP` | replaced, below |
| `LockPayIff.lean` | 60 | ``Unknown identifier `inv_iff` `` | a name of Iris-Lean's invariant library that `LantanaNames.lean` did not export | `export Lantana (… inv_iff)` in `LantanaNames.lean`; the linked file is unchanged |
| `UMemMisPlan.lean` | 29 | ``unknown module prefix 'Xv6'`` | the file imports `Xv6.UmodeArith`, which is not in the overlay's package | not fixed; reported |

`UMemMisPlan.lean` is a file of the main tree's `MachCSL/` that imports a module of `Xv6/`.
`Xv6/UmodeArith.lean` imports only `Std.Tactic.BVDecide`.  The overlay could build the twelve
modules behind it if it linked that file and declared a library for it, which is a change to
`toy/lakefile.toml` and so the integrator's.  The twelve are `UMemAccess`, `UMemExec`,
`UMemFrStore`, `UMemMisLoad`, `UMemMisPhysR`, `UMemMisPhysW`, `UMemMisRam`, `UMemMisTrv`,
`UMemMisVmemR`, `UMemMisVmemW`, `UMemPfPhys` and `UMemStore`.  Judgment: nothing in them names
the base differently from their siblings that re-check, so they are expected to re-check once
they can be built; that is not proved here.

### `HartCustody.lean`

```
$ git diff --no-index --numstat MachCSL/HartCustody.lean toy/MachCSL/HartCustody.lean
55	35	{MachCSL => toy/MachCSL}/HartCustody.lean
```

`wp_stateInterp_fupd` is stated on Lantana's `lWP` at a thread id: a fancy update that closes the
state interpretation again runs before a step, and its yield goes to the continuation.  It is
proved by custody of the state interpretation in a model update, which the weakest
precondition absorbs (`Lantana.mupd_of_stateInterp`, `Lantana.mupd_lwp`).
`wpHart_startAuth_fupd` keeps its statement; its proof unfolds `wpHart` and `wpHartAt` in place
of `wpHart` and `hartWP`, frames the ledger, and tails the dead case into `wp_dead`.
`wpHart_crash_fupd` keeps its statement and its proof.  These two are the ones `Xv6` uses
(`Xv6/LogGhostCommit.lean`).

## Lemmas that belong in Lantana

None was needed.  One fact is a candidate.  `keepsCrashed_hart` proves inline that a step that
changes one thread's entry to an entry of the same status, in a state that keeps every status,
keeps the crashed threads.  ToyMach has the same fact for its own language
(`Lantana.ToyMach.crashed_set_eq`, `Lantana/ToyMach/Crash.lean`).  Its general form, over any
language with crashed threads, belongs in `Lantana/ProgramLogic/Configuration.lean`, beside
`Cfg.crashed_eq_of_iff`.  `WpDev.lean` will need it again for a device thread.

## What `WpDev.lean` needs

1. A device thread's weakest precondition at a thread id, its counts and its bill, as
   `wpHartAt`, and the uniform form at the empty bill for `wpDev d tid m`.  The bare `devWP gen d
   tid m` is named by two linked files above `WpDev.lean`: `WpWire.lean` (lines 142, 167, 259,
   which unfold it) and `WpDevDisk.lean` (lines 229, 250, 631, 653).  Either `WpDev.lean` keeps a
   definition of that name whose unfolding those proofs accept, or the two files are replaced.
2. The forked threads.  The main tree's device lifting lemmas hand back
   `[∗list] ef ∈ efs, WP ef @ Stuckness.NotStuck; ⊤ {{ _v, True }}`, a weakest precondition
   with no thread id; `WpDevDisk.lean:88` states it too.  Lantana runs a forked thread at the id
   `tp.length + j`, with the postcondition `lwp.liftTerm (tp.length + j) forkPost`, which is
   vacuous since `Val` is empty.  The ledger gives each forked thread its counts at zero and the
   other half of its record at the empty bill (`ledger_append`).  So the form a statement can
   keep is a named weakest precondition of a forked expression at every id, given those two
   resources, and the files that write `WP ef …` must use the name.
3. A device step that forks: `ledger_acc` puts the stepping thread's entry back into
   `ledger (tp.set i e')`, and `ledger_append (tp.set i e') efs` then adds the forked threads,
   from the pieces `thCarriers (tp.length + j) ∅` that the lifting lemma hands over.
4. `KeepsCrashed` for a device thread.  A forked task is of the live generation of its parent,
   so it is not crashed, and no older thread changes status; `crashed_congr` of `Wp.lean`
   covers the rest.
5. Who pays a device step: the entry pays a step that answers a primitive (`DevBelow`), and a
   large unit of each obligation pays the root's restart, a finished task's self-loop and a
   blocked retry (`ledgerEntry_dev_step`).  At the empty bill nothing is owed, so the uniform
   lifting lemmas keep the main tree's statements, as here.
6. The main tree's proofs destruct `obsInterp` as `⟨%h, %htot, %hwf, Ha⟩` and pass `htot` to
   `obsInterp_close`; the new `obsInterp` is `⌜obsWf es g⌝ ∗ obsAuth es` at the events so far.
   `devWP_loop` names `IrisGS_gen.forkPost`, which is now `instLantanaGS`'s `forkPost`.
