# Task C2c: report

The hypothesis holds.  The device rules keep the main tree's statements except where a statement
names Iris-Lean's weakest precondition of a forked expression; there it names `forkWP`, the
weakest precondition of a forked thread, and keeps the rest.  No further rule's statement had to
change.  `lake build MachToy` is green on Lantana's weakest precondition.  Of the overlay's
linked modules outside `MachCSL.Power` and `MachCSL.Adequacy`, all 286 re-check unchanged and
none fails; six files of the main tree are replaced.  The root `toy/MachToy.lean` cannot import
`MachToy.Spec` yet, for a reason inside the toy: `Flag.lean` and `Spec.lean` both define
`MachToy.flagStored` (last section).

Written on 2026-12-02 by the prover of task C2c (Claude, Opus 5.5), on branch
`agent/sub-agent-a9fc8baa673596267`, after the merge of `agent/sub-agent-a913cecf043fb288a`
(tasks C1, C2a, C2b).  Both gates of the brief are green:

```
cd toy && LEAN_NUM_THREADS=4 lake build MachToy
cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan
```

No `sorry`, `admit`, axiom or `native_decide` is in a new or replaced file of this task, and no
new `set_option`: the three of `WpDevDisk.lean` are the main tree's.  `#print axioms` of `wpDevAt_lift_gen`, `wpDev_lift_obs_disk`, `wpDev_lift`, `wp_dev_dead`,
`wpDev_iff`, `wpDevAt_bill`, `forkWP_of_wpHart`, `keepsCrashed_hart` and the loop rules
`wpDev_localO`, `wpDev_wireR`, `wpDev_dmaD` shows `propext`, `Classical.choice` and `Quot.sound`
only; `Lantana.Cfg.crashed_set_append_eq` shows `propext` and `Quot.sound`.

## What changed

| file | change |
|---|---|
| `toy/MachCSL/WpDev.lean` | replaces the link; new above the heading "The device mirrors in the interpretation", the main tree's text from it on |
| `toy/MachCSL/WpDevDisk.lean` | replaces the link; one statement, `wpDev_lift_disk`, names `forkWP ef` in place of `WP ef`; a paragraph in the docstring |
| `toy/MachCSL/Bills.lean` | imports `MachCSL.Resources` in place of `MachCSL.Wp`; its section for Lantana holds `Lantana.Cfg.crashed_set_append_eq`, the lemma on crashed threads; the hart's two bill lemmas move to `Wp.lean` |
| `toy/MachCSL/Wp.lean` | imports `MachCSL.Bills`; `keepsCrashed_hart` uses the lemma of `Bills.lean`; `wpHartAt_of_wpHart` and `wpHartAt_bill` are here now, unchanged |
| `toy/MachCSL/LantanaNames.lean` | exports Lantana's `inv_acc_timeless`, which `toy/MachToy/Devices.lean:168` uses |
| `toy/REPLACED` | two lines: `WpDev.lean`, `WpDevDisk.lean` |

`toy/tools/relink.sh` prints `289 linked, 6 replaced, 7 new`.  `toy/MachToy/Devices.lean` is
unchanged: `wpDev` keeps the main tree's definition, so `wpDev_of_cert` re-checks as it is.

### Why `Bills.lean` moved below `Wp.lean`

The brief puts the lemma on crashed threads in the section for Lantana at the top of
`Bills.lean` and asks both `Wp.lean` and `WpDev.lean` to use it.  `Bills.lean` imported
`Wp.lean`, for the hart's two bill lemmas only.  So `Bills.lean` now imports `MachCSL.Resources`,
`Wp.lean` imports `Bills.lean`, and the two lemmas sit at the end of `Wp.lean`'s new part with
their statements and proofs unchanged.  The device's two (`wpDevAt_bill`, `wpDevAt_of_wpDev`)
are in `WpDev.lean`.

### `WpDev.lean`

From the heading "The device mirrors in the interpretation" on, the file is byte for byte the
main tree's: 389 lines, among them `machInterp_acc_dev`, `DevM.LocalO` and the loop rule
`wpDev_localO`.  Above it the file is new, 864 lines in place of 384.

```
$ git diff --no-index --numstat MachCSL/WpDev.lean toy/MachCSL/WpDev.lean
590	110	{MachCSL => toy/MachCSL}/WpDev.lean
```

| declaration | what it is |
|---|---|
| `devOpStep_or_blocked`, `devStep_total` | as in the main tree |
| `devStep_forks`, `primStep_dev_shape`, `keepsCrashed_dev`, `primStep_dev_forks_ne_power` | a device thread's step forks only tasks of its device and generation, which are live after it, so it keeps every status (`Lantana.KeepsCrashed`) |
| `forkWP e` | `∀ i c, Fair.countsOn (fun f => f.owner = i) c -∗ billIs i ∅ -∗ lWP e @ i; ⊤ {{ fun v : Val => nomatch v }}` |
| `devWP gen d tid m` | `forkWP (Expr.dev gen d tid m)`; the name is kept |
| `bigSepL_range_length`, `forks_split`, `forkWPs_lwp` | the forked threads' pieces: their nodes and empty bills apart, and their weakest preconditions at the ids Lantana gives them from `forkWP` and the ledger's counts and records |
| `lwp_dev_step` | a device thread's step over the state interpretation, as `lwp_hart_step`, with forks: the caller gets the forked threads' nodes and gives back `forkWP` of each forked expression; the forked threads' empty bills go into the ledger (`ledger_append`) |
| `wp_dev_dead` | the corpse rule, in place of the main tree's: once generation `gen` is over, a device thread of it has `lWP` at any thread, any counts, any bill and any postcondition |
| `wp_dev_dead'` | the corpse rule "with the WP spelled out": `genDead gen ⊢ forkWP (Expr.dev gen d tid m)` |
| `devWP_loop` | `devWP gen d rootTask (pure ()) = forkWP (DevLoop gen d)` |
| `wpDevAt i c B d tid m` | `genCert -∗ Fair.countsOn (fun f => f.owner = i) c -∗ billIs i B -∗ lWP (Expr.dev genId d tid m) @ i; ⊤ {{ fun v : Val => nomatch v }}` |
| `wpDev d tid m` | the main tree's definition, `genCert -∗ devWP genId d tid m` |
| `wpDev_elim` | the main tree's statement |
| `wpDev_iff`, `wpDevAt_of_wpDev` | `wpDev d tid m ⊣⊢ ∀ i c, wpDevAt i c ∅ d tid m` |
| `forkWP_of_wpHart` | `wpHart cpu m ⊢ genCert -∗ forkWP (Expr.hart genId cpu m)`, for the power thread's fork of the harts |
| `wpDevAt_dead`, `wpDev_dead` | the corpse rule at the ambient generation |
| `wpDevAt_lift_gen` | the general base lemma, below |
| `wpDevAt_bill` | a device thread changes its bill in front of its weakest precondition, as `wpHartAt_bill` |
| `wpDev_lift_obs_disk`, `wpDev_lift_obs`, `wpDev_lift` | the main tree's statements with `forkWP ef` for the forked threads; `wpDev_lift_obs_disk` from `wpDevAt_lift_gen` at the empty bill, the other two with the main tree's proofs |
| `devStep_silent`, `devOpStep_obs_nil` | as in the main tree |

The uniform form.  The brief asks for `wpDev` as `wpHart`, that is `∀ i c, wpDevAt i c ∅ d tid
m`.  `wpDev` keeps the main tree's definition instead, `genCert -∗ devWP genId d tid m`, and
`wpDev_iff` proves the two equal.  The reason is the linked files.  `WpWire.lean:170` and
`WpDevDisk.lean:254` prove a `wpDev` by `unfold wpDev; iintro _; iapply IH`, where `IH` gives a
`devWP`; and `toy/MachToy/Devices.lean:132` reads the definition the same way.  With the
definition kept, `WpWire.lean` re-checks unchanged and `Devices.lean` needs no change.

### The statement of `wpDevAt_lift_gen` as built

```lean
theorem wpDevAt_lift_gen (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    (tid : TaskId) (m : DevProg d) :
    (∀ (tp : ThreadPool Expr) (g : GState) (h : List Obs),
      ⌜tp[i]? = some (Expr.dev (genId (GF := GF)) d tid m)⌝ -∗
      ⌜obsWf h g ∧ threadLive g (genId (GF := GF))⌝ -∗
      machInterp g.m ∗ obsAuth h ∗ diskFixedAuth (diskOf g.m.devs) ∗
        startAuth (genId (GF := GF) + 1) ={⊤,∅}=∗
      ⌜∃ obs m' σ' efs, devStep (genId (GF := GF)) d tid m g.m obs m' σ' efs⌝ ∗
      ∀ obs m' σ' efs, ⌜devStep (genId (GF := GF)) d tid m g.m obs m' σ' efs⌝ ={∅}=∗
        (⌜DevBelow m' m⌝ ∨ Obl.fuels B ℵ) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Lantana.Fairness.Assumptions.move (Idx := Fairness.Idx) (tp, g)
            (tp.set i (Expr.dev (genId (GF := GF)) d tid m') ++ efs, { g with m := σ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (fun f : Fairness.Idx => f.owner = i) (fun f => c f + (mv f).grants) -∗
          ([∗list] j ∈ List.range efs.length,
            thActive (tp.length + j) ∗ thKids (tp.length + j) ∅) -∗
          ▷ (£ 1 ={∅,⊤}=∗ machInterp σ' ∗ obsAuth (h ++ obs) ∗
            diskFixedAuth (diskOf σ'.devs) ∗ startAuth (genId (GF := GF) + 1) ∗
            Fair.countsOn (fun f : Fairness.Idx => f.owner = i)
              (fun f => c f + (mv f).grants) ∗
            wpDevAt i (fun f => c f + (mv f).grants) B d tid m' ∗
            [∗list] ef ∈ efs, forkWP ef))
    ⊢@{IProp GF} wpDevAt i c B d tid m
```

It is `wpHartAt_lift_gen` with three differences.  The caller is also lent the durable disk's
authority and the started-generations authority, as the main tree's `wpDev_lift_obs_disk`
does.  The step may fork: the caller gets the node of each forked thread, the `j`-th at the id
`tp.length + j` in the pool `tp.set i (…) ++ efs` that the move names, and gives back `forkWP`
of each forked expression.  The payment follows the ledger (`ledgerEntry_dev_step`): the entry
pays a step that lands below, and a large unit of each obligation pays the rest.  A dead device
thread's step forks nothing and is free; the dead arm continues with `wp_dev_dead`.

### The forked threads' nodes

Lantana's lifting lemma hands over `thActive j ∗ thKids j ∅ ∗ thCarriers j ∅` for each forked
thread.  `lwp_dev_step` puts the empty bills `thCarriers j ∅` into the ledger and hands the
nodes on, and `wpDevAt_lift_gen` hands them to its caller.  Neither lemma drops them, and no
`forkWP` receives them.

The nodes are dropped in one place: `wpDev_lift_obs_disk`, at `toy/MachCSL/WpDev.lean:764`
(`iintro %mv %_ - - Hc -`, the last pattern), under the comment "the forked threads' nodes are
dropped here; the power thread's task parks them in the era's crash registry".  Every other
rule that allows forks is derived from it: `wpDev_lift_obs`, `wpDev_lift`, `wpDev_lift_disk`
(`WpDevDisk.lean`), and the loop rules `wpDev_localO`, `wpDev_wireR` (`WpWire.lean`) and
`wpDev_dmaD` (`WpDevDisk.lean`).  No rule of the overlay's base other than these forks.  The
toy's devices fork nothing: the UARTs and the PLIC have no tasks.  The main tree's disk forks
its request tasks through `wpDev_dmaD` (`Xv6/DiskInv.lean`).  The power thread forks too, in
`MachCSL/Power.lean`, which this task does not build.

## The measure

The overlay has 289 linked modules.  Three are not built, as the brief asks: `MachCSL.Power`,
`MachCSL.Adequacy`, and the root `MachCSL`, which imports both.  One `lake build` of the other
286, with the overlay's own files below them, is green: 744 jobs, 7 minutes 43 seconds of wall
time and 21 minutes of CPU at `LEAN_NUM_THREADS=4`.

| set | linked modules | result |
|---|---|---|
| below `Wp.lean` (they do not import it) | 65 | re-check unchanged |
| above `Wp.lean`, below `WpDev.lean` | 204 | re-check unchanged, as in task C2b |
| `MachCSL.UMemMisPlan` and the 12 that import it | 13 | re-check unchanged |
| above `WpDev.lean` | 4 | re-check unchanged |
| total | 286 | 286 re-check unchanged, none fails |

The first row counts `Xv6.UmodeArith`, the one file of `Xv6/` the overlay links.

The modules above `WpDev.lean` are the brief's first set: every linked module that imports
`MachCSL.WpDev` and neither `MachCSL.Power` nor `MachCSL.Adequacy`.  There were five when the task
started.  `SmodeDevDefs`, `WpSmodeDev`, `WpSmodeDev4` and `WpWire` re-check unchanged.
`WpDevDisk` is replaced: line 88 states the disk's lifting lemma with Iris-Lean's `WP ef` of the
forked threads, which the brief allows to change.  Its proofs unfold `devWP` and `wpDev`
(lines 254 and 631) and re-check as they are.  The overlay's own files above `WpDev.lean` build
too: `WpMmodeDev.lean`, `toy/MachToy/Devices.lean` and `toy/MachToy/RulesCheck.lean`.
`Devices.lean` first failed at line 168 with ``Unknown identifier `inv_acc_timeless` ``, a name
of Iris-Lean's invariant library.  Its fix is an export in `LantanaNames.lean`, as task C2b did
for `inv_iff`; the toy file is unchanged.

The brief's second set is `MachCSL.UMemMisPlan` and the 12 modules that import it, which task
C2b could not build.  With `Xv6.UmodeArith` linked, all 13 re-check unchanged: `UMemMisPlan`,
`UMemAccess`, `UMemExec`, `UMemFrStore`, `UMemMisLoad`, `UMemMisPhysR`, `UMemMisPhysW`,
`UMemMisRam`, `UMemMisTrv`, `UMemMisVmemR`, `UMemMisVmemW`, `UMemPfPhys` and `UMemStore`.

The totals for the whole base so far:

| result | files |
|---|---|
| linked modules that re-check unchanged | 286 |
| linked modules that fail | 0 |
| files of the main tree replaced (`toy/REPLACED`) | 6 |
| files only the overlay has | 7 |
| linked modules not built (`Power`, `Adequacy`, the root) | 3 |

The six replaced files, against the main tree's:

| file | lines added | lines removed | task |
|---|---|---|---|
| `KernelElf.lean` | 23 | 1359 | the toy kernel's bytes |
| `Resources.lean` | 108 | 61 | C1, C2b |
| `Wp.lean` | 419 | 117 | C2b, C2c |
| `HartCustody.lean` | 55 | 35 | C2b |
| `WpDev.lean` | 590 | 110 | C2c |
| `WpDevDisk.lean` | 6 | 1 | C2c |

The files only the overlay has are `Bills.lean`, `LantanaLang.lean`, `LantanaNames.lean`,
`Ledger.lean`, `WpMmodeBranch.lean`, `WpMmodeDev.lean` and `WpMmodeShared.lean`.

## The statements that changed

The hypothesis is that the device rules keep their statements but for the forked threads'
weakest precondition.  No statement refutes it.  The statements that changed:

| statement | change | why |
|---|---|---|
| `devWP` (definition) | `forkWP (Expr.dev gen d tid m)` in place of Iris-Lean's `WP` | the base itself |
| `wp_dev_dead` | `genDead gen ⊢ ∀ i c B, counts -∗ billIs i B -∗ lWP …` | an internal of the base, as task C2b's `wp_dead` |
| `wp_dev_dead'` | `genDead gen ⊢ forkWP (Expr.dev gen d tid m)` | named Iris-Lean's `WP` of the device expression |
| `devWP_loop` | `devWP gen d rootTask (pure ()) = forkWP (DevLoop gen d)` | named Iris-Lean's `WP` of the forked root, with its `forkPost` |
| `wpDev_lift_obs_disk`, `wpDev_lift_obs`, `wpDev_lift` | `forkWP ef` in place of `WP ef` | the forked threads' weakest precondition |
| `wpDev_lift_disk` (`WpDevDisk.lean`) | `forkWP ef` in place of `WP ef` | the same |

`wpDev`, `wpDev_elim`, the totality lemmas, the mirrors' lemmas, `devInv`, the permits and the
loop rules `wpDev_localO`, `wpDev_wireR` and `wpDev_dmaD` keep the main tree's statements, and
only `WpDev.lean` and `WpDevDisk.lean` are replaced for them.

## What the power thread's rule and adequacy need from this file

1. The weakest precondition of a forked thread.  The power-on forks the new generation's harts
   and device roots.  Lantana's lifting lemma asks, for each, `lWP` at its id `tp.length + j`,
   and the ledger gives each thread its counts at zero and the other half of its record at the
   empty bill (`ledger_append`).  `forkWP` is that form, and `forkWPs_lwp` turns a list of them,
   with the ledger's pieces, into what the lifting lemma asks.  The main tree's
   `[∗list] d ∈ DevId.all, devWP gen d rootTask (pure ())` keeps its shape, and `devWP_loop`
   rewrites a root at its loop boundary to `forkWP (DevLoop gen d)`.  The main tree's power
   rule also names `hartWP gen cpu (pure ())` (`MachCSL/Power.lean:513`), which task C2b
   removed.  `forkWP (Expr.hart gen cpu (pure ()))` stands for it, and `forkWP_of_wpHart`
   gives it from `wpHart` and the certificate at the ambient generation.  A definition
   `hartWP gen cpu m := forkWP (Expr.hart gen cpu m)` would keep that statement.
2. The nodes.  The power-on's forks hand over their nodes as a device's do; the power thread's
   rule must park them in the era's crash registry itself.  For a task a device forks during an
   era, the rules with the main tree's statements drop the node (above).  To park it, a device
   proof must use `wpDevAt_lift_gen`, or the derived rules must take a registry and hand the
   nodes to it; that is the next task's design.
3. The statuses.  A device thread's step keeps every status (`keepsCrashed_dev`), and so does a
   hart's.  The power thread's steps do not: power-off crashes the era's threads and power-on
   forks live ones.  Its rule needs the late lifting lemma
   (`lwp_lift_step_gen_si_late_owned`), as ToyMach's power-on has it.
   `Lantana.Cfg.crashed_set_append_eq` covers the forked threads of a power-on, which are live
   after it, but not the crashed ones of a power-off.
4. Adequacy.  `MachCSL.Adequacy` states the initial pool's device roots with `devWP`, which is
   now `forkWP`.  Lantana's adequacy asks each initial thread's `lWP` at its id with its counts
   and bill, so `forkWP` fits at counts zero and the empty bill.  The corpse rules
   `wp_dev_dead` and `wp_dev_dead'` serve a dead era's device threads at any counts and bill.

## Whether the root can import the theorem's statement

Not yet.  Nothing in the toy library's cone reaches Iris-Lean's weakest precondition any more: a
module importing `MachToy.Kernel`, `MachToy.RulesCheck`, `MachToy.Devices` and `MachToy.Spec`
elaborates.  But `toy/MachToy.lean` with `import MachToy.Spec` fails on another clash, inside
the toy:

```
error: MachToy.lean:12:0: import MachToy.Spec failed, environment already contains
'MachToy.flagStored' from MachToy.Flag
```

`MachToy.flagStored` is the flag's ghost record in `toy/MachToy/Flag.lean:98` and the state
predicate in `toy/MachToy/Spec.lean:93`.  It is the only name the two files share.  Once one of
them is renamed, the root can import `MachToy.Spec` and the library's `globs` can go.  This task
left both files and `toy/MachToy.lean` unchanged.
