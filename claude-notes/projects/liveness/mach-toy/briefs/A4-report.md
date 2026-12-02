# Report of task A4: the toy's theorem from its boot hook

The toy's theorem, all six items, follows from the boot hook of the client with promises and
from nothing else.  `toyTheorem_of_bootHook (Hboot : ToyBootHook toyPGF) : ToyTheorem` builds
with Lean's three axioms.  Every other premise of stage 2 of adequacy is a slot or a hook that
the lane had already proved.  The hypothesis of the task held.

Two files are new, `toy/MachToy/SlotsPromise.lean` and `toy/MachToy/Theorem.lean`, both
imported by `toy/MachToy.lean`.  No other file changed.  Branch
`agent/sub-agent-a5a3d4d235c467f77`: the task's commit `2813c8a37`, on the lane's `4e64b11cc`;
then a merge of `agent/mach-toy-next` at `f5bf2caed` (tasks M2f and M2g), with no conflict and
no edit of the new files.

## The theorem and its hypothesis

The hypothesis is stage 2's premise `Hboot` (`riscvPowerAdequacy`, `toy/MachCSL/Adequacy.lean`)
at the toy's slots.  The proof passes it to stage 2 as it is, with no conversion, so the later
task proves exactly what stage 2 takes.

```lean
-- toy/MachToy/SlotsPromise.lean
abbrev toyRecord (M : ModelGS Fairness.Idx GF) (T : TemporalGS Expr GState Obs GF)
    (L : LedgerGS GF) (γgen γstart γreg γdisk γswap γobs γhist γpow : GName) (c : GName) :
    MachFixedGS GF :=
  bootFixedGS M T L γgen γstart γreg γdisk writeDiskBytes γswap (writeCrash γdisk γswap)
    toyTk toyHk γobs (toyObsPredAt c γobs) γhist
    rxTagTriv (fun _ => inferInstance) (fun _ => inferInstance)
    killCredTriv inferInstance inferInstance
    consResTriv (fun _ _ _ => inferInstance)
    wildNone (fun _ => inferInstance) (fun _ => inferInstance)
    wildNone (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ _ => True)
    (fun _ => iprop(emp)) (fun _ _ => iprop(emp)) iprop(emp)
    (fun _ _ => iprop(emp)) (fun _ _ => inferInstance)
    (fun _ => iprop(emp)) (fun _ _ => iprop(emp)) (fun _ _ => inferInstance) γpow

def toyBorn (γdisk _γsw _γreg _γst : GName) (c : GName) : Prop := c = γdisk

@[reducible] def toyGrp (F : MachFixedGS GF) (_ : GName) : @MachGroupGS GF F :=
  @toyGroup GF F _ _

def ToyBootHook (GF : BundledGFunctors.{0}) [MachGpreS GF]
    [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)] : Prop :=
  ∀ [F : MachFixedGS GF] (M : ModelGS Fairness.Idx GF)
      (T : TemporalGS Expr GState Obs GF) (L : LedgerGS GF)
      (γgen γstart γreg γdisk γswap γobs γhist γpow : GName) (c : GName),
    F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c →
    toyBorn γdisk γswap γreg γstart c →
    @BootHook GF F (toyGrp F c) toyKernelMap (fun _ => True) writeMirror
      (fun _ _ => iprop(emp)) (fun _ => iprop(emp))

-- toy/MachToy/Theorem.lean
theorem toy_theorem (GF : BundledGFunctors.{0}) [MachGpreS GF]
    [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
    (Hboot : ToyBootHook GF) : ToyTheorem

theorem toyTheorem_of_bootHook (Hboot : ToyBootHook toyPGF) : ToyTheorem :=
  toy_theorem toyPGF Hboot
```

`BootHook`'s four arguments after the kernel map are the crash predicate's pure projection
(`True`), the era's mirror of the disk (`writeMirror`, the empty view), the lent resource and
the era's turn (both `emp`).  Unfolded, the later task proves this, at every `n E gen σ` with
`bootFacts σ` and `σ.devs = ds0.reset`:

```lean
obsInv ∗ powerBootRes0 writeMirror (fun _ _ => emp) (fun _ => emp) E gen σ ∗
    CrashRegistry.opened (eraSpec gen) E.regNames ∅ ∗ forkedRecs E.regNames gen n ⊢
  |={⊤ \ ↑erasN}=>m ∃ tags, CrashRegistry.opened (eraSpec gen) E.regNames tags ∗
    (eraSpec gen).link tags ∗ (genCertAt gen E -∗ |={⊤}=>m forkedWPs gen E n)
```

The slots are those of `Safe.lean` but three.  The group is `toyGroup` at every record.  The
trace predicate is `toyObsPredAt`, with the birth and hooks of `TracePred.lean`
(`toyObsPredAt_birth`, `toyPowerHook`, `toyBack`, `toyUserExit`, `toyUserEnter`).  The trace
specification is `toyG`, with `toyG_external_subset` for `G.external ⊆ ToyItems`.

The birth's value is the disk's ghost name.  The toy's trace predicate reads the durable fact at
that name, but stage 2 hands the trace slot only the history's name.  So the birth returns the
disk's name it is handed (`toyBirth`), and `toyBorn` says it did.  Stage 2 tells the global
formula and every boot `toyBorn`, which makes the record's trace predicate the toy's.

The global formula is `toyHG`, stage 2's `HG` at `toyG`, from `toyGlobal`.  Its premise `heq`
is `toyRecord_obsPred`, and `hR` holds by `rfl`.  One step was needed that the brief did not
name: in `HG`, Lantana's model and temporal layer are the binders `M` and `T`, so the update and
the guarantee in its conclusion are at those binders, while `toyGlobal`'s are at the record's.
`toyRecord_modelGS` and `toyRecord_temporalGS` rewrite them.

For the later task the file gives the facts a boot reads off the record, in the form
`Safe.lean` used for `toyBoot`: `toyRecord_obsPred` (the premise `heq` of `root_start`,
`uart1_safe_toy` and the first UART's step permits), `toyRecord_crashPred` (the premise `hc`
of `disk_boot`) and `toyRecord_modelGS` (the rewrite of the model's binder).

## What `#print axioms` prints

```
'MachToy.toyTheorem_of_bootHook' depends on axioms: [propext, Classical.choice, Quot.sound]
'MachToy.toy_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MachToy.toyHG' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The `bv_decide` certificates of `toy_safe_closed` are absent: no instruction rule is used, since
the threads' proofs enter only through the hypothesis.  No `sorry`, `admit`, `axiom`,
`native_decide` or `set_option` in the new files.

## The functor list

`toyPGF` is `toyGF` of `Safe.lean` with four slots changed or added; slots 0 to 39 are
`toyGF`'s.

| slot | camera | needed by |
|---|---|---|
| 40 | ghost map `OblId → Tag × Parent` | the group's records of the promises (`toyGroup`) |
| 41 | mono list `OblId × Tag` | the group's log of the registered promises |
| 42 | ghost variable `OblId × Nat × Bool` | the record of the UART root's current promise (`popsCur`, `uart_boot`) |
| 43 | mono list `OblId × Nat` | the promises a waiter has seen (`uartLinkInv`, `uart_boot`) |

The instances are `toyPGF_machGpreS` (with the name 0 for the counter's camera, as
`toy_safe_closed` takes it), `toyPGF_recordG`, `toyPGF_logG`, `toyPGF_popsG` and
`toyPGF_seenG`.  The theorem needs only slots 40 and 41; slots 42 and 43 are for the later task.

What I found by reading the classes each file asks for.  The first UART's invariant for the link
(`toy/MachToy/UartRoot.lean`) is the only proof under a promise that allocates a camera outside
`MachGpreS`: slots 42 and 43.  Its counters (`sentAuth`, `boundAuth`, the primary's counter)
are `MonoNat`, which the record holds.  The flag's invariant with its promise, the secondary,
the toy's hart instance and the byte store with the dead case ask for the group's two cameras
alone.  The four files of task M2e on its branch so far (`PrimaryFront`, `PrimaryLoops`,
`PrimaryThird`, `PrimaryWait`) ask for the same four classes.  If M2e's last parts allocate more,
the list gains a slot.

## What was refuted

Nothing.  The theorem needed no premise beyond the boot hook.  It does not depend on the shape of
a hart's weakest precondition: `ToyBootHook` names `BootHook` and the proof never unfolds it.
The merge of tasks M2f and M2g, which add the floor's receipts to `hartWPAt`, changed neither new
file; `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green after it (see the last section).

## What the boot hook must do

This is the list the later task works from.  Thread ids are those of `forkedRecs` and
`forkedWPs` (`toy/MachCSL/Power.lean`): hart `k` of `cpus` at `n + k`, device `k` of
`DevId.all = [uart0, uart1, plic, virtio]` at `n + 8 + k`.

### What stage 2 hands it

- The trace invariant, whose predicate is the toy's (`toyRecord_obsPred`).
- `powerBootRes0`: the page table root's variable; `genCertAt0 gen E`, with `eraRegistered gen
  E` for the link; then the rows of `powerBootRows`.  The rows are each hart's register cells
  but the pins, every byte's history, a fresh context token and an empty lock set per hart, the
  kernel map's authority and static claims, the wire invariant, each device's mirror half at
  reset, the trivial console claim, the empty turn and tickets, the era's half of the disk's
  mirror, the swap receipt, the empty lent resource, and the crash invariant at `writeCrash`.
- The era's registry opened with no promise.
- `forkedRecs`: for each of the twelve threads, the registry's record of its children (none)
  and half of the record of its bill (empty).

Part one is a model update at `⊤ \ ↑erasN`; part two, after the base registers the registry,
is handed `genCertAt gen E`.  The fancy updates of the set-up lemmas (`flagP_alloc`, the device
invariants' births) enter part one through Lantana's `fupd_mupd_elim`.

### The promises, in part one

| thread | promise | layer | lemma | reserve |
|---|---|---|---|---|
| `n` (hart 0) | `stores` | 0 | `promise_new_under` (`WpAtPromise.lean`); its record and layer go to `flagP_alloc` | task M2e's |
| `n` (hart 0) | `sends 0`, `sends 1` | 1 | gap, see below | task M2e's |
| `n + k`, `k = 1..7` | `leaves (cpus[k])` | 1 | `leaves_new` (`BootPromise.lean`) | `secReserve` |
| `n + 8` (first UART's root) | `pops 0` | 0 | `uart_boot` (`UartRoot.lean`) | `ℵ + ℵ · ▽` |

No promise is made under the second UART, the PLIC or the disk.

The gap: `promise_new_under` takes the thread's children at `∅` and its bill at `∅`, so it makes
one promise per thread.  The primary needs three.  The general form is a few lines from its two
parts, `CrashRegistry.promise_create_true` and `bill_obl_new`, which already take any children
`K` and bill `B`.  The brief of M2e asks for this lemma as the boot's part.

### The link at the tags

The tags are the eleven promises above.  `(eraSpec gen).link tags` is `toyLink gen tags` by
`rfl` (`eraSpec_link_toy`).  Its four parts at era `E`:

- `eraRegistered gen E`, from `genCertAt0`;
- `storesPart`, by the tag of `stores`;
- `leavesPart`, by the seven tags `leaves x` (every `x ≠ primary` is in `cpus.tail`);
- `sendsPart`, the quarter of the first UART's mirror at `Uart.reset` that `uart_boot` returns,
  covered at any tags because the queue is empty (`covered_empty`).

Each creation answers that its key was free, which keeps the earlier tags in the map.

### The weakest preconditions, in part two

`forkedWPs` asks, per thread, for half of the record of its bill `B` and its weakest
precondition at zero counts and `B`.  The half of the bill is the one `forkedRecs` handed over,
after the promises joined it.

| thread | `B` | weakest precondition from | status |
|---|---|---|---|
| `n`, hart 0 | `{stores, sends 0, sends 1}` | task M2e's theorem at `ToyHart ⟨E, gen, n⟩`, through `hartWPAt_of_wpHartIn` | gap: M2e has not landed |
| `n + k`, harts 1 to 7 | `{leaves x}` | `secondary_hartWPAt` (`BootPromise.lean`) at `ToyHart ⟨E, gen, n + k⟩` | exists |
| `n + 8`, first UART | `{pops 0}` | `root_start` (`UartRoot.lean`) at `toyI E gen (n + 8)` and counts 0, then `wpDevAt_eq` | exists |
| `n + 9`, second UART | `∅` | `uartInv_alloc` (`Devices.lean`), `uart1_safe_toy` (`UartPinned.lean`), `devWPAt_of_wpDev` | exists |
| `n + 10`, PLIC | `∅` | `plicInv_alloc`, `plic_safe` (`Devices.lean`), `devWPAt_of_wpDev` | exists |
| `n + 11`, disk | `∅` | `disk_boot` (`Boot.lean`: `diskReq_setup`, `disk_req_safe`, at `toyRecord_crashPred`), `devWPAt_of_wpDev` | exists |

What each takes, beyond the certificate:

- The secondaries take the kernel's text (`image_carve`, `text_of_cells`), the flag's invariant
  with its promise (`flagPInv γ k (.thread n)`, from `flagP_alloc`), `secPromise` (from
  `leaves_new`), the carved cells (`harts_carve`) and the context token.
- The first UART's root takes `rootCtx`: the invariant `uartLinkInv` from `uart_boot`, the
  registry from `genCertAt`, `genCertAt0` and the trace invariant.  It also takes the root's
  records from `uart_boot` (`rootRec`, `popsCur`, `sentLb`, the fuel of `pops 0`), and
  `heq` (`toyRecord_obsPred`).
- The primary, by task M2e's brief, takes its carved cells, the kernel's text, the flag's
  invariant with its token `flagPrim`, `uartLinkInv` with the counter's half at 0 that
  `uart_boot` returns, the disk's invariant and stage token from `disk_boot`, and the records of
  its three promises with their reserves.

Two smaller gaps, both assembly.  `flagP_alloc` takes the flag's cells in `flag_alloc`'s form,
and `image_carve` gives them over `flagAddrs`; the conversion is the first half of
`flag_of_cells` (`Boot.lean`), not yet its own lemma.  `devices_boot` (`Boot.lean`) sets the
devices up for the trivial trace predicate and the first UART without the link; the toy needs
its variant with `uart_boot` for the first UART and `uart1_safe_toy` for the second.

## Build

`cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green at the task's commit, 643 jobs, and
again after the merge of `agent/mach-toy-next`, 643 jobs.  `#print axioms` prints the same
three after the merge.  The only warning is the old one, `toy/MachCSL/WpDev.lean`, `if_pos`
deprecated.
