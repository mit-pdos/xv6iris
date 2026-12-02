# Task M2b2: the report

Branch `agent/sub-agent-a89c1be325c500e9b`.  Brief: `briefs/M2b2-merge-and-retries.md`.

Both milestones are done.  `swp` and every rule at a bill no longer carry a condition on the
bill.  The ledger pays a blocked retry from its own fairness witness of the hart's progress
assumption.  One thing in the design changed from the M2b report.  A witness allocated in front of
a step cannot reach that step through Lantana's lifting lemma, so the overlay now has a copy of
the lemma's chain with a model update in front of the step (`toy/MachCSL/LiftMupd.lean`).  The
section "What was refuted" says why.

## Milestone 1: the line on the whole base

Commit `d4978f50a`, a merge of `agent/mach-toy` at `7fd192569`.  I messaged the integrator when
its gate went green.

- `PowerSpec.lean` was deleted by the lane.  Its four passage lemmas (`threadId_atThread`,
  `hartWPAt_of_wpHartIn`, `hartWPAt_of_wpHart`, `devWPAt_of_wpDev`) are now in a block at the end
  of `Power.lean`.
- `powerOn`, `powerCut`, `powerRule`, `powerAdequacy` and `riscvPowerAdequacy` keep their
  statements.
- Four statements changed, because since M2b a hart's proof is at the thread of its instance:
  - `hartWP gen j cpu m := forkWPAt j (Expr.hart gen cpu m)`, where it was `forkWP …`, which
    held at every id.  `forkWPAt` is new, in `WpDev.lean`.
  - `hartWP_loop gen j cpu : hartWP gen j cpu (pure ()) = forkWPAt j (Loop gen cpu)`.
  - The boot premise of `bootHook_noPromise`, `wp_power_noPromise` and
    `riscvPowerAdequacy_noPromise` now starts with `∀ (n : Nat)`, the pool's length.  It gives
    `[∗list] k ↦ cpu ∈ cpus, hartWP gen (n + k) cpu (pure ())`.
  - `MachGS.ofEra E gen cP cI j` sets `thread := j`.  `wpLoop_ofEra … j cpu` concludes
    `hartWP gen j cpu (pure ())`.
- New module `toy/MachToy/HartsAtThread.lean`.  `primary_hartWP` shows that a boot client can
  use `primary_safe` at the instance of the primary's thread (`toyEraAt E gen j`).  The resources
  read at any thread's instance are the same ones by `rfl`.
- Gate: 621 jobs, green.

## Milestone 2, first commit: the assumption

Commit `da3dd7b05`.  It touches only `MachCSL/Liveness/` and the one use in
`toy/MachCSL/WpAtWait.lean`.

`Fairness.Hart.pending` before:

```lean
def pending (i : Nat) (c : Cfg Expr GState) (x : CPU) (pa : PAddr) (n : Nat) : Prop := ∃ o k,
  hartAt i c x (.impure (.inl (.ok o)) k) ∧ ramBytes pa n ∧
  match o with
  | .memRead req => akExcl req.accessKind = true ∧ pa = req.pa ∧ n = req.size
  | .memWrite req _ _ => pa = req.pa ∧ n = req.size
  | _ => False
```

After: the same without `ramBytes pa n ∧`.  The doc of `Idx.hart` says so too.

Every lemma of the family is proved again.  Some statements had to change, because without
`ramBytes` a pending access may lie on devices.

| lemma | change |
|---|---|
| `Hart.served_of_unblocked`, `Hart.exists_served` | take `ramBytes pa n` |
| `Hart.moves_of_unblocked` (new) | an unblocked step is an event step; `Hart.changes` uses it |
| `Hart.pending_of_blocked`, `enabled_of_blocked_step` | take `¬ devBytes pa n`: the device arm of `evStep` does not look at reservations |
| `resvRam` (new, `Cycle.lean` §4b) | every reservation lies in RAM; `resvRam_step`, `resvRam_run`, `resvRam_boot`, `not_devBytes_of_blocked` |
| `enabled_until_hit`, `progressOrCut_of_strongFair`, `strongFair_iff_progressOrCut`, `response_of_strongFair`, `strongFair_iff_response` | take `resvRam` at the behaviour's start, true of a booted state |
| `Hart.entry` (`Owned.lean`) | concludes `Hart.access o`, a store or an exclusive read |

- No name listed in `tools/audit/liveness.txt` changes or disappears.  Six of them changed
  statement: `pending_of_blocked`, `served_of_unblocked`, `exists_served`,
  `progressOrCut_of_strongFair`, `strongFair_iff_progressOrCut` and `strongFair_iff_response`.
- `lake build MachCSL` in the root: 737 jobs, green.

## Milestone 2: the ledger

### The hart's entry

The hart's entry (`toy/MachCSL/Ledger.lean`):

```lean
| .hart _ _ m => iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪SailBelow.wellFounded, m⟫) ∗
    hartFair j B)
hartFair j B := ∃ e, Fair.count (.hart j) e ∗ Obl.fuels B 1 ∗
  (hartWit j e B ∨ Obl.fuels B (1 * ▽))
hartWit j e B := ∃ kw α P, Fair.wit kw (.hart j) e ∗ Fair.fuels kw α P ∗ ⌜covers P B⌝
hartUnit := 1 + 1 * ▽        hartLarge := hartUnit * ℵ + hartUnit
```

- The entry holds the count of `hart j`.  So a thread's weakest precondition holds the counts of
  `thOwns i := fun f => f.owner = i ∧ f ≠ .hart i`.  This holds for harts and device threads
  alike, so forks are uniform.  A device's entry drops the count.
- `covers P B` says that the package releases one unit of each obligation of `B` per credit.
- A device thread's entry is unchanged.

### The base lemma

`wpHartAt_lift_gen` (`toy/MachCSL/Wp.lean`) changes in three places:

```lean
      ∀ m' σ', ⌜hartStep cpu m g.m m' σ'⌝ ={∅}=∗
        (⌜m ≠ .pure ()⌝ ∨ Obl.fuels B hartLarge) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), ⌜m' = m → Rf = ∅⌝ ∗ Wit.layers R ∗
          Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = …⌝ -∗ Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (thOwns i) (fun f => c f + (mv f).grants) -∗ ▷ (…)
```

- **Payment.**  Every step from a term other than `pure ()` is the ledger's to pay.  The
  restart is paid by the caller, with `hartLarge` of each obligation of the bill.
- **No witness at a retry.**  The caller names no fairness witness at a blocked retry.
- **Counts.**  The counts are those of `thOwns i`.

How the base pays each kind of step:

- **In front of every step.**  `hartFair_refresh` makes a base model update at the step's
  position.  If the entry has no witness, it allocates one of `hart i` at the entry's count and
  fills its package from the fuel of the next package.
- **A blocked retry.**  It is a refused attempt of `hart i` (`blockedStep_drop`, the one lemma
  that the choice between the ways of closing the gap changes).  The reserve pays it and the base
  names the entry's witness.  The witness's credit refills the reserve (`hartPackage_refill`).
- **A step below, or the restart.**  The rank, or the caller's `hartLarge`, frees one unit and
  `1 * ▽` of each obligation (`hartRank_step`).  The unit pays the step.  The `1 * ▽` is the
  fuel of the next package, since a grant of `hart i` leaves the old witness behind.
- **The counts.**  The base merges the entry's count with the thread's counts, hands them in,
  and splits them back afterwards (`countsOn_merge_hart`, `countsOn_split_hart`).

### Lemmas changed or removed above the base

- `lwp_hart_step` now takes the counts from its callback, the part `S` and `c`, and gives the
  callback the step's position.
- `wp_dead`, `wpHartAt`, `forkWP`, `forkWPAt`, `devWPAt`, `wpDevAt`, `hartWPAt` and
  `forkedWPs` are at `thOwns`.
- `ledger_append` gives the counts of `thOwns`.
- `bill_obl_new` keeps its statement.  It now gives the entry `hartLarge` of the new obligation.
- `retriesPaid`, `noBlocked`, `retriesPaid_empty`, `retriesPaid_acc`, `swp_event_paid` and
  `wpHartIn_lift_below` are gone.  `wpHartIn_lift_paid` replaces the last one: it covers a step
  from a term other than `pure ()`, at any bill.
- `swp` has no `retriesPaid` premise.  `swp_wpHartIn`, and every schema and rule of `WpAt.lean`,
  take `Obl.fuels B hartLarge` for the boundary.  It was `Obl.fuels B ℵ ∗ retriesPaid B cpu`,
  and `lapFuels` and `lapMeasure` count in `hartLarge`.
- `wpHartAt_store_wit` (D2) is gone: the base does what it did.
- `wpHartAt_load_wit` and `swp_memRead_wit` are adapted: they give the fact `m' = m → Rf = ∅`,
  and `thOwns`.

## The merge of the lane's branch before the final gate

Commit `08aa166ed` merges `agent/mach-toy` at `eb000e7f0`: tasks T1e, U3, G2 and M2c.

- **The conflict.**  The one conflict was in `toy/MachCSL/WpAt.lean`.  The lane turned
  `LdWaitAt` into the theorem `wpIn_m_ld_wait`; the line had removed `retriesPaid`.  It is
  resolved to the lane's theorem, at the payment `Obl.fuels B hartLarge`.
- **The rules that lose `retriesPaid B cpu`.**  `wpIn_m_lhu_wait` (`WpMmodeWait2.lean`),
  `flag_spin_wait`, `flag_lap_wait` and `flag_wait_phase2` (`MachToy/FlagWait.lean`).  Their
  `Obl.fuels B ℵ` became `Obl.fuels B hartLarge`, including in `flag_wait_phase2`'s `hP`.
- **Unchanged.**  `wpLoopB_fresh_wit` took no `retriesPaid` and is unchanged.  `Slots.lean`,
  `Boot.lean` and `Safe.lean` build unchanged.  The change of the entry and of the counts reaches
  them only through `riscvPowerAdequacy_noPromise`, `bootHook_noPromise` and `wpLoop_ofEra`,
  whose statements milestone 2 does not change.  `powerAdeqBirth`, `ledger_init` and the functor
  list are unchanged.  `forkedWPs` and `hartWPAt` changed inside: their counts are those of
  `thOwns`.

## How the base's statements changed, for proofs written against the old ones

`thOwns i := fun f : Fairness.Idx => f.owner = i ∧ f ≠ .hart i` (`Ledger.lean`).

- **`wpHartAt i c B cpu m`**: `genCert -∗ Fair.countsOn (thOwns i) c -∗ billIs i B -∗ lWP …`.
  The counts were `Fair.countsOn (fun f => f.owner = i) c`.
- **`wpDevAt i c B d tid m`**: the same change of the counts.
- **`forkWPAt i e`, `forkWP e`**: `∀ c, Fair.countsOn (thOwns i) c -∗ billIs i ∅ -∗ lWP e @ i; ⊤ …`.
  `forkWP` also quantifies over `i`.
- **`lwp_dev_step`**: only the counts change.  The premise is `Fair.countsOn (thOwns i) c` and
  the callback's continuation gets `Fair.countsOn (thOwns i) (fun f => c f + grants)`.  In the
  proof the hand-in part is `thOwns i`, through `thOwns_of_dev`: `hart i` is never enabled at a
  device thread.
- **`lwp_hart_step`**: three changes.
  - It takes no counts: the premise is `billIs i B` alone.
  - The callback receives the step's position `n` (`∀ tp g es n`).  After the first update its
    goal is `|=[n]=>m (⌜Reducible⌝ ∗ ∀ es' e₂ g₂, …)`.  A proof that makes no model update
    writes `imodintro` there.
  - After the step the callback chooses the counts it hands in: `∃ G G' R Rf S c,
    ⌜∀ f, Fairness.Idx.owner f = i → (Fairness.Idx.action f).enabled (tp, g) → S f⌝ ∗
    thCarriers i G ∗ (payment) ∗ Wit.layers R ∗ Fair.witnesses Rf ∗ Fair.countsOn S c ∗ …`.
    The continuation gets `Fair.countsOn S (fun f => c f + grants)`.  The rest is unchanged.

  The count of `hart i` is now in the entry, `ledgerEntry_hart`:
  `thCarriers i B ∗ Obl.fuels B (hartUnit * ⟪…, m⟫) ∗ hartFair i B`.  So a proof hands in
  `S := fun f => f.owner = i`, with the entry's count merged in (`countsOn_merge_hart`), and
  splits the counts back afterwards (`countsOn_split_hart`), as `wp_dead` does.  At a dead hart
  the entry's count comes out with `ledgerEntry_hart_count`, and the entry at the empty bill is
  `ledgerEntry_empty i e he n : thCarriers i ∅ ∗ Fair.count (.hart i) n ⊢ ledgerEntry i e ∅`,
  which gained the count.  A device's entry at the empty bill is `ledgerEntry_dev_empty`.
- **`wpHartAt_lift_gen`**: three changes.
  - **Payment.**  It was `(⌜SailBelow m' m⌝ ∨ Obl.fuels B ℵ)` and is now
    `(⌜m ≠ .pure ()⌝ ∨ Obl.fuels B hartLarge)`.
  - **No witness at a retry.**  The caller's witnesses are `∃ R Rf, ⌜m' = m → Rf = ∅⌝ ∗
    Wit.layers R ∗ Fair.witnesses Rf ∗ …`, where they were `∃ R Rf, Wit.layers R ∗ …`.
  - **Counts.**  The counts in the continuation are `Fair.countsOn (thOwns i) …`.
- **`wpDevAt_lift_gen`**: only the counts change, to `thOwns i`.  The payment stays
  `(⌜DevBelow m' m⌝ ∨ Obl.fuels B ℵ)`.
- **Removed.**  `ledgerEntry_hart_below`, `ledgerEntry_hart_large` and `ledgerEntry_hart_step`
  are gone; their replacements are `hartRank_below`, `hartRank_large` and `hartRank_step`, on
  the rank's fuel.

A secondary's proof that takes `retriesPaid B cpu` as a premise drops it.  The rules of
`WpAt.lean`, `WpMmodeWait2.lean` and `FlagWait.lean` no longer take it.  Their boundary is paid
by `Obl.fuels B hartLarge`, where it was `Obl.fuels B ℵ`.

## The measure

The measure is taken at `08aa166ed`, after the merge.  The overlay's build directory was
emptied, so every module was elaborated again.  Then one call built the lane's gate, every
linked module and every overlay file:

```
cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy +MachCSL.WpAt \
  +MachCSL.WpMmodeWait +MachCSL.WpMmodeWait2 +MachCSL.Ledger +MachCSL.WpDevDisk +MachCSL.WpWire \
  +MachCSL.UMemMisPlan +MachCSL.WpMmodeDev4 +MachCSL.WpMmodeShared2 +MachCSL.DiskImgRange \
  +MachCSL.HartCustody <the 286 linked modules> <the 24 overlay files>
```

| measure | value |
|---|---|
| jobs | 790, green, 9 minutes 7 seconds of wall time, 31 minutes of CPU at 4 threads |
| linked modules elaborated again | 286 of 286 (285 of `MachCSL/` and `Xv6.UmodeArith`), none changed, none fails |
| overlay files built | 24 of 24 |
| toy modules built | 25 |
| the lane's gate alone, before the fresh build | 633 jobs, green |
| `relink.sh` | `287 linked, 8 replaced, 16 new` |
| `lake build MachCSL` in the root | 737 jobs, green |
| `declaration uses 'sorry'`, `admit`, `axiom`, `native_decide` | none |
| raised limits | the two `set_option maxHeartbeats 4000000` of D2 and M2a, on `wpLoopIn_m_base` (`WpAt.lean:122`) and `wpLoopIn_m_base_obl` (`WpAt.lean:438`); no new one |

Before the merge, at `6ed6245c7`, the same fresh build with the old gate was also green: 780
jobs, 9 minutes 13 seconds.

## What was refuted

1. **The refresh through Lantana's lifting lemma.**  The witness of `hart i` must be allocated
   after the grant that leaves the old one behind, and before the next blocked retry.  That is a
   model update.  Lantana's `lwp_stateInterp_mupd` gives one in front of the step, but at a
   separate opening of the state interpretation.  The step then opens the interpretation again
   and sees only `hartFair`, not that the entry has a witness.  Lantana's step does have a base
   model update between the opening and the step (`lwp.step`), but its lifting lemmas drop it.
   So `toy/MachCSL/LiftMupd.lean` copies the chain with that update kept:
   `lwp_lift_step_gen_si_late`, `_gen_later`, `_or_crashed_later` and
   `_or_crashed_later_owned`, each with `_mupd` added to its name, about 300 lines of Lantana's
   proofs.  They belong in Lantana.
2. **The response theorems with `Hart.pending` without `ramBytes`.**  These fail on a behaviour
   where another hart's blocking reservation covers a device byte.  The pending device store can
   then leave by the device arm without a hit.  The fix is the invariant `resvRam` at the
   behaviour's start.

## What the device side needs (stage M3)

- `Dma.pending` still requires `ramBytes`.  A DMA write blocked by `anyReserve` therefore
  retries without an attempt of `dma i tid`, the same gap as the harts' had.
- The device's entry needs a fairness part for `dma i tid` like `hartFair`.  The task's count
  would move to the entry.  The device's rank would be scaled by `hartUnit`.
- The device's base lemma would need the refresh, through `lwp_lift_step_or_crashed_later_owned_mupd`.
- `wpDev` needs the thread, as the M2b report said.
- A device thread's counts are already those of `thOwns`.

## What the next task and the toy's hart proofs need to know

- **The rules at a bill.**  Every rule of `WpAt.lean` takes `Obl.fuels B hartLarge` for its
  boundary and nothing else.  A proof that holds `ℵ` units must hold `hartLarge` units.
  `bill_obl_new`'s reserve `μ` is the caller's to choose, so a client asks for `hartLarge`.
- **The load with a wait.**  `swp_memRead_wit` is unchanged for its callers.  The floor receipts
  of the next task attach to `fresh`, which `thOwns` keeps in the thread.
- **Exact counts.**  Since the count of `hart i` is the ledger's, a client never sees it.  A wait
  on `fresh i t a` at exact counts uses `thOwns i` (`wpHartAt_load_wit`).
- **The toy's hart proofs** are at the empty bill and need no change.  `MachToy/Boot.lean`, not
  built, must build each hart's instance at its thread (`toyEraAt E gen (n + k)`,
  `primary_hartWP`).
