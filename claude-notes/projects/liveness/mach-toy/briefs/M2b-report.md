# M2b: the thread in the ambient instance; the ledger's retries stopped

The objection is right, and I built milestone 2 as the brief has it.  If the base kept the
witnesses its thread waits on, their credits would be one more parameter of the hart's weakest
precondition, like the counts.  A rule stated with `swp` is uniform in such a parameter.  At the
next boundary the proof unfolds `wpHartAt` and finds the kept credits at some value, with nothing
that relates it to the value at the lap's start, so it cannot tell that this lap added one.

The pure fact the proof does know, that its load read 0 and so read before the store, does not
help.  To tie it to a credit, the base would have to record each refused attempt under a name the
proof can find again, such as the view the load read at or the attempt's index.  Two laps read at
the same view, and the uniform leaf gives no index.  In ToyMach the credit reaches the proof at
the load's step, and with the thread in the instance it does here too: `swp_memRead_wit` is an
ordinary `swp` rule that names a witness of `fresh threadId t a`.

Milestones 1, 2 and 4 are done.  Milestone 3 stopped at a gap in MachCSL's own definitions, not
in Lantana.  A store whose footprint is not wholly in RAM can be blocked and retried, but it is
not an attempt of the hart's progress assumption, so no witness of `hart i` gets a credit there.
So `retriesPaid` stays.

Written 2026-12-02 by the prover of task M2b (Claude, Opus 5.5), on branch
`agent/sub-agent-a89c1be325c500e9b`.

| milestone | commit | state |
|---|---|---|
| 1. the line on P1a's base | `415148896` (merge of `agent/mach-toy` at `a73f9fe4d`) | gate green, 601 jobs |
| 2. the thread in the ambient instance | `7b24817f8`, docs `690fa9696` | gate green; all 286 linked modules green |
| 3. the ledger pays blocked retries | none | stopped; see below |
| 4. the measure and the merge's readiness | `446602e08` (merge of `agent/mach-toy` at `82c144b3c`, stage M5's line) | green on an emptied build directory, 774 jobs |

## What `MachGS` gained

One field and two names (`toy/MachCSL/Resources.lean`):

```lean
  thread : Lantana.ThreadId          -- a field of `MachGS`, after `gen`

def threadId [MachGS GF] : Lantana.ThreadId := MachGS.thread (GF := GF)

@[reducible] def MachGS.atThread (I : MachGS GF) (j : Lantana.ThreadId) : MachGS GF :=
  { I with thread := j }
```

`wpHart`, `wpLoop` and `swp` are at `threadId`:

```lean
def wpHart (cpu : CPU) (m : SailM Unit) : IProp GF :=
  iprop(∀ c : Fairness.Idx → Nat, wpHartAt (threadId (GF := GF)) c ∅ cpu m)

def swp (cpu : CPU) {X : Type} (m : SailM X) (Φ : X → IProp GF) : IProp GF := iprop%
  ∀ (B : Lantana.OblIds) (C : SailM X → SailM Unit), ⌜MCtx C⌝ →
    retriesPaid B cpu -∗ (∀ v : X, Φ v -∗ wpHartIn (threadId (GF := GF)) B cpu (C (pure v))) -∗
      wpHartIn (threadId (GF := GF)) B cpu (C m)
```

The explicit forms `wpHartAt i c B` and `wpHartIn i B` stay.  No statement of a linked file
changed.  The proofs that changed are `wpHart_dead`, `wpLoop_bupd`, `wpLoop_fupd`,
`wpHart_lift_obs`, the four laws of `swp`, its four event rules that apply the base lemma, and
`wpHart_startAuth_fupd` in `HartCustody.lean`.  The statements that changed are all in the
overlay's own files:

| declaration | file | now |
|---|---|---|
| `wpHartAt_of_wpHart` | `Wp.lean` | at `threadId`, no thread argument |
| `wpHart_iff_wpHartIn` | `Wp.lean` | `wpHart cpu m ⊣⊢ wpHartIn threadId ∅ cpu m` |
| `forkWP_of_wpHart` | `WpDev.lean` | at `threadId`: the uniform `forkWP` no longer follows from `wpHart` |
| `swp_wpHartIn`, the schemas and rules at a bill of D2 and M2a | `WpAt.lean` | no thread argument; target `wpLoopB B cpu := wpLoopIn threadId B cpu` |
| `swpAt`, its laws, the stage specifications at a thread | `WpAtThread.lean` | removed: `swp` is at one thread already |
| `swpAt_memRead_wit` | `WpAtThread.lean` | `swp_memRead_wit`, at `threadId` |

The passage a client needs is definitional, because `I.atThread j` has `I`'s era, generation and
group (`toy/MachCSL/PowerSpec.lean`, section "The passage from a thread's instance"):

```lean
theorem threadId_atThread (I : MachGS GF) (j : ThreadId) :
    @threadId GF (I.atThread j) = j

theorem hartWPAt_of_wpHartIn (I : MachGS GF) (j : ThreadId) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) (c : Fairness.Idx → Nat) :
    @wpHartIn GF (I.atThread j) j B cpu m ⊢@{IProp GF}
      @hartWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) j c B cpu m

theorem hartWPAt_of_wpHart (I : MachGS GF) (j : ThreadId) (cpu : CPU) (m : SailM Unit)
    (c : Fairness.Idx → Nat) :
    @wpHart GF (I.atThread j) cpu m ⊢@{IProp GF}
      @hartWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) j c ∅ cpu m

theorem devWPAt_of_wpDev (I : MachGS GF) (i : ThreadId) (d : DevId) (tid : TaskId)
    (m : DevProg d) (c : Fairness.Idx → Nat) :
    @wpDev GF I d tid m ⊢@{IProp GF}
      @devWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) i c ∅ d tid m
```

At a power-on the client builds the instance of the `k`-th hart as `I.atThread (n + k)` and
proves `wpLoopB B cpu` there.  `hartWPAt_of_wpHartIn` at the counts zero then gives the hart's
part of `forkedWPs`.  A device thread stays uniform in the thread: at a fork, any instance of the
era serves, and `devWPAt_of_wpDev` gives the new thread's weakest precondition at the id that
`wpDevAt_fork` reports.  The proofs of the passage are `exact forall_elim c`: the defeq between
`wpHartAt` at `I.atThread j` and `hartWPAt` at `I` goes through.  P1b's pitfall did not appear,
because no lemma unfolds `I.atThread j` inside a goal of the proof mode.

## Milestone 3: where it fails

The design was the D2 note's, made concrete.

- **The hart's entry.**  It holds the count of `hart j` (`Fair.count`, which `countsOn_take`
  splits off) and a reserve of one unit of each obligation.  It also holds either a witness of
  `hart j` at that count, with a package of one unit of each obligation per credit, or, after a
  granted access, the fuel of the next package.
- **The thread's counts.**  The thread's weakest precondition would hold the counts of
  `owner = j ∧ f ≠ hart j`.
- **The rank's fuel.**  It is scaled by `U = 1 + 1 · ▽`, so that each step below frees one unit
  to pay and one package entry (`Obl.fuel_mul`, as `embedFuels_decr` does).  The boundary would
  cost `U · ℵ + U`.
- **A blocked retry.**  The reserve pays it, the base names the entry's witness, and the refused
  attempt's credit refills the reserve from the package.
- **A granted access.**  The witness goes stale.  A model update in front of the base lemma
  (`mupd_lwp`, through `mupd_of_stateInterp`) allocates the next witness at the new count, since
  allocation is a model update.

It fails at a blocked retry whose footprint is not wholly in RAM.  `blockedStep`
(`MachCSL/Lang.lean:530`) blocks any write, and any exclusive read, that another hart's blocking
reservation overlaps.  `Hart.pending` (`MachCSL/Liveness/Fairness.lean:915`), the enabling
condition of `hart i`, requires `ramBytes pa n`.  At a blocked store that straddles RAM's
boundary, `hart i` is not enabled, its move is `stay`, and the ledger's witness gets no credit.
The reserve paid this retry and nothing refills it, so the next retry cannot be paid.  The two
generic rules that take blocked retries, `swp_event_step_dep` and `swp_event_step_dep_lc`, do not
know their event's footprint.  Their callers, the eleven leaves in five linked files, know it
from their resources, but their statements do not hand it to the generic rule.

The three attempts, each to the point where it fails:

1. **The ledger's witness**, as above.  It fails at the straddling retry: no credit.
2. **RAM from the machine.**  The blocking reservation overlaps the footprint in one byte.
   `resvInv` says that the reservation's bytes have histories, so they are RAM, and says nothing
   of the footprint's other bytes.
3. **Another payer.**  The rank does not drop at a retry, since the term stays.  The caller's
   statement has no fuel.  Such a hart is stuck once the reservation goes, but it is not crashed,
   so its steps are not free.

What would close it is MachCSL's, not Lantana's:

| change | file | cost |
|---|---|---|
| `blockedStep` blocks only an access whose footprint is in RAM; a straddling access is stuck at once, as it is once the reservation is released | `MachCSL/Lang.lean`, a main-tree file | a few proofs that case on `blockedStep` (`DiskOf`, `ObsTrace`, `DecodeBridge`, `URunRW`, `Liveness/Cycle`) |
| `Hart.pending` without `ramBytes` | `MachCSL/Liveness/Fairness.lean` | a declared assumption changes, which the owner reviews |
| the generic rules' callback states the footprint in RAM at a blocked step | `Wp.lean` and five linked files | six statements change and eleven leaves' proofs |

Judgment: the first.  It makes the language match the assumption, and no statement of a rule
changes.  With it, I expect the design to close as described.  That is not checked, since the
brief says to stop.

The ledger's entry and the base lemma are as they were.  The entry is
`thCarriers j B ∗ Obl.fuels B ⟪SailBelow.wellFounded, m⟫` for a hart.  `wpHartAt_lift_gen` takes
`(⌜SailBelow m' m⌝ ∨ Obl.fuels B ℵ)` for each step.  With the change above, its statement would
change in three places:

- the payment becomes `⌜m ≠ .pure ()⌝ ∨ Obl.fuels B (U · ℵ + U)`;
- the callback names no fairness witness at a blocked retry (`⌜m' = m → Rf = ∅⌝`);
- the thread's counts exclude `hart i`.

The last change also changes `wpHartAt`, `hartWPAt`, `devWPAt`, `forkWP` and the counts that
`ledger_append` hands a forked thread.  `bill_obl_new` and `bill_erase_discharged` would keep
their statements.

A device thread has the same kind of retry: a DMA write blocked by a reservation
(`DevBelow.of_devStep`).  Stage M3 will need it paid the same way, from a witness of `dma i tid`
in the device's entry, and the same question about the footprint arises (`Dma.pending` requires
`ramBytes`).  Stage M3 will also meet the device side's uniformity in the thread.  The UART root's
loop head under its standing promise waits on its arm, `arm i k`, a fairness witness that names
the thread, so `wpDev` will need the thread too.

## The measure

After the merge of the lane's branch, with stage M5's line, the build directory was emptied, so
that every module was elaborated again.  Then one call built the gate and the rest of the
linked modules:

```
cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt +MachCSL.Ledger \
  +MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan +MachCSL.PowerSpec <the 286>
```

| measure | value |
|---|---|
| jobs | 774, green, 9 minutes 9 seconds of wall time, 30 minutes of CPU at 4 threads |
| linked modules elaborated again | 286 of 286 |
| linked modules that re-check with no change to them | 286 |
| linked modules that fail | 0 |
| overlay files built | 19 of 20; the twentieth, `HartCustody`, is outside the gate's cone and builds on its own (`lake build +MachCSL.HartCustody`) |
| toy modules built | 14 |
| `relink.sh` | `289 linked, 6 replaced, 14 new` |
| `declaration uses 'sorry'` | none |

The three instruction rules at a bill of D2 (`wpIn_m_li`, `wpIn_m_sd_au`, `wpIn_m_ld_auv`) build
at the ambient thread, and each still takes `retriesPaid B cpu`, because milestone 3 did not
close.  The raised limits are the two `set_option maxHeartbeats 4000000` of D2 and M2a, on
`wpLoopIn_m_base` (`WpAt.lean:122`) and `wpLoopIn_m_base_obl` (`WpAt.lean:421`), as on the
schema they copy.  No new one.

## What was refuted

With the thread in the ambient instance, no statement of an event rule, a stage specification or
an instruction rule changed: the 286 linked modules re-check as they are.  That half of the
hypothesis holds.  The other half does not, because milestone 3 did not close: a condition on
the bill stays.  `swp` still takes `retriesPaid B cpu`, and so does every rule at a bill that is
not empty, the three instruction rules of D2 among them.

## What the next task and the toy's hart proofs need to know

- **The load with a wait.**  `swp_memRead_wit` (`toy/MachCSL/WpAtThread.lean`) is the leaf at
  the event level.  The `ld` with a wait needs its form at the Sail primitive, beside
  `swp_sail_mem_read_plain_auv`, and the main tree's scripts of
  `swp_checked_mem_read_load8_M_auv` and `execSpec_ld_auv` run again with it.  `swp_run` works on
  them as it is.  `LdWaitAt` in `WpAt.lean` is the statement to prove.
- **The floor receipts.**  They remove the disjunct `Fair.granted (fresh threadId t a) (e + 1)`
  from the leaf's refused case.  The credit then reaches the proof at the load's step, as in
  ToyMach.
- **The hart proofs.**  Each hart is proved at `I.atThread j`.  Every definition that does not
  read `thread` is the same at `I` and at `I.atThread j` by definitional unfolding, so an
  invariant made at the era's instance serves every hart's.  State such lemmas at a named
  instance, as P1b's pitfall advises.
- **P1b's `Power.lean` and `Adequacy.lean`.**  `MachGS.ofEra` must set `thread`.  The power-on
  builds each hart's instance with `atThread (n + k)` and uses `hartWPAt_of_wpHartIn`.
  `forkWP_of_wpHart` now gives the weakest precondition at the instance's thread, not the uniform
  `forkWP`.  P1b's files were not on the lane's branch at the end of this task, so I did not
  build them.
