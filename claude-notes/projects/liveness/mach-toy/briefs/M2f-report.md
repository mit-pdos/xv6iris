# Task M2f: the report

Branch `agent/sub-agent-a89c1be325c500e9b`, commit `557bab290`.  Brief:
`briefs/M2f-floor-receipts.md`.

The hypothesis held.  The base keeps a receipt of the hart's floor for every grant of the
visibility assumption that the hart's counts record, and no linked file's statement changed.
The wait's rules lost their stale case.  A refused load with a witness now gives the credit
and nothing else, and the toy's second phase hands no case to its caller.

## The receipts and where the base keeps them

The receipts are defined in `toy/MachCSL/Wp.lean`:

```lean
def freshRcptsAt (E : EraGS) (i : ThreadId) (c : Fairness.Idx → Nat) (cpu : CPU) : IProp GF :=
  iprop(□ ∀ (t : Nat) (a : PAddr), ⌜1 ≤ c (.fresh i t a)⌝ → floorLbAt E cpu a t)
abbrev freshRcpts (i c cpu) := freshRcptsAt (MachGS.era) i c cpu
```

They sit with the thread's part of the counts, `thOwns i`, which keeps `fresh`.  The ledger's
entry does not change.

- **The weakest precondition.**  `wpHartAt` and `hartWPAt` take the receipts right after the
  counts.
- **The callback.**  The base lemma hands its callback the receipts at the counts before the
  step.
- **After the step.**  The base builds the receipts at the counts after the step
  (`freshRcptsAt_step`).
  - For an assumption the old counts already record, the old receipt stays.
  - For a grant the step makes, the step is a reset of `fresh i t a`.  By the assumption's
    definition it leaves the hart's floor of `a`, a RAM byte, at or past `t`
    (`fresh_reset_floor`).  The receipt of that floor comes out of the memory-model mirrors at
    the machine after the step (`memModelAt_floorRcpts`, `machInterp_floorRcpts`).
- **A blocked retry** grants nothing, so its receipts are the old ones (`freshRcptsAt_mono`).
- **Forks and power-ons.**  At zero counts the receipts are free (`freshRcptsAt_zero`).  That
  covers a fork and a power-on.

## Every statement that changed

No linked file changed.  In the overlay:

| file | statement | change |
|---|---|---|
| `Wp.lean` | `wpHartAt i c B cpu m` | `genCert -∗ Fair.countsOn (thOwns i) c -∗ freshRcpts i c cpu -∗ billIs i B -∗ lWP …`: the receipts after the counts |
| `Wp.lean` | `wpHartAt_lift_gen` | the callback gains `freshRcpts i c cpu -∗` after `⌜obsWf h g ∧ threadLive …⌝ -∗`, before `machInterp g.m ∗ obsAuth h ={⊤,∅}=∗`; nothing else |
| `Wp.lean` | new | `freshRcptsAt`, `freshRcpts`, `freshRcptsAt_zero`, `freshRcptsAt_mono`, `memModelAt_floorRcpts`, `fresh_reset_floor`, `freshRcptsAt_step`, `machInterp_floorRcpts` |
| `WpDev.lean` | `forkWPAt i e` | `Fair.countsOn (thOwns i) (fun _ => 0) -∗ billIs i ∅ -∗ lWP e …`: at zero counts, where it was `∀ c` |
| `Power.lean` | `hartWPAt gen E i c B cpu m` | `… -∗ Fair.countsOn (thOwns i) c -∗ freshRcptsAt E i c cpu -∗ billIs i B -∗ …` |
| `Power.lean` | `hartWPAt_lwp` | takes `freshRcptsAt E i c cpu` after the counts |
| `Power.lean` | `hartWPAt_of_hartWP` | concludes `hartWPAt gen E i (fun _ => 0) ∅ cpu m`, at zero counts |
| `WpAtThread.lean` | `swp_memRead_wit` | the outcome is `⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ Fair.cred kw 1` |
| `WpAtThread.lean` | new | `machInterp_floorLb`, `countsOn_granted_le`; `MState.afterLoad_view_eq` and `evStep_load_coh` moved here from `WpMmodeWait.lean` |
| `WpMmodeWait.lean` | `waitOut kw t aw e tv` | `⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ Fair.cred kw 1`; `waitOut_rcpt` and `memModel_floorLb_load` are gone |
| `MachToy/FlagWait.lean` | `flagWaitOut` | `(⌜w = 1⌝ ∗ floorLbs cpu flagAddr 8 t) ∨ (⌜w = 0⌝ ∗ Fair.cred kw 1)` |
| `MachToy/FlagWait.lean` | `flag_lap_wait` | the continuation at 0 takes `Fair.cred kw 1` |
| `MachToy/FlagWait.lean` | `flag_wait_phase2` | its continuation is the one wand past the spin; the stale conjunct is gone |

`forkWPAt` moved to zero counts for a reason.  The receipts are free only at zero counts, and
a fork always gives zero (`ledger_append`).  `forkWP`, the uniform form of a forked device
thread, keeps `∀ i c`.

Unchanged statements include:

- `lwp_hart_step`, `lwp_dev_step` and `wpDevAt_lift_gen`;
- `wp_dead`, `wpHartAt_dead`, `wpHart`, `wpHartIn`, `wpLoop`, `wpHartAt_bill`, `wpDevAt`;
- `wpHart_lift_obs`, `wpHartIn_lift_obs`, `wpHartIn_lift` and `wpHartIn_lift_paid`;
- `swp` and every rule;
- `forkWP_of_wpHart`, whose text is unchanged; its meaning moves with `forkWPAt`;
- `forkedWPs`, `bootHook_noPromise`, `wp_power_noPromise` and `riscvPowerAdequacy_noPromise`;
- the toy's `Boot.lean` and `Safe.lean`, which build with no edit.

The texts of `wpIn_m_ld_wait`, `wpIn_m_lhu_wait`, `flag_spin_wait`, the leaf, the stage and the
execute-stage facts are unchanged.  Their meaning changes through `waitOut` and `flagWaitOut`.

### For the two provers who adapt

**The variants of the step lemmas.**  These stand on `lwp_hart_step` and `lwp_dev_step`, which
did not change.

- If a variant unfolds `wpHartAt`, its introduction `#Hcert Hc Hb` becomes `#Hcert Hc #Hr Hb`.
- It passes receipts to the next `wpHartAt` it applies:
  - after a dead step, or any step that grants no `fresh`, `freshRcptsAt_mono`;
  - after a step that may grant one, `freshRcptsAt_step` with `machInterp_floorRcpts`, as the
    base does.
- A variant that applies `wpHartAt_lift_gen` adds `#-` before the machine interpretation in its
  callback's introduction.

Judgment: their adaptation is smallest if the dead-case variant of the hart's base lemma is
written as an edit of `wpHartAt_lift_gen` itself, which already keeps the receipts in both
tails.  A copy of it would have to keep them a second time.

**The secondary under its promise.**  It drops the stale premise.  It also drops the second
conjunct of `flag_wait_phase2`'s continuation and the stale branch of any case split on
`flagWaitOut`.

## The wait's rules as they are now

- `swp_memRead_wit` refutes a grant before the load.
  - The callback holds the receipts at the counts before the step.  For the load's `(t, a)`
    it turns them, at the machine before the step, into the pure fact that if the counts record
    a grant, then `t ≤` the hart's floor of `a`.
  - At a refused load the witness reports a credit or a grant at `e + 1`.  The grant, with the
    counts after the step, shows the count is at least `e + 1` (`countsOn_granted_le`).  A
    refused load grants nothing, so the count before the step is at least one as well.
  - The load read at or past the floor of `a` (`evStep_load_coh`), so it could not have read
    before `t`.
- The leaf `swp_sail_mem_read_plain_auv_wit`, `waitOut`, `wpIn_m_ld_wait` and `wpIn_m_lhu_wait`
  carry the credit alone.
- `flag_spin_wait`, `flag_lap_wait` and `flag_wait_phase2` close the secondary's second phase.
  Each refused lap's credit lowers the witness's budget and pays the next lap, and the phase
  ends past the spin.

## The measure

The measure is taken at `557bab290`.  The overlay's build directory was emptied, so every module
was elaborated again.  Then one call built the brief's gate, the 286 linked modules and the 24
overlay files.

| measure | value |
|---|---|
| the brief's gate alone, before the fresh build | 633 jobs, green |
| the fresh build | 790 jobs, green, 9 minutes 33 seconds of wall time, 32 minutes of CPU at 4 threads |
| linked modules elaborated again | 286 of 286 (285 of `MachCSL/` and `Xv6.UmodeArith`), none changed, none fails |
| overlay files built | 24 of 24 |
| toy modules built | 25 |
| `relink.sh` | `287 linked, 8 replaced, 16 new` |
| `lake build MachCSL` in the root | 737 jobs, green; no file of the root changed |
| `declaration uses 'sorry'`, `admit`, `axiom`, `native_decide` | none |
| raised limits | none new |

## What was refuted

Nothing.  No linked statement changed, and no rule kept the stale case.

## What is left of the hart's base for xv6's switch

- **The dead case in the step lemmas.**  The variants from `lwp_hart_step` and `lwp_dev_step`
  whose accessor may answer that the era is over are another prover's task.  They fold into
  the two base lemmas when they land.
- **The compressed-instruction schema at a bill.**  This is the copy of `wpLoop_m_rvc` with the
  boundary paid by `hartLarge`, the counterpart of `wpLoopIn_m_base`.  It is not made
  (`WpAt.lean`'s header).
- **The device side, stage M3.**
  - `Dma.pending` still requires `ramBytes`.
  - A device's entry needs a fairness part for `dma i tid`, a scaled rank, and the refresh
    through `LiftMupd`.
  - `wpDev` needs the thread.
  - The receipts are a hart's only: a device thread owns no `fresh`.
