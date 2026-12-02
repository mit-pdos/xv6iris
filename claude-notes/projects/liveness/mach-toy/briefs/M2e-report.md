# M2e: the primary under its promises

The primary's theorem is proved, with no premise that cannot be discharged.  At its thread's
instance with the toy's group, hart 0 holds `stores`, `sends 0` and `sends 1` with their reserves
and is safe from the kernel's entry at the bill of the three.  It discharges `stores` in front of
the driver.  It keeps the link at each byte store.  It makes `sends 2` in front of the third
store.  In its two loops it waits on the UART root's current `pops` until its bytes are known
sent, then discharges them.  The hypothesis holds: every instruction is one schema at a bill;
every registry operation is a model update in front of a step; the byte stores are M3h's store
with the dead case; both waits name the root's promise at a branch's or a jump's boundary.  No
lemma of an existing file changed, and no step of mine unfolds `wpHartAt`.  Each part closed at
its first attempt.

Written 2026-12-02 by the prover of task M2e (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`.  The branch merged `agent/mach-toy-next` at `2475311d6`
(M3a and M3h) and at `f5bf2caed` (the floor's receipts; the dead case folded into the base).
`relink.sh` prints `287 linked, 8 replaced, 19 new`.  After the second merge,
`cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green, 648 jobs, with `Slots`, `Boot` and
`Safe`.  The new files have no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`, and
no limit was raised.  `toy/MachToy.lean` imports them through `PrimaryBoot`, and its header names
them.

## The files

| file | what it holds |
|---|---|
| `PrimaryFront.lean` | model updates in front of a step: `sends_new`, `sends_discharge`, `peek_front`, `seen_front`; the UART invariant's side of a byte store, `primary_uartSide` |
| `PrimaryWait.lean` | the wait on the root's promises for any loop: `wait_inner`, `wait_outer`; `bundle`, `bundles` |
| `PrimaryLoops.lean` | `stepB` (one straight-line instruction at a bill); the poll's lap `poll_lapB`; `poll_empty`; the halt's lap `halt_lapB`; `halt_empty` |
| `PrimaryThird.lean` | `sendsRec`; the pending promises' discharge as a premise (`DisP`, `dis_none`, `dis_two`); `third_core` |
| `PrimaryDriver.lean` | `swB`, `bound_front`, `driver_promise` |
| `PrimaryPromise.lean` | `primPromises`, `stReserve`, `sReserve`, `primary_promise` |
| `PrimaryBoot.lean` | `primary_hartWPAt`, `sends_new_under`, `primary_promises_new` |

## What the primary holds, and the reserves

```lean
def primPromises (k₁ ka kb : OblId) (K : OblIds) : IProp GF :=
  iprop(⌜k₁ ∉ bill01 ka kb ∧ ka ≠ kb ∧ ka ∈ K ∧ kb ∈ K⌝ ∗ promKids (.obl k₁) ∅ ∗
    promPers k₁ Tag.stores ∗ Obl.fuel k₁ 0 stReserve ∗ sendsRec ka 0 ∗ sendsRec kb 1 ∗
    promKids (.thread threadId) K ∗ [∗set] f ∈ bill01 ka kb, Obl.fuel f 1 sReserve)

def sendsRec (k : OblId) (j : Nat) : IProp GF :=
  iprop(promRec k (Tag.sends j) (.thread threadId) ∗ promKids (.obl k) ∅ ∗ promPers k (Tag.sends j))
```

`bill01 ka kb` is `{ka, kb}`.  The record of `stores` is not here: the flag's invariant
(`flagPInv`) holds it until the store's accessor hands it back.

The reserves are counted in the ledger's large unit `hartLarge`, where `lapMeasure n` is
`n · hartLarge`.  A round of a wait on a loop of `n` instructions is
`bundle n = lapMeasure n + lapMeasure n · ▽`: the round's first lap, and a package for the root's
promise's witness that pays a lap at each credit.

| promise | layer | reserve | for |
|---|---|---|---|
| `stores` | 0 | `stReserve = lapMeasure 10` | the ten instructions from the entry to the flag's store |
| `sends 0`, `sends 1` | 1 | `sReserve`, the sum below | |
| | | `lapMeasure 10` | the same ten instructions |
| | | `lapMeasure 11` | the driver, `pcDisk` to the poll |
| | | `bundles 2 2` | two rounds of the poll's wait |
| | | `lapMeasure 2` | `li` and the third store |
| | | `bundles 1 3` | three rounds of the halt's wait |
| `sends 2` | 1 | made with `lapMeasure 1 + bundles 1 3` | the third store; three rounds of the halt's wait |

The number of rounds comes from M3a's lemmas.  A round starts when the primary sees the root's
current promise, with its bound `b` between a known lower bound `x` and the pending byte `jb`.
When that promise is found discharged, the current bound has passed `b`.  So a wait for byte `jb`
has at most `jb + 1 - x` rounds: two in the poll (`jb = 1`) and three at the halt (`jb = 2`).
`sends 2` is made in a model update, which gives a new obligation any fuel.

## The theorem

```lean
theorem primary_promise [CurCtx] (γf : GName) (γd : DiskNames) (k₁ ka kb : OblId) (K : OblIds)
    (dq : DFrac) (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
    toyText ∗ flagPInv γf k₁ (.thread threadId) ∗ flagPrim γf ∗
      uartLinkInv γ γp γs γl γb (MachGS.era) jr ∗
      MonoNat.auth_own γ (.own ½) (MaxNat.ofNat 0) ∗
      diskReqInv γd ∗ stageTok γd 0 ∗ primPromises k₁ ka kb K ∗
      mBoot flagPrimary dq ∗ clockCells flagPrimary ∗ ctxTok flagPrimary curCtx ∗
      pcIs flagPrimary pcEntry ∗
      Register.x5 ↦ᵣ[flagPrimary] v5 ∗ … ∗ Register.x31 ↦ᵣ[flagPrimary] v31 ⊢
    wpLoopB ((bill01 ka kb).insert k₁) flagPrimary
```

It is stated at the section variables `[MachFixedGS GF]`, the toy's group cameras and
`[ToyHart]`.  `γ γp γs γl γb` are the UART invariant's names, and `jr` is the UART root's
thread.  The era's certificate is not a premise: the rules read it in front of a step
(`wpHartIn_cert`).

The proof's parts:
1. From the entry to the flag's store (`primary_promise`), at the bill of the three promises:
   ten `stepB`, the branch `wpIn_m_branchz_obl` with no witness, the two bytes through
   `primary_sbA_dead` and `wpIn_m_sb_dev_dead` (with M3h's `uart0_writeAUd` and
   `primary_uartSide`), and the flag's store `wpIn_m_sd_au` with `flagP_writeAU`.  In front of
   `pcDisk`, `storeKnown_in_front` and `stores_discharge` discharge `stores`.
2. The driver (`driver_promise`), at `{ka, kb}`: eleven `stepB` and `swB`, then `bound_front`
   and `wait_outer` with the poll's lap.  The poll leaves to `third_core` with both promises
   pending.  Or, once byte 1 is known sent, `dis_two` discharges both, and `poll_empty` runs the
   poll at the empty bill to `third_core` at `∅`.
3. The third byte and the halt (`third_core`, for any pending set `P`): `li`, `sends_new` in
   front of the store, the store, and `wait_outer` with the halt's lap.  When byte 2 is known
   sent, `sends_discharge` discharges `sends 2` and `DisP` the rest; then `halt_empty`.
4. The waits (`wait_outer`, `wait_inner`): in front of each round, `peek_front`.  If the last
   pending byte is known sent, a handler discharges.  Otherwise the primary spends one bundle,
   fills the package (`lapPackage_fill`) and runs laps that name `{k}`, each paid by a credit
   (`lap_refill`).  When `k` is found discharged, `seen_front` raises the lower bound and the
   next round begins.

## The lemmas for the boot

```lean
theorem primary_promises_new (gen : Nat) (E : EraGS) (j : ThreadId) {tags} {Em} :
    CrashRegistry.opened (eraSpec gen) E.regNames tags ⊢
      CrashRegistry.kids E.regNames (.thread j) ∅ -∗ billIs j ∅ -∗
      |={Em}=>m ∃ k₁ ka kb,
        CrashRegistry.opened (eraSpec gen) E.regNames
          (insert (insert (insert tags k₁ Tag.stores) ka (Tag.sends 0)) kb (Tag.sends 1)) ∗
        billIs j ((bill01 ka kb).insert k₁) ∗
        CrashRegistry.own E.regNames k₁ Tag.stores (.thread j) ∗ Wit.layer k₁ 0 ∗
        ⌜k₁ ∉ bill01 ka kb ∧ ka ≠ kb⌝ ∗
        CrashRegistry.kids E.regNames (.obl k₁) ∅ ∗ (∃ P Q, promisePers (eraSpec gen) k₁ Tag.stores P Q) ∗
        Obl.fuel k₁ 0 stReserve ∗
        CrashRegistry.own E.regNames ka (Tag.sends 0) (.thread j) ∗ CrashRegistry.kids E.regNames (.obl ka) ∅ ∗
        (∃ P Q, promisePers (eraSpec gen) ka (Tag.sends 0) P Q) ∗
        CrashRegistry.own E.regNames kb (Tag.sends 1) (.thread j) ∗ CrashRegistry.kids E.regNames (.obl kb) ∅ ∗
        (∃ P Q, promisePers (eraSpec gen) kb (Tag.sends 1) P Q) ∗
        CrashRegistry.kids E.regNames (.thread j) ((bill01 ka kb).insert k₁) ∗
        [∗set] f ∈ bill01 ka kb, Obl.fuel f 1 sReserve

theorem primary_hartWPAt [CurCtx] … :
    (the premises of primary_promise) ⊢
      hartWPAt ToyHart.gen ToyHart.era ToyHart.thread (fun _ => 0)
        ((bill01 ka kb).insert k₁) flagPrimary (pure ())
```

`primary_promises_new` makes `stores` with M2d's `promise_new_under`, and the two `sends` with
`sends_new_under`, its form at any children and bill.  Its output is `primPromises` at the
instance `⟨E, gen, j⟩` field by field, with `K` the bill.  I did not prove the `rfl` lemma
that `secPromise_at` is for the secondary.  `primary_hartWPAt` is at the counts zero, as
`secondary_hartWPAt` is, so the merge's change to `forkWPAt` does not reach it.

## `#print axioms`

`primary_promise` and `primary_hartWPAt` print the standard three and the main tree's
`bv_decide` certificates of the instruction rules they use:

```
[propext, Classical.choice, Quot.sound,
 MachCSL.add_lsb0._native.bv_decide.ax_1_5,
 MachCSL.from_bytes_le_vecbytes_2._native.bv_decide.ax_1_10,
 MachCSL.from_bytes_le_vecbytes_4._native.bv_decide.ax_1_10,
 MachCSL.nthByte_hi0._native.bv_decide.ax_1_5, MachCSL.nthByte_hi1._native.bv_decide.ax_1_5,
 MachCSL.nthByte_lo0._native.bv_decide.ax_1_5, MachCSL.nthByte_lo1._native.bv_decide.ax_1_5,
 MachCSL.page_mask_same2._native.bv_decide.ax_1_5, MachCSL.page_mask_same4._native.bv_decide.ax_1_5,
 MachCSL.page_mask_same8._native.bv_decide.ax_1_5,
 MachCSL.sext_lsb0_13._native.bv_decide.ax_1_5, MachCSL.sext_lsb0_21._native.bv_decide.ax_1_5,
 MachCSL.vecbytes_to_bitvec_to_bytes_le_4._native.bv_decide.ax_1_13,
 MachCSL.vecbytes_to_bitvec_to_bytes_le_8._native.bv_decide.ax_1_13]
```

`primary_promises_new`, `wait_outer`, `sends_new` and `sends_discharge` print the standard three.

## What was refuted

Nothing.  No lemma of an existing file changed, and no rule is of a new kind.  Every instruction
is `wpLoopIn_m_instr_tok`, `wpLoopIn_m_instr_tok_obl` or `wpIn_m_branchz_obl` with an existing
execute-stage fact, or `wpIn_m_sd_au` or `wpIn_m_sb_dev_dead`.  Every operation on a promise
runs in front of a step, through `wpHartIn_bill_cert`, `wpHartIn_registry` or `wpHartIn_cert`,
and ends the proof as a dead hart if the registry answers dead.

Two points are worth saying.
- `sends_discharge` opens the UART's invariant before the registry, so it uses
  `wpHartIn_bill_cert` and repeats `wpHartIn_registry`'s dead case, about ten lines.  It cannot
  use `wpHartIn_registry`, whose opened mask puts the registry first, so the obligation's
  namespace is not where `promise_discharge_drop` asks for it.  This is the order M3a's
  `root_front` uses.
- The waits open the UART's invariant in front of a step (`peek_front`, `seen_front`,
  `bound_front`).  That is the same kind of step as the registry's operations, an update in
  `wpHartIn_bill_cert`.

## What the merges changed in these files

Nothing.  The second merge folded the dead case into the base and added the floor's receipts to
`wpHartAt`; my files build unchanged.  Its `toy/MachToy.lean` header merged with my import line
without a conflict, and I added a paragraph for M3a's and M2e's modules.

## What the boot hook with promises must assemble

From this task, M2d's and M3a's:
- **The era's first promises**, under the forked threads' records:
  - for the primary, `primary_promises_new` (`stores`, `sends 0`, `sends 1`);
  - for each secondary, `leaves_new` (`leaves x`);
  - for the UART root at its thread `jr`, `uart_boot` (`pops 0`), which also makes the UART's
    invariant from the era's half of the mirror at reset.
- **The flag's invariant**, from `flagP_alloc` with the record of `stores` and its layer.
- **The link at the final tags.**  `storesPart` holds because `stores` is registered, and
  `leavesPart` because every `leaves x` is.  `sendsPart` holds with the UART's quarter at reset
  that `uart_boot` hands out: its queue is empty, so it covers nothing.
- **The forked threads' weakest preconditions at their bills**, each beside half of the record
  of its bill:
  - the primary: `primary_hartWPAt`, at `(bill01 ka kb).insert k₁`, with the counter's half from
    `uart_boot`, the disk's invariant and stage token as today, and `jr` the root's thread;
  - each secondary: `secondary_hartWPAt`, at `{k₂}`;
  - the UART root: `root_start`, at `{k}` and any counts, with `rootCtx` (the UART invariant, the
    era's registry, its certificate and the trace invariant).  The step from its `wpDevAt` to
    the fork's form is the boot hook's to write, as `wpDev_dead` and the devices' set-up do.
