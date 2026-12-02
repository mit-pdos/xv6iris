# M2d: a secondary keeps its promise `leaves x`

The secondary's theorem is proved.  At its thread's instance with the toy's group, a secondary
that holds its promise `leaves x`, with a reserve of seven large units and two packages of two
large units per credit, keeps it from the kernel's entry.  It waits on the primary's promise with
an obligation witness, then on the store's visibility with a fairness witness, and discharges
its promise at `0x80000014`.  One premise is left that cannot be discharged yet: the stale grant
of the load with a wait, which the floor's receipts remove.  The hypothesis holds with one
exception.  The link's knowledge of the store needs the store's position to be positive, which no
accessor hands out, so a model update reads it off the era's memory model.  That is a step of a
kind the hypothesis does not list.  No lemma of an existing file changed.

Written 2026-12-02 by the prover of task M2d (Claude, Opus 5.5), on branch
`agent/sub-agent-a50da15c334c43975`.  It started from the lane's `a1c8fb71c` and merged
`agent/mach-toy-next` at `25fb00236` (the ledger's payment of blocked retries) before the end.
`relink.sh` prints `287 linked, 8 replaced, 17 new`.
`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.Power +MachCSL.Adequacy +MachCSL.WpAt
+MachCSL.WpAtPromise` is green, 637 jobs.  There is no `sorry`, `admit`, `axiom`, `native_decide`
or `set_option` in the new files.  `toy/MachToy.lean` imports the four new modules of `MachToy/`.

## The flag's invariant with its promise

The invariant is `flagInv` with two changes (`toy/MachToy/FlagPromise.lean`).  Before the store it
holds the record of the primary's promise `stores`, the obligation `k₁` under the node `p₁`.  A
recorded promise is pending, so a waiter that finds `k₁` discharged learns that the invariant is
in its second state.  After the store it keeps half of each byte's cell and a discarded share of
the first byte's cell, and the receipt that hart 0 authored the store's position.  The invariant
carries the layer of `k₁`, which a waiter needs to name `k₁` with an obligation witness.

```lean
def storeSeen (t : Nat) : IProp GF :=          -- storeKnown without 0 < t; persistent
  iprop(∃ H : Hist, flagAddr ↦ₕ□ H ∗ ⌜(⟨t, hartAgent primary, 1#8⟩ : HEnt) ∈ H⌝)

def flagHalf (t : Nat) : IProp GF :=
  iprop(∃ Hold : Nat → Hist,
    histBytes flagAddr 8 (fun _ => DFrac.own (1 : Qp).half)
      (WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold) ∗
    ⌜tailOk 8 0 0 Hold⌝)

def flagPBody (γ : GName) (k₁ : OblId) (p₁ : Parent) : IProp GF := iprop%
  (wordCell flagAddr 8 0 0 [] ∗ flagPrim γ ∗ promRec k₁ Tag.stores p₁) ∨
  (∃ t : Nat, flagHalf t ∗ flagRec γ t ∗ storeSeen t ∗ authoredBy t (hartAgent flagPrimary))

def flagPInv (γ : GName) (k₁ : OblId) (p₁ : Parent) : IProp GF :=
  iprop(inv flagPN (flagPBody γ k₁ p₁) ∗ Wit.layer k₁ 0)
```

`promRec k t p` is the registry's record of the promise `k` with the toy's tag `t` under `p`.
The set-up at a power-on is `flagP_alloc`: from the flag's eight cells as the power-on hands them,
the record of `stores` and its layer, `|={E}=> ∃ γ, flagPInv γ k₁ p₁ ∗ flagPrim γ`.  The primary
keeps its token.

The discarded share is what the group's link takes, `storeKnown E t`, but `storeKnown` asks
`0 < t`.  The store's accessor `writeAU` (`MachCSL/WpAtomic.lean`, linked) hands out
`authoredBy t` and `topLb t`, and neither says that `t` is positive.  So the invariant keeps the
authorship.  A hart that needs `storeKnown` reads `0 < t` off the era's memory model in front of a
step (`storeKnown_in_front`).

## The accessors

```lean
def flagSeenP (γ : GName) (ot : Option Nat) (w : BitVec 64) (tvn : Nat) : IProp GF := iprop%
  ⌜w = 0 ∨ w = 1⌝ ∗ ⌜∀ t, ot = some t → t ≤ tvn → w = 1⌝ ∗
    (⌜w = 0⌝ ∨ ∃ t : Nat, flagRec γ t ∗ storeSeen t ∗ authoredBy t (hartAgent flagPrimary) ∗
      ⌜t ≤ tvn⌝)

theorem flagP_readAUv (γ k₁ p₁) (cpu : CPU) (hcpu : cpu ≠ flagPrimary) (K : Nat) (ot : Option Nat) :
    flagPInv γ k₁ p₁ ∗ flagKnown γ ot ⊢ readAUv cpu flagAddr 8 K [] (flagSeenP γ ot)

def storedOut (γ k₁ p₁) : IProp GF :=
  iprop(∃ t : Nat, flagRec γ t ∗ storeSeen t ∗ authoredBy t (hartAgent flagPrimary) ∗
    promRec k₁ Tag.stores p₁)

theorem flagP_writeAU (γ k₁ p₁) :
    flagPInv γ k₁ p₁ ∗ flagPrim γ ⊢ writeAU flagPrimary flagAddr 8 flagSet (storedOut γ k₁ p₁)
```

The load without a wait is `flagP_spin` (`wpIn_m_ld_auv` and `flagP_readAUv` at `none`).  On
reading 1 it gives the store's knowledge, and with the floor receipt at the view read at, the hart
has what `seenKnown` needs, but for `0 < t`.  The load with a wait is `flagP_spin_wait`
(`wpIn_m_ld_wait` and `flagP_readAUv` at `some t`), with M2c's outcome `flagWaitOut`.  The store's
accessor moves the invariant to its second state and takes the record of `stores` out.  The
primary discharges `stores` later, in front of its next step:

```lean
theorem storeKnown_in_front {i B cpu m} {t : Nat} :
    storeSeen t ∗ authoredBy t (hartAgent flagPrimary) ∗
      (storeKnown (MachGS.era) t -∗ wpHartIn i B cpu m) ⊢ wpHartIn i B cpu m

theorem stores_discharge {i B cpu m} (k₁ : OblId) (p₁ : Parent) (K : OblIds) (t : Nat) :
    promRec k₁ Tag.stores p₁ ∗ promKids (.obl k₁) ∅ ∗ promKids p₁ K ∗
      promPers k₁ Tag.stores ∗ storeKnown (MachGS.era) t ∗
      (promKids p₁ (K.erase k₁) -∗ Obl.discharged k₁ -∗ wpHartIn i (B.erase k₁) cpu m) ⊢
      wpHartIn i B cpu m
```

The discharge needs the primary's records of the promise (`own`, the promise's children, none,
and the node's children `K`), the promise's persistent part, and the store's knowledge.  The
knowledge guarantees the goal (`guar_storeKnown`) and keeps the link (`toyLink_delete_stores`).
The passage of a waiter is `flagP_stored_of_discharged`: with `Obl.discharged k₁`, in front of a
step, the registry is opened, the first state is refuted (`own_discharged_false`), and the hart
gets `flagRec γ t`, `storeSeen t` and the authorship.

## The secondary's theorem

`toy/MachToy/SecondaryPromise.lean`:

```lean
def secPromise (k₂ : OblId) (x : CPU) (μ : Measure) : IProp GF :=
  iprop(promRec k₂ (Tag.leaves x) (.thread threadId) ∗ promKids (.thread threadId) {k₂} ∗
    promKids (.obl k₂) ∅ ∗ promPers k₂ (Tag.leaves x) ∗ Obl.fuel k₂ 1 μ)

def noStaleWait : IProp GF := iprop(□ ∀ (kw : FairWitId) (t e : Nat),
  Fair.wit kw (Fairness.Idx.fresh threadId t flagAddr) e -∗
    Fair.granted (Fairness.Idx.fresh threadId t flagAddr) (e + 1) -∗ False)

theorem secondary_promise [ToyHart] [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent)
    (k₂ : OblId) (x : CPU) (hx : x ≠ flagPrimary) (dq : DFrac) (v5 v6 v7 : BitVec 64) :
    noStaleWait ∗
      toyText ∗ flagPInv γ k₁ p₁ ∗ secPromise k₂ x secReserve ∗
      mBoot x dq ∗ clockCells x ∗ ctxTok x curCtx ∗ pcIs x pcEntry ∗
      Register.x5 ↦ᵣ[x] v5 ∗ Register.x6 ↦ᵣ[x] v6 ∗ Register.x7 ↦ᵣ[x] v7 ⊢
      wpLoopB {k₂} x
```

The proof has four parts.

1. The prelude: `auipc` and `csrr` are `wpLoopIn_m_instr_tok` with the main tree's
   execute-stage facts.  The branch not taken is `wpIn_m_branchz_obl` with no witness.
2. The first phase, `flagP_phase1`, by induction on the budget of `k₁`'s witness.  Each lap is
   `flagP_spin` and `wpIn_m_branchz_obl` naming `{k₁}`.  A credit pays the next lap through
   `lap_refill`; a load that reads 1 leaves the spin.  A discharged `k₁` hands the lap to the
   passage.
3. The passage: `flagP_stored_of_discharged`, then `wpLoopB_fresh_wit` (M2c) allocates the
   fairness witness, whose package `Fair.fuels_add_map` fills.
4. The second phase, `flagP_wait_phase2`: M2c's `flag_wait_phase2` stated over the new invariant.
   The refused case's stale grant is refuted by `noStaleWait`.

At `0x80000014` the hart discharges `k₂` in front of its next step (`secondary_exit`,
`leaves_discharge`), then runs `j sechalt` and `j .` at the empty bill (`wp_m_j`, `halt_safe`).

The discharging resource is the hart's cell of its program counter at `pcPastSpin`, with the
first part of the era's certificate (`guar_pastSpin`, `toy/MachToy/ToyHart.lean`).  While the era
is live, the cell agrees with the machine's register `PC`.  At every cycle boundary that register
is the address of the next instruction, and the hart holds `pcIs x pcPastSpin` exactly from the
end of the branch that leaves the spin to the start of the next cycle.  The discharge runs in that
interval, lends the cell, and gets it back.  When the era is over, the certificate's birth and
start records give `g < σ.gen` (`stateInterp_live_or_over`).  The resource also holds the hart's
`seenKnown`, which keeps the link through `toyLink_delete_leaves`.

`noStaleWait` is the one premise left.  It is used in one place, the refused case of
`flagP_wait_phase2`.  Once the floor's receipts land, the refused case is the credit alone, that
branch goes, and the premise is deleted.

## The fuel of `leaves x`

At layer 1, counted in the ledger's large unit `hartLarge` (`toy/MachCSL/Ledger.lean`):

```lean
def secReserve : Measure :=
  hartLarge + hartLarge + hartLarge + (hartLarge + hartLarge) + lapMeasure 2 * ▽ +
    ((hartLarge + hartLarge) + lapMeasure 2 * ▽)
```

| for | fuel |
|---|---|
| the prelude, three instructions | `3 · hartLarge` |
| the first lap of the first phase | `2 · hartLarge` |
| the package of `k₁`'s witness, two large units per credit (`lapPackage_fill`) | `lapMeasure 2 · ▽` |
| the first lap of the second phase, which no credit of `k₁` pays | `2 · hartLarge` |
| the package of the fairness witness (`Fair.fuels_add_map`) | `lapMeasure 2 · ▽` |

This is M2a's count, with `hartLarge` for the large unit.  The discharge is a model update and
costs nothing.  The exit's two jumps run at the empty bill.

## The boot's part

`toy/MachToy/BootPromise.lean`.  The generic lemma is `promise_new_under`
(`toy/MachCSL/WpAtPromise.lean`).  A promise whose left side reads `True`, made under a forked
thread `j` from the records the power-on hands over (`forkedRecs`: no children, half of an empty
bill), joins `j`'s bill.  `j` gets the promise's records, its layer and a reserve `μ` at that
layer.  The goal's formula is `genDead g`.  The toy's instance at `leaves x`:

```lean
theorem leaves_new (gen : Nat) (E : EraGS) (j : ThreadId) (x : CPU) {tags} {Em} :
    CrashRegistry.opened (eraSpec gen) E.regNames tags ⊢
      CrashRegistry.kids E.regNames (.thread j) ∅ -∗ billIs j ∅ -∗
      |={Em}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.opened (eraSpec gen) E.regNames (insert tags k (Tag.leaves x)) ∗
        billIs j {k} ∗ @secPromise GF _ _ _ ⟨E, gen, j⟩ k x secReserve
```

The boot hook must hand the hart what `secondary_promise` takes:
- the boot resources of `secondary_safe` and the kernel's text;
- the flag's invariant, from `flagP_alloc` with the record of `stores`, which the boot hook makes
  under the primary's thread with `promise_new_under` at `Tag.stores`;
- the secondary's records from `leaves_new`.

`secondary_hartWPAt` turns the theorem into the `hartWPAt gen E j (fun _ => 0) {k₂} x (pure ())`
that `forkedWPs` asks, beside `billIs j {k₂}`.  The boot hook must also give the link back at the
final tags.  `leavesPart` holds there because each secondary's `leaves x` is registered.  Only the
records and `noStaleWait` speak of the thread, so the invariant can be made at any thread's
instance.

The hart's instance.  A thread that keeps a toy's promise needs its instance's group to be
`toyGroup`.  `ToyHart` (`toy/MachToy/ToyHart.lean`) is a class of three fields: the era, the
generation and the thread.  With it in scope, the ambient instance is `toyHartGS`, which is
`toyEraAt` with `toyGroup`.  A boot client builds the `k`-th hart's proof under
`letI : ToyHart := ⟨E, gen, n + k⟩`.  The group's fields then unfold to the toy's by `rfl`
(`eraSpec_link_toy`, `eraSpec_goal_toy`, `eraSpec_layer_toy`).  Records at the toy's tags need the
tag type given by hand (`promRec`, with `(Tag := MachGroupGS.Tag)`).  The boot hook works at the
group `toyGroup` as a local instance, and `secPromise_at` relates its records to the hart's by
`rfl`.

## `#print axioms`

`secondary_promise` and `secondary_hartWPAt` print the standard three and the main tree's
`bv_decide` certificates, the same as the instruction rules they use:

```
[propext, Classical.choice, Quot.sound,
 MachCSL.add_lsb0._native.bv_decide.ax_1_5,
 MachCSL.from_bytes_le_vecbytes_2._native.bv_decide.ax_1_10,
 MachCSL.from_bytes_le_vecbytes_4._native.bv_decide.ax_1_10,
 MachCSL.from_bytes_le_vecbytes_8._native.bv_decide.ax_1_10,
 MachCSL.nthByte_hi0._native.bv_decide.ax_1_5, MachCSL.nthByte_hi1._native.bv_decide.ax_1_5,
 MachCSL.nthByte_lo0._native.bv_decide.ax_1_5, MachCSL.nthByte_lo1._native.bv_decide.ax_1_5,
 MachCSL.page_mask_same8._native.bv_decide.ax_1_5,
 MachCSL.sext_lsb0_13._native.bv_decide.ax_1_5, MachCSL.sext_lsb0_21._native.bv_decide.ax_1_5]
```

`leaves_new`, `stores_discharge`, `flagP_alloc` and `flagP_writeAU` print the standard three.

## What was refuted

No lemma of an existing file changed.  `Flag.lean`, `FlagWait.lean`, `Harts.lean`, `Group.lean`,
`Readings.lean` and `WpAt.lean` are as they were, apart from what the merge brought.  Every
instruction is one schema at a bill and an existing execute-stage fact.  Both waits are the rules
that exist: the obligation witness at the branch's boundary (`wpIn_m_branchz_obl`) and the
fairness witness at the load (`wpIn_m_ld_wait`).  Every registry operation is a model update in
front of a step.  None is inside a step's accessor.

The registry operations are four derived lemmas (`toy/MachCSL/WpAtPromise.lean`), proved from
`wpHartAt`'s definition, `mupd_lwp`, the registry's operations and `bill_erase_discharged`:
- `wpHartIn_bill_cert` and `wpHartIn_cert`: the base's `wpHartAt_bill` at every counts, with the
  certificate;
- `wpHartIn_registry`: the registry opened and closed, the dead answer ending the proof by
  `wpHartAt_dead`;
- `wpHartIn_discharge`: a promise discharged with a resource that guarantees its goal and keeps
  the link;
- `promise_new_under`, for the boot.

One step needed a kind the hypothesis does not list: `wpHartIn_eraFact`, a pure fact of the era's
interpretation read in front of a step through `mupd_of_stateInterp`.  The hart uses it for
`0 < t`, from hart 0's authorship of `t` and the memory model's author log.  It is needed because
`storeKnown` asks `0 < t` and the store's accessor `writeAU` gives no bound on `t`.  The smaller
fix is in the main tree: the leaf `swp_sail_mem_write_plain_au` knows `t = σ.top + 1`, so
`writeAU`'s continuation could take `⌜0 < t⌝`.  That is one statement of `MachCSL/WpAtomic.lean`
and the proofs of its callers.

Two smaller costs are not refutations:
- `flag_spin_wait`, `flag_lap_wait` and `flag_wait_phase2` are stated over `flagInv` and could not
  be reused.  Their copies over `flagPInv` (`flagP_spin_wait`, `flagP_lap_wait`,
  `flagP_wait_phase2`) run the same scripts with the other accessor.
- One elaboration of `flagP_wait_phase2`'s package hypothesis ran out of heartbeats when given
  inline.  Given as a `have`, it builds at the default limit.  No limit is raised.

## What the merge changed in these files

The merge of `agent/mach-toy-next` removed `retriesPaid` from every rule.  I deleted it from
`flagP_spin`, `flagP_phase1`, `flagP_spin_wait`, `flagP_lap_wait`, `flagP_wait_phase2`,
`secondary_promise` and `secondary_hartWPAt`, with their proofs' `#Hrp`.  The large unit is now
`hartLarge`: every `Obl.fuels B ℵ` of these files is `Obl.fuels B hartLarge`, `lapFuels_two` and
`lapPackage_pays` count in it, and `secReserve` is restated in it.  `WpAtPromise.lean`,
`ToyHart.lean`, `FlagPromise.lean` and `BootPromise.lean` needed nothing else.  They do not reach
`wpHartAt`'s counts but through `wpHartAt`'s definition, uniformly.  The other prover's
adaptations of M2c's lemmas say what I meant.

## What the primary's proof can reuse, and what it needs

It can reuse:
- the store's accessor `flagP_writeAU`, `storeKnown_in_front` and `stores_discharge`;
- `promise_new_under` for `stores`, `sends 0` and `sends 1` at the boot;
- the four lemmas in front of a step, and `guar_storeKnown`;
- the hart's instance `ToyHart`;
- the schemas at a bill, for its eleven instructions to the store and for the driver's code.

It needs:
- A rule at a bill for the plain store to the flag.  `wpIn_m_sd_au` exists, with `writeAU`.  The
  store's blocked retries are now the ledger's.
- The device stores at a bill.  `wp_m_sb_dev` and `wp_m_sw_dev` exist only at the empty bill.
  Their accessor `devWriteAU` must join the link's quarter of the first UART's mirror, so it
  opens the registry inside the step, and M3a's obstruction applies.  The base must take the
  dead case there, or the cut must return the link.
- Its promises `sends j` with the UART's invariant reworked as the G2 report says.  It waits on
  the root's `pops` with obligation witnesses at each loop's branch, as the secondary does on
  `stores`.
- The load with a wait at the disk's poll, `wpIn_m_lhu_wait` (M2c), with its own stale-grant case
  until the floor's receipts land.

## Files

- `toy/MachCSL/WpAtPromise.lean`: the operations in front of a step, `promise_new_under`,
  `stateInterp_eraInterp_at`, `stateInterp_live_or_over`, `stateInterp_genDead`.
- `toy/MachToy/ToyHart.lean`: `ToyHart`, `toyHartGS`, the `rfl` lemmas, `guar_pastSpin`,
  `guar_storeKnown`, `promRec`, `promKids`, `promPers`.
- `toy/MachToy/FlagPromise.lean`: the invariant, its set-up, the two accessors, the passage, the
  primary's discharge.
- `toy/MachToy/SecondaryPromise.lean`: the secondary's discharge and exit, the two phases, the
  theorem.
- `toy/MachToy/BootPromise.lean`: `leaves_new`, `secPromise_at`, `secondary_hartWPAt`.
