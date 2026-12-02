# B6: the boot hook with promises, and the theorem closed

The toy's theorem is closed: `toy_theorem_closed : ToyTheorem`, all six items on every run of
the bundle, with no hypothesis.  It is A4's `toyTheorem_of_bootHook` applied to the boot hook
of the client with promises, which this task proves.  The hypothesis holds: the hook is an
assembly of lemmas that exist.  No thread's proof, no statement of the base and no statement of
`toy/MachToy/Spec.lean` changed, and no lemma was missing.  The new lemmas are the assembly's
own: two conversions between a thread's instance and the boot's, a fold over the seven
secondaries, the link at the final tags, and the flag's cells in the form its set-up takes.  Each
part closed at its first attempt.

Written 2026-12-02 by the prover of task B6 (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`.  The branch merged `agent/mach-toy-next` at `8ac1ff2f5`
(M2e and A4 merged, brief B6), with no conflict; `relink.sh` prints
`287 linked, 8 replaced, 19 new`.
`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.HartCustody +MachCSL.WpMmodeWait2
+MachCSL.UMemMisPlan` is green, 658 jobs, with `Slots`, `Boot` and `Safe`.  The two new files
have no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`, and no limit was raised.
`toy/MachToy.lean` imports `TheoremClosed`, and its header names both files.

## The closed theorem

```lean
-- toy/MachToy/TheoremClosed.lean
theorem toy_theorem_closed : ToyTheorem :=
  toyTheorem_of_bootHook (toyBootHook_holds toyPGF)

-- toy/MachToy/Spec.lean
def ToySpec (τ : Run) : Prop :=
  noStuck τ ∧ eventsWellFormed τ ∧ primaryStores τ ∧ leavesSpin τ ∧ bytesLive τ ∧
    writeDurable τ

def ToyTheorem : Prop := ∀ τ : Run, Fairness.Hyps τ → ToySpec τ
```

## The boot hook

```lean
-- toy/MachToy/TheoremClosed.lean
theorem toyBootHook_holds (GF : BundledGFunctors.{0}) [MachGpreS GF]
    [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
    [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] :
    ToyBootHook GF

-- toy/MachToy/BootHookPromise.lean, at [MachFixedGS GF], those four cameras and the group
-- toyGroup
theorem toyBootHookP (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred)
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF))) :
    BootHook (GF := GF) (fun _ => True) writeMirror (fun _ _ => iprop(emp))
      (fun _ => iprop(emp))
```

`ToyBootHook` is A4's statement (`toy/MachToy/SlotsPromise.lean`).  `toyBootHook_holds`
introduces the record and its two equations, and passes `toyRecord_obsPred` and
`toyRecord_crashPred` to `toyBootHookP` as `heq` and `hc`.  Unfolded, `toyBootHookP` proves,
for every `n E gen σ` with `bootFacts σ` and `σ.devs = ds0.reset`:

```lean
obsInv ∗ powerBootRes0 writeMirror (fun _ _ => emp) (fun _ => emp) E gen σ ∗
    CrashRegistry.opened (eraSpec gen) E.regNames ∅ ∗ forkedRecs E.regNames gen n ⊢
  |={⊤ \ ↑erasN}=>m ∃ tags, CrashRegistry.opened (eraSpec gen) E.regNames tags ∗
    (eraSpec gen).link tags ∗ (genCertAt gen E -∗ |={⊤}=>m forkedWPs gen E n)
```

### Its proof

1. It reads the boot rows at the era's instance at the thread `n`, as `toyBoot` does, with
   `genCertAt0` in place of the certificate.  It takes the first UART's mirror half for
   `uart_boot`, and splits the twelve records into the primary's, the seven secondaries' and
   the four devices'.
2. The promises, in the first part's model update:
   - `primary_promises_new` under the primary at `n`;
   - `leaves_list` under the secondaries at `n + 1` to `n + 7`;
   - `uart_boot` under the first UART's root at `n + 8`, which also makes the UART's invariant.

   Each creation answers that its key was free, so the earlier tags stay (`KeepsTags`).
3. The link at the final tags (`link_boot`): `eraRegistered` from `genCertAt0`, `storesPart`
   by the tag of `stores`, `leavesPart` by the seven `leaves x` (`mem_cpus_tail`), and
   `sendsPart` by `uart_boot`'s quarter at reset (`covered_empty`).
4. With the certificate, in the second part, the set-ups:
   - `image_carve`, then `text_of_cells`;
   - `flagP_alloc` with the record of `stores`, through `flagCells_of_bytes`;
   - `disk_boot` at `hc`, `uartInv_alloc` for the second UART, `plicInv_alloc`;
   - `harts_carve` for the harts' cells.
5. Then the twelve weakest preconditions of `forkedWPs`:
   - the primary through `primary_boot`;
   - each secondary through `secondary_at`;
   - the first UART's root through `root_start` at `heq`, with `rootCtx`;
   - the second UART (`uart1_safe_toy`), the interrupt controller (`plic_safe`) and the disk
     (`disk_boot`), at the empty bill through `devWPAt_of_wpDev`.

## What `#print axioms` prints

```
'MachToy.toy_theorem_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 MachCSL.add_lsb0._native.bv_decide.ax_1_5,
 MachCSL.from_bytes_le_vecbytes_2._native.bv_decide.ax_1_10,
 MachCSL.from_bytes_le_vecbytes_4._native.bv_decide.ax_1_10,
 MachCSL.from_bytes_le_vecbytes_8._native.bv_decide.ax_1_10,
 MachCSL.nthByte_hi0._native.bv_decide.ax_1_5,
 MachCSL.nthByte_hi1._native.bv_decide.ax_1_5,
 MachCSL.nthByte_lo0._native.bv_decide.ax_1_5,
 MachCSL.nthByte_lo1._native.bv_decide.ax_1_5,
 MachCSL.page_mask_same2._native.bv_decide.ax_1_5,
 MachCSL.page_mask_same4._native.bv_decide.ax_1_5,
 MachCSL.page_mask_same8._native.bv_decide.ax_1_5,
 MachCSL.sext_lsb0_13._native.bv_decide.ax_1_5,
 MachCSL.sext_lsb0_21._native.bv_decide.ax_1_5,
 MachCSL.vecbytes_to_bitvec_to_bytes_le_4._native.bv_decide.ax_1_13,
 MachCSL.vecbytes_to_bitvec_to_bytes_le_8._native.bv_decide.ax_1_13]
```

These are Lean's three and fifteen `bv_decide` certificates of the linked files' instruction
rules.  `toyBootHook_holds` prints the same.

## The functor list

`toyPGF` of task A4 (`toy/MachToy/Theorem.lean`): `toyGF` of `Safe.lean` in slots 0 to 39,
then slot 40 the ghost map `OblId → Tag × Parent` and slot 41 the mono list `OblId × Tag` (the
group's records and log), slot 42 the ghost variable `OblId × Nat × Bool` (`popsCur`), and
slot 43 the mono list `OblId × Nat` (the promises a waiter has seen).  Slots 42 and 43 are
the two cameras `uart_boot` allocates, and the instances `toyPGF_popsG` and `toyPGF_seenG` give
them to `toyBootHook_holds`.  No slot was added.

## The reserves handed to each promise

| promise | thread | layer | reserve | from |
|---|---|---|---|---|
| `stores` | `n`, hart 0 | 0 | `stReserve = lapMeasure 10` | `primary_promises_new` |
| `sends 0`, `sends 1` | `n`, hart 0 | 1 | `sReserve` (M2e's report) | `primary_promises_new` |
| `leaves x`, seven | `n + k`, `k = 1..7` | 1 | `secReserve` (M2d's report) | `leaves_list`, by `leaves_new` |
| `pops 0` | `n + 8`, the first UART's root | 0 | `ℵ + ℵ · ▽` | `uart_boot` |

`sends 2` is not the boot's: the primary makes it in front of its third store, with
`lapMeasure 1 + bundles 1 3`.

## What was refuted

Nothing.  No thread's proof, no statement of the base, no statement of `Spec.lean` changed,
and no file of item 1's client (`Slots`, `Boot`, `Safe`) changed.  Every set-up and every
thread's theorem is used as it is.

The new lemmas, all in `BootHookPromise.lean`, are assembly:
- `leaves_list` folds `leaves_new` over the secondaries.
- `link_boot` builds `toyLink` from its four parts with `toyLink_close`.
- `flagCells_of_bytes` is the first half of `flag_of_cells`: the conversion A4 named, from
  `image_carve`'s form of the flag's cells to `flagP_alloc`'s.
- `keepsTags_trans` and `bigSepL_cpus_cons` are small facts.
- Two conversions between a thread's instance and the boot's: `secondary_at` (for
  `secondary_hartWPAt`) and `primary_boot` (for `primary_hartWPAt`).  Both are proved by `rfl`
  or by the theorem itself at its expected type.  Inside the proof mode, `iframe` does not see
  that the thread's `threadId` and `genId` at the instance `⟨E, gen, j⟩` are `j` and `gen`.
  Restated with the boot's terms, the definitional unfolding happens once, at the lemma's type.

The passage from `root_start`'s `wpDevAt` to the hook's `devWPAt` is `wpDevAt_eq` by
definition, so it needed no lemma.  The devices' set-up for this client uses the existing
`uartInv_alloc`, `uart1_safe_toy`, `plicInv_alloc`, `plic_safe` and `disk_boot` directly, in
place of a variant of `devices_boot`.
