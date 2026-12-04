<!-- Copied by lane F (2026-12-03) from /tmp/xv6iris-unify/decisions.md: the owner decisions on plan Q1-Q14 and the Rev 3 deltas (they override U-plan.md). Decisions taken during the waves after these are recorded in U-final.md. -->

# Decisions for plan of record rev 2 (U series): the answers to §5 Q1–Q14

The owner said "Just do the whole plan now" (2026-12-03). The integrator therefore adopts the plan's recommendation for every §5 question, with the following notes. Lane agents must follow these.

- **Q1 (Zalasr absent from the model).** Drop the kit classes. Keep label-level coverage per [OWN.P9]:
  - the aq/rl label fields stay;
  - `bStep` maps aq/rl;
  - C2 ports the old `loadAq`/`storeRl` simulations.
- **Q2 (scope).** No FENCE.I, fetch-image-only, NA-6 single-size, no devices/CMOs. State all four in every headline docstring.
- **Q3 (reservation opaque).** The spike's U0.2c decides:
  - If a free `P` is cheap: parametrise as `pstepV2P P`, with `pstepV2 := pstepV2P xv6_resv_matches` by `rfl`. LR/SC rows are stated `∀ P`.
  - Otherwise: fallback (a)–(c) of the plan.
- **Q4.** Remove the fused `LRmw`/`rmw` in PURGE (before C2). The spike's U0.5 (`rmw_split`) must pass first.
- **Q5.** Accept NA-6 (single size) as a hypothesis. mixSca has no `ref_`.
- **Q6.** Keep `v2Roles`/`depsOfBits` as the trusted dependency table. F5′ is DROPPED.
- **Q7.** Lane H proves the 10 budgeted extra rows. The remaining 8 (addrpoR, mix26a/b/c/dNot/h/i, disjLists) become oracle rows. The integrator records this in `U-final.md` as a decision taken under the owner's "do the whole plan" instruction.
- **Q8.** `sNext` is deleted, and the oracle drives `wkX`. Fallback: `sNext_sound`.
- **Q9.** MachTornWit is deleted at PURGE. Its evidence stays at U-base and is cited in `U-final.md`.
- **Q10.** RefX CMO/amocas/IO content is deleted (out of scope).
- **Q11.** Arm-form encoder, with no builders. Fallback only if U0.1 measures > 1.5×.
- **Q12.** Allowed verdicts: G oracle rows plus 3 kernel witnesses `ref_{mp,lb,sb}_allowed`.
- **Q13.** Havoc semantics are kept: every row is `SailForbidden` (including `NoErr`). Pointer rows use D2-P. If D2-P is killed, take (a) (wkX device-read/trap arms, ≤ 500 lines, lane A1c), else (b).
- **Q14.** The program deviations are as listed in the plan. Lane G checks deviated programs against herd's verdicts for the originals.

## Schedule compression (integrator)

The plan's calendar is in agent-days. Lanes run in parallel wherever their inputs exist, and spike items run in parallel with the lanes that do not depend on them: C0-pre, E, C0.

# Rev 3 deltas: spike results (U0, 2026-12-03). These OVERRIDE plan rev 2 where they differ.

The spike commits (read them with `jj file show -r <change> <path>` or `jj diff -r <change> --summary`):
- lane1 `rpqurzxlnyxl`: U0.1 + U0.3. SpikeU0Enc, SpikeU01, SpikeU01w, SpikeU03.
- lane2 `tltprollpwvr`: U0.2, the reservation question.
- lane3 `mvymuvomnvsm`: U0.4 + U0.6. SpikeUDefs etc. The racc/AMO patch is at `/tmp/xv6iris-unify/lane3/racc-amo.patch`.
- lane4 `mozynsxmvopl`: U0.5 `rmw_split`.
- lane5 `owtooyoqpylr`: U0.7 SpikeU7.
- lane6 `qymmszxpqprq`: U-ledger / U-verdicts (MERGED).

U-base = `uvsxwtovlovs` (commit 47fc0756a058).

## Decisions

1. **ENCODER (U0.1).** Arm form, as designed (ratio 0.98).
   - The field lemmas MUST be passed to the stepper as lemma terms (route L, `sA_*`), NEVER as local hypotheses. Hypotheses cost 1.4×.
   - Each class needs one helper-unfolded arm lemma (like `enc_storeU`, one `bv_decide`), because `encdec_reg_forwards` zero-extends from the model's regidx width.
   - `enc` is computable, so `#eval` works. Kernel `decide` over `enc` on concrete programs is acceptable where cheap; U0.3 used it.
2. **RESERVATION (U0.2).** Parametrise Emit as `pstepV2P (P : reservation predicate)`, with `pstepV2 := pstepV2P xv6_resv_matches` by `rfl`. The cost is 1.00×.
   - SC success is reachable; all three SC cases walk.
   - The LR/SC rows are stated `∀ P`. Non-vacuity uses `P := fun _ => true`.
   - The AMO walks with a symbolic `op` (≠ AMOCAS) in ONE walk (1.12×).
3. **NoErr → NoErrF.** The plan's unguarded `NoErr` is unprovable: fetches may answer arbitrary bytes. THE definition is the fetch-guarded `NoErrF P := ∀ h s L q, P.start[h]? = some s → progRun … s L q → (∀ l ∈ L, fetchOk P.txt l) → ¬ sailErr q`.
   - `progRun_walk` must carry the same fetch guard.
   - Export `∀ h, fetchesOk (textOf img T) (run.trace h)` as a component of `sail_adequacy_text`/`_g`, so every row gets `noHavoc` generically.
4. **PROGRAM ORDER (C0 open problem 1): adopt option (b).** The spec's program order is the label order: `ii` advances per pushed event, not per `LInstr`.
   - Fidelity argument (goes into the TCB): on Sail streams of in-scope instructions, each instruction yields at most one memory-access event (an AMO is one event), plus fences (FENCE.TSO's two). No ppo rule distinguishes events within one instruction, so per-event po = the manual's per-instruction po on in-scope programs.
   - **Note (fix pass after lane F's review, 2026-12-03):** the premise "at most one memory-access event per instruction" is FALSE for the streams the completeness theorems quantify over. `InScope` admits a misaligned plain load or store that Sail splits into byte-disjoint pieces (Emit's `splittable`; on bootPMA RAM `plat_misaligned_access.load_store = none`) and `cbo.zero`'s store chunks. The conclusion still holds by the argument of the RefStream.lean header (case (iii): the pieces are byte-disjoint, unannotated, have the same register sources and no `LRegW` between them, so no ppo rule, "between" clause or load-value clause tells two pieces of one instruction apart). That header, and U-final.md §3.3, are the record of the argument.
   - This makes the generic completeness theorem true, and C2's "past ⇒ po-earlier" free.
5. **AMO builder representation (U0.4 F-2).** `BSt.amo : Option Nat` (an event index). The read is pushed at `LAmoLd` and upgraded in place at `LAmoSt`; `bClose` only clears the mark. Reconcile C0's RefStream with this.
6. **Emit guards (all in the TCB; each removes only behaviour Sail never produces; each is re-confirmed by the class walks):**
   - A-AMO (done, lane E).
   - A-AMO-wb: `old ≠ []` on the failed-amocas write-back.
   - A-AMO-adj: no memory label other than the AMO write while `amoRd ≠ none ∧ ¬amoWr`.
   - A-SC: at most one exclusive write per SC instruction.

   With these, `shapeOk` (C0's clauses: strict AMO adjacency, LExStore-first-in-window) follows from Emit (`pstepV2_shape`).
7. **ONE fetch predicate.** `fetchOk`, Sail-free, in `Run.lean` (lane E moved it there). C0's `imgFetch` is deleted and replaced by it.
8. **PURGE list (U0.5).** Use U0.5's complete list of `LRmw`/`memStep.rmw` survivors; the plan's list is incomplete. Also delete:
   - `RefOps.lean` (once A1a re-keys the kit) and the `CoreRun.lean` stub (lane E deviations);
   - MachSail, which now imports SailLProg (delete it in PURGE).
9. **sail_adequacy_g.** Proved in 7 lines over `sail_adequacy` (U0.7). Port it as is.
10. **E deviations accepted:**
    - the `RefOps` module (temporary);
    - the `DecidableEq PLabel` instance in Run.lean (namespace `Mach.Cert`, so its name is unchanged — rename it at PURGE);
    - `loadOk_b0nc` in TraceKit;
    - Run imports MachSolo.
