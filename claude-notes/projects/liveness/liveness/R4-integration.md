# R4 — Integrating the xv6iris proof tower with Lantana

> **2026-11-29.**  This report was written against Lantana at `effc218`.  The goal, the façade, the
> tower's counts and the switch as one branch stand.  Five things changed in Lantana, and
> `../lantana-fairness/HANDBACK-integrator.md` sections 4 to 7 give each with its consequence.  The
> thread token is three resources, of which a step needs only the bill.  Era death is the power thread's
> work at the cut, so "one corpse step suffices" no longer holds.  Lantana uses Iris-Lean's `Language`,
> so MachCSL's existing instance serves.  Every step says which fairness assumptions it grants.  The
> lemmas I1 expected from a Lantana lane, the credit bridge among them, are not in Lantana.  The names
> of §3 to §5 are translated in the hand-back's section 9.

Report 4 of 4 (2026-10-17; counts re-checked 2026-10-23 after the model bump, `reviews/2026-10-23-model-bump-catch-up.md`; revised 2026-10-18 after `reviews/R4-review.md` and the cross-report
review; the integrator's addition to the owner's three categories).  Status: design, with the key
lemmas probed; nothing is implemented in the tree.  Evidence base: `archive/challenges/lantana.md`
(the base logic, the switch, re-deriving today's theorems, the `□◇` idiom, maturity),
`archive/challenges/proof-eng.md` (the WP tower quantified, fuel through machine code, loops, era
death), `archive/lantana-improvements.md` (I1–I12), `archive/challenges.md` §1 and §4; the probes
`probes/Bridge.lean` (the credit bridge; compiles) and `probes/I2.lean` (`lwp_lift_step_si_later`
sorry-free; `lwp₀_lift_step` with one `sorry` in a list lemma).  Revisions: `lean-lantana` @
bb95896cb (iris 439abbb, the pin Lantana @ effc218 uses; `lantana` is not yet a `[[require]]`).
"Judgment:" marks an estimate.

Contents: 1 goal · 2 why a fourth report · 3 facts established · 4 design decisions · 5 plan ·
6 risks · 7 decisions · 8 open questions.

---

## 1. Goal

Make Lantana usable inside the xv6iris-lean tree **without weakening any result the tree has
today**, and leave the proof tower ready for counted (fuel-paying) proofs:

1. one base logic: the tree's invariants, credits and fancy update are Lantana's (or a shared
   abstraction), with no textual change to the ~27k theorems above the WP layer;
2. the WP tower (`hartWP`, `wpHart`, `wpLoop`, `wpDev`, `devWP`, `wp_power`) redefined over
   Lantana's `lWP`, such that every derived rule and every `Spec*`/`Proof*`/`Link*` file re-checks
   with at most import changes (the nine adequacy-tower files excepted, §4);
3. today's thirteen audited theorems (the five closed ones and eight tower lemmas) re-derived
   through Lantana's adequacy, with the audit set unchanged and the trusted-base report extended to
   Lantana's definitions;
4. the obligation ledger and the fuel discipline designed into the base definitions from the
   start, so that the first counted proof (the boot banner) needs no second rework of the base;
5. the tooling that goes with it: the `lantana` dependency, the CI pin check, the layering and
   drift lints for the new directories, the audit and trusted-base baselines, a canary that CI can
   actually compile.

**Non-goals.** Any liveness theorem (the targets follow the roadmap).  Changes to Lantana's model
(R1).  The wrapper language itself (R2 B1), although R4's base lemmas are proved against it.

---

## 2. Why a fourth report

The owner's three categories cover the research (R1), the semantics (R2) and the specification
with its kernel changes (R3).  Between them and the first liveness theorem stands an engineering
layer that none of them owns and that the challenge review found to hold the single largest design
decision of the project: where a hart's obligation state lives, and where fuel is paid.  Getting it
wrong means re-proving the base lemmas twice and threading a budget through 195 specification
files.  This report fixes those decisions and plans the switch.

---

## 3. Facts established

### 3.1 The base logic

- `IProp GF` can carry one `BIFUpdate`.  Iris-Lean's (`uPred_fupd` over `|==£>`) and Lantana's
  (over `|==>r ◇`) are both global instances; Iris's WP needs Iris's `InvGS_gen`, `lWP` needs
  Lantana's `ModelGS`.  No intermediate tree compiles.  2,228 of the 2,422 modules were downstream
  of `MachCSL.Wp` at `bb95896cb` (2,257 of `Resources`; re-derived by the reviewer from the import
  graph); after the model bump the tree has 2,428 modules under `MachCSL/` + `Xv6/` (`4bf323201`), and
  I0 re-derives the downstream counts.  The bump re-expressed `MachCSL/Lang.lean` over lean-sail's
  `InstructionEffect` free monad natively (`.impure (.inl (.ok o)) k` event nodes, `.inr n` finite
  choices, `.error` failures with no step), which is the shape the base lemma of §4 lifts.
- The port is cheaper than stage 0 assumed, verified by probes against Lantana: a 17-line bridge
  (`probes/Bridge.lean`) makes Lantana's ordinal credits an instance of Iris-Lean's
  `BILaterCredits` (four fields) and `BIFUpdLaterCredits` (one field) with `£ n := £ₙ n`, after
  which `£ 1`, `lc_split`, `lc_weaken`, `lc_fupd_add_laterN`, `lc_fupd_elim_later` and `iinv` work
  over Lantana's fupd (no rename of the 917 `£` sites); xv6 uses no Iris-Lean `Boxes` (its boxes
  are `MachCSL/CtxBox.lean`); cancellable invariants are used in 2 files (5 call sites), needing
  a 282-line copy of `CInvariants`.  `Iris.Instances.Lib.Invariants` is imported by exactly one
  file (`MachCSL/Resources.lean:44`) and `CInvariants` by one (`Xv6/UartTrace.lean:14`).
- The literal upstream proposal (one camera-parametric update, `lantana/docs/iris-lean-proposal.md`
  §4) would drop Iris's escape disjunct `▷^[n+1] False`.  Judgment: the fork's `Nat`-index build
  needs that escape to *prove* its elimination theorem (`le_upd_finally_soundness` through
  `laterN_soundness`); without it, elimination goes through satisfiability, which needs the
  existential property `SIdxLarge`, false for `Nat` at a `Nat` index.  A smaller fork change,
  **B′-min** (abstract `Invariants`, `CInvariants`, `NaInvariants`, `Boxes`, `InvHeap` over a
  "wsat-based fupd" interface, one introduction law plus non-expansiveness; both fupds are
  `wsat ∗ ownE E₁ -∗ U (wsat ∗ ownE E₂ ∗ P)` over the same `WSat`; the fork's `Invariants.lean`
  unfolds the fupd in three proofs plus `inv_contractive`, the other four libraries only bind the
  class), makes the switch rename-free and lets Lantana delete 833 lines.
- Both libraries define `inv`, `InvGS`, `InvGpreS`, `lc_fupd_*`; with both opened a scratch file
  showed an ambiguous term.  A façade module fixes this (§4).  The tree does not use the module
  system, so module-visibility questions do not arise.

### 3.2 Re-deriving today's theorems

Today's adequacy knows the future (`obsTotal` pins the history to the run's observations,
`Resources.lean:242`, used in `Resources.lean` and `Adequacy.lean`) and reads the final fact once
(`Hphi : … ⊢ ◇ ⌜phi⌝`).  Lantana needs a resource allocated before the first step with a guarantee
checked at every position, and its state atoms are pure entailments without `◇`.  Verified
mitigations: `alwaysIGuar_register` registers an *existing* invariant; today's phis are
single-invariant facts; `TrSpec` is an open structure and `UPred.satisfiable` quantifies over all
indices, so a state atom whose internal reading is `◇ ⌜φ⌝` is sound and needs one rule
(`guar_state_except0`, mirroring `guar_state`); `TraceStep` admits stuck stutter, so a finite run
extends to a fair behaviour, and reducibility of every thread at a position needs one such
extension *per thread* (R2's `fair_exists`).  One adequacy instance per application with a
meta-level case split on the oracle predicate gives safety for all oracles and liveness for fair
ones (`guar_imp` is classical; `G := (⌜fair σ₀⌝ₛ →ₛ Live) ∧ₛ □ₛ Safe` is one fixed `TrSpec`).
Lantana's `Language` has no observations, so the re-derivation needs a Lantana language whose
state carries the observation history: that is R2's wrapper, with the arbitration rule switched
off for the safety theorems (§4).  The audit baseline lists 13 theorems (the five closed ones and
eight tower lemmas) and 2 platform hooks.

### 3.3 The tower, quantified

Every hart step goes through `wpHart_lift_obs` (two callers) and every cycle boundary through
`wpLoop_restart(_lc)` (10 call sites in 7 files at `4bf323201`: `KCtx`, `UCycleSwp`, `WpCycle` ×2, `WpSmodeCycleB32`, `WpSmodeCycleRvc`, `WpSmodeCycleT` ×2, `WpSmodeWait` ×2; the S-mode and M-mode sites open `clockCells`
just before, the user-mode site `UCycleSwp.lean:369` threads its own frames); 212 per-event `swp_*`
rules, 131 `execSpec*` and 14 `fetchSpec*` leaves, 37 cycle schemas, 156 `wp_s_*`/`wp_m_*` rules in
`MachCSL/` (4 more in `Xv6/`), 7,682 `k_step`-family invocations in 373 files (2,651 `k_step_gen`
plus 2,690 `k_step_e` are the 5,341 sites whose continuation may resume on another hart); `k_step`
is a tactic macro, not a lemma; 195 of the 263 `Spec*` files bind a generic `k : KCtx`; 54
code-level `iloeb` in 46 files at `bb95896cb` (64 occurrences counting comments; 67 in 48 files at
`4bf323201`, the bump's U-tier modules included — I0 re-classifies).  The other counts of this
section were taken at `bb95896cb`, before the bump, and are re-measured in I0.  The derived layer never uses
Iris's `wp_bind`, `wp_wand`, `wp_strong_mono` or `wp_fupd`.  The sites that would not re-check
unchanged: `HartCustody.lean` unfolds Iris's `wp`; the device lifting lemmas put raw
`WP … @ NotStuck` fork lists in their statements and three generic loop lemmas discharge them by
`unfold devWP`; four `Xv6` files state `hartWP`/`devWP`; two `rfl` lemmas against Iris's
`forkPost`; and the nine adequacy-tower files (`MachCSL/Adequacy.lean`, `Xv6/{SystemAdequacy,
SystemSlot,SystemBootEra,AppIface,AppPreGS,AppLaws,UnionBootAdequacy,LinkUInitUnion,
NiAdequacy}.lean`), whose *top* lemmas keep their statements so that `Link*` re-check unchanged
while `powerAdequacyCore`/`adeqBirth` (which mention Iris's `WP` and `obsTotal`) change.

### 3.4 Fuel through machine code

Lantana wants `thKids i G ∗ oblFuels G 1` at every step of an obligation's owner, and a step is one
Sail event executed by leaves that never see `kctx`.  Fuel in `KCtx`/`kctxP` therefore does not
work: the leaves cannot pay from it, a budget field changes every generic-`k` statement and adds a
side goal at 7,682 sites, and the base lemma's dead branch drops the client continuation, so a
corpse could not reach obligation material living only there.  The payment itself needs the step's
*result*: the rank measure drops by `Obl.fuel_embed` with the specific child `m' = k x`, so fuel
cannot be presented before the step as `lwp_lift_step_si` and `lwp₀_lift_step` require; Lantana's
`lwpStep` runs the progress round after `⌜primStep⌝`, so a lemma with post-step fuel presentation
is derivable from the raw `lwp_lift_step`.  The boundary step `pure () → riscvStep tick` is not a
child step, so the rank cannot pay it; neither can the blocked arms (every plain store has one,
`m' = m`), parked `wfi` cycles or corpses.  `Measure.embed` applies to `SailM Unit` (in `Type`); the
rank pays every in-cycle live step, interrupt entry included.  The banner path is 22 files, 10,064
lines, 533 step invocations and 98 distinct rules (61 `wp_s_*`, all 37 `wp_m_*`), not the ~30 first
assumed.

### 3.5 Lantana lemmas and idioms

`lwp_lift_step_si_later` (`▷ ∀ e₂ σ₂ efs, ⌜step⌝ -∗ £ₙ 1 -∗ …`) is derived from `lwp_lift_step_si`
with no `sorry` (`probes/I2.lean`); the obligation-free `lwp₀_lift_step` has one `sorry`, the list
lemma zipping the forked threads with their tokens.  `renew` reads on traces as `◇`, not `□◇`;
"infinitely often" is `guar_always_finally` (discharge and re-creation inside an always-invariant),
which has no client in Lantana yet.  Temporal formulas are not timeless (`▷ (P ⊨ₜ G)`), so
invariants holding promises are opened with a credit, never `inv_acc_timeless`.  Obligation
operations conclude `|={E}=>m` (they are `mupd_of_base`, usable at mask `∅`); MachCSL's adequacy
hooks are `|==> ◇`/`|={⊤}=>` and must be generalised.  The axiom set is unchanged by Lantana
(`propext`, `Classical.choice`, `Quot.sound`); `tools/tcb` lists only `MachCSL`/`Xv6`/model roots
and must gain `Lantana` from the first liveness statement (the safety theorems' cones do not change
at the switch: Lantana enters their proofs, not their statements).

---

## 4. Design decisions

| topic | decision | rationale |
|---|---|---|
| base logic | path (B): the tree over Lantana's base logic, with the credit bridge and a `CInvariants` copy; B′-min offered to the owner as the fork-side cleanup; the literal proposal §4 rejected | §3.1 |
| the façade (I0) | `MachCSL/BaseLogic.lean` replaces the one import of `Iris.Instances.Lib.Invariants` and aliases, into the namespaces files open, `inv`, `inv_alloc`, `inv_acc`, `inv_acc_timeless`, `inv_iff`, `InvGS`, `InvGpreS`, the `IntoInv`/`IntoAcc`/`ElimInv` instances `iinv` needs and the `CancelableInvariant.*` API; nothing for `£`/`lc_*` (the bridge).  Kept from Iris: `Language`/`nsteps` (the closed statements), BI, proof mode, `WSat`, the algebra.  Dropped: `FUpd`, `LaterCredits`, `Invariants`, `CInvariants`, `WeakestPre`, `Adequacy`.  Lint: no `Iris.Instances.Lib.{FUpd,LaterCredits,Invariants,CInvariants}` and no `Iris.ProgramLogic.{WeakestPre,Adequacy}` imported in `MachCSL`/`Xv6` | removes `Iris.inv` from the whole tree in one import; judgment: the switch then touches ~15 core files, the worlds and the nine tower files |
| the switch | the façade on `lean-lantana` first (the integrator branch; the human merges into `lean`); then one big-bang branch with a short freeze window | no intermediate tree compiles; `lean-lantana` keeps moving |
| WPs | `hartWP gen cpu m := ∀ i, lWP (hart gen cpu m) @ i; ⊤ {{ _, True }}` and likewise `devWP`: no thread token in the proof; the token lives in the ledger (next row).  Only the power thread keeps `lWP₀ e i E Φ := thKids i ∅ -∗ lWP …`: the initial pool is `[Expr.power]` and adequacy hands its `thKids 0 ∅` after the state interpretation | the token is exclusive (`kids_excl`, `OForest.lean:193`): a WP that demands it and a ledger that holds it cannot both be established; an obligation-free proof is uniform in its id; every statement keeps its shape; forks land at `tp.length + j` and their tokens are deposited into the ledger by the forking step's continuation, which owns the state interpretation at `tp ++ efs` |
| thread ids | per-era positional ids; no rebirth arm.  The ledger is indexed by pool position and matched on `tp[i]`, so no `tid` appears in any WP statement or in the state interpretation; `tid c` is read from `tp[i]? = some (.hart _ c _)` only as the `Obl.move` target in handler and scheduler proofs | no planned obligation crosses an era (`genDead` escape); the rebirth arm would restructure `wp_power`'s `Hboot` |
| obligation state | a **ledger in Lantana's state interpretation**: for every pool position `i`, matched on `tp[i]`: a hart entry `∃ G b R, thKids i G ∗ ([∗set] g ∈ G, Obl.fuel g ℓ₀ (ℵ * b + ⟪childWf, m⟫)) ∗ witLayers R ∗ £ₙ |G| ∗ ledgerAuth i G b R` with `m` the hart's Sail term read from the pool; a device entry of the same shape (uniform: device obligations such as L1's drain promise live in the ledger too); `emp` for `power`.  The base lemma pays each in-cycle live step *after* the step (`Obl.fuel_embed_set` with the child); create/discharge/move are a custody operation at `⊤` (today's `wp_stateInterp_fupd` ported to `lwp_unfold`), which opens one or two entries | the base lemma is the only place that can reach the token at every step and in the dead branch; leaves, schemas and rules never see it, except the seven blocked-arm leaves and the boundary (next rows) |
| the counted base lemma's premise | for every `m' σ'`: either `FreeM.Child m' m` (paid by the rank), or the hart's `G = ∅`, or the callback supplies the payment or refutes the arm (the seven blocked-arm leaves: `Wp.lean:1843`, `WpSmodeDev.lean:153`, `WpStoreOrd.lean:70`, `WpPtWalkOwn.lean:213`, `WpAtomic.lean:551/629/724`); the boundary is the certificate's business | a blocked arm keeps the term, so the rank does not drop |
| the boundary payment | a certificate in `clockCells`: `clockCellsC cpu G b := clockCellsRegs cpu ∗ ledgerFrag cpu G b`, a real ghost fragment agreeing with the ledger's auth, with `b` ignored when `G = ∅` so that `kctxC _ _ _ ∅ b ⊣⊢ kctx _ _ _`; today's `clockCells cpu := clockCellsC cpu ∅ 0`; the boundary lemma consumes the fragment at `b+1` and returns it at `b` (free when `G = ∅`); counted schemas generic in `(G, b)`, today's schemas their `G = ∅` corollaries; counted rules generated as one-line re-instantiations | the uncounted boundary can know `G = ∅` only from the fragment; no uncounted *statement* changes, but the 8 `clockCells_cases` and 14 `clockCells_introW` proof sites rebuild the fragment (in I2, since the certificate is a base definition); the user-mode boundary (`UCycleSwp.lean:369`) has no `clockCells` and needs its own certificate (open question 2) |
| counted contracts | **replace** the uncounted originals on counted paths (the uncounted contract is the `G = ∅` instance) rather than twin them; needs a `k_norm_simps` lemma `kctxC _ _ _ ∅ _ = kctx _ _ _` (so `k_iapply`'s fast path still frames exactly `[Hk, Hpc]`) and budget premises of the form `… ≤ b` with `b` chosen by the caller | +10% on those lines rather than +100% |
| interrupts on | process promises are **grandchildren** under a per-computation obligation `k_run`, a direct kid of the running hart's position at layer 0 paid from the ledger; `k_run`'s kids token rides in the hart-free context; `Obl.move k_run` only in the handler contract `ihsF`, `SwtchCtx` and the yield/sched/swtch proofs; a migration consumes one unit of `k_run`'s fuel and one `ℵ` of the receiving hart's certificate (the handler reserve, the analogue of the trap stack reserve) and touches both harts' ledger entries; grandchildren need `k_run`'s witness layer below theirs.  **While the process is RUNNABLE on no hart**, `k_run` stays under the position of the hart that parked it, its kids token lent in the `ParkCap`/`SwtchCtx` record, and the dispatcher `Obl.move`s it; during that hart's own user runs the parking hart's fuel is the oracle-paid allowance (open question 2), or, once R1's PR-1 lands, `k_run` is owned by that hart's `tick` event | hart-owned obligations are wrong where the continuation may resume elsewhere; `step_progress` burns direct kids only, so grandchildren are free per step; `parBelow (.thread _) = True` |
| era death | conventions from the first counted proof: every era promise is `Q ∨ genDead gen`; obligation material lives only in the ledger or in invariants openable at `⊤`; parked kids tokens in the `SwtchCtx`/`ParkCap` records; no user-half fraction in private proof state; one corpse step suffices (`mupd_lwp`) | the dead branch drops the continuation |
| loops | static bounds stay `induction` with `c·(n+1) + r ≤ b` in `kctxC`; polls get a `k_poll` rule on `Wit.layer_ind` with the awaited obligation in the ledger's witness set; oracle-bounded loops read the distance from the state interpretation; uncontended `acquire` on the banner path needs a boot-time `lockFree` token or the ticket lock first | §3.4 |
| hooks | generalise the adequacy hooks' conclusions to model updates at the right masks: `Hobs`, `Hswap`, `Hback`, `HuserExit`, `HuserEnter` run inside the power step while the state interpretation is open, so `|={∅}=>m`; `Hboot` runs after the state interpretation is returned, so `|={⊤}=>m`; backward compatible via `mupd_intro` | obligation work inside hooks (the banner promise at `PowerOn`) |
| the language for the switch | R2's wrapper with its **arbitration rule switched off** (a policy parameter of the wrapper: oracles always, H1 on or off); the safety theorems are re-derived at H1 off, where `reach_of` is unconditional; the liveness theorems at H1 on (safety transfers by projection in both) | Lantana has no observations, so the history must be state; H1 keeps `reach_of` conditional before the A/D preset |
| idioms | `guar_always_finally` for `□◇`; credits when opening promise-holding invariants; `untilI` split into its timeless and persistent halves in invariant bodies | §3.5 |
| Lantana contributions | a branch of the owner's Lantana fork pinned by commit during the early phases, upstreamed in batches (R4's lemmas) or as PR-0/1/2 (R1's); nothing lives only in the fork; the canary is a `LantanaTest` module (`Probe.lean` and the fair-events probes move there in I1 / R1 PR-0: `local-plan/` is not a CI input); import `Lantana.ProgramLogic.*`/`Trace.*`/`BaseLogic.*`, never `Lantana` | three repositories move their iris pin in lockstep |

---

## 5. Plan

| phase | work | acceptance | estimate (judgment) |
|---|---|---|---|
| I0 de-risk on `lean-lantana` (before Lantana is a dependency) | the façade module `MachCSL/BaseLogic.lean` (§4) and its lint; `MachFixedGS` taking its invariant world from one class; the adequacy hooks restated as model-update-compatible shapes at their masks; `obsTotal` isolated; the device fork lists restated over `devWP`; `HartCustody.lean`'s unfoldings isolated; the build baseline (`tools/ci/timed_build.sh`) and the §3.3 counts re-measured at `4bf323201` | the tree builds; all CI steps green; `git diff --stat` shows no statement of a `Spec*`/`Proof*` changed; `tools/ci/tcb.sh` passes without `--update` (the façade touches no trusted definition) | 3–5 days |
| I1 the Lantana lane (a Lantana worktree, a fork branch) | the credit bridge (`probes/Bridge.lean` as a Lantana module); the `CInvariants` copy; `lwp_lift_step_si_later` and `lwp₀_lift_step` (from `probes/I2.lean`, the list lemma finished); **`lwp_lift_step_si_post`** (fuel presented after the step: `stateInterp σ₁ tp ={E,∅}=∗ ⌜reducible⌝ ∗ ∀ e₂ σ₂ efs, ⌜primStep⌝ ={∅}=∗ ∃ G, thKids i G ∗ oblFuels G 1 ∗ ∃ R, witLayers R ∗ (thKids i G -∗ witCreds R -∗ … ALC (…))`, the lemma the hart base lemma ports to); the leads-to calculus on `TrProp`; `guar_imp_state` and `guar_state_except0` (with `satisfiable_except0_pure`); the canary modules in `LantanaTest`.  CI: the `lantana` `[[require]]` and manifest entry land on `lean-lantana` as one commit (lane `live-dep`); `tools/ci/toolchain_check.sh` learns the package | `lake build --wfail`, `lake test`, `lake lint` green in Lantana; xv6 pins the branch; `toolchain-check` green | 1–2 weeks (+2–4 days for the post-step lemma and the canary move) |
| I2 the switch (one branch, freeze window on `lean-lantana`) | `Resources` (classes; slot 3 replaced by Lantana's credit camera and Lantana's 12 model/temporal slots 4–15 added to `xv6GF`/`unionGF`), `Wp`, `WpDev`, `WpDevDisk`, `Power`, `Adequacy`, `HartCustody`, `SwtchCtx`; the `∀ i` WPs; the ledger in the state interpretation (empty entries) and `clockCellsC` with its fragment in the base definitions, with the `clockCells_cases` (9 occurrences in 6 files) and `clockCells_introW` (15) proof sites rebuilt; `obsTotal` removed; per-position guarantees via `alwaysIGuar_register`; the `◇`-state atom; the run-extension lemmas from R2 B1 (`fair_exists`, `fair_extend`); the nine tower files restated with their top lemmas' statements kept.  CI: `tools/check_layering.sh` admits `Lantana.*` imports and `MachCSL/Live`; the `drift` lint knows the new directories; `build-deps` caches Lantana; `tools/audit/baseline.json` byte-identical; `tools/tcb/expected.json`: the module/axiom/`opaque` sets unchanged for the safety theorems (Lantana enters their proofs only), but since the content pin of 2026-10-23 the per-constant hashes of the four open-interpretation statements (`riscvPowerAdequacy`, `xv6PowerAdequacy`, `xv6FsAdequacy_xv6GF`, `userProof`) MOVE when the ledger and the oracle cursors enter the state interpretation through `memModelAt` — a change of those statements' hypotheses, re-baselined with `tcb.sh --update` in the switch commit, its diff read line by line and recorded in `notes/design-rulings.md` (policy §6); the eleven closed statements' pins must not move; vtest unaffected (it imports `MachCSL.Lang` only) | every `Spec*`/`Proof*`/`Link*` unchanged except imports/opens (the nine tower files excepted; `Link*` re-check because the top tower lemmas keep their statements); the 13 audited theorems re-derived; all 11 CI steps green; clean-build CPU within +10% and critical path within +15% of the baseline I0 re-measures at `4bf323201` with `tools/ci/timed_build.sh` (the 5,600 CPU-s / ~4 min figure of 2026-10-18 predates the bump); `k_norm` per-call time unchanged; 2–3 full rebuilds | 1–2 weeks wall time; depends on I0, I1 and R2 B1 (the wrapper with the policy parameter) |
| I3 counted infrastructure | (every I3/I4 change to `memModelAt` or another trusted definition follows the content-pin procedure of R2 §6) the counted cycle schemas generic in `(G, b)` with today's as corollaries; the `k_norm_simps` lemma `kctxC _ _ _ ∅ _ = kctx _ _ _`; the counted `k_step`; `k_poll`; the custody operation; the `lockFree` token or the ticket lock (R3) | `wpLoop_s_base`, `wpLoop_k_setReg`, `wp_s_addi` generalised and their originals derived with `k_norm` only; `ups_poll` timed under the counted `k_step` | 8–12 days |
| I4 the first counted path (the banner) | the 98 rules re-instantiated; the 22 files of the path re-proved counted (replace); the "no reservation before `started`" invariant; the banner promise created at `PowerOn` and discharged at the UART1 observation | the first "this string will appear" theorem (L2 of the roadmap) | 10–15 days; after open question 4 (and R3 S-C if "ticket lock first") |

Probes first (each ≤ 1–2 days): (a) point `Resources.lean` at Lantana's base logic plus the
bridge, `MachFixedGS.invGS := ModelGS.toInvGS`, build `MachCSL` up to `Lock.lean`, count breakages
and measure the elaboration-time delta (the input to R4-D1), then through `Wp.lean` with the
post-step lifting lemma in place of `wp_lift_step`; (b) the toy adequacy with an invariant
registered at birth, a `◇`-state atom and the run-extension lemma; (c) the ledger on a toy `FreeM`
language with a `pure → restart` boundary: one instruction lemma shared between the
obligation-free and the one-obligation proof, exercising post-step payment, a non-child self-loop
arm, and a boundary paid from a real certificate fragment opened and rebuilt around it; (d) the
generalised schemas and the timing of `ups_poll`; (e) probe A of the roadmap written with
`guar_always_finally`; (f) a toy with a handler that resumes the computation on another thread, the
promise under `k_run`, including one migration with its fuel accounting.

---

## 6. Risks

1. **The freeze window.** The switch cannot be split into mergeable lanes; a long-lived branch
   accumulates conflicts in the highest-churn files.  Mitigation: I0 first, so the switch touches
   ~15 core files, the worlds and the nine tower files (judgment).
2. **Proof-mode cost under Lantana's fupd and `lWP`.** Unmeasured; the same `BIFUpdate`
   interface, so a small delta is expected; `k_step`/`k_norm` never see `lWP`; the critical path
   grows by Lantana's import chain (~10%).  Measured in probe (a); thresholds in I2's acceptance.
3. **Lantana's youth.** Days old, HeapLang-only; API churn likely; the iris bump already broke the
   stage-0 probe once.  Mitigation: the canary in `LantanaTest`, the fork branch pinned by commit,
   batched upstreaming.
4. **Hidden unfoldings.** The dozen known sites (§3.3) may not be all.  Mitigation: the I0
   isolation step surfaces them before the switch.
5. **The state interpretation grows** (ledger entries with `Obl.fuel`, `thKids`, `witLayers`, banked
   credits): the obligation predicates are timeless, `witLayers` persistent, credits timeless, so
   `machInterp_acc`-style accessors should survive (judgment; probe (c)).
6. **Maintenance.** Budgets tie counted proofs to instruction counts, so a kernel bump gains a step
   (static loop constants); symbolic addresses keep the rest stable.

---

## 7. Decisions

| id | decision | recommendation |
|---|---|---|
| R4-D1 | base logic: (B) with the bridge now, B′-min in the fork, or the literal proposal §4 | (B) + bridge; offer B′-min; not the literal §4; decide after probe (a) |
| R4-D2 | a freeze window on `lean-lantana` for the switch | yes, short, after I0 and I1 |
| R4-D3 | a hart's (and a device's) obligations as system state in the state interpretation; no thread token in the hart and device WPs | yes |
| R4-D4 | counted contracts replace (not twin) the uncounted ones | replace |
| R4-D5 | thread ids: per-era positional ids; no rebirth arm | yes |
| R4-D6 | process promises migrate with the computation (`k_run`), parked under the parking hart's position with a lent token while on no hart | migrate |
| R4-D7 | the trusted-base report lists Lantana's statement-level definitions (from the first liveness statement) | yes (R2-D7 is the same decision) |
| R4-D8 | where the Lantana contributions live and how xv6 pins them; which lane lands the dependency | a fork branch by commit now, upstream in batches; the canary in `LantanaTest`; the dependency as one commit on `lean-lantana` (lane `live-dep`) |

---

## 8. Open questions

1. Can a counted `k_step` regenerate counted proofs from today's `Proof*` scripts mechanically, or
   does every budgeted contract need hand edits?  This decides I4's cost.
2. The layer stack, fixed once: devices and reservation windows at 0; queued accesses at
   `1 + stamp`; the in-cycle rank; `k_run` at 0; instructions; loops; kernel promises `≥ ω`.  Where
   do the handler reserve, the user-mode allowance and the user-mode boundary's certificate sit?
3. For the banner: the cross-hart "no reservation before `started`" invariant now, or wait for R2's
   `Lang` drop (R2-D3) and the ticket lock (R3-D2)?
4. For the banner's uncontended `acquire`: a boot-time `lockFree` token or the ticket lock first?
5. The exact number of Sail events per instruction (said "tens"): count by tracing `swp_run` for
   `addi`, `lw`, `sd`, `csrr`, `amoswap`.
6. Does the era-death sweep reach obligation material parked with lent kids tokens when the parking
   hart dies with a token outstanding?
7. Does a witness on a *grandchild* (a process promise under `k_run`) receive a credit when the
   owning hart steps, as `k_poll` on process promises needs?  `step_progress` credits the witnesses
   the stepping thread names; whether a descendant's measure drops with its ancestor's fuel is a
   property of `OForest`/`owitLbRel` to trace before I3.
8. Does `iinv` over Lantana's `inv` work in its namespace form (through `IntoInv`/`IntoAcc`
   instances for `Lantana.inv`), or only with a named hypothesis?  The 104 `iinv` sites in 21
   files decide whether the façade needs instances.
