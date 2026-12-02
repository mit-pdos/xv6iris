# Task M2g: the report

Branch `agent/sub-agent-a89c1be325c500e9b`.  Brief: `briefs/M2g-join-and-fold.md`.

The hypothesis held.  The fold changed no statement that a linked file or a thread's proof
uses.  The two variant files shrank to what is new in them:

| file | before | after |
|---|---|---|
| `toy/MachCSL/WpMmodeDevDead.lean` | 676 lines | 368 lines |
| `toy/MachCSL/WpDevDead.lean` | 317 lines | 211 lines |

`secondary_promise` has no premise left that cannot be discharged.

Commits on the branch:

- the merge of `agent/mach-toy-next` at `73d488a6d`, with no conflict;
- `cca445ef3`, the join and the fold.

## What the join changed, file by file

- **`toy/MachCSL/WpAtPromise.lean`.**  `wpHartIn_bill_cert` unfolds `wpHartAt`, so it now
  passes the receipts on.  This is two lines of its proof.  No statement of the file changed.
- **`toy/MachToy/SecondaryPromise.lean`.**  The definition `noStaleWait` is gone, with its
  instance.
  - `flagP_lap_wait`: the continuation at 0 takes `Fair.cred kw 1`, as `flag_lap_wait` does.
  - `flagP_wait_phase2`: it loses the premise `noStaleWait`, and the refused case is the
    credit alone, as in `flag_wait_phase2`.
  - `secondary_promise`: it loses its first premise, `noStaleWait`.
- **`toy/MachToy/BootPromise.lean`.**  `secondary_hartWPAt` loses the premise `noStaleWait`.
  Nothing else in the lane uses it.

## The fold

### The hart's side

The callback of `wpHartAt_lift_gen` (`toy/MachCSL/Wp.lean`) may answer `genDead genId` in its
first update.  The lemma refutes the answer with the generation's authority (`genAuth_dead`).
It can, because by then it has found the state at the hart's generation.  The proof gains
three lines.

```lean
theorem wpHartAt_lift_gen (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) :
    (∀ (tp : ThreadPool Expr) (g : GState) (h : List Obs),
      ⌜tp[i]? = some (Expr.hart (genId (GF := GF)) cpu m)⌝ -∗
      ⌜obsWf h g ∧ threadLive g (genId (GF := GF))⌝ -∗
      freshRcpts i c cpu -∗
      machInterp g.m ∗ obsAuth h ={⊤,∅}=∗
      genDead (genId (GF := GF)) ∨ (⌜∃ m' σ', hartStep cpu m g.m m' σ'⌝ ∗
      ∀ m' σ', ⌜hartStep cpu m g.m m' σ'⌝ ={∅}=∗
        (⌜m ≠ .pure ()⌝ ∨ Obl.fuels B hartLarge) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), ⌜m' = m → Rf = ∅⌝ ∗ Wit.layers R ∗
          Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Lantana.Fairness.Assumptions.move (Idx := Fairness.Idx) (tp, g)
            (tp.set i (Expr.hart (genId (GF := GF)) cpu m'), { g with m := σ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (thOwns i) (fun f => c f + (mv f).grants) -∗
          ▷ (£ 1 ={∅,⊤}=∗ machInterp σ' ∗ obsAuth (h ++ hartObsM cpu m g.m) ∗
            Fair.countsOn (thOwns i) (fun f => c f + (mv f).grants) ∗
            wpHartAt i (fun f => c f + (mv f).grants) B cpu m')))
    ⊢@{IProp GF} wpHartAt i c B cpu m
```

`wpHartIn_lift_paid` is the lemma that M3h's event rule needed with the dead case.  It now
stands on the base lemma directly, and its callback may answer dead too.  Its statement gains
`genDead genId ∨ (…)` in the first update.

Six callers answer the live case with `iright`:

- `wpHart_lift_obs`, `wpHartIn_lift_obs`, `wpLoopIn_restart_obl`, `wpHartAt_load_wit` and
  `swp_memRead_wit`, which use the base lemma;
- `swp_event_step_dep`, `swp_event_step_dep_lc` and `swp_choose_fin`, which use
  `wpHartIn_lift_paid`.

None of those callers' statements changed, and `wpHartIn_lift_obs` and `wpHartIn_lift` keep
theirs.

In `WpMmodeDevDead.lean`, `wpHartAt_lift_gen_dead` is gone.  It was the 262-line copy of the
base lemma, and its one user is now `wpHartIn_lift_paid`.  `wpHartIn_lift_paid_dead` keeps its
statement and is one line, `wpHartIn_lift_paid i B cpu m hm`.  The other lemmas of the file
keep their statements and proofs:

- `devWriteAUd`, `devWriteAU_dead`;
- `swp_event_step_dead`, `swp_event_step_at_dead`;
- the device leaf, the stage and `execSpec_sb_dev_dead`;
- `wpIn_m_sb_dev_dead`, `wp_m_sb_dev_dead`.

`swp_event_step_dead` stays a variant because `swp_event_step_dep` is the main tree's
statement, which linked files use.  The file is now 368 lines.

### The device's side

The callback of `wpDevAt_lift_gen` (`toy/MachCSL/WpDev.lean`) may answer `genDead genId` in its
first update, and the lemma refutes it as on the hart's side.  Its one caller, the device
lifting lemma at a step that forks nothing, answers `iright`.

```lean
theorem wpDevAt_lift_gen (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    (tid : TaskId) (m : DevProg d) (hnf : ∀ t k, m ≠ .op (.fork t) k) :
    (∀ (tp : ThreadPool Expr) (g : GState) (h : List Obs),
      ⌜tp[i]? = some (Expr.dev (genId (GF := GF)) d tid m)⌝ -∗
      ⌜obsWf h g ∧ threadLive g (genId (GF := GF))⌝ -∗
      machInterp g.m ∗ obsAuth h ∗ diskFixedAuth (diskOf g.m.devs) ∗
        startAuth (genId (GF := GF) + 1) ={⊤,∅}=∗
      genDead (genId (GF := GF)) ∨
      (⌜∃ obs m' σ', devStep (genId (GF := GF)) d tid m g.m obs m' σ' []⌝ ∗
      ∀ obs m' σ', ⌜devStep (genId (GF := GF)) d tid m g.m obs m' σ' []⌝ ={∅}=∗
        (⌜DevBelow m' m⌝ ∨ Obl.fuels B ℵ) ∗
        ∃ (R : OblIds) (Rf : FairWitIds), Wit.layers R ∗ Fair.witnesses Rf ∗
        ∀ mv, ⌜mv = Lantana.Fairness.Assumptions.move (Idx := Fairness.Idx) (tp, g)
            (tp.set i (Expr.dev (genId (GF := GF)) d tid m'), { g with m := σ' })⌝ -∗
          Wit.creds R -∗ Fair.outcomes mv Rf -∗
          Fair.countsOn (thOwns i) (fun f => c f + (mv f).grants) -∗
          ▷ (£ 1 ={∅,⊤}=∗ machInterp σ' ∗ obsAuth (h ++ obs) ∗
            diskFixedAuth (diskOf σ'.devs) ∗ startAuth (genId (GF := GF) + 1) ∗
            Fair.countsOn (thOwns i)
              (fun f => c f + (mv f).grants) ∗
            wpDevAt i (fun f => c f + (mv f).grants) B d tid m')))
    ⊢@{IProp GF} wpDevAt i c B d tid m
```

`wpDevAt_localD` (`toy/MachCSL/WpDevDead.lean`) now stands on `wpDevAt_lift_gen` and keeps its
statement.  The client's dead answer is passed to the base lemma.  The rule keeps what is new
in it:

- the agreement of the client's half of the mirror with the machine;
- the local step;
- the history's facts;
- the facts of the step's moves.

The era's bookkeeping and the dead generation's branch, about 100 lines, are now the base
lemma's.  The disk's authority is given back by `diskOf_set_other`: a local device is not the
disk.  The file is now 211 lines.

## `secondary_promise`

```lean
theorem secondary_promise [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (k₂ : OblId) (x : CPU)
    (hx : x ≠ flagPrimary) (dq : DFrac) (v5 v6 v7 : BitVec 64) :
    toyText (GF := GF) ∗ flagPInv γ k₁ p₁ ∗ secPromise k₂ x secReserve ∗
      mBoot x dq ∗ clockCells x ∗ ctxTok x curCtx ∗ pcIs x pcEntry ∗
      Register.x5 ↦ᵣ[x] v5 ∗ Register.x6 ↦ᵣ[x] v6 ∗ Register.x7 ↦ᵣ[x] v7 ⊢
      wpLoopB {k₂} x
```

It holds at the toy's hart instance (`ToyHart`).  Every premise is a resource the boot hook
hands out (`BootPromise.lean`).

Its axioms, by the language server's check of `#print axioms`:

- Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`;
- the `bv_decide` certificates of eleven bit-vector lemmas of the main tree.  These are
  `add_lsb0`, `from_bytes_le_vecbytes_2`, `_4` and `_8`, `nthByte_hi0`, `nthByte_hi1`,
  `nthByte_lo0`, `nthByte_lo1`, `page_mask_same8`, `sext_lsb0_13` and `sext_lsb0_21`, each in
  the form `MachCSL.<lemma>._native.bv_decide.ax_…`.

The audit's rules accept `bv_decide` certificates (`tools/audit/liveness.txt`).  There is no
`sorryAx` and no axiom of the tree.

## The measure

The measure is taken at `cca445ef3`.  The overlay's build directory was emptied, so every module
was elaborated again.  One call built the brief's gate, the 286 linked modules and the 27 overlay
files.

| measure | value |
|---|---|
| the brief's gate alone, before the fresh build | 647 jobs, green |
| the fresh build | 799 jobs, green, 9 minutes 19 seconds of wall time, 31 minutes of CPU at 4 threads |
| linked modules elaborated again | 286 of 286 (285 of `MachCSL/` and `Xv6.UmodeArith`), none changed, none fails |
| overlay files built | 27 of 27 |
| toy modules built | 31 |
| `relink.sh` | `287 linked, 8 replaced, 19 new` |
| `lake build MachCSL` in the root | 737 jobs, green; no file of the root changed |
| `declaration uses 'sorry'`, `admit`, `axiom`, `native_decide` | none |
| raised limits | none new |

## What was refuted

Nothing.

- No statement that a linked file or a thread's proof uses changed.
- The changed statements are all of the overlay's base or of the toy's own boot interface:
  - `wpHartAt_lift_gen`, `wpHartIn_lift_paid` and `wpDevAt_lift_gen` gain the dead answer;
  - `secondary_promise`, `secondary_hartWPAt` and `flagP_wait_phase2` lose `noStaleWait`;
  - `flagP_lap_wait` loses the stale case.
- The statements the primary's proof (task M2e) uses are unchanged.  These are
  `wpIn_m_sb_dev_dead`, the statements of `WpAtPromise.lean`, the schemas of `WpAt.lean`,
  `uart_store_au`, and the lemmas of `UartRoot.lean` and `FlagPromise.lean`.
