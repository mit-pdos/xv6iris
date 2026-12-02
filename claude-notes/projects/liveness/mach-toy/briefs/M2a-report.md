# M2a: the rules a waiting hart needs, on today's base

The wait on another thread's promise works on today's base.  A cycle schema at a bill can name
obligation witnesses at its boundary and hand their credits on, and a credit pays a lap of any
fixed number of instructions from the witness's package.  Both are proved from
`wpHartAt_lift_gen` as it is stated, with no change to the base.  The wait on a fairness
witness does not work yet, for a reason the D2 note missed.  `swp` at one thread is built, with
its laws, the stage specifications at a thread and a load at a thread that names a witness of
`fresh i t a`.  But a stage at a thread cannot be put together from the main tree's proofs: their
symbolic execution runs only on `swp` goals, and a rule stated with `swp` holds at every thread,
so it cannot name a witness of one thread.  The load with a wait is therefore stated
(`LdWaitAt`), not proved.  Judgment: the fairness wait should be done by the base, which keeps
the witnesses its thread waits on and names them at every step, beside the floor receipts.

Written 2026-12-02 by the prover of task M2a (Claude, Opus 5.5), on branch
`agent/sub-agent-a89c1be325c500e9b`, on the base of D2 (before task P1a's merge).  The terms
are the brief's.  A *lap* is one pass of the spin, `ld t2,0(t1)` then `beqz t2,spin`.

## The hypothesis

| piece | built from `wpHartAt_lift_gen` as stated | change to the base needed |
|---|---|---|
| `swp` at one thread, its laws, the stage specifications at a thread, a load at a thread with a witness | yes | none |
| a stage at a thread composed from the main tree's uniform proofs and one leaf at the thread | no | none of the base; see below |
| the boundary with obligation witnesses, its schema, the lap's fuel | yes | none |

`git diff` from the start of the task touches only `toy/MachCSL/WpAt.lean` (326 lines added) and
the new `toy/MachCSL/WpAtThread.lean` (293 lines).  `Wp.lean`, `Ledger.lean`, `Bills.lean` and
`Resources.lean` are unchanged.  So the hypothesis holds as the brief states it.  The refutation
is not in the base: it is in the tactic layer and in what a rule stated with `swp` can know.

## `swp` at one thread and its bill

```lean
def swpAt (i : ThreadId) (B : OblIds) (cpu : CPU) {X : Type} (m : SailM X)
    (Φ : X → IProp GF) : IProp GF := iprop%
  ∀ C : SailM X → SailM Unit, ⌜MCtx C⌝ →
    retriesPaid B cpu -∗ (∀ v : X, Φ v -∗ wpHartIn i B cpu (C (pure v))) -∗
      wpHartIn i B cpu (C m)
```

Its laws, all in `toy/MachCSL/WpAtThread.lean`:

| law | statement |
|---|---|
| `swp_swpAt` | `swp cpu m Φ ⊢ swpAt i B cpu m Φ` |
| `swpAt_ret`, `swpAt_mono`, `swpAt_bind` | as `swp_ret`, `swp_mono`, `swp_bind` |
| `swpAt_bind_swp` | `swp cpu m (fun v => swpAt i B cpu (f v) Φ) ⊢ swpAt i B cpu (m >>= f) Φ` |
| `swpAt_swp_bind` | `swpAt i B cpu m (fun v => swp cpu (f v) Φ) ⊢ swpAt i B cpu (m >>= f) Φ` |
| `swpAt_wpHartIn` | `retriesPaid B cpu ⊢ swpAt i B cpu m (fun _ => wpHartIn i B cpu (pure ())) -∗ wpHartIn i B cpu m` |

The stage specifications at a thread are `execSpecPPAt`, `execSpecPAt`, `execSpecClkAt` and
`execSpecAt`: the main tree's definitions with `swpAt i B` for `swp`.  The passage is
`execSpecPP.at`, so every execute-stage fact of the main tree holds at a thread.  The frames are
`execSpecPAt.clk`, `execSpecPPAt.pre` and `execSpecPPAt.tokFrame`.  The leaf:

```lean
theorem swpAt_memRead_wit {X : Type} (req : MemRequest)
    (k : InstructionEffect.ret (.memRead req) → SailM X) (Φ : X → IProp GF)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {t : Nat} {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j)
    {e : Nat} {kw : FairWitId} :
    Fair.wit kw (.fresh i t a) e ⊢@{IProp GF}
      (∀ σ, machInterp σ ={⊤,∅}=∗
        ⌜t ≤ σ.top ∧ ∃ v σ', evStep cpu (.memRead req) σ v σ'⌝ ∗
        ▷ ∀ (v : InstructionEffect.ret (.memRead req)) (tv : Nat),
          ⌜evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv) ∧ tv ≤ σ.top⌝ -∗
          £ 1 -∗
          (⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ (Fair.cred kw 1 ∨ Fair.granted (.fresh i t a) (e + 1)))
            ={∅,⊤}=∗
            machInterp (σ.afterLoad cpu req.pa req.size tv) ∗ swpAt i B cpu (k v) Φ) -∗
      swpAt i B cpu (.impure (.inl (.ok (.memRead req))) k) Φ
```

It is uniform in the counts, so a refused attempt gives the credit or a past grant.  At exact
counts the second case is excluded, as in D2's `wpHartAt_load_wit`.  The floor receipts of the
next base task exclude it at any counts.  A past grant of `fresh i t a` left the hart's floor of
`a` at `t` or later, and a load reads at or past its floor, so this load would not be refused.
That is the hypothesis the floor receipts remove: the disjunct
`Fair.granted (.fresh i t a) (e + 1)`.

## Why a stage at a thread is not one composition

The load's step is deep inside the `ld` instruction's execute stage.  It comes after the
register reads, the address translation and the PMP check, inside `checked_mem_read`.  The main
tree proves that stage, `execSpec_ld_auv`, with `swp_run` (`MachCSL/Tactics.lean`), which finds
`MachCSL.swp` in the goal and applies the `swp_*` rules to its head.  On a `swpAt` goal it finds
nothing.  `swpAt_bind_swp` lets a uniform head run before an at-thread rest, but only if the
term is split at the leaf, and the split exists only as `swp_run` walks the term.

The leaf cannot be made uniform either.  A rule stated with `swp` holds at every thread `i'`.  At
a thread other than `i` the load does not attempt `fresh i t a`, the witness's outcome is
`stay`, and the continuation gets nothing.  The continuation cannot tell that case from the
real one, because a postcondition of `swp` does not depend on the thread.  So no rule stated with
`swp` can deliver a credit of a witness that names a thread.  This also corrects D2's note.  Its
second judgment said that, with floor receipts, "the leaf `swp_sail_mem_read_plain_auv` then
takes the witness through its accessor, and `execSpec_ld_auv` re-checks".  It would re-check, but
the witness it takes would have to name the running thread, which the leaf does not know.

What would make it one composition:

| fix | where | cost |
|---|---|---|
| `swp_run` on `swpAt` goals | `MachCSL/Tactics.lean`, a main-tree file | about 30 rules in a form at a thread, and the dispatch made generic in the notion |
| the thread in the ambient instance: `swp` at the instance's thread | `MachGS`, in `Resources.lean` | every rule holds at any instance, so at any thread, with no statement changed |
| the base names the witnesses its thread waits on | `wpHartAt` and the proof of `wpHartAt_lift_gen` | the wait needs no rule at a thread at all |

Judgment: the third, done with the floor receipts as one change.  `wpHartAt` carries the
fairness witnesses its thread waits on and the floor receipts of the grants of `fresh`.  The
base lemma names those witnesses at every step, at exact counts, which it has.  At a refused
attempt it keeps the credit.  A stale witness cannot give a refused attempt, because its past
grant left a receipt that makes this load read at or past `t`.  At a grant it keeps a receipt.
The spin then uses the uniform rules (`wpIn_m_ld_auv`, `wpIn_m_branchz_obl`) and reads the
credits at the next boundary, where it unfolds `wpHartAt`.  `swpAt` stays, unused by the toy.

The rule the second phase needs is stated in Lean, so that its shape is checked:

```lean
def LdWaitAt [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (pc : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (v a va : BitVec 64) (K : Nat)
    (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → Nat → IProp GF) (t : Nat) (aw : PAddr)
    (e : Nat) (kw : FairWitId) : Prop :=
  Fair.wit kw (.fresh i t aw) e ∗ topLb t ∗ Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
    readAUv cpu va 8 K ts Ψ ∗
    ▷ (∀ (w : BitVec 64) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) w -∗ gpr cpu rs1 (DFrac.own 1) a -∗ Ψ w tvn -∗
        floorLbs cpu va 8 tvn -∗
        (⌜t ≤ tvn⌝ ∨ ⌜tvn < t⌝ ∗ (Fair.cred kw 1 ∨ Fair.granted (.fresh i t aw) (e + 1))) -∗
        wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu
```

## The boundary with obligation witnesses

The boundary is a step of the hart that every instruction has, and it is in the schema's own
proof, not inside `swp`.  So the schema can name the witnesses there, which needs no rule at a
thread (`toy/MachCSL/WpAt.lean`):

```lean
theorem wpLoopIn_restart_obl (i : ThreadId) (B : OblIds) (cpu : CPU) (R : OblIds) :
    Obl.fuels B ℵ ∗ Wit.layers R ∗ resvAny cpu ∗
      (∀ tick : Bool, ∀ ew : Bool,
        ▷ (resvAny cpu -∗ Wit.creds R -∗ wpHartIn i B cpu (riscvStep tick ew)))
    ⊢@{IProp GF} wpLoopIn i B cpu
```

`wpLoopIn_m_base_obl` is `wpLoop_m_base` proved a third time around it.  It takes
`Wit.layers Rw`, and the instruction's precondition comes as `Wit.creds Rw -∗ P`.  The wrappers
are `wpLoopIn_m_instrClk_obl` and `wpLoopIn_m_instr_tok_obl`, whose continuation gets the
credits.  `execSpecPP.frame` frames a resource through an execute stage.  The spin's branch is
one application:

```lean
theorem wpIn_m_branchz_obl [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (Rw : OblIds)
    (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 13)
    (rs1 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (op : bop) (v1 : BitVec 64) :
    Obl.fuels B ℵ ∗ Wit.layers Rw ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false (instruction.BTYPE (imm, regidx.Regidx 0#5, regidx.Regidx rs1, op)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) v1 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if bcond op v1 0#64 then pc + BitVec.signExtend 64 imm else pc + instrLen false) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ Wit.creds Rw -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu
```

The lap's fuel, for a lap of `n` instructions at the bill `B`, whose obligations are at the layer
`ℓ`, with the witness at a layer `ℓw` below:

```lean
def lapFuels (B : OblIds) : Nat → IProp GF          -- n large units of each obligation of B
def lapMeasure : Nat → Measure                       -- 0, then + ℵ
def lapPackage (B : OblIds) (ℓ : Layer) (n : Nat) : OblMap (Layer × Measure) :=
  ∅ ∪ (FiniteMap.ofSet (ℓ, lapMeasure n) B : OblMap (Layer × Measure))

theorem lap_refill (k : OblId) (ℓw : Layer) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat) :
    Wit.fuels k ℓw α (lapPackage B ℓ n) ⊢@{IProp GF} Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓw α₀ (lapPackage B ℓ n) ∗ lapFuels B n

theorem lapPackage_fill (k : OblId) (ℓw : Layer) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat)
    (hl : ℓw < ℓ) :
    Wit.fuels k ℓw α ∅ ⊢@{IProp GF} ([∗set] f ∈ B, Obl.fuel f ℓ (lapMeasure n * ▽)) ==∗
      Wit.fuels k ℓw α (lapPackage B ℓ n)
```

## The secondary's proof of item 4, in outline

The secondary runs at its thread `i` under the bill `{k₂}` of its own promise: it will be past
the spin, at `0x80000014`, at layer 1.  It holds the layer of the primary's promise `k₁`, layer
0, which the era's group gives it.  Each instruction costs one large unit of `k₂` at its
boundary, and every rule also takes `retriesPaid {k₂} cpu` until the ledger pays blocked retries.

1. **The prelude.**  `auipc`, `csrr` and the `beqz` not taken are three instructions, each
   `wpLoopIn_m_instr_tok` and its main-tree execute-stage fact (`execSpec_auipc`,
   `execSpec_csrr_mhartid_hw`, `execSpec_btypez`).  They take three large units from the
   reserve.  Before the spin the proof makes `k₁`'s package from the layer of `k₁`
   (`Wit.fuels_init`) and fills it with `lapPackage_fill k₁ 0 α {k₂} 1 2`.
2. **Phase 1, the flag not known stored.**  Each lap is `wpIn_m_ld_auv` (one large unit) and
   `wpIn_m_branchz_obl` with `Rw = {k₁}` (one large unit).  The branch's continuation gets
   `Wit.cred k₁ 1 ∨ Obl.discharged k₁`.  A credit gives two large units for the next lap by
   `lap_refill k₁ 0 α {k₂} 1 2`, and the budget `α` drops: the proof is an induction on `α`, as
   ToyMach's `spin_wait_flagStored` is.  A value read that is not 0 makes the branch fall
   through to `0x80000014`.  The secondary is past the spin there, discharges `k₂` in front of
   the boundary and runs `j sechalt` and `j .` at the empty bill, for nothing.  A discharged
   `k₁` means the flag is stored, by the flag's invariant and the group's link (P1a and after),
   and the proof moves to phase 2.
3. **Phase 2, the flag stored.**  At the next boundary the proof unfolds `wpHartAt`, allocates a
   fairness witness `kw` of `fresh i t a` for a byte `a` of the flag at its count, and fills its
   package with two large units of `k₂` per credit.  Each lap is the `ld` with a wait
   (`LdWaitAt`, one large unit) and the branch (`wpLoopIn_m_instr_tok` with `execSpec_btypez`,
   one large unit).  A refused load gives a credit, which pays this lap's branch and the next lap's load,
   and lowers `kw`'s budget, as in ToyMach's `spin_wait_inv`.  A granted load read at a view at
   or past the store, so it read 1, and the branch falls through as in phase 1.

The fuel of `k₂` that the power-on must give, at layer 1:

| for | fuel |
|---|---|
| the prelude, three instructions | `3 · ℵ` |
| the first lap of phase 1, before any credit | `2 · ℵ` |
| the package of `k₁`'s witness, two large units per credit | `lapMeasure 2 · ▽` |
| the first lap of phase 2, which no credit of `k₁` pays; it also keeps one unit for the branch of the lap whose load is granted | `2 · ℵ` |
| the package of `kw`, two large units per credit | `lapMeasure 2 · ▽` |

That is seven large units and two packages of two large units each: ToyMach's
`secondaryReserve` with laps of two instructions and a prelude of three.

## What the two base tasks must deliver for item 4

- **The ledger pays blocked retries.**  `retriesPaid` goes from `swp`, `swpAt` and every rule
  above.  The secondary never stores, but today every rule at its bill asks `noBlocked`, which
  cannot be proved.
- **Floor receipts, and the base names the waiting witnesses.**  `wpHartAt` carries the
  fairness witnesses its thread waits on and the floor receipts of the grants of `fresh`.  The
  base lemma names the witnesses at every step and keeps their credits.  Phase 2 then runs on
  `wpIn_m_ld_auv` and the branch at a bill, and reads the credit at the next boundary.
  `LdWaitAt` is then not needed.  If the base task keeps to receipts alone, `LdWaitAt` still
  needs `swp_run` on `swpAt` goals or the thread in the ambient instance.
- **Outside the base,** for phase 1: the flag's invariant must tie the discharge of `k₁` to the
  flag's store, through the group's link, as ToyMach's `storeContent` does.  The discharge of
  `k₂` at `0x80000014` needs the group's registry, which task P1a's line builds.

## Files and builds

- `toy/MachCSL/WpAtThread.lean`, new: `swpAt` and its laws, the stage specifications at a
  thread, `swpAt_memRead_wit`.
- `toy/MachCSL/WpAt.lean`: `LdWaitAt`, `wpLoopIn_restart_obl`, `wpLoopIn_m_base_obl`,
  `wpLoopIn_m_instrClk_obl`, `execSpecPP.frame`, `wpLoopIn_m_instr_tok_obl`,
  `wpIn_m_branchz_obl`, `lapFuels`, `lapMeasure`, `lapPackage`, `lapFuels_of_set`,
  `lap_refill`, `lapPackage_fill`.

`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt` is green, 587 jobs.  No `sorry`,
`admit`, `axiom` or `native_decide`.  One more `set_option maxHeartbeats 4000000`, on
`wpLoopIn_m_base_obl`, as on the schema it copies.  The new theorems' axioms are the standard
three and, through `execSpec_btypez`, the main tree's `bv_decide` certificates.
