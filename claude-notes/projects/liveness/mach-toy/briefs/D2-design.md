# D2: a hart that owes a promise, through MachCSL's instruction rules

A bill passes through the instruction rules as they are stated.  `swp` now holds at every
thread and every bill whose blocked retries are paid.  Every event rule, stage specification and
instruction rule of the overlay re-checks with no change and holds at such a bill, and an
instruction under a bill is one cycle schema at a bill and the instruction's existing
execute-stage fact (Q3).  The condition on the retries is where the hypothesis fails.  A store
or an exclusive read that another hart's reservation blocks is retried in place.  The retry
costs a large unit of each obligation before the step, and no rule's statement can supply it.
So at a bill that is not empty, `swp` asks that no event of the hart is ever blocked.  That is
true in the toy but not provable yet, and false in xv6, whose locks use AMOs.  The counts stay
uniform in every rule (Q4).  A wait needs the exact count of its assumption at each attempt, and
no rule between the cycle boundary and the attempt says that the count stayed.  So the spin's
wait is a rule for one step, not yet a rule for the `ld` instruction.

Written 2026-12-02 by the prover of task D2 (Claude, Opus 5.5), on branch
`agent/sub-agent-a89c1be325c500e9b` from `ed412f00b`.  The terms are the brief's: a *bill* is
the set of obligations a thread pays one unit of fuel for at each of its steps; a *large unit*
`ℵ` pays a step that does not land below the hart's Sail term; a *count* says how often a
declared assumption was granted; a *witness* is the handle a thread waits on, and a refused
attempt gives it a *credit*.  `wpHartAt_lift_gen`, the base lemma, is not touched, so the power
thread's task (P0) can adapt it as planned.

## The change: `swp` quantifies over the thread and the bill

`swp` used to be stated on `wpHart cpu`, the hart's weakest precondition at every thread and
every counts at the empty bill.  It is now stated on `wpHartIn i B cpu`, the weakest
precondition at thread `i` and bill `B` at every counts, for every `i` and `B`:

```lean
def wpHartIn (i : ThreadId) (B : OblIds) (cpu : CPU) (m : SailM Unit) : IProp GF :=
  iprop(∀ c : Fairness.Idx → Nat, wpHartAt i c B cpu m)

def swp (cpu : CPU) {X : Type} (m : SailM X) (Φ : X → IProp GF) : IProp GF := iprop%
  ∀ (i : Lantana.ThreadId) (B : Lantana.OblIds) (C : SailM X → SailM Unit), ⌜MCtx C⌝ →
    retriesPaid B cpu -∗ (∀ v : X, Φ v -∗ wpHartIn i B cpu (C (pure v))) -∗
      wpHartIn i B cpu (C m)

def retriesPaid (B : OblIds) (cpu : CPU) : IProp GF := iprop(⌜B = ∅⌝ ∨ noBlocked cpu)
```

`noBlocked cpu` is persistent: at every machine the interpretation allows, no event of hart
`cpu` is blocked.  At the empty bill `retriesPaid` holds, so `swp` closes a cycle at the empty
bill as before (`swp_wpHart`, unchanged).  Inside a cycle every step of an answered event or a
choice lands below the hart's Sail term, and the ledger pays it from the rank at any bill.  The
event rules that are proved from the base lemma say so before the step's later, where the
payment is due.  A blocked retry is paid there by the empty bill, or does not happen.  The
counts are uniform: a step that grants something moves the counts, and the target takes every
counts (`toy/MachCSL/Wp.lean:660`, `:847`).

| `toy/MachCSL/Wp.lean` | number |
|---|---|
| definitions changed | 1, `swp` |
| proofs changed | 8: `swp_ret`, `swp_mono`, `swp_bind`, `swp_wpHart`, `swp_event_step_dep`, `swp_event_step_dep_lc`, `swp_event_obs`, `swp_choose_fin` |
| statements changed | 0 of the file's 109 earlier theorems |
| theorems after "Sub-computation WPs" that apply the base lemma | 6: the four lifts above, and `wpLoop_restart`, `wpLoop_restart_lc` at the empty bill, unchanged |
| theorems after "Sub-computation WPs" that use only `swp`'s laws and other rules | 81 of 91, unchanged |
| new declarations | 11: `wpHartIn`, `noBlocked`, `retriesPaid` and two instances, `retriesPaid_empty`, `retriesPaid_acc`, `wpHart_iff_wpHartIn`, `wpHartIn_lift_obs`, `wpHartIn_lift`, `wpHartIn_lift_below`, `swp_event_paid` |
| lines | 259 added, 34 removed |

## The measure

After the change, the base merge's measure is green on a build directory emptied first, so
every module was elaborated again:

```
cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt +MachCSL.Ledger \
  +MachCSL.WpDevDisk +MachCSL.WpWire +MachCSL.UMemMisPlan
```

That is 590 jobs, 134 modules of `MachCSL` and 10 of the toy, 1 minute 54 seconds of wall time,
9.5 minutes of CPU.  The rest of the 286 linked modules that task C2c measured were then built
in one more call, with the same build directory: 754 jobs, 165 more modules, 28 minutes of wall
time on a loaded machine and 20 minutes of CPU.

| linked modules | result |
|---|---|
| elaborated again after the change | 286 of 286 |
| re-check with no change to them | 286 |
| fail | 0 |
| not built, as before: `Power`, `Adequacy`, the root | 3 |

`toy/tools/relink.sh` prints `289 linked, 6 replaced, 9 new`.  No file of the main tree is
replaced that was not replaced before; the two new files are `WpAt.lean` and `WpAtWait.lean`.

## What an instruction under a bill costs

In fuel, one large unit of each obligation of the bill, paid at the cycle boundary that starts
the instruction.  The boundary restarts the hart at `riscvStep tick ew`, which is no subterm of
`pure ()` (`wpLoopIn_restart_any`, `toy/MachCSL/WpAt.lean:75`).  Every other step of the cycle,
the clock tick of `MachCSL/WpTick.lean` included, is a register event, a choice or a memory
event that lands below, and the ledger pays it.  So a hart that runs `n` instructions while it
owes `B` holds `n` large units of each obligation of `B`, or a witness that refills them.

In proof, nothing per instruction.  `wpLoopIn_m_base` is the main tree's `wpLoop_m_base` proved a
second time, line for line after the boundary, with the payment and the target `wpLoopIn i B cpu`
(68 lines; with the three wrappers and the boundary, 160 lines of `WpAt.lean`).  An instruction
rule at a bill is then that schema applied to the existing execute-stage fact, as the main
tree's rule is.  The three the brief asks for:

| rule | proof | from |
|---|---|---|
| `wpIn_m_li` (`li rd, imm`) | one term | `execSpec_li`, main tree |
| `wpIn_m_sd_au` (the flag's store) | 20 lines, those of `wp_m_sd_au` | `execSpec_sd_au`, overlay |
| `wpIn_m_ld_auv` (the flag's load, no wait) | 10 lines, those of `wp_m_ld_auv` | `execSpec_ld_auv`, overlay |

```lean
theorem wpIn_m_li [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rd : BitVec 5)
    (hrd : rd ≠ 0#5) (v : BitVec 64) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.ITYPE (imm, regidx.Regidx 0#5, regidx.Regidx rd, iop.ADDI)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) (BitVec.signExtend 64 imm) -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu :=
  wpLoopIn_m_instr_tok i B cpu dq c c hok pc _ _ _ _ (execSpec_li cpu dq c pc _ imm rd hrd v)
```

`wpIn_m_sd_au` and `wpIn_m_ld_auv` have the same shape: the main tree's premises and
continuation, with `Obl.fuels B ℵ ∗ retriesPaid B cpu` in front and `wpLoopIn i B cpu` for
`wpLoop cpu`.  The schemas cover a 32-bit instruction; the compressed one is the same copy of
`wpLoop_m_rvc`, not made.  A hart's liveness proof can use the three as they are, except where it
waits, and except that at a bill that is not empty it must supply `noBlocked`.

## Where the counts live

Nowhere a proof can see them, between two steps proved from the base lemma.  A rule stated with
`swp` holds at every counts, and so does each schema.  That is what lets a plain load grant
`fresh` for every store up to the view it read at, a number no rule says.  The exact counts exist inside the base lemma, at one step, and in a proof that
unfolds `wpHartAt` at the cycle boundary.  A wait needs them at every attempt: a refused attempt
gives the witness a credit only where the attempted count equals the witness's
(`Fair.countsOn_outcome_drop`), and otherwise the outcome may be a past grant.  From the boundary
to the load, the fetch, the decode and the address computation are uniform rules, and none says
that the count of `fresh` stayed.  So Q4's plan, the counts of `fresh` for the flag's bytes kept
with the secondary's proof and handed in only at the spin's load, fails for the same reason: the
load is inside `execSpec_ld_auv`, which is a uniform rule.

## What the wait's rule gives (Q6)

The answer to Q6 is that the step's facts must be exposed: the rule is stated over the step, at
exact counts, and the load's accessor cannot give the grant.  `wpHartAt_load_wit`
(`toy/MachCSL/WpAtWait.lean:59`) is a plain RAM load at exact counts `c`, at any bill, with a
witness of `fresh i t a` allocated at its count `e`, for a byte `a` of the footprint and a store
`t` the caller shows exists:

```lean
theorem wpHartAt_load_wit (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (req : MemRequest) (k : InstructionEffect.ret (.memRead req) → SailM Unit)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {t : Nat} {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j)
    {e : Nat} {kw : FairWitId} (he : c (.fresh i t a) = e) :
    Fair.wit kw (.fresh i t a) e ⊢@{IProp GF}
      (∀ σ, machInterp σ ={⊤,∅}=∗
        ⌜t ≤ σ.top ∧ ∃ v σ', evStep cpu (.memRead req) σ v σ'⌝ ∗
        ▷ ∀ (v : InstructionEffect.ret (.memRead req)) (tv : Nat) (c' : Fairness.Idx → Nat),
          ⌜evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv) ∧ tv ≤ σ.top⌝ -∗
          £ 1 -∗ (⌜t ≤ tv⌝ ∨ ⌜tv < t ∧ c' (.fresh i t a) = e⌝ ∗ Fair.cred kw 1) ={∅,⊤}=∗
            machInterp (σ.afterLoad cpu req.pa req.size tv) ∗ wpHartAt i c' B cpu (k v)) -∗
      wpHartAt i c B cpu (.impure (.inl (.ok (.memRead req))) k)
```

On a granted attempt the continuation learns `t ≤ tv`, where `tv` is the view the load read at,
and the machine after is `afterLoad` at `tv`, whose coherence floors of the footprint are `tv`.
Every later load of those bytes reads at a view at or past the store, which is what item 4 of the
toy's theorem needs.  On a refused attempt it gets the credit, and the count of `fresh i t a`
after the step is still `e`, so the same witness serves the next lap.  The ledger pays the step
at any bill, because it lands below.  The proof is 60 lines from `wpHartAt_lift_gen` and
`loadMoves_move` (`MachCSL/Liveness/Owned.lean`), the shape of ToyMach's `wpHartAt_load_wit_acc`.

`wpHartAt_store_wit` (`WpAtWait.lean:154`) is the store's step in the same form, for a hart that
cannot supply `noBlocked`: a witness of `hart i` and a reserve of one large unit.  An answered
store lands below, the reserve comes back, and only the count of `hart i` may move.  A blocked one
is retried in place, the reserve pays it, the witness gets a credit, and the counts stay.

## What does not work, and why

The hypothesis is refuted at one place and confirmed elsewhere.  No statement of an event rule,
a stage specification or an instruction rule changed, and an instruction under a bill is one
schema at a bill and its existing execute-stage fact.  But `swp` is not parametric in the thread
and its bill alone: it needs `retriesPaid`.

**A blocked retry needs a payment no statement provides.**  The failure is in the blocked branch
of `swp_event_step_dep` and `swp_event_step_dep_lc`, the two generic rules for an event that may be
blocked.  A blocked step goes from a term to the same term, so the ledger does not pay it, and
the base lemma wants `Obl.fuels B ℵ` once the step is known, before its later.  The rules' callers
hand over a continuation under that later, and cannot name the bill.  Seventeen theorems in seven
files have such a blocked branch or retry a blocked event: the two rules, their four derived
forms and eleven leaves.  Every rule that stores to RAM or to a device, and every SC, LR and AMO,
rests on them.  The rules for events that are never blocked, `swp_event` and `swp_event_dep`,
are proved through `swp_event_step` today; proved directly, they would not need the condition.

| file | theorems |
|---|---|
| `Wp.lean` | `swp_event_step_dep`, `swp_event_step_dep_lc`, `swp_event_step`, `swp_event_step_lc`, `swp_event_step_at`, `swp_sail_mem_write_plain` |
| `WpAtomic.lean` | `swp_event_step_lc_at`, `swp_sail_mem_write_plain_au`, `swp_sail_mem_read_excl_au_gen`, `swp_sail_mem_write_excl_au_kind`, `swp_sail_mem_read_excl_resv` |
| `URunRW.lean` | `swp_memRead_excl_au_k`, `swp_memWrite_plain_k`, `swp_memWrite_excl_ctx_k` |
| `WpCtxBytes.lean`, `WpSmodeDev.lean`, `WpStoreOrd.lean` | `swp_sail_mem_write_excl_ctx`, `swp_sail_mem_write_dev`, `swp_sail_mem_write_plain_auT` |

No resource inside `swp` can pay instead.  A fund would have to pay any number of retries in
rules that do not know they hold it; a credit refills it only at the exact count of `hart i`,
which uniform rules lose; and after a store is granted the fund needs a new witness and a new
package, `ℵ · ▽` of each obligation, which no step below yields.

So at a bill that is not empty every rule needs `noBlocked`, `li`'s included, because the
condition is part of `swp` and not of the rules that can block.

**`noBlocked` cannot be proved yet.**  In the toy it is true: no hart runs an AMO, and machine
mode does not walk page tables, so no hart ever holds a blocking reservation.  But each hart's
reservation fragment is in its own context token, and no invariant can see all of them.  A
proof needs a ghost protocol on the reservations, which is a change to `Resources.lean`.  In xv6
`noBlocked` is false: `acquire` and `release` use `amoswap`, whose read half takes a blocking
reservation, and the walker's write takes one too.

**The spin's wait is not an instruction rule yet.**  The brief's third rule was to be the flag's
load with a wait.  The wait's step is `wpHartAt_load_wit`, but the `ld` instruction is the
schema and `execSpec_ld_auv`, both uniform in the counts, and the step is inside the latter.

The integrator's three notes check out.  Note (a) is the refutation above: a blocked retry
costs a large unit per obligation, and only the progress assumption `hart i` bounds the
retries, through a witness's credits.  Note (b) is right: a plain load attempts `fresh` for every store it could see, and only a rule
uniform in the counts can leave that number unsaid.
Note (c) costs nothing new.  The tick's restart at the cycle boundary is `wpLoop_restart` in
`Wp.lean`, a large unit at a bill like any boundary.  The clock tick of `WpTick.lean` is
register events inside the cycle, which the ledger pays.  `UWait.lean` states facts about the
model's step function and has no weakest precondition.

## What the switch of xv6's proofs would have to do

Take `Wp.lean`'s change as it is.  Then, by kind of rule:

| what | in xv6 | what to do |
|---|---|---|
| event rules, stage specifications, instruction rules | 251, the stages, 370 | nothing: they re-check and hold at any bill with `retriesPaid` |
| cycle schemas that close a cycle with `swp_wpHart` | 9, in `WpCycle`, `WpSmodeCycleT`, `WpSmodeCycleRvc`, `WpSmodeCycleB32`, `WpSmodeWait`, `UCycleSwp` | prove each once at a bill, and derive the main tree's statement from it at the empty bill, three lines each |
| an instruction under a bill | every one, since every hart holds a promise | the schema at a bill applied to the execute-stage fact; no new rule |
| stores, SC, LR, AMO under a bill | every lock operation | one of the three options below |
| waits on a fairness witness | the toy's spin; xv6's visibility waits | one of the two options below |

For blocked retries:

| option | statements that change | cost |
|---|---|---|
| a reservation protocol that proves `noBlocked` | none | a ghost change in `Resources.lean`; covers only code that never meets an AMO, so not xv6's locks |
| store, SC, LR and AMO rules with a witness of `hart i` and a reserve, as `wpHartAt_store_wit` | every such rule and every stage and instruction rule above it | exact counts of `hart i` through the instruction, which the uniform rules lose |
| the ledger pays blocked retries from a witness of `hart i` it holds for each hart with a bill | none; `retriesPaid` goes | a new ledger entry, and ranks that free a package `ℵ · ▽` at a granted store |

Judgment: the third.  The first does not cover xv6's locks.  The second changes the statement of
every store rule and needs exact counts that the rules lose.  The third changes no statement and
covers the locks: it moves ToyMach's primary store into the base lemma, which holds the exact
counts at every step.

For waits:

| option | cost |
|---|---|
| exact counts through every instruction of the waiting loop | every rule those instructions use, proved again at exact counts |
| `wpHartAt` carries a floor receipt for every `fresh` it has seen granted | one more premise of `wpHartAt`, kept by the base lemma at each grant; then a refused attempt always yields the credit, uniform counts suffice, and the load with a witness is an `swp` rule |

Judgment: the second.  A grant of `fresh i t a` leaves the hart's floor of `a` at `t` or later.
If floors only grow, which this task did not check for every kind of step, the receipt is a
persistent fact the base lemma can mint from the machine after the step (`memModel_floorLb`).
With it, a refused attempt whose outcome is a past grant contradicts the floor, so the outcome
is the credit.  The leaf `swp_sail_mem_read_plain_auv` then takes the
witness through its accessor, and `execSpec_ld_auv` re-checks.  This changes `wpHartAt` and the
proof of `wpHartAt_lift_gen`, which P0's follow-up also adapts; the two should be one change.

A wait on another hart's promise, as xv6's lock spins and the secondary's first phase are, needs
an obligation witness, whose credit needs no count.  It can be named at the cycle boundary, a
step of the hart that every lap has, so a schema at a bill that takes obligation witnesses would
serve every such wait.  This is not built.

## Files

- `toy/MachCSL/Wp.lean`: the change above.
- `toy/MachCSL/WpAt.lean`: `wpLoopIn`, `wpLoop_wpLoopIn`, `swp_wpHartIn`, `wpLoopIn_restart_any`,
  `wpLoopIn_m_base`, `wpLoopIn_m_instrClk`, `wpLoopIn_m_instr`, `wpLoopIn_m_instr_tok`,
  `wpIn_m_li`, `wpIn_m_sd_au`, `wpIn_m_ld_auv`.
- `toy/MachCSL/WpAtWait.lean`: `wpHartAt_load_wit`, `wpHartAt_store_wit` and two small lemmas.

`cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpAt` is green.  No `sorry`, `admit`,
`axiom` or `native_decide`; one `set_option maxHeartbeats 4000000`, on `wpLoopIn_m_base`, as on
the schema it copies.
