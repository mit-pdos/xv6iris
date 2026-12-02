# Checkpoint M1: the statements of the base on Lantana

The base lemmas for a step of a hart and of a device thread are proved on Lantana.  The
rule of the power thread and adequacy are stated in Lean and not yet proved.  This note
lists the statements to read, bottom-up, and the choices in them that the owner may want
to make differently.  It is the hand-off's checkpoint "M1, before its proofs".

Written by the integrator on 2026-12-02, at commit `a2f000b54` of `agent/mach-toy`.  Line
numbers are of that commit.  The statements are by `lean-prover-3` (task P0,
`briefs/P0-design.md`); the review below is the integrator's.

The work did not stop here.  Task P1a has started: it moves the definitions of the
statements into the base files and proves the first statement, the forking device step.
Judgment: that work is needed under every variant of the choices below except a change to
choice 2, which would cost its part on the state interpretation.  The proofs of the
power-on, the cut and adequacy are not handed out yet.

Terms.  An *era* is the time from a power-on to the next cut; its threads share a
generation.  A *promise* is an obligation with an until, made through Lantana's crash
registry.  A *group* is the set of threads one step crashes together; here, an era's
threads.  Its *members* are the threads whose nodes the group's registry holds.  The
*killer* is the power thread, whose cut crashes the group.  A thread's *bill* is the set of
obligations it pays fuel for at each of its steps.  A *count* says how often a declared
fairness assumption was granted.  An *"always" formula* is an invariant of Lantana whose
content guarantees a trace property at every position of the run.

## What to read

Proved, in the replaced base files:

| statement | where | what it says |
|---|---|---|
| `wpHartAt` | `toy/MachCSL/Wp.lean:314` | a hart's weakest precondition at a thread id, its counts and its bill: from the era's certificate, the counts and half of the record of the bill, Lantana's `lWP` |
| `wpHart` | `Wp.lean:323` | the same at every thread id and every counts, at the empty bill; every instruction rule is stated on it |
| `wpHartAt_lift_gen` | `Wp.lean:379` | the base lemma for one step of a hart: who pays the step (the rank of the Sail term, or a large unit per obligation), the witnesses it names, the counts after the step's move |
| `wpDevAt`, `wpDev`, `forkWP` | `toy/MachCSL/WpDev.lean:438`, `:446`, `:232` | the same three for a device thread; a forked thread's weakest precondition is uniform in the thread and its counts |
| `wpDevAt_lift_gen` | `WpDev.lean:531` | the base lemma for one step of a device thread; today it hands the forked threads' nodes to its caller, which P1a changes (choice 5) |
| `ledger`, `ledgerEntry` | `toy/MachCSL/Ledger.lean:446`, `:270` | the state interpretation's part that holds each thread's bill with fuel at the rank of its program |

Stated, in `toy/MachCSL/PowerSpec.lean`, each a definition in `Prop`:

| statement | line | what it says |
|---|---|---|
| `eraGroupInterp` | 159 | the state interpretation's new conjunct: while the power is on, the outer half of the record of the current era's members, which are the threads of the current generation |
| `MachGroupGS` | 237 | the client's slots for the eras' groups: the type of its tags, their readings on traces, their layers, the link, and two laws |
| `eraSpec` | 282 | era `g`'s group: the client's slots at `g`, with the dead state "generation `g` is over" |
| `erasAlways` | 346 | an "always" formula that the base keeps: the power is off, or it is on at generation `g` and era `g`'s registry exists |
| `genCertAt'` | 370 | the certificate of an era's thread, which now includes the era's registry |
| `BootHook'` | 590 | what the client does at a power-on: it makes its first promises under the forked threads, then owes each forked thread's weakest precondition at the bill it chose |
| `PowerOnRule` | 627 | the power-on, one step |
| `PowerCutRule` | 662 | the cut, one step: the registry's crash, with "generation `g` is over" meeting every goal |
| `PowerRule` | 675 | the power thread's rule, in place of `wp_power`; `powerRule_of_on_cut` (685) proves it from the two above |
| `DevForkRule` | 732 | the forking device step, a base lemma of its own |
| `PowerAdequacy` | 786 | adequacy, in place of `powerAdequacyCore` |

The two statements a client meets:

```lean
def PowerRule [KernelMap] : Prop :=
  ∀ (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF),
    PowerHooks' Ppure Mof Rb Tn Tn' Tn'' → TraceHook' Tn → BootHook' Ppure Mof Rb Tn'' →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar' (1 : Qp).half.half g false
      ⊢@{IProp GF} wpPower' i

def PowerAdequacy [MachGpreS GF] : Prop :=
  ∀ (G : TrSpec Expr GState Obs GF) (R : TrProp (EventCfg Expr GState Obs)), G.external ⊆ R →
  ∀ τ : Trace (EventCfg Expr GState Obs), Fairness.Hyps τ →
    (∀ [M : ModelGS Fairness.Idx GF] [T : TemporalGS Expr GState Obs GF],
      ⊢@{IProp GF} |={⊤}=> ∃ (F : MachFixedGS GF) (F' : @MachFixedGS' GF (F.withLantana M T))
        (Grp : @MachGroupGS GF (F.withLantana M T) F'),
        @adeqBirth' GF (F.withLantana M T) F' Grp (τ.seq 0).cfg.2 G) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr GState Obs => c.cfg.NotStuck) τ
```

`PowerAdequacy` in words: let `τ` be a run that satisfies the bundle of hypotheses
`Fairness.Hyps` (a behaviour from the power thread alone, at generation 0 with the power
off, fairly scheduled, every declared action strongly fair).  If the client builds its
ghost records and the power thread's weakest precondition, with a global formula that
guarantees the trace specification `G`, then `τ` satisfies every trace property `R` that
`G` implies, and no thread is ever stuck on `τ`.

## The review

The statements were checked against Lantana's rules for the registry
(`docs/crash-registry.md`) and against the late lifting lemma
(`lwp_lift_step_gen_si_late_owned`).

- The members of era `g`'s group are exactly the threads of generation `g` in the pool.
  A power-on starts the group with the forked threads (`CrashRegistry.alloc`).  A device's
  fork adds one (`member_add`).  The cut crashes exactly the threads of generation `g`,
  which is the side condition of `crash_close_si`.
- The late lifting lemma returns the state interpretation before its model update.  So
  the registry is started in the update that returns the state interpretation, and the
  client's first promises and the registration run in the model update after.  `BootHook'`
  has these two parts in this order.
- The client can make a promise under a forked thread before that thread runs: it is
  handed the thread's children's record and half of the record of its bill
  (`forkedRecs`), and `bill_obl_new` is a model update.
- `PowerRule` follows from `PowerOnRule` and `PowerCutRule` by Löb induction; that is
  proved, so the three statements fit each other.

One thing the review added.  Lantana's `alwaysIGuar_register` turns an invariant that
exists into an "always" formula.  So item 2 of the toy's theorem (the events are well
formed) can be read off the trace invariant `obsInv` as it is, when the client's trace
predicate holds its half of the history with the fact.  The power thread's rule needs no
hook before the step for it, and `obsInv` keeps its definition.

## The choices

Each is a place where the statements could be otherwise.  The first four are forced by a
rule of Lantana or by keeping the linked files unchanged; the reason is given.

1. **The client's group is a second class, which the ambient class `MachGS` carries.**  A
   group's `Spec` holds two guarantees, and a guarantee is read through the state
   interpretation, which is built from the fixed record.  So the group cannot be a field
   of the fixed record.  `MachGS` carries it because every thread's certificate holds the
   era's registry, and all 370 instruction rules are stated at `MachGS` alone.  Cost: in
   `Resources.lean`, `MachGS` and six definitions move below the state interpretation.
2. **The state interpretation holds the outer half of the record of the members.**  The
   other design keeps it in an invariant with a branch for the dead group, as Lantana's
   test `CrashGroup` does.  Here every change of membership is a step, and no thread of
   MachCSL ends, so the state interpretation can hold it and the invariant is not needed.
   Cost: every base lemma frames one more conjunct.
3. **The base keeps one more "always" formula, `erasAlways`.**  A liveness item reads the
   registry of the era that is current at each position.  ToyMach keeps the formula for
   that in its client.  In MachCSL the power thread's rule is the base's, and only the
   power thread's steps switch eras, so the base keeps it.
4. **A power mirror**: a ghost variable over the generation and the power bit, half in
   the state interpretation, a quarter with the power thread, a quarter in `erasAlways`.
   It lets the power-on and the cut be two rules, each with an exact precondition.
5. **The device's fork is a base lemma of its own**, and `wpDevAt_lift_gen` excludes a
   program at a fork.  The fork must open the era's registry before the step, and the
   general lemma hands the mask to its caller.  The integrator asked for one refinement:
   the forking thread can make a promise under the new thread within the fork's step.
   xv6's fourth target will need that; the toy does not.
6. **`wp_power`'s statement changes for its clients.**  Its premise `Hboot` becomes
   `BootHook'`, which hands the opened registry and asks for bills.  Planned with the
   proof: a corollary for a client that makes no promise, with the premise in the main
   tree's form, so that the toy's boot client of task T1d applies as it is and xv6's can
   at the switch.

Judgment: choices 1 to 4 are the simplest that Lantana's rules allow.  Choice 2 is the one
with a real alternative.

## What this does not settle

- How a hart that owes a promise uses the instruction rules (questions Q3, Q4 and Q6).
  Task D2 is the experiment; its note is the next checkpoint.
- Stage M5.  Task D5 designs the kernel's new bytes and item 6's statement; its note is
  the checkpoint at M5's start.
