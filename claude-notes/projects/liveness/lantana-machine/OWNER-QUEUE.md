# What waits for the owner

The lane is finished and you are reviewing it.  The merge into `fairness` waits for your word
(your decision of 2026-12-01).  Open besides: checkpoint M5 on the toy's power cut and the
session's decisions of section 3.  The toy in MachCSL is decided (row 17, section 2) and its
hand-off is `../mach-toy/HANDOFF.md`.

Kept current by the lane's session; last update 2026-12-01.  Details are in the files named.

## 1. Open

| # | question | where | what it blocks | judgment |
|---|---|---|---|---|
| 13 | Merge `agent/machine` into `fairness`?  The lane holds all six tasks of the plan: T0 to T5 and the toy with its end-to-end theorem.  The full gate is green on the tip; there is no `sorry`, no `admit`, no new axiom and no `native_decide`; one option that disables a check was added (row 16).  In the main checkout: `git merge --no-ff agent/machine`, then the gate | `HANDBACK-integrator.md`, `FINDINGS.md`, `LOG.md` | the xv6 side, which builds on this | the lane's acceptance (plan §6) is met; your call |
| M5 | The power cut of the toy, proved on the crash registry: its statement, its order, and the choices behind it (rows 12, 14, 15 below) | `CHECKPOINT-M5.md` | nothing: the last stage does not change the cut | read §6 of the note; row 15 fixes the shape of every era-liveness goal in MachCSL |
The registry's design was settled on 2026-11-30: `DESIGN-registry.md`, fourth version, and
`LOG.md`, "the registry's design settled with the owner".  Its foundation is merged
(`0428771`), with one refinement by the session (decision 12 below); the members' operations
and the crash are being built.

## 2. Decided on 2026-11-30

Row 3 in context: in MachCSL and in the toy the generation advances at the cut
(`MachCSL/Lang.lean:749`).  After generation `g` is cut, "the power is off" holds until the next
power-on and "generation `g` is over" holds for ever.  The first settles the pending promises
at the cut, in the form of xv6's `EraLive`.  The second is the marker left in the registry.

| # | question | decision |
|---|---|---|
| 1 | T1's definitions and names, the layout after T0 | as built; the sweep runs |
| 2 | the registry as a content predicate in an "always" invariant, with tags and a link | as recommended; take much time on the design, since the library will be one of the main overheads |
| 3 | how the registry's specification carries the crash | one fact, the persistent "this generation is over"; the crash lemma takes the momentary "the power is off" as an argument |
| 4 | the name `CrashRegistry` | keep |
| 5 | Lantana's three credit lemmas that duplicate Iris-Lean's names | delete (done in the sweep) |
| 6 | the state and event atoms read under `◇`, one pair | keep |
| 7 | the toy's language | as built |

Decided on 2026-12-01:

| # | question | decision |
|---|---|---|
| 13 | when to merge `agent/machine` into `fairness` | after your review; you will say when (the row stays open in section 1) |
| 16 | the option on the instance `intoAcc_cinv` | keep; Iris-Lean's own instance has it |
| 17 | the toy in MachCSL: a kernel of 14 machine-mode instructions on the real machine, with ToyMach's five items as its theorem (`../mach-toy/HANDOFF.md`) | this is what you want, as a unit test before the full verification of xv6; the dependency on Lantana's unmerged tip `d5b9b18` is fine as a temporary one, until the review ends; the work is done on a fresh branch of xv6iris-lean's repository; you give the hand-off to another agent there |

## 3. Decisions taken by the session, to confirm or reverse

Each adds to Lantana or departs from the plan.  None changes the statement of a lemma older
than this lane.  No comment so far, so they stand.

| # | decision | reason | where |
|---|---|---|---|
| 8 | Four adequacy forms `…_si_late` hand the initial bills and counts before they ask for the state interpretation | the toy's state interpretation holds a ledger of the bills, so the present forms cannot be applied to it | `docs/adequacy.md` §5.1 |
| 9 | The late lifting lemma ends in a two-mask model update `|={∅,E}=>m` | an "always" formula allocated at a step must be stored in an invariant that was opened around the step | `docs/program-logic.md` §3 |
| 10 | The state interpretation mirrors the bytes emitted in the current era | the device must tie its era's bytes to the global events | `docs/toymach.md` §3.1, §4.1 |
| 11 | A forked thread's counts live in its weakest precondition, not in the ledger | a thread must know a count exactly to turn a refused attempt into a credit; the instruction rules still name no count | `docs/toymach.md` §5 |
| 12 | The registry's record of its members is exact, and a member can end only with the holder's half of that record | otherwise a running member could leave with its node, and the killer could not hand in the nodes of the threads a crash kills.  A group with fixed members keeps the half with the killer; a group whose members come and go keeps it in an invariant.  Members can still end | `LOG.md`, "the registry's membership had a gap"; `DESIGN-registry.md` §5, §7 |
| 13 | A thread's bill in the toy is a set of obligations, without their layers, and fuel is stated with `Obl.fuels` | `Layer` is in `Type 1` and Iris-Lean's ghost map wants its values in `Type` | `LOG.md`, "Toy-S3a returned" |
| 14 | The era's first promises are made by the power thread in the model update after its step, through the model update's custody of the state interpretation | made at each thread's first step, the promises would be missing between the power-on and that step, and the registry's link would be false there | `LOG.md`, "decision on the power-on" |
| 15 | In the toy, the goals of an era's promises read "… or generation `g` is over", and the cut discharges them with that persistent fact.  The theorem's form "eventually the goal or the power is off" is derived on runs, from "a generation ends only by a cut" | a member discharges with a persistent resource, which is also owned in later eras, so its guarantee cannot be "a fact of the live era, or the power is off".  The library still takes any fact at the crash, as you decided on row 3.  The alternative, a share of the power mirror borrowed by every member, costs more | `LOG.md`, "retraction of that correction" |

| 16 | One instance carries `set_option synthInstance.checkSynthOrder false in`: `intoAcc_cinv` in `BaseLogic/CInvariants.lean`, added by task T2a, which lets `iinv` open a cancelable invariant.  Found by the lead's final check of the lane's diff; it was not reported when it was merged | it copies the instance for plain invariants, `intoAcc_inv`, which has the same option since before the lane; the mask is free in the instance's head | `LOG.md`, the entry of M7.  Decided 2026-12-01: keep it |

## 4. What comes to you next

Nothing more from this lane.  What to read, in order: `HANDBACK-integrator.md` (two pages on
what was built and what differs from the plan), `FINDINGS.md` (the verdicts, what MachCSL
should copy and avoid), `CHECKPOINT-M5.md` (the cut), and in Lantana `docs/toymach.md` §4
(the theorem).

The leftovers are done (2026-12-01): the scratch branch of the registry's prototype is
deleted, and the two old background sessions are stopped, with their conversations kept.
