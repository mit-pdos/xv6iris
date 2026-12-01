# Task C2b: the hart's weakest precondition on Lantana's

You replace `Wp.lean` in the overlay: the weakest precondition of a hart becomes Lantana's
`lWP`, with the thread's counts and bill, and the base lemmas are proved from Lantana's
lifting lemmas.  The 251 rules for single events, in the same file and above it, must
re-check with no change.  It is the centre of stage M1 of lane `mach-toy` and answers most
of question Q1: how much of MachCSL re-checks unchanged on `lWP`.

Terms.  A thread's *bill* is the set of obligations it pays one unit of fuel for at each
step; the thread holds half of a record of it, `billIs i B`, and the ledger in the state
interpretation holds the other half with the bill itself.  A *count* is the exclusive
resource that says how often a declared fairness assumption was granted; a thread holds the
counts of the assumptions it owns.  A *large unit* is the fuel `ℵ`.  The *base lemmas* are
the rules proved directly from a lifting lemma of `lWP`.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. `claude-notes/projects/liveness/mach-toy/plan.md` (decision 3, "faithful") and `log.md`
   (the entries for C1, G1, C2a, L1 and L2).
3. Lantana at `.lake/packages/lantana`: `docs/toymach.md` §3.2, §5 and §6;
   `docs/program-logic.md` §2 and §3; `docs/fairness.md` §4.  Then the template,
   `Lantana/ToyMach/BaseLemmas.lean`, whole: `wpHartAt`, `wpHart`, `lwp_step_gen`,
   `wpHartAt_of_eraOver`, `wpHartAt_lift_gen`, `wpHart_lift_gen`, `wpHart_lift`,
   `bill_obl_new`, `bill_erase_discharged`, `wpHartAt_bill`.  The lifting lemmas are in
   `Lantana/ProgramLogic/OwnedActions.lean` (`lwp_lift_step_or_crashed_later_owned` and its
   neighbours) and `Lifting.lean`.
4. `MachCSL/Wp.lean` of the main tree to line 330 (the part you rewrite), and a few of the
   rules below it to see how they use `wpHart_lift` and `swp`.
5. The replaced `toy/MachCSL/Resources.lean` (the state interpretation, `instLantanaGS`),
   `toy/MachCSL/Ledger.lean` (the entry and who pays a step: `ledgerEntry_hart_step`,
   `SailBelow.of_hartStep`, `ledger_acc`), `briefs/C1-report.md` (both sections on what
   `Wp.lean` needs), and `MachCSL/Liveness/Owned.lean` (the declared assumptions as actions
   owned by threads, with the moves of the hart's steps).

## Where you start

The base so far is on a branch that is not merged into the lane's:
`agent/sub-agent-a679fddb785f28694` (tasks C1 and C2a).  **Your first step is
`git merge agent/sub-agent-a679fddb785f28694`** in your worktree; expect conflicts only in
`toy/REPLACED` (keep every line) and run `toy/tools/relink.sh` after it.  On that base
`lake build MachToy` is red until this task and the next one are done; do not use it as a
gate.

## What to produce

1. `toy/MachCSL/Resources.lean`: import `MachCSL.Liveness.Owned`, so that the instance of
   the declared assumptions is in scope of every file above.
2. `toy/MachCSL/Wp.lean`, a regular file in place of the link (add it to `toy/REPLACED`).
   Above the heading "Sub-computation WPs" it is new; from that heading on it is the main
   tree's text, unchanged.
   - `wpHartAt i c B cpu m`: given the generation's certificate, the counts `c` of the
     assumptions owned by the thread at `i`
     (`Fair.countsOn (fun f : Fairness.Idx => f.owner = i) c`) and the thread's half of the
     record of its bill `B`, the `lWP` of `Expr.hart genId cpu m` at thread `i`, mask `⊤`,
     with the empty postcondition (no hart ends).
   - `wpHart cpu m := ∀ i c, wpHartAt i c ∅ cpu m`: uniform in the thread and its counts,
     at the empty bill.  It is the form of every existing rule.  `wpLoop`, `MCtx` and `swp`
     keep their definitions.
   - The dead rule, in place of `wp_dead`: once its generation is over (`genDead`), a hart
     has its weakest precondition at any counts and any bill.
   - The general base lemma `wpHartAt_lift_gen`, in the shape of ToyMach's.  The caller is
     told that the thread runs the hart in the pool, that the history is well formed and
     the hart is live; it is handed `machInterp g.m ∗ obsAuth h`; it shows that the hart
     can step; for every step it says who pays (the step lands below, `SailBelow m' m`, or
     the caller gives `Obl.fuels B ℵ`), names obligation witnesses and fairness witnesses,
     and then, with the witnesses' credits, the outcomes of the step's move and the counts
     after the move, owes after a later and from `£ 1` the interpretation at the new state,
     the history extended by the step's observations, and `wpHartAt` at the new counts and
     the same bill.
   - `wpHart_lift_obs` and `wpHart_lift` with **exactly the statements of the main tree**,
     derived from the general lemma at the empty bill.  The rules below use them.
   - `wpLoop_bupd`, `wpLoop_fupd`: same statements.
3. `toy/MachCSL/Bills.lean`, new: what a proof under a bill needs from the base, as
   ToyMach has it.  `bill_obl_new` and `bill_erase_discharged` (model updates that take
   custody of the state interpretation and change a thread's bill in the ledger),
   `wpHartAt_bill` (a model update that changes the thread's own bill in front of its
   weakest precondition), and `wpHartAt_of_wpHart`.
4. The measure.  Build every linked module that imports `MachCSL.Wp` and does not import
   `MachCSL.WpDev`, `MachCSL.Power` or `MachCSL.Adequacy` (find the set from the import
   lines; it is most of the framework).  Write `briefs/C2b-report.md`: the count that
   re-check unchanged; each that fails, with file, line, error and its kind; the diff
   statistics of `Wp.lean` against the main tree's; the final statement of
   `wpHartAt_lift_gen`.  If a linked file fails only because it names an internal of the
   base that changed (`hartWP`, `wp_dead`, `stateInterp_eq`, the shape of `obsInterp`),
   replace that file too, with the smallest change, and list it.  If a linked file fails
   for another reason, do not fix it: report it.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Wp +MachCSL.Bills +MachCSL.WpCycle
  +MachCSL.WpMmode +MachCSL.WpMmodeBranch +MachCSL.WpStore` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no new `set_option` that disables a
  check.
- The hypothesis this task tests: with `wpHart` uniform at the empty bill and
  `wpHart_lift_obs` stated as today, every rule above the base re-checks with no change.
  It is refuted by each linked file that fails for a reason other than a changed internal.

## Rules

- Work in your worktree, under `toy/` and the notes directory only.  Never edit through a
  link; never edit a lakefile, a manifest or Lantana.
- A general lemma that Lantana lacks goes into a section of its own at the top of
  `Bills.lean`, in namespace `Lantana`, with a line saying which file it belongs in.
- Wording: a thread never waits on its own fuel.  It burns fuel at every step of its own
  and waits only on witnesses.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.  The first
  build of the tower above `Wp.lean` takes several minutes of CPU.
- Commit to your branch as you go, with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; what builds; the counts of linked modules above `Wp.lean` that re-check and
that fail; the files you had to replace beyond `Wp.lean`, and why; the statement of
`wpHartAt_lift_gen` as built; lemmas that belong in Lantana; what `WpDev.lean` needs.
