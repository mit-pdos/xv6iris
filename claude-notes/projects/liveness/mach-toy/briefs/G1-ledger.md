# Task G1: the ledger of the threads' bills, with fuel at the rank of the program

You build the part of MachCSL's state interpretation that Lantana adds: for every thread of
the pool, its bill and fuel for it.  It answers the lane's question Q2: does fuel held at
the rank of a thread's remaining program pay the thread's steps, when the program is a Sail
term?  It is part of stage M1 of lane `mach-toy`.

Terms.  A thread's *bill* is the set of obligations it pays one unit of fuel for at each of
its steps (`thCarriers i B` in Lantana).  The *ledger* is the part of the state
interpretation that holds each thread's bill and fuel for it.  The *rank* of a program is
its ordinal in a well-founded order; Lantana writes fuel at a rank as `⟪hwf, a⟫`.  A *large
unit* is the fuel `ℵ`, which buys the rank of any program.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`; it governs comments and docstrings too.
2. Lantana's `docs/toymach.md` §3.1 and §6, at `.lake/packages/lantana`.  They describe
   exactly what you build, for a toy machine.
3. The template: `Lantana/ToyMach/Prog.lean` (the order on programs),
   `Lantana/ToyMach/Resources.lean` lines 660 to 745 (the records of the bills) and 836 to
   1110 (the ledger's entry, the ledger, its lemmas).
4. `Lantana/ProgramLogic/OblForestRules.lean`: `Obl.fuels`, `Obl.fuels_embed` (line 799),
   `Obl.fuels_large` (line 815), `Fair.countsOn` and its splitting lemmas.
5. `MachCSL/Lang.lean` from line 316: the expressions (`Expr.hart gen cpu m` with
   `m : SailM Unit`, `Expr.dev gen d tid m` with `m : DevProg d`, `Expr.power`), `hartStep`
   (line 636) and `devStep` (line 708); `MachCSL/Dev/DevLang.lean` for `DevM`;
   `MachCSL/Liveness/Idx.lean` for the index of the declared assumptions and its `owner`.

## What to produce

One new file of the overlay, `toy/MachCSL/Ledger.lean`, in namespace `MachCSL`.  It imports
`MachCSL.Lang`, `MachCSL.Liveness.Idx` and Lantana; it does not import
`MachCSL.Resources`.

1. **The orders.**  `SailBelow m' m`: `m'` is what is left of the Sail term `m` after its
   head node is answered, an event (`.impure (.inl (.ok o)) k`, `m' = k v`) or a finite
   choice (`.impure (.inr n) k`, `m' = k v`).  `DevBelow` is the same for a device program
   (`.op o k`, `m' = k v`).  Prove both well-founded and irreflexive.  Check that the type
   of Sail terms is in `Type`, as `Obl.fuels_embed` asks; if it is not, stop and report.
2. **The records.**  As in ToyMach: a ghost map from thread ids to the set of obligations
   of the thread's bill, in halves (`billIs j B`, `billsAuth M`), with agreement, update and
   allocation.  State the camera and the ghost name as a small class of this file,
   `LedgerGS GF`, so that MachCSL's fixed ghost-state record can carry it later.
3. **The entry.**  `ledgerEntry j e B`:
   - a hart at the term `m`: `thCarriers j B` and `Obl.fuels B ⟪…, m⟫`;
   - a device thread at the program `m`: the same, with the device's order;
   - the power thread: the empty bill and the other half of its record, as in ToyMach.
4. **The entry's lemmas**, one per kind of step:
   - a step to a term below (an event answered, a choice answered, a device's primitive
     answered): the entry at the new term and one unit of each obligation (`Obl.fuels B 1`),
     by `Obl.fuels_embed`;
   - a step that does not land below (the hart's cycle boundary, where `pure ()` restarts
     the cycle; a blocked retry, where the term stays; the device root's restart of its
     body; a finished task's self-loop): from a large unit of each obligation
     (`Obl.fuels B ℵ`), the entry at any term and one unit, by `Obl.fuels_large`;
   - the entry at the empty bill costs nothing; inserting and erasing an obligation, as
     ToyMach's `ledgerEntry_insert` and `ledgerEntry_erase`.
5. **The ledger.**  `ledger tp`: the records' authority with no record past the pool's
   length; for every thread, half of its record and its entry; and the counts of the
   assumptions owned by threads not yet forked, at zero
   (`Fair.countsOn (fun f : Fairness.Idx => tp.length ≤ f.owner) fun _ => 0`).  Its lemmas,
   as ToyMach's: `ledger_lookup`, `ledger_acc`, `ledger_acc_power`, `ledger_snoc`,
   `ledger_append`.  MachCSL's pool has no fixed shape (a device may fork a task during an
   era), so nothing may depend on the pool's shape; ToyMach's `ledger_append` already does
   not.

Leave out what needs the state interpretation: the model updates that change a bill
(`bill_obl_new`, `bill_erase_discharged`) come in a later task.

## Accepted when

- `cd toy && LEAN_NUM_THREADS=4 lake build +MachCSL.Ledger` is green.
- No `sorry`, `admit`, `axiom`, `native_decide`, and no `set_option` that disables a check.
- The hypothesis this task tests: the subterm order on Sail terms and on device programs is
  well-founded in a form `Obl.fuels_embed` accepts, so that the ledger pays every step
  inside an instruction and the four kinds of step listed above are the only ones that
  cost a large unit.  It is refuted if a step of `hartStep` or `devStep` fits neither
  lemma of item 4; list the kinds of step you checked against the two definitions.

## Rules

- Work in your worktree, under `toy/` only.  Do not edit a linked file, a lakefile, a
  manifest or Lantana.  A general lemma about fuel or counts that Lantana lacks goes at the
  top of your file under a heading that says so, in namespace `Lantana`.
- `LEAN_NUM_THREADS=4`; one `lake build` at a time; other provers are building.
- Commit to your branch with clear messages that end in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the definitions and lemmas by name; the universe of Sail terms; the kinds of
step and which lemma pays each; lemmas that belong in Lantana; what is left.
