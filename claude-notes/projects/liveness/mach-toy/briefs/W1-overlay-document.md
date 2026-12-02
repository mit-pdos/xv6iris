# Task W1: the document of the overlay

You write the document of the overlay package `toy/`: what it is, how it is built and
checked, what each replaced and each new file is for, and what a reader must know before
changing it.  It is one of the things the lane hands back.  You prove nothing; you read
the tree and the lane's notes, and you check every number you write with a command.

Terms.  The *overlay* is the second lake package `toy/` inside the tree.  Its directory
`toy/MachCSL/` holds a symbolic link to every file of the main tree's `MachCSL/`, except
the *replaced* files, listed in `toy/REPLACED`, which are regular files of the overlay,
and the *new* files, which only the overlay has.  Lake compiles the linked files again
against the replaced ones.  The *lane* is `mach-toy`: a toy kernel verified on MachCSL's
machine with Lantana, the liveness logic that MachCSL's base is moved onto here.

Read first:
1. `claude-notes/projects/liveness/WRITING.md`.  It governs the document: lead with the
   answer, short sentences, define a term before its name is used, no asides in dashes,
   "Judgment:" before an opinion, numbers checked against the code.
2. `claude-notes/projects/liveness/mach-toy/plan.md` and `log.md`, whole.  The log has one
   entry per merge, with what each file is and why.
3. `toy/lakefile.toml`, `toy/lake-manifest.json`, `toy/REPLACED`, `toy/tools/relink.sh`,
   `toy/MachToy.lean` (its header lists the toy's modules by task).
4. The headers of the replaced and new files under `toy/MachCSL/` and of the files under
   `toy/MachToy/`.

## What to produce

`toy/README.md`, for a reader who knows Lean and MachCSL and has not followed the lane.

1. **What the overlay is and why**: one page.  What is linked, what is replaced, what is
   new; why a second package and not a branch of the main one; the name clash between
   Iris-Lean's weakest precondition and Lantana's language file, and what it forces.
2. **How to build and check**: the commands, with what each covers and how long it takes
   on this machine (take the times from the log; do not run the full builds yourself
   unless a number is missing): the toy library, the measured modules, the rest of the
   linked modules, the main package's liveness files, `relink.sh` and what its three
   counts mean, the scan for forbidden constructs.  The rule "never edit through a link".
3. **The replaced files**, a table: for each, why it is replaced, and its size against the
   main tree's file (lines added and removed; run the diff).
4. **The new files of the base** (`toy/MachCSL/`), grouped by layer, a table: what each
   holds, which task wrote it, and what becomes of it when MachCSL itself moves onto
   Lantana (it joins a main-tree file, it stays, or it goes).
5. **The toy** (`toy/MachToy/`), a table by stage: the kernel and its image; the threads'
   safety; the durable write; the readings and the items on traces; the group and the
   link; the threads under promises; the boot client and the closed theorems.  Say which
   items of the toy's theorem are closed and which are not, as the tree has them on the
   day you write.
6. **What a change must respect**: the statements that the linked files use; the branch
   that holds a change of a declared assumption that the owner has not approved
   (`agent/mach-toy-next`, `decision-blocked-retries.md`); the options that raise a limit
   and where; the lemmas marked as belonging in Lantana or in a main-tree file.

Keep it to what a reader needs; point to `plan.md`, `log.md` and the reports for the rest.

## Accepted when

- `toy/README.md` exists, and every number in it is the output of a command that the
  document or your report names.
- It follows `WRITING.md`.
- You changed no other file.

## Rules

- Work in your worktree.  Write only `toy/README.md`.  Never edit a Lean file, a
  lakefile, a manifest or Lantana.
- Other provers are building.  Do not run `lake build` beyond a single module if you need
  to check that something exists; the lean-lsp tools and `grep` are enough for this task.
- Commit to your branch with a clear message that ends in the line
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.  Never push.

## Report

Your branch; the document's outline; the commands behind its numbers; anything in the tree
that you found undocumented or inconsistent with the log.
