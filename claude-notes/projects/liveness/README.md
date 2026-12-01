# Project: liveness of xv6 with Lantana

**What is left.**  The toy kernel on MachCSL's machine (`mach-toy/plan.md`) is planned and not
started: its overlay, the move of `MachCSL/Liveness/` onto Lantana's theory, safety and
liveness of the toy on Lantana's weakest precondition, then durability.  After it comes the
switch of MachCSL's and xv6's proofs onto Lantana, and xv6's liveness targets
(`liveness/HANDOFF.md` §6).

The goal of the project: xv6iris-lean's top theorem becomes one temporal property of every
fair run of the machine, safety and liveness together, proved with Lantana
(<https://github.com/mit-pdos/lantana>).  Lantana is the theory of fairness and of trace
properties that xv6's verification builds on; xv6 keeps no theory of its own (the owner,
2026-12-01).

This directory is the home of the project's notes and documents, by the owner's decision of
2026-12-01.  Before that they lived in `local-plan/` of the main checkout, which git ignores.
`../liveness.md` beside this directory is an earlier proposal, parked on 2026-09-04, that the
Lantana direction replaced.

## What is here

Each subdirectory keeps the name it had under `local-plan/`, so the documents' references to
one another still resolve.  Read `WRITING.md` before writing anything for a person.

| path | what it is |
|---|---|
| `WRITING.md` | the writing guide for every note, hand-off, report and answer |
| `mach-toy/plan.md` | the plan of the current lane, with the owner's decisions |
| `mach-toy/log.md` | the lane's log: merges, gate runs, decisions |
| `mach-toy/HANDOFF.md` | the hand-off the lane started from; `plan.md` says where the plan now differs |
| `mach-toy/liveness-on-lantana-map.md` | `MachCSL/Liveness/` against Lantana: what is duplicate, what is restated, what Lantana lacks |
| `mach-toy/durability-facts.md` | what survives a power cut, the smallest disk write, how the logic carries durable state |
| `mach-toy/trigger-kinds.md` | the triggers and goals of xv6's planned liveness properties, by the kind of state they read |
| `mach-toy/probe-overlay.py` | the probe of the overlay mechanism on trivial packages |
| `liveness/HANDOFF.md` | the project's master hand-off: the goal, the owner's decisions, the order of work |
| `liveness/fairness-report.md` | the fairness design as it stood on 2026-11-05, with the status of the older documents |
| `liveness/four-assumptions.md`, `liveness/assumptions-audit.md` | the trusted fairness assumptions, exactly, and their audit against hardware |
| `liveness/R3-xv6-spec-and-kernel.md` | the planned statement of xv6's liveness and the kernel changes it needs |
| `liveness/R4-integration.md` | the earlier integration plan; `lantana-fairness/HANDBACK-integrator.md` §4 to §6 corrects it |
| `lantana-fairness/HANDBACK-integrator.md`, `MAP-fairness-theory.md` | what Lantana's fairness lane built, and the map of names from xv6's stand-in theory to Lantana's |
| `lantana-machine/HANDBACK-integrator.md`, `FINDINGS.md`, `CHECKPOINT-M5.md`, `OWNER-QUEUE.md` | what Lantana's machine lane built (events, the crash registry, ToyMach), what to copy and avoid, and what waits for the owner |
| `xv6-liveness-spec/target-1.md`, `HANDBACK-integrator.md` | xv6's first liveness target and the lane that stated it |

## What stayed in `local-plan/`

Logs of finished lanes, prover briefs, drafts, reviews, probes and superseded designs.  A
reference from a document here to a file that is not here points into
`/work/xv6iris-lean/local-plan/`, under the same relative path.  The documents were copied
on 2026-12-01 and the copies here are the ones kept current; the originals are still in
`local-plan/` until the owner removes them.
