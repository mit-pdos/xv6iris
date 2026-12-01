# Lane `xv6-liveness-spec`: HAND-BACK to the integrator session (liveness with Lantana)

> Corrected by the integrator after the independent audit of 2026-11-05 (`audit-2026-11-05.md`, the
> dispositions at its head): `latch_inflight` also assumes the latch free at position 0, so decision 10's
> "every run theorem assumes only `PoolRun` and the boot pool" does not hold for it (R3); the finite-competitors
> antecedent of plan decision D5 is not formalised, `BoundedInflight` caps requests in flight, not arrivals
> during a wait, and the disk targets need the antecedent (R2, N1); `Hyps` is at `Spec.lean:471`, not 521
> (R4); the C4 commit is +230/−7 (R5).  The text below is left as written.

Written 2026-11-05 by the lane's session (Claude, Fable 5.1, as integrator over three Opus 5.5 prover
subagents and one read-only Opus investigator), at the end of the roadmap of `PLAN.md`.  Everything
below was checked against the lane's tip `agent/liveness-spec` = `7d8872f83` (four squashed commits on
`a9dc2acac`, the `lean-lantana` tip the lane started from); the merge history with the provers' own
commits is `agent/liveness-spec-history` (`665f91af8`), whose tree is byte for byte the tip's.
`file:line` references are to that state; re-verify any you rely on.  The three prover worktrees and
branches are removed; the lane's worktree `/work/wt/xv6iris-lean-liveness-spec` stays for the owner's
merge.  Nothing is pushed; nothing is merged into `lean-lantana` or `lean`.

## 0. What changed, in one paragraph

Two new modules under `MachCSL/Liveness/`, outside the trusted base (nothing above the directory
imports them), and one CI check.  `Spec.lean` (899 lines) states xv6's liveness theorem over
MachCSL's runs: the temporal vocabulary, the initial configuration, fair scheduling of every live
thread, the declared device arms, the kernel's MMIO discipline while a disk request is in flight,
the hypothesis bundle `Hyps img σ`, the era-locality of every assumption, the shapes `xv6EraLive`
and `xv6Live`, and the first target T1 (every secondary hart leaves its boot spin on `started`) as a
component with its two kernel-side facts stated as hypotheses.  `DiskProtocol.lean` (2391 lines)
proves the disk's protocol facts the owner's obligation-wait mechanism rests on: one live root per
device, bounded paths of the disk programs (a request's service within 16 of the task's own moves),
one live serving task per head under no busy reset, the latch's holder, at most one competitor
under two requests in flight, and for each gate of `Gates.lean` a lemma whose conclusion is the gate
theorem's closer-excluding hypothesis.  `tools/audit/liveness.txt` lists the 102 main theorems of
the five Liveness modules, and `tools/ci/audit.sh` checks each for axioms of the baseline kinds,
counted and not pinned.  The trusted base did not change: `TsoMem.lean`, `Lang.lean`, `Dev/`,
`Resources.lean`, `Ctx.lean`, the `Wp*` files, `Xv6/` and `model/` keep their text, and
`tools/ci/tcb.sh` reports the pin unchanged (2,603 constants under 2,257 declarations).  No
`sorry`, no new axiom; the build with warnings as errors, the lints, the audit, the pin check and
its self-test are green.

| commit | milestone | what |
|---|---|---|
| `5549efb0f` | C1 | `tools/audit/liveness.txt`, the audit's liveness section, one sentence in four records |
| `06050e1e7` | C2 | `MachCSL/Liveness/Spec.lean` sections 1 to 8, the bundle and the shapes; 28 theorems audited |
| `6e6bff121` | C4 | `Spec.lean` section 9, the first target's component; 6 theorems audited |
| `7d8872f83` | C3 | `MachCSL/Liveness/DiskProtocol.lean`; 29 theorems audited (tip) |

The order is the landing order (C4 landed before C3).  Each commit's message is a complete record
of the milestone, with the prover's branch and commit.

## 1. How to evaluate the lane's work

Read, in this order, all in `local-plan/xv6-liveness-spec/`:

1. `log.md`: the setup decisions (C0), each milestone's entry with what the prover proved against the
   brief's wording and the findings against the brief, the integrator's checks after each merge.
2. The four commits with their messages; `git diff a9dc2acac agent/liveness-spec --stat` is 9 files,
   +3,514/−11 (two new modules, the list, `MachCSL.lean`'s two import lines, `Audit.lean`, the two
   scripts and the two records).
3. The briefs (`brief-C1.md`, `brief-C2.md`, `brief-C3.md`, `brief-C4-image.md`, `brief-C4-lean.md`),
   the image report `c4-image-report.md`, `target-1.md`, and the two scratch checks
   (`scratch-T1Consts.lean`, `scratch-T1Mirror.lean`), which tie `Spec.lean`'s literals to the image
   and to `Xv6/`'s constants.
4. `PLAN.md` §2 (the owner's six decisions) and §3 (the acceptance per milestone) against the log.

The decisions taken beyond the plan's wording, for your judgment (each is recorded in the log and in
the module headers):

1. **Runs are `PoolRun`**, every position a step of some thread, the previous lane's convention, not
   the stutter-closed `Behaviour` of `fairness-formulas.md` §1.  The Lantana integration removes
   stutters before applying the bundle (`Spec.lean`'s header).
2. **Fair scheduling is "a live thread is eventually scheduled"** (`FairSched`, `four-assumptions.md`
   §1's form); the power thread is exempt because position 0 is never `liveAt`.  A thread that died
   since it was last seen live is still scheduled once more, as a corpse, which is harmless.
3. **The MMIO discipline is required only while a request is in flight** (`KernelStores σ := ∀ n,
   inflight ≠ [] → Disk.kernelStores (σ n)`).  The plan's "`Disk.kernelStores` at every position" is
   false on every run that initialises the disk, since `virtio_disk_init` stores to the status,
   feature and queue registers at every boot, and with `EvAlwaysOn` the bundle would admit no run.
   `NoBusyReset`, `NoWceOff` and `NoConfigWrite` still follow, because a busy reset and a busy store
   each require a request in flight.  `DiskProtocol.lean` takes the same busy form inline.
4. **The disk image is a parameter** `img` of `boot`, `Hyps`, `xv6EraLive` and `xv6Live`: the closed
   adequacy theorem's `fsImgDisk` is `Xv6/`'s, which `MachCSL/` cannot import; xv6's statement is
   `xv6EraLive fsImgDisk Target1.components σ`, to be written on the `Xv6/` side when the proof
   begins.
5. **`StartedOnce` admits two kinds of entry**, the boot image's at position 0 with the byte of `0`
   and the primary's at a positive position with the byte of `1`, where the power is on.  The
   brief's "every entry is the primary's store of 1" is false on every run, because every byte's
   history begins with the image's entry and `.bss` is zero.  `fresh_enabled_of_stored` takes
   `t ≤ top` as a hypothesis, since no run lemma gives `mmOk`.
6. **A serving task must still be able to move the disk** (`servingAt`): the stall and end nodes are
   shared by every head's program, so reachability alone names no head; a finished or stalled task
   closes no gate.  **`oneServer` and everything after it assume `NoBusyReset`**: the plan's risk 2
   is real, a busy reset empties the in-flight map while the serving task lives on, and once the
   driver has set the disk up again the root can pop the same head.
7. **The first target's constants are literals** in `Spec.lean` (`0x8000a400`, `0x80000ee4`,
   `0x80000eee`), each docstring naming the `Xv6/` fact it mirrors, because the library cannot import
   `Xv6/KernelImage.lean`; the equalities are checked by the two scratch files, not by the tree.  An
   `example` on the `Xv6/` side would make the tree check them; it is one line in a later lane.
8. **The audited list is counted, not pinned, and hand-kept**: the audit does not check that a listed
   name comes from a Liveness module.  The provers of C1 and C4 wrote their lines; the integrator
   added C2's and C3's in commits of their own, so three parallel branches did not edit one file.
9. **`UncutExtension` (D4) is a stated conjecture** in `Spec.lean`'s header, in words and as commented
   Lean, with two premises beyond `fairness-formulas.md` §7.1: `EvAlwaysOn σ'` in the conclusion and
   the kernel's discipline on every run from the same start.  Not proved; nothing downstream needs it
   before the first proof.
10. Small ones: `progs` is not a field of `Hyps` (it follows from `boot`); `ag_of_hyps` is one line
    from `Action.attemptGrant_of_sf` and the live-or-dead case split lives in the converse
    `sf_iff_ag`; `Hyps.ramHist` holds from position 1 (the memory before the first power-on is
    arbitrary); every run theorem of `DiskProtocol.lean` assumes only `PoolRun σ` and `(σ 0).1 =
    [Expr.power]`, weaker than `boot`; generic lemmas that could move into `Fairness.lean` later:
    `Spec.Action.sf_of_dead_from`, `Spec.Action.sf_iff_ag`, `at?_chooseLt`, `at?_chooseBool`.

No independent clean-context audit was run; nothing here touches the trusted base, so the shape of
`../lr-fix/` does not apply.  If you want one, the two statements worth a fresh reading are
`Spec.Hyps` (is this the hypothesis set the design means?) and `Target1.atSpinLoad`/`pastSpin`
(do they name the spin?).

## 2. What this gives the liveness plan, and what it does not

**Task 4 of the liveness `HANDOFF.md` §6 (the statements over MachCSL) is done in the form the
design now wants.**  The hypothesis bundle is `Spec.Hyps img σ` (`Spec.lean:521`): a run of the
pool from `boot img`, `FairSched`, the five strong assumptions as `SF` of the instances of
`Fairness.lean` (`∀ i, Tick.SF i σ`; `∀ i, ArmFair i σ` over `declaredArms`; `∀ i t a, Fresh.SF i
t a σ`; `∀ i, Hart.SF i σ`; `∀ i tid, Dma.SF i .virtio tid σ`), and `KernelStores`.  The forms the
logic consumes come out of it with no case split (`X.ag_of_hyps` for every instance,
`Hart.progressOrCut_of_hyps`), and under fair scheduling the two forms coincide at every position
(`X.sf_iff_ag`), which is `fairness-base.md` §3's "the derived side assumes nothing more", now
with eras.  Era-locality is `X.sf_of_dead_from`.  The theorem shapes are `xv6EraLive img comps σ`
and `xv6Live img comps σ`, with `xv6Live_of_xv6EraLive` the step `fairness-formulas.md` §4 and
§7.5 describe.  What task 4 listed and this lane did not do: the stable forms with escapes and the
side-condition predicates of `conversions.md` §3, which the attempt–grant design superseded; and
`InputQuiet` is defined but no input target is stated.

**The disk's protocol facts (leftovers 3 and 4 of `../xv6-liveness-now/audit-2026-11-05.md`) are
in, with two named gaps.**  Done: one live root per device (`Disk.oneRoot`), no second serving task
of a head (`oneServer`, under `NoBusyReset`), a serving task's head is in flight
(`inflight_of_serving`), the latch's holder is the head's serving task and unique
(`latchHolder_unique`), the latch is held only by a head in flight (`latch_inflight`), at most one
competitor under `BoundedInflight 2` (`competitor_unique`), the competitor's remaining path is at
most 16 of its own moves (`serving_within`, from `bounded_serve`), and for each gate the closer
hypothesis of `Gates.lean`'s theorem as a lemma (`latch_hK`, `push_hK`, `pop_hK`, `req_hK`,
`snap_hK`; the pop guard's and the fill's hold outright under `NoBusyReset`).  Not done, named in
the module's header: that no two tasks are past their latch at once (`latch_excludes`; the node
sets do not record whether a request is a write), and that a serving task's end is its completion
(a stage invariant: the request unchanged, the snapshot's used index holding, the configuration
unchanged by `NoConfigWrite`), which is what makes "the latch and the push gate re-open within 16
moves" a theorem and would show the used-index gate never closes.  The whole-task `Dev.SF`/`Dma.SF`
(leftover 3) are still not derived; `tasksOk` (every disk task at a node of its program within its
bound) is the position invariant they need.

**The first target is stated and its proof is designed.**  `Target1.components` typechecks against
`Hyps` (the `rfl` example at the end of `Spec.lean`), `atSpinLoad` is `Fresh.atLoad`'s shape at
the flag (`atSpinLoad_atLoad`), and `target-1.md` gives the proof's seven steps with the assumption
each uses, the hypotheses by name, and the Lantana rules by name (the fairness witness for the
pair `(Fresh.enabled i t a, Fresh.grant i t a)` with its step rule and `wit_fuels` package, planned
in `../lantana-fairness/PLAN.md` M4; the obligation witness on the primary, Lantana's existing
`owit`; the receipt at the hit through the bridge `memModel_load_floor`; fair scheduling with the
exemption; the era sweep).  What T1's proof needs that is not in the tree: the two kernel-side
facts' discharge (`PrimaryStores`, itself a liveness target of the primary's path; `StartedOnce`,
from the safety invariant `startedInv`), `BoundedInflight 2` and `KernelStores` as kernel
invariants for the disk targets, a plain-load leaf or accessor that hands the floor receipt under a
view tied to the grant (the leftover R1 of the previous audit; the spin's leaf is `wp_s_lw_aur`
over `readAUr`), and Lantana's extension itself.

**For the Lantana extension.**  The language instance it will ask for (`../lantana-fairness/PLAN.md`
M7's hand-back) now has its xv6 side: the pairs are the instances of `Fairness.lean`, the
exemption set is `{0}` (the power thread), the `SF` hypotheses are `Hyps`'s five fields, the
attempt lemma per primitive is `atSpinLoad_atLoad`'s kind of statement, and the trace-level
counters are `X.counter_of_sf`.

## 3. Remaining work: the liveness documents

All under `local-plan/`, outside the repository; write through `$CLAUDE_JOB_DIR/tmp` and `cp`.

1. `liveness/HANDOFF.md` §6 task 4: done in the attempt–grant form (`MachCSL/Liveness/Spec.lean`,
   lane `xv6-liveness-spec`); name the bundle and the shapes, and strike the side-condition
   predicates of `conversions.md` §3 as superseded.  Task 5's remaining machine lemmas: the protocol
   facts are in `DiskProtocol.lean` with the two gaps above; the whole-task `Dev.SF`/`Dma.SF` stay
   open with `tasksOk` named as their position invariant.
2. `liveness/fairness-formulas.md` §1 and §4: note the three differences of the tree (`PoolRun`, the
   image parameter, the in-flight form of the discipline), and that `UncutExtension` as stated there
   needs `EvAlwaysOn σ'` and the kernel's discipline as premises (`Spec.lean`'s header).  §3.4: the
   declared arms are `Spec.declaredArms`, checked against the programs (`declaredArms_classes`).
3. `liveness/fairness-base.md` §5 and `fairness-report.md` §3: the protocol facts the obligation
   wait rests on are proved (`oneRoot`, `oneServer`, `competitor_unique`, `serving_within`, the
   `_hK` lemmas) under `NoBusyReset` and `BoundedInflight 2`; the bound is 16 moves; the two gaps.
4. `liveness/attempt-grant.md`: add `Spec.lean`'s `ag_of_hyps`/`sf_iff_ag`/`sf_of_dead_from` to the
   theorem list, or point at the module's header.
5. `liveness/README.md`: the lane landed; T1 is the first target, stated.
6. `xv6-liveness-spec/PLAN.md` §2: the decisions as taken (items 1 to 10 of §1 above); §4: risk 1
   did not occur, risk 2 did (`NoBusyReset` assumed), risk 3 did not.
7. A records-only commit in the tree, when convenient: the stale doc comments the image
   investigation found (`Xv6/StartedInv.lean:5-10`, `:26-29`; `Xv6/SpecMainSecondary.lean:7-13`;
   `Xv6/MainSecondaryParts.lean:5-24`, `:120`; `Xv6/MainStarted.lean:6-14`, `:68`) describe an older
   `main.c` (a `__sync_synchronize()` after the loop; the immediates 1110 and 1008 where the image
   has 1318 and 1168); the proofs use the current image.  Comments only; no pin moves.
8. `../lantana-fairness/PLAN.md` M7: the xv6 side of the language instance is §2's last paragraph.

Nothing in `notes/`, `MachCSL/` or `Xv6/` is left to do for this lane.

## 4. Lessons for the next lane of this kind

- **Brief the plan's claims as hypotheses to verify, again.**  Three claims of the briefs were false
  against the tree and each prover reported the true statement: the MMIO discipline at every
  position (C2), "every entry of the flag's history is the primary's" (C4), and "no second serving
  task" without `NoBusyReset` (C3).  The brief's sentence asking for exactly this is what made the
  results usable; keep it.
- **A finding that affects a running prover is sent to it at once.**  C2's discipline finding
  reached C3 by message within minutes; C3 used the busy form from the start of its item 3 and no
  rework was needed.
- **A read-only investigation before a Lean task pays.**  The image report made C4's Lean part a
  one-hour task with no exploration; the investigator's suggested predicates were adopted as they
  were.
- **Priority-ordered deliverables give a usable partial result.**  C3's brief said "1, 2, 3 first,
  then 4, 5, 6, 7" and asked for the open case to be named; the prover delivered six of seven items
  whole and named the two gaps precisely, in 46 minutes.
- **One shared file, one writer at a time.**  The audited list was appended by the integrator for the
  parallel milestones and by the prover for the sequential one; no conflict arose.  The one
  conflict, `MachCSL.lean`'s import line, is the same as the previous lane's and resolves by keeping
  both lines.
- **The squash recipe holds**: the side branch keeps the merge history; each milestone's commit is
  built from its merge commit's tree with `git commit-tree`, one command per call, in landing order.

## 5. Pointers

- The lane's documents: `local-plan/xv6-liveness-spec/{PLAN,HANDOFF,log,target-1}.md`, the five briefs,
  `c4-image-report.md`, the two scratch checks, this file.
- The commits: `5549efb0f` (C1), `06050e1e7` (C2), `6e6bff121` (C4), `7d8872f83` (C3, the tip of
  `agent/liveness-spec`); the merge history `agent/liveness-spec-history` (`665f91af8`).
- The modules: `MachCSL/Liveness/Spec.lean` (header: the map, the differences from the prose, the
  conjecture), `MachCSL/Liveness/DiskProtocol.lean` (header: the map, the gate table, the answers,
  what is not proved); `tools/audit/liveness.txt`.
- The design documents this touches: `local-plan/liveness/fairness-formulas.md` §1, §3.4, §4, §7.1;
  `fairness-base.md` §5; `fairness-report.md` §3; `HANDOFF.md` §6 tasks 4 and 5;
  `../lantana-fairness/PLAN.md` M7.
