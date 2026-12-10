# mpCheck: the owner's checked message-passing row (2026-12-10)

The owner's request (verbatim): "Can we write a new version of this litmus [mpFF], that checks in the reader that the
data and the flag are the same, by invoking an illegal instruction if they aren't, and proving in the top level
theorem that no illegal instructions are hit?" … "this new version should be in addition".

This file records what was built for it, the chain of changes, the proof route, the litmus runner's positive control
and its output, what the statement does and does not say, the acceptance lines, every deviation from the plan, the
plan's critique dispositions, and the plan's eleven questions to the owner, which were PUNTED: the work went ahead on
the plan's safe defaults, each provisional and open for owner review (§9).

- **The plan** was a scratch design, `/tmp/xv6iris-unify/mpcheck/design/DESIGN.md` rev 2 (two lenses,
  `lens-statements.md` and `lens-proof.md`; two critiques, `critique-0.md` (soundness) and `critique-1.md`
  (feasibility); rev 1 kept as `DESIGN-rev1.md`).  None of it is committed, and `/tmp` is deleted by HANDOFF §4 item 8;
  everything a reader needs from it is restated here.  The design was written in item 7's names before item 7 landed.
- **Status: done**, as one linear chain of five changes on item 7's head (§2), with no merge commit.  mpFF is untouched,
  no existing proof and no existing trusted text was edited, and no frozen module (I3.md §10's 38) was touched: no
  class build.
- **What a reader checks.**  The new trusted text is quoted in §1.2 and §1.3 (it was NEW: there was no OLD text).
  The verdict was about HART 1 only; since §11 it is about BOTH harts.
- **2026-12-10: hart 0 covered at the owner's request** ("cover hart 0 as well" / "show that hart 0 never traps"):
  `O_mpCheck` widened from hart 1 to harts 0 and 1 (OLD/NEW quoted in §11), hart 0 re-proved over `ΨN` with a new
  store leaf `wp_swN`; the root statement unchanged.  §11 is the record; the sections below are updated to it.

## 1. What was built

### 1.1 The program (`Weak/Program/LitmusCheck.lean`, lane PROG)

`Program.Lit.mpCheck`: hart 0 is mpFF's writer, hart 1 a reader that checks what it read.

```lean
def mpCheck : Program :=
  mk [[sw 5 6, fWW, sw 5 7], [lw 5 6, fRRW, lw 7 8, beq 5 0 16, bne 5 7 8, j 8, .ILLEGAL 0]]
    [[(5, 1), (6, locX), (7, locY)], [(6, locY), (8, locX)]]

def mpCheckBad : Nat := codeBase 1 + 4 * 6
```

Hart 0: `sw x5,0(x6); fence w,w; sw x5,0(x7)` (`x5 = 1`, `x = locX`, `y = locY`).  Hart 1, at `codeBase 1 = 0x80410000`:

| idx | PC | instruction | word | successor |
|---|---|---|---|---|
| 0 | `0x80410000` | `lw x5,0(x6)` (the flag `y`) | `0x00032283` | 1 |
| 1 | `…04` | `fence r,rw` | `0x0230000f` | 2 |
| 2 | `…08` | `lw x7,0(x8)` (the data `x`) | `0x00042383` | 3 |
| 3 | `…0c` | `beq x5,x0,+16` | `0x00028863` | 4, or 7 if `x5 = 0` |
| 4 | `…10` | `bne x5,x7,+8` | `0x00729463` | 5, or 6 if `x5 ≠ x7` |
| 5 | `…14` | `j +8` | `0x0080006f` | 7 |
| 6 | `…18` = `mpCheckBad` | `ILLEGAL 0` | `0x00000000` | trap to `mtvec = 0` |
| 7 | `…1c` = `endPC 1` | `j .` (appended by `Program.code`) | `0x0000006f` | 7 |

The check is "if the flag is set, the data equals it" (plain `x5 = x7` fails on a legal run: flag 0, data 1).  The
kernel checks the program: `mpCheck_wf` (`prog_wf`), `mpCheckBad_ins` (index 6 is `ILLEGAL 0`, `mpCheckBad =
0x80410018`), `mpCheck_asm` (the branch targets through THE resolver `Asm.assemble`: `done` after the last instruction
resolves to the end idiom), `mpCheck_words` (the encoded words above).  The text holds `ILLEGAL 0` (the model's
constructor) as the word `0` (`encdec_forwards`); the model fetches 4 bytes there (Ziccif, aligned PC) and decodes the
parcel `0x0000` as `C_ILLEGAL`, which executes `Illegal_Instruction` under any `misa.C` (the module docstring cites the
model lines).  The verdict tests the FETCH address and the trap entry, never the decoded instruction, so it does not
depend on the decoder.

`Program.Lit.mpCheckNoF`, the POSITIVE CONTROL: mpCheck without its two fences (plain MP), with `mpCheckNoF_wf` and
`mpCheckNoF_asm`.  No theorem names it; only the litmus runner uses it (§4).

### 1.2 The outcome (`Weak/Litmus/Proof/MpCheck.lean`, namespace `Weak.Litmus`, lane ROW; TRUSTED, new)

```lean
def O_mpCheck (T : Nat → List PromiseMach.PLabel) (_B : Nat → Nat) : Prop :=
  ∃ h, h < 2 ∧ ∃ l ∈ T h, Complete.fetchAt (Program.Lit.mpCheckBad : Int) l = true ∨
    ∃ s, l = .LRegW (PromiseMach.wcsr PromiseMach.MEPC) s
```

About BOTH harts, 0 and 1 (since §11; the first text read `∃ l ∈ T 1, …`, hart 1 only): some hart FETCHED the illegal
instruction (a fetch label at `mpCheckBad`, hart 1's index 6: for hart 1, its check failed), or some hart ENTERED A
TRAP, of any cause: every M-mode trap entry writes the tracked CSR `mepc` (`writeReg mepc`,
model/Lean_RV64D/LeanRV64D/SysControl.lean:780; key `wcsr MEPC = 34`), and mpCheck has no CSR instruction, so a hart
writes `mepc` only by entering a trap.  The vocabulary is already trusted: `fetchAt` through `ranL`
(Complete/Exec.lean), `wcsr`/`MEPC` with the promise machine (PromiseMach/Base.lean).

### 1.3 The verdict (`Weak/Litmus/MessagePassing.lean`, lane ROW; TRUSTED, new; a root)

```lean
theorem mpCheck_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck
```

Unfolded (`SailForbidden`, Logic/Verdict.lean), what the owner reads:

```lean
(∀ (d0 : MachCSL.DevStates) (M : List PromiseMach.PMsg) (run : PromiseMach.PFRun Emit.HState MachCSL.DevStates),
   PromiseMach.validRun (Emit.step Pr) Program.Lit.mpCheck.img d0 Program.Lit.mpCheck.start M run →
   ¬ ∃ h, h < 2 ∧ ∃ l ∈ (run.trace h).map (·.1), Complete.fetchAt (Program.Lit.mpCheckBad : Int) l = true ∨
       ∃ s, l = .LRegW (PromiseMach.wcsr PromiseMach.MEPC) s)
∧ Logic.NoHavoc Pr Program.Lit.mpCheck
```

At every reservation policy `Pr`, over every initial device fabric, every final memory and every valid run of the
promise machine over the Sail emission of `mpCheck`: NO HART (hart 0 or hart 1) fetches the illegal instruction or
enters a trap, so in particular HART 1's CHECK NEVER FAILS, and no started hart of a valid run ends at a Sail error
node.  The ROW review checked by a scratch `Iff.rfl` on the VM that the root's statement was exactly the unfolded form
of the hart-1 text (`run.trace 1`); the form above is the same unfolding of §11's text.  Scope: M-mode programs (the
boot pins), valid runs (HAVOC-PROM, `I1.md` Q1, as for every row).

### 1.4 Non-vacuity (`Weak/Litmus/MessagePassing.lean`, lane PROG; `mpCheck_mach` is a root)

`mpCheck_exec (Pr) : Complete.ExecRan Pr Program.Lit.mpCheck` (`exec_ran` with hart 1's answers `[ans 1, z, ans 1, z,
z, z, z]`: it reads the flag 1 and the data 1, so `beq` and `bne` fall through and `j done` reaches `endPC 1`; gmo as
mpFF's) and `mpCheck_mach (Pr) : Complete.MachRan Pr Program.Lit.mpCheck` (through `mach_ran`), at every policy.  They
show the PASS path.  That the FAIL path is reachable where RVWMO allows it is the positive control's job (§4): a
machine-level reach theorem for `bad` is out of reach (`aStep` refuses `ILLEGAL`: `sideB (.ILLEGAL _) = false`).

### 1.5 The reusable layers (lanes LEAFN, CTRL)

- **`Weak/Logic/LeafN.lean`** (492 lines, imports `Weak.Logic.View`): the invariant with labels
  `ΨN F R := guarded F (fun τ => R (memEvS τ) (Walk.nsl τ))`, an invariant of the memory entries AND the non-silent
  labels, so it sees what `memEvS` drops (`LIFetch`, `LInstr`, `LCtrl`, `LRegW`).  `nsl_at` (cut a trace at a
  non-silent label), `pfxL_labs_pfx`; `wp_KN` (one class step with the boundary taken INLINE through `wpH_lift`, whose
  continuation hands over `ΨN F R τ`), `wp_KqN`, `wp_KldN`, and since §11 the store rule `wp_KstN`; the leaves
  `wp_lwN`, `wp_fenceN`, `wp_btypeN`, `wp_jalN`, `wp_spinN` (Löb), `wp_spinPN`, and since §11 `wp_swN`; five in-file helpers (`pfxL_fetch`, `memEvS_instr`, `nsl_instr`, `front_run_at`,
  `cls_cut_nsl`).  The ΨR rules and leaves are untouched (`ΨR F R` is `ΨN F (fun ev _ => R ev)`).
- **`Weak/Walk/Ctrl.lean`** (344 lines): RVWMO rule 11 along a solo run.  `nsl_all`; the `memStep` arm lemmas
  `memStep_vcap_mono`, `memStep_fulfil_gt_vcap` (every fulfil is above the capture view `wVcap`), `memStep_ctrl_vcap`
  (a control label raises `wVcap` to its sources' view), `memStep_regv_keep`, `memStep_regW`, `memStep_ldv_mono`,
  `memStep_nowrite`, `memStep_load_facts`; the solo lemmas `solo_fulfil_gt_vcap`, `solo_nowrite`, `solo_ctrl_ldv`
  (DLdRes → `LRegW r` → `LCtrl` reading `r`: every later fulfil is above the load-result view), `solo_fence_r`;
  `validRun_store_msg`; ten in-file helpers.
- **`Weak/Logic/Escape.lean`** (133 lines, imports `Weak.Logic.Adequacy`): `frozen_below` (if every message below a
  bound has ONE author whose guarded invariant keeps its writes off the text, the text is frozen below it and the
  author's invariant holds UNGUARDED up to each such message), `not_doomedS`, `noHavocRun_ofS` (`noHavocRun_of` with
  the escape tested only at the text store it appends).  Generic on purpose: the next escape rows (mpPtr after item
  6a, addrpo's `NoHavoc`) need them.

### 1.6 The row's proof (`Weak/Litmus/Proof/MpCheck.lean`, 871 lines at ROW, 976 since §11, namespace `Weak.Litmus.MpCheck`, lane ROW)

The row vocabulary (`xC`, `yC`, `badA`, `msgX`, `msgY`, `BadAns`, `badPfx`, `EC`, `noTrapL`, `QC`, `RC`, `Q0C`, `EsC`,
`QsC`, `tsMax`, `bnd`), the small lemmas (`EC_append`, `RC_step`, `EC_store`, `EsC_append`, `EsC_store`, `QsC_nil`,
`stXY_off`, `R0_off`, `QsC_off`, `QC_noBad`, `ok_st`, `Q0C_step`, `ldVal4_obs`), the harts (`mpc_h0`, `mpc_h1`), the run level (`mpc_reader_cut`,
`mpc_reader`, `mpc_authors`, `mpc_hart0`, `byte_src`, `mpc_core`, `mpc_noEsc`) and their helpers (§7).  §3 is the
route.

### 1.7 CI data

- `tools/ci/roots-weak.txt`: an mpCheck group after mpFF's, `Weak.Litmus.mpCheck_forbidden` and
  `Weak.Litmus.mpCheck_mach`: 155 → 157 roots; the header's exceptions say mpCheck has no `_rvwmo`.  lint's binder
  check covers 87 verdict roots (86 + `mpCheck_forbidden`).
- `tools/audit/baseline-weak.json`: both entries generated on the VM (placeholder, `audit.sh --weak`, the audit's own
  entry copied): axioms `Classical.choice`, `Quot.sound`, `propext`; opaque `LeanRV64D.Functions.xv6_resv_is_valid`,
  as `mpFF_forbidden`/`mpFF_mach`.
- `tools/ci/dead_allow_weak.txt`: five rows in the section on tests of the trusted program text (`mpCheck_asm`,
  `mpCheck_words`, `mpCheckBad_ins`, `mpCheckNoF_wf`, `mpCheckNoF_asm`).  Since DOCS, `mpCheckNoF` is also live
  through the runner's `main` (a liveness row).
- `Weak/Litmus/Runner.lean` (a driver, not imported by `Weak`): `import Weak.Program.LitmusCheck` and the two hand rows
  (§4).

## 2. The chain

Linear, on item 7's DOCS change `okttrsunslrr` (H7, commit `766ed9745566`), no merge commit:

| Change | Commit | Lane (workspace) | What |
|---|---|---|---|
| `nppknmrvqyqw` | `c77b66a0980c` | LEAFN (lane14) | `Weak/Logic/LeafN.lean`; `Weak.lean` +1 |
| `kxvytrvpzltz` | `f4f2b7bc44b5` | CTRL (lane15) | `Weak/Walk/Ctrl.lean`, `Weak/Logic/Escape.lean`; `Weak.lean` +2 |
| `okxsnxsskszk` | `5d2940ae278d` | PROG (lane16) | `Weak/Program/LitmusCheck.lean`; `mpCheck_exec`/`_mach` in MessagePassing; roots +1, baseline +1, dead-allow +5 |
| `nkqnxquwlszx` | `4148ee0196c7` | ROW (lane17) | `Weak/Litmus/Proof/MpCheck.lean`; `mpCheck_forbidden` in MessagePassing; roots +1, baseline +1 |
| `tmqzzwppxlos` | (this change) | DOCS (lane18) | the runner's two hand rows and their run; README, MessagePassing's header, U-final, HANDOFF, this file |

LEAFN and CTRL were cut on item 7's LINT change `rutzmlwxvmvn` in parallel, then rebased onto H7 (no conflict: jj
merged `Weak.lean`, whose new lines are in other hunks than REGROUP's); PROG was cut on CTRL, ROW on PROG, DOCS on ROW.
LEAFN, CTRL and ROW were reviewed adversarially (§7, §8).

## 3. The proof route

### 3.1 Shape

```
mpCheck_forbidden Pr  =  SailForbidden.intro, per valid run:
  sail_adequacy (RAW)  with  Ψ h := guarded txt (EsC h ∨ QsC h)
    hart 0:  mpc_h0 (hartWW's proof, ΨN leaves)    ΨN txt Q0C         (mpFF's writer; R0 + no bad fetch, no mepc: §11)
    hart 1:  mpc_h1                                ΨN txt (EC ∨ QC)   (lw; fence; lw; beq; bne; j / spin; DOOM at the taken bne)
  by_cases on ∃ h, EsC h (run.trace h):
    escape    → False by mpc_noEsc:  mpc_reader (five cuts) → mpc_reader_cut (fence; rule 11 at the bne's LCtrl via x7)
                                     mpc_authors (every message at or below the bound is hart 0's)
                                     mpc_hart0   (frozen_below + qWW_writer: x := 1, or y := 1 above an x := 1)
                                     mpc_core    (4 + 4 bytes, no global noCmo: flag ≠ 0 ⇒ data = flag)
    no escape → unguard_of: Q0C / QC of each hart's whole trace ⇒ ¬ O_mpCheck at h = 0, 1
                (QC_noBad: no bad fetch, no mepc write);
                noHavocRun_ofS ⇒ NoHavocRun
```

### 3.2 Hart 1 over `ΨN`, and the doom

`mpc_h1` walks hart 1's code with the ΨN leaves (`wp_lwN`, `wp_fenceN`, `wp_lwN`, `wp_btypeN` for `beq`, `wp_btypeN`
for `bne`, `wp_jalN`, `wp_spinPN`), carrying the exact non-silent labels of its trace.  On every good path its
invariant is `QC` ("no fulfilled write, no fetch at `mpCheckBad`, no `mepc` write"), each leaf obligation one
`RC_q`/`RC_ld` (the fetch PC is not `badA`, no `LRegW 34`).  At the TAKEN `bne` it is DOOMED (`Logic.wp_doom`) into
the persistent escape `EC`: "my labels start with the failing prefix `badPfx a` (the labels of instructions 0-4 when
`beq` falls through and `bne` is taken, spelled as the leaves emit them), the flag is not 0 and the data is not the
flag".  `EC` survives any append, so the guarded invariant is vacuous from there on and the trap path is never
walked.  There is no view reasoning in the logic: the views move to the run level.

### 3.3 Why a run-level refutation, and why rule 11

`sail_adequacy_g`/`_pi`'s escape branch exports only `∃ h, E h (run.trace h)`, dropping hart 0's invariant; `memEvS`
drops the fetch, control and register labels; `noHavocRun_of`'s `hEw` is false for an escape that ends at an `LCtrl`.
So the route is the RAW `sail_adequacy` with a case split (D3, §3.6).

The "own-message" lemma (a hart never fulfils a message it read) is true but does not refute the escape.  A valid
counter-run, consistent with everything the run level gets from the logic:

1. hart 0 writes `x := 1` at ts 1, `fence w,w`, `y := 1` at ts 2, then spins on its `j .` at `codeBase 0 + 12`;
2. hart 1 promises `m2` at ts 3: hart 0's word 3 := `sw x0,0(x6)` (promises are uncertified);
3. hart 0 re-fetches its word 3, now `m2` (Ziccid), and writes `x := 0` at ts 4;
4. hart 1 reads `y@2 = 1`, `fence r,rw`, `x@4 = 0`; `beq` falls through, `bne` is taken: the escape;
5. hart 1 fulfils ts 3 later; in the logic an escaped hart's later writes are unconstrained.

Hart 1 never read `m2`, so own-message does not apply; hart 0's invariant is guarded and its fetch of ts 3 is not
faithful.  The fence does not forbid the fulfil either: `fence r,rw` raises `wVwNew` only to `wVrOld ≥ 2`, and
`3 > 2`.  What forbids it is RVWMO RULE 11 at the machine: the fulfil of ts 3 comes after the `bne`'s
`LCtrl [x5, x7]`, which raised `wVcap ≥ regv 7 ≥ 4 > 3` (`memStep.ctrl`), and every fulfilling arm has `stPre ≥ wVcap`.
ONE cut at `x7` is enough: the data load raises `wVrOld` and `wLdv` by the same view, so `regv 7 = wLdv_x ≥ ldPre_x ≥
wVrNew ≥ wVrOld_y`, which bounds every flag byte (`x5` is subsumed through the fence).  Everything the run level needs
(hart 0's text faithful below the bound, no CMO below it, no own read) follows from "every hart-1 fulfil is above the
bound"; it is NOT needed that hart 1 fulfils nothing, so the trap path is irrelevant.

### 3.4 The run level

- `mpc_reader` cuts hart 1's trace five times by its labels `badPfx a ++ rest` (`nsl_at`; at the flag load, the fence,
  the data load, `LRegW 7`, the taken `bne`'s first `LCtrl [5, 7]`), the side conditions by `nsl_all`, and calls
  `mpc_reader_cut`, the machine half over the cut trace: `solo_nowrite` (no fulfil before the `LCtrl`, so the forward
  bank is empty), `memStep_load_facts` at both loads, `solo_fence_r`, `ldPre_ge`, ONE `solo_ctrl_ldv` at `x7`.  Result:
  a cited-invalidate view `vi`, a write-free window for each data byte back to the flag's byte-0 source (or a cited
  invalidate at `ti ≤ vi`), and every fulfil of hart 1 above both reads' sources and `vi`.
- `mpc_authors`: below the bound `B = bnd a vi` every message is hart 0's (the partition; harts ≥ 2 have empty traces).
- `mpc_hart0`: `frozen_below` at hart 0 with `Q0 := R0 ∘ memEvS`, `qWW_writer`, `validRun_store_msg`: every message
  below `B` is `msgX` (`x := 1`), or `msgY` (`y := 1`) above an `msgX`.
- `mpc_core`, byte-wise and without a global `noCmo` (an escaped hart's messages above `B` may be CMOs; mpFF's
  `mp_core` is byte-0-only and assumes `noCmo M`): a set flag forces the data to equal it.
- `mpc_noEsc` assembles them; a cited invalidate at `ti ≤ vi ≤ B` is a plain store there, not a CMO.

### 3.5 The verdict

`mpCheck_forbidden`: `SailForbidden.intro`; RAW `sail_adequacy` at `Ψ h := guarded txt (EsC h ∨ QsC h)` (the harts by
`wp_iff`); `by_cases` on an escape.  Escape: refuted by `mpc_noEsc`.  No escape: `unguard_of` gives hart 0's `Q0C` and
hart 1's `QC` of their whole traces, so `QC_noBad` (on their common label half) refutes `O_mpCheck` at `h = 0` and
`h = 1` (a fetch and an `LRegW` are non-silent, so they are in `nsl`; a
silent entry neither fetches nor writes `mepc`); `NoHavoc` from `noHavocRun_ofS` (doomed would mean the one-byte text
store satisfies `EsC ∨ QsC`: `QsC` fails by `QsC_off`, `EsC` by `EsC_store` and the case hypothesis).  `noHavocRun_of`
does not apply: its `hEw` quantifies over every non-reading entry, and appending the `bne`'s second `LCtrl` or the
tick's `LRegW` can complete the failing prefix.

### 3.6 The three changes to the sketch the owner was told (each forced by the tree)

| # | Sketch | As built | Why |
|---|---|---|---|
| D1 | `done: j done; bad: ILLEGAL 0` | `j done` jumps over `bad`; `done` is the appended `j .` at `endPC 1` | otherwise `endPC 1` is unreachable and `ranL` makes the non-vacuity witness FALSE |
| D2 | an own-message machine lemma | RVWMO rule 11 at the machine (`Walk/Ctrl`): the taken `bne`'s `LCtrl` raises `wVcap` above every timestamp both loads read, and every fulfil is above `wVcap` | own-message is true but insufficient (§3.3's counter-run); rule 11 subsumes it, and the trap path is never walked |
| D3 | `sail_adequacy_g`/`_pi` with an escape | RAW `sail_adequacy` + a case split + `unguard_of` + `noHavocRun_ofS`; the invariant shape `ΨN` that sees fetches and non-memory labels | `_g`'s escape branch drops hart 0's invariant; `memEvS` drops `LIFetch`, `LCtrl`, `LRegW`; `noHavocRun_of`'s `hEw` is false here |

### 3.7 Why there is no spec-level row

`refForbidden_of` needs `InScope` of EVERY RVWMO execution; its discharge `inScope_of_scope` runs `scopeB`, which
runs `lineS` on every code index, and `lineS` starts with `sideB`, which is `false` on `ILLEGAL`
(Complete/Scope.lean), so `scopeB Lit.mpCheck Gs = false` for every `Gs` (the outcome-pinned `scopeO` also runs
`lineS`).  `refForbiddenValid_of` needs `InScope` only where `O` holds, but there hart 1's stream contains the trap
path (the trap, then faulting fetches at `mtvec = 0` forever), and the cover `covS` is built from `kstepU`, which has
no trap class.  So `mpCheck_rvwmo` and `mpCheck_eraseInv` are OUT (§9 Q3, §10); the litmus runner's hand row is the
spec-side evidence.

## 4. The litmus runner: mpCheck and its positive control

The positive control answers critique I5: a slip that made `bad` unreachable (a register, a hart-0 address, a branch
offset) would make `mpCheck_forbidden` trivially true, and neither `mpCheck_mach` (the pass path) nor the kernel checks
would show it.  The runner walks each hart's paths with THE walker, STOPS a path at a trap, and reports
`stop-reachable(<why>)` when some stopped prefix is reached by an RVWMO-consistent execution (`Spec.refCoreB`);
otherwise the verdict.  The two rows (`Weak/Litmus/Runner.lean`, `handRows`; the 4th field is the store count, the
answer domain's round bound):

```lean
   ("mpCheck(true)", Lit.mpCheck, .tt, 2),
   ("mpCheckNoF(true)", Lit.mpCheckNoF, .tt, 2)
```

**The run** (DOCS, 2026-12-10 12:31-12:33 UTC), in lane18's VM tree at this change's working copy, right after
`vb.sh … Weak Weak.Litmus.Runner` (485 jobs, green), under item 5's VM lock `/mnt/rocq/i5/run.lock`:

```
R=/mnt/rocq/trees/_home_bsdinis_dev_xv6iris-pcsl3/.lake/litmus/repo     # litmus-tests-riscv 08728edc (U-G.md)
lake build --no-build Weak.Program.Litmus Weak.Program.LitmusTrap Weak.Program.LitmusCheck Weak.Spec.SailStreams
lake env lean --run Weak/Litmus/Runner.lean $R $R/model-results/herd.logs 0 1 rows
```

PROVENANCE: `sha256 Weak/Litmus/Runner.lean = a6ee1731d8e6027438ea77fc401f5d0b5aa86f4fdefcea7e54cd2c99182198a8`,
`Weak/Program/LitmusCheck.lean = eecf8ac120a4d141bea7a5659b5711f90f1ff0b026f2f5b0847e055929711651`; the staleness
guard: `All targets up-to-date (417 jobs).`  `RUN EXIT 0 WALL 118s`.  The hand rows, verbatim:

```
ROW addrpo(0:a0=1/\1:a1=z) row=stop-reachable(trap) [paths=[2, 2] rounds=3 conv=true dom=2 nodes=7 cons=1 stops=1]
ROW mpPtr(true) row=Always [paths=[2, 1] rounds=2 conv=true dom=1 nodes=3 cons=1 stops=0]
ROW mpCheck(true) row=Always [paths=[1, 4] rounds=2 conv=true dom=2 nodes=15 cons=1 stops=1]
ROW mpCheckNoF(true) row=stop-reachable(trap) [paths=[1, 4] rounds=2 conv=true dom=2 nodes=28 cons=1 stops=1]
```

- **mpCheck**: hart 1 has 4 paths (flag and data each 0 or 1); the one with flag 1 and data 0 takes the `bne` and
  stops at the trap at `mpCheckBad` (`stops=1`), and NO consistent execution reaches that prefix: the verdict under
  `true` is `Always`.  This is the spec-side counterpart of `mpCheck_forbidden`, which has no `_rvwmo` (§3.7).
  Differential evidence, not a theorem.
- **mpCheckNoF** (the positive control): the same stop IS reached by a consistent execution (without the fences RVWMO
  lets the reader see `y = 1, x = 0`): `stop-reachable(trap)`, so the check fires, and it fires through the walker's
  TRAP (the word 0 at the bad index), not a walk failure.  This is the expected output (the design's R15 would have
  stopped the line on `Always` or no stop).
- addrpo and mpPtr are as at item 5 (`I5.md` §3.5) and item 6 (`I6.md` §4).  The 18 catalogue lines are unchanged
  too: LB, MP, SB `file=Sometimes row=Sometimes herd=Sometimes`, the other 15 `file=Never row=Never herd=Never`,
  `same=true` on all 18.
- The output format is `row=stop-reachable(trap)`, not the design's `row=INTR:stop-reachable(trap)`: the `rows` mode
  prints the `why` without the `INTR:` prefix (as addrpo's line).  A deviation of the design's text only.

The driver is in no theorem's cone; `tools/ci/reports.sh --weak` builds it for the dead-code walk (§6).

## 5. What the statement says, and what it does not

- **Both harts (since 2026-12-10).**  `O_mpCheck` reads `T h` for every `h < 2`, i.e. every hart of mpCheck.  Until
  the owner's request it read `T 1` only (hart 0 was not constrained; ROW review, finding 1); Q2 (c) was then taken:
  hart 0 re-proved over `ΨN` (§11).
- **The trap window.**  The model's M-mode `trap_handler` writes `mcause` twice, `mstatus` three times, `mtval`, then
  `mepc` (model/Lean_RV64D/LeanRV64D/SysControl.lean:770-780); `mcause` and `mtval` are untracked (`LSilent`), so the
  stream shows `LRegW 39` three times, then `LRegW 34` (as `Spec.rsFault`).  A run that stops between the `mstatus`
  writes and the `mepc` write is outside the trap disjunct.  This does not weaken the universal statement (ARGUED, not
  proved; ROW review, finding 3): such a run extends, by the trapping hart's own register-write steps (they need no memory), to a
  valid run that writes `mepc`, which the theorem forbids, or else it is stuck at a Sail error, which `NoHavoc`
  forbids.  At `mpCheckBad` the fetch disjunct holds before the trap starts.  From M-mode every trap of either hart
  is taken in M-mode (the delegation target is Machine), so every trap writes `mepc` (`eregNum .mepc = some (wcsr MEPC)`,
  `wcsr MEPC = 34`: checked by `rfl`/`decide` on the VM by the reviewer).
- **The check, not MP.**  That the reader never sees the flag set with different data is `mpFF_forbidden`'s statement
  for the same reader prefix; a run that reads `y = 1, x = 0` and stops before the `bne` completes is neither
  `O_mpCheck` nor an escape.  `mpCheck_forbidden` is about the check (critique I2).
- **The pass path is witnessed, the fail path is not.**  `mpCheck_mach`'s statement (a valid run in which every hart
  reached its end) would also be met by a run on the flag-0 path (`beq` taken), so it does not show that the `bne`
  comparison is ever made with the flag set; the flag-set values appear only inside `mpCheck_exec`'s proof term.  The kernel checks the
  branch targets (`mpCheck_asm`), the run-level proof depends on `y` being the flag (`mpc_core`), and the runner's
  positive control shows the bad branch reachable where RVWMO allows it (§4).  A witness naming hart 1's observed
  values is a follow-up (§10).  (ROW review, finding 2.)
- **The decoder.**  The outcome tests the fetch's base address (`fetchAt`) and the `mepc` write, never what the word
  `0` decodes to.
- As every verdict: M-mode programs (the boot pins), VALID runs (HAVOC-PROM open, `I1.md` Q1), every reservation
  policy.

## 6. Acceptance (exact lines)

At this change (`tmqzzwppxlos`, on ROW `nkqnxquw`), lane18's VM tree (seeded at H7):

- `tools/gcp/vb.sh /home/bsdinis/dev/xv6iris-lane18 Weak Weak.Litmus.Runner` (before the docs edits):
  `Build completed successfully (485 jobs).` / `VB EXIT 0` (`Built Weak.Litmus.Runner (3.1s)`, `Built
  Weak.Litmus.Proof.MpCheck (2.0s)`, `Built Weak.Litmus.MessagePassing (1.8s)`): the driver typechecks with the two
  rows.
- After the docs edits (MessagePassing's header is a docstring, so `Weak.Litmus.MessagePassing` and the root rebuild),
  the same command: `Build completed successfully (485 jobs).` / `VB EXIT 0` (`Built Weak.Litmus.MessagePassing
  (1.7s)`, `Built Weak (530ms)`); no warning from a new or edited file.
- `tools/ci/lint.sh`: `layering: ok` / `lint: ok (3026 files; sorry, axiom, native, trust, options, drift, stage)` /
  `delgrep: 116 files, 466 tokens, 0 code hit(s)` / `toolchain-check: ok (leanprover/lean4:v4.32.2)` / `roots: ok (15
  Xv6/MachCSL top theorems, the audited ones)` / `roots: ok (157 Weak top theorems, the audited ones)` / `roots: ok
  (only Weak.Emit.riscvStepP_opaque reaches LeanRV64D.Functions.xv6_resv_matches)` / `roots: 87 verdict roots checked
  for the reservation-policy binder` / `lint.sh: all lints passed`.
- `tools/ci/audit.sh --weak` (VM): `AUDIT EXIT 0`; `20011 declarations of MachCSL/Xv6/Weak (as imported) looked up: 0
  depend on sorryAx; 548 bv_decide certificates are declared in the tree. No declaration uses an axiom outside the
  baseline kinds.`
- `tools/ci/reports.sh --weak` (VM; it builds the runner, whose `main` is an entry point): `REPORTS EXIT 0`; `79
  unreached … (cone of the top theorems: 10817 constants)`, the 79 of item 4's head (`I4.md`: 77 `named-live`, 2
  frozen rfl-simp); none from MpCheck, LeafN, Escape, Walk/Ctrl or LitmusCheck (`dead.tsv`: 0 matching lines); no stale
  allowlist row.

At ROW (`nkqnxquw`, lane17's VM tree; its description), the proof's acceptance: `vb.sh … Weak` `Build completed
successfully (484 jobs). VB EXIT 0`; `tools/ci/lint.sh` all lints passed (`roots: ok (157 Weak top theorems, the
audited ones)`, `roots: 87 verdict roots checked for the reservation-policy binder`, `delgrep: 116 files, 466 tokens, 0
code hit(s)`); `tools/ci/audit.sh --weak` `AUDIT EXIT 0`, 20011 declarations, 0 depend on `sorryAx`;
`tools/ci/cone_weak.sh` `PASS`; `tools/ci/reports.sh --weak` `REPORTS EXIT 0`, no declaration of MpCheck, LeafN,
Escape, Walk/Ctrl or LitmusCheck reported dead.  No `sorry`, `admit`, `axiom` or `native_decide` in any new file.

## 7. Deviations from the plan (DESIGN rev 2), by lane

None changes a trusted statement; the two forced changes to frozen statements (CTRL) do not change how a caller uses
them.

- **LEAFN.**  No frozen statement changed (`ΨN`, `nsl_at`, `pfxL_labs_pfx`, `wp_KN`, `wp_KqN`, `wp_KldN` verbatim,
  checked by script).  The leaves' exact shapes, which §2.3 gave only as a table, were fixed by the lane: the `nsl`
  conjunct comes right after the `memEvS` conjunct in each continuation; `wp_lwN` takes two obligations, `hob0`
  (prefixes of `[LIFetch …, LCtrl []]`) and `hob1` (`wp_KldN`'s); `wp_spinPN`'s closure is at `paZ (BitVec.ofNat 64
  (P.endPC h))`.  Five in-file helpers (`pfxL_fetch`, `memEvS_instr`, `nsl_instr`, `front_run_at`, `cls_cut_nsl`),
  because Rules' `cls_cut`/`front_run` do not export the fetch answer or the non-silent labels.  A usability note:
  `wp_spinN`/`wp_spinPN` need `(R := …)` (and `(F := …)` for `wp_spinN`) when the closure is a lambda.
- **CTRL.**  Two frozen statements changed, forced (the design text does not elaborate): `validRun_store_msg`'s
  implicit binders `{as vs}` are `{asrc vsrc}` (`as` is a keyword); `noHavocRun_ofS`'s `hT` binds `(h : Nat) (s :
  Emit.HState)` (as `noHavocRun_of`'s does; with `∀ h s` the `GetElem?` instance is stuck).  Ten in-file helpers
  (`cohRaise_vcap/_regv/_ldv`, `loadRunV_vcap/_regv/_ldv`, `loadBytes_ge`, `srcsView_ge`, `solo_ldv_mono`,
  `solo_regv_keep`).  `memStep_load_facts` needs the forward bank empty and at least one answered byte.
- **PROG.**  The module header follows LitmusTrap's style ("Weak/Program: …"); `mpCheck_mach`'s docstring says "the
  promise machine" where the design says "machine v2" (item 7's vocabulary); the roots group comment names the program
  and proof files, and the header exception is rewrapped.  Every definition and theorem is verbatim §1.1 / §1.5.
- **ROW.**  No `writerFF_h0`: hart 0 is the existing generic `Litmus.Hart.hartWW` at mpCheck (as mpFFrr's hart 0); its
  `qWW` is mpFF's `R0` by definitional equality, so `mpc_h0` is one term with the design's statement, and the design's
  follow-up "make `mp_h0` an instance of `writerFF_h0`" is moot.  (Superseded by §11: `mpc_h0` is now `hartWW`'s
  proof redone over `ΨN txt Q0C`; `Hart.hartWW` itself is untouched.)  Both `mpc_reader` (the design's statement: the five
  cuts) and `mpc_reader_cut` (R13's fallback form: the machine half) exist and are used; `mpc_reader_cut`'s `hcut` is
  right-nested.  Helpers beyond §2.9's list, all used: `okL`, `ok_regW`, `ok_tick`, `ok_lw`, `ok_fence`, `ok_br`,
  `ok_jal`, `ok_ins`, `pfx_cons`, `RC_q`, `RC_ld`, `offJ8` (hart 1's obligations); `segB`, `segB_nw`, `segB_ne7`,
  `segB_tick`, `nsl_atK`, `nsl_atKK` (cuts behind the ticks' label lists, which do not compute while the tick bits
  are unknown); `tsMax_lt`, `bytes_le`, `byte_src`.  `badPfx` writes the fence part `(LCtrl [] :: fenceLs 2#4 3#4) ++
  tickL a.k1`, the leaf's parentheses (the same list).  `ldVal4_obs` needs no `bv_decide`.  `mpCheck_forbidden`'s
  docstring says "the promise machine" (item 7's vocabulary); `O_mpCheck`'s is §1.3's word for word.
- **DOCS.**  The runner's output format (§4).  The README lists the new files in their layers (Program, Walk, Logic,
  Litmus), beyond §3.7's three places.

## 8. The plan's critique dispositions (DESIGN rev 2 §7)

Rev 2 answered `critique-0.md` (soundness, I) and `critique-1.md` (feasibility, C): 16 issues, each re-verified against
item 4's head, all accepted (three with a refinement).  Where each landed:

| # | Issue | Disposition (rev 2) | In the tree |
|---|---|---|---|
| 1 (I1) | `O` narrower than "no illegal instruction is hit"; "no trap is visible" was false | ACCEPTED: `O_mpCheck` gets the `mepc` disjunct (`noTrapL`, `QC`, `RC_step`, `QC_noBad` updated); refinement: the `mstatus`→`mepc` window stated; rev 1's fetch-only outcome kept as R14's fallback | the default landed (the fallback was not needed); the window: §5 |
| 2 (I2) | the verdict's docstring overclaimed MP | ACCEPTED: "hart 1's check never fails"; MP's claim attributed to `mpFF_forbidden` | `mpCheck_forbidden`'s docstring |
| 3 (I3) | what executes at `mpCheckBad` is `C_ILLEGAL` (one 4-byte fetch under Ziccif) | ACCEPTED (docs only) | `mpCheck`'s docstring, §1.1 |
| 4 (I4) | rev 1's counter-run was refuted by the fence; "x5 AND x7 needed" was false | ACCEPTED: §3.3's `m2` run; refinement: ONE cut at `x7` (the `ldPre ≤ wLdv` conjunct of `memStep_load_facts`, one `solo_ctrl_ldv`, five cuts) | `mpc_reader`/`mpc_reader_cut` |
| 5 (I5) | no positive control | ACCEPTED: `mpCheckNoF` (+ `_wf`, `_asm`) and the two runner rows | §1.1, §4: the control fires |
| 6 (I6) | the trusted text should say "hart 1" | ACCEPTED: `O_mpCheck`'s and `mpCheck_forbidden`'s docstrings and the README name hart 1; "every hart" stays Q2 (c) | §1.2, §5, README's trusted list; since §11 they name both harts (Q2 (c) taken) |
| 7 (C1, major) | `wp_KN` cannot be built over a `wp_bnd`-shaped `wp_bndN` (its premise is unavailable where `WObl` is built) | ACCEPTED: `wp_KN` takes the boundary inline through `wpH_lift`; `wp_bndN` dropped; client statements unchanged | `Logic/LeafN.lean` (`wp_KN`), no `wp_bndN` |
| 8 (C2) | `![…]` is Mathlib notation (no Mathlib here) | ACCEPTED: `BadAns` has plain fields | `BadAns` |
| 9 (C3) | `badPfx` must be spelled as the leaves emit the labels | ACCEPTED; refinement: the load ADDRESS is `yC`/`xC` (rewritten once at the leaf) | `badPfx` |
| 10 (C4) | the solo lemmas fixed `none` where the cut leaves `o` unknown | ACCEPTED: any `o`, proved `none` inside by `cases` on the arm | `solo_ctrl_ldv`, `solo_fence_r` |
| 11 (C5) | R3 (promise steps in the solo run) is moot | ACCEPTED: R3 deleted | — |
| 12 (C6) | `writerFF_h0`'s docstring misdescribed `mp_h0` | ACCEPTED: the route named | superseded: `Hart.hartWW` (§7 ROW) |
| 13 (C7) | `mpc_reader`'s side conditions need a segment lemma | ACCEPTED: `nsl_all` in Walk/Ctrl | `Walk.nsl_all` |
| 14 (C10) | `mpc_reader` is the long pole | ACCEPTED: fallback `mpc_reader_cut` stated | both exist (§7 ROW) |
| 15 (C8) | a stronger outcome (hart 1 fetches only its legal words) costs the same | ACCEPTED as an OPTION, Q2 (b); default unchanged | §9 Q2 |
| 16 (C9) | citations | ACCEPTED: corrected | — |

The reviews of the lanes added these (none changed a statement): CTRL review, the two forced statement changes
(above; ROW copied the statements from the files, not the design) and an optional cleanup (the ten helpers could be
private or move to `PromiseMach/ViewKit`; §10); LEAFN review, the leaves' shapes were fixed by the lane (ROW coded
against `LeafN.lean`), the `(R := …)` usability note, and `front_run_at`/`cls_cut_nsl` as a third copy of the
front-of-class reasoning (§10); ROW review, four minor findings, all for DOCS: hart 1 only (§5; resolved by §11), the positive control
not yet landed (landed: §4), the trap window (§5), the trusted inventory (README's trusted list, MessagePassing's
header: landed).

## 9. The owner's questions: PROVISIONAL decisions (punted 2026-12-10, open for owner review)

The plan's eleven questions were punted: the work went ahead on each SAFE DEFAULT below.  Every line is open for
review; the cost of a different ruling is given.

| # | Question | Context | Provisional default (applied) | Other choice, its cost |
|---|---|---|---|---|
| Q1 | Layout (D1) | the literal sketch `done: j done; bad: ILLEGAL 0` makes `endPC 1` unreachable, so the non-vacuity witness (`ranL`) is FALSE | `j done` over `bad`; `done` = the appended `j .` | `beq x5,x0,done; beq x5,x7,done; ILLEGAL 0; done:` (one instruction fewer): the program, its kernel checks, `mpCheck_exec` and `mpc_h1`/`badPfx` redone |
| Q2 | What "no illegal instruction is hit" means | a trap entry IS visible on the stream (`LRegW 34`, the `mepc` write); hart 0 is straight-line code | HART 1 never fetches its `ILLEGAL 0` word AND enters no trap of any cause (`O_mpCheck`); the trusted text says "hart 1".  ANSWERED 2026-12-10 by the owner's request: (c), every hart (§11) | (a) narrower: rev 1's fetch-only outcome (R14's fallback; not needed); (b) stronger at the same cost: hart 1 fetches ONLY its 7 legal code words (`O_mpCheckL` with `legalPC`, one `QC` conjunct; a new trusted outcome); (c) every hart: hart 0 re-proved over `ΨN`, about +150 lines |
| Q3 | No spec-level `mpCheck_rvwmo` | the bad branch's trap path is outside every scope cover (§3.7) | OUT; the runner's hand row is the spec-side evidence (§4) | a trap-path cover: item 6a's kit (K1-K5 of `I6.md` §10) and an `aStep` trap arm |
| Q4 | The proof route differs from the one described to the owner (D2, D3) | own-message is insufficient (§3.3) | rule 11 + raw adequacy + `ΨN`; no own-message lemma; nothing in the statement changes | — (no known alternative proves it) |
| Q5 | `ΨN` as new parallel leaves | generalising the ΨR rules rebuilds every row | new leaves (`Logic/LeafN`), no rebuild | generalise `Logic.Rules`/`Leaf` now, so `ΨR` is a `ΨN` instance: every row rebuilt, the baseline churned (§10) |
| Q6 | Hart 0 | the plan: a new generic `writerFF_h0`, `mp_h0` untouched | applied BETTER than planned: the existing generic `Hart.hartWW` (no new hart proof); `mp_h0` untouched.  Superseded 2026-12-10 (§11): hart 0 re-proved over `ΨN` (`mpc_h0` at `Q0C`, `hartWW`'s proof with `wp_swN`); `Hart.hartWW` and `mp_h0` untouched | copy `mp_h0` at mpCheck (about 60 lines) |
| Q7 | Generic helpers | mpPtr (after 6a) and addrpo's `NoHavoc` will want them | `Weak/Walk/Ctrl.lean` and `Weak/Logic/Escape.lean` as reusable files | row-local in `Proof/MpCheck.lean` |
| Q8 | Program module | appending to `Program/Litmus.lean` rebuilds everything above it | a leaf `Weak/Program/LitmusCheck.lean` (the LitmusTrap pattern) | append to `Litmus.lean`: a full Weak rebuild |
| Q9 | Runner hand rows | the control is driver-only (kernel-checked for `wf` and its branch targets, named by no theorem) | both rows, run (§4): mpCheck `Always` with an unreachable trap stop, mpCheckNoF `stop-reachable(trap)` | no runner rows (then nothing shows the bad branch reachable) |
| Q10 | The fallback `mpCheck_forbidden_valid` (outcome half only) | only if `NoHavoc` could not be had | not added: `NoHavoc` is proved (`noHavocRun_ofS`) | — |
| Q11 | Name and record | — | `mpCheck` (`mpCheckNoF`, `mpCheckBad`), this file `notes/progress/mpCheck.md` | another name: the program, the row, the roots, the baseline and the runner row renamed |

## 10. Follow-ups that mpCheck leaves (not done)

1. **A spec-level `mpCheck_rvwmo`** (and `mpCheck_eraseInv`): needs a trap-path cover (§3.7; Q3), with item 6a's kit.
2. **Every hart in the outcome** (Q2 (c)): DONE 2026-12-10 at the owner's request (§11).  Q2 (b)'s stronger outcome
   (a hart fetches ONLY its legal words) stays open.
3. **A witness that names the observed values**: a non-vacuity statement with hart 1's flag and data (both 1), so the
   flag-set comparison is in a statement, not only in `mpCheck_exec`'s proof term (ROW review, finding 2).
4. **`ΨR` as a `ΨN` instance** (Q5): generalise `Logic.Rules`/`Leaf` in place; then LeafN's `cls_cut_nsl` and
   `front_run_at` collapse into Rules' `cls_cut`/`front_run` (LEAFN review: a third copy of the front-of-class
   reasoning).  Rebuilds every row.
5. **Ctrl's helpers** (CTRL review, optional): the ten in-file helpers are public in `Weak.Walk` though they describe
   promise-machine objects; they could be private or move to `PromiseMach/ViewKit` (`loadBytes_ge` partly repeats
   `Logic.loadBytes_ldv` and `PromiseMach.loadBytes_vrOld_pre`).
6. **The escape helpers' next users**: mpPtr (item 6a) and addrpo's `NoHavoc` (`frozen_below`, `noHavocRun_ofS`).

## 11. Hart 0 covered (2026-12-10, the owner's request)

2026-12-10: hart 0 covered at the owner's request.  The owner, verbatim: "cover hart 0 as well" / "show that hart 0
never traps".  Q2 (c) taken (§9): `mpCheck_forbidden` now says that NO HART, hart 0 (the writer) or hart 1 (the
checking reader), fetches the illegal instruction at `Lit.mpCheckBad` or writes `mepc` (enters a trap).  The root
statement `theorem mpCheck_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.mpCheck O_mpCheck`
is unchanged; only its trusted outcome is wider, and every hart-1 claim is kept (`h = 1` is one case).

**The trusted text changed** (`Weak/Litmus/Proof/MpCheck.lean`; also in the IMPL change's description):

```lean
-- OLD
def O_mpCheck (T : Nat → List PromiseMach.PLabel) (_B : Nat → Nat) : Prop :=
  ∃ l ∈ T 1, Complete.fetchAt (Program.Lit.mpCheckBad : Int) l = true ∨
    ∃ s, l = .LRegW (PromiseMach.wcsr PromiseMach.MEPC) s
-- NEW
def O_mpCheck (T : Nat → List PromiseMach.PLabel) (_B : Nat → Nat) : Prop :=
  ∃ h, h < 2 ∧ ∃ l ∈ T h, Complete.fetchAt (Program.Lit.mpCheckBad : Int) l = true ∨
    ∃ s, l = .LRegW (PromiseMach.wcsr PromiseMach.MEPC) s
```

Its docstring says "about BOTH harts, 0 and 1"; `mpCheck_forbidden`'s says "NO HART (hart 0, the writer, or hart 1,
the checking reader) reaches (fetches) the illegal instruction at `Lit.mpCheckBad` or enters a trap (`O_mpCheck`); in
particular HART 1's CHECK NEVER FAILS"; MessagePassing's module header says the same.  mpCheck has two harts, so
`h < 2` is every hart (`QsC h` for `h ≥ 2` is the empty trace).

**The chain** (lane3, on `ztoykktwlnok`, the owner's item-8 answers; linear, no merge commit):

| Change | Lane | What |
|---|---|---|
| `psrulzymzoyn` | IMPL | `Weak/Logic/LeafN.lean`: the store rule `wp_KstN` (`wp_Kst` over `wp_KN`, cut by `cls_cut_nsl`) and the leaf `wp_swN` (`wp_sw`'s, over `wp_KstN` at `store_class`, `n := 4`; mirrors `wp_lwN`).  `Weak/Litmus/Proof/MpCheck.lean`: `O_mpCheck` widened; hart 0's invariant `Q0C`; `QsC 0`; helpers `R0_off`, `ok_st`, `Q0C_step`; `mpc_h0` re-proved over `ΨN`; `QC_noBad` takes the label half only.  `Weak/Litmus/MessagePassing.lean`: `mpCheck_forbidden`'s proof and docstring, the header's mpCheck item |
| `wvlnuzrquxtx` | DOCS | this section; §1, §3, §5, §7-§10 brought up to date; README, U-final, HANDOFF; `Program/LitmusCheck`'s `mpCheck` docstring (a comment) |

**The proof route** (the same adequacy call; nothing at the run level changed but the two projections):

1. `wp_KstN` is `wp_Kst` built over `wp_KN` with the `cls_cut_nsl` cut (`hob0` over prefixes of the front `[LIFetch …,
   LCtrl []]`, `hob1` with the store entry and a prefix of the tick's labels); `wp_swN` instantiates it.
2. Hart 0's invariant is `Q0C ev ls := R0 ev ∧ ∀ l ∈ ls, fetchAt badA l = false ∧ noTrapL l = true` (mpFF's writer
   invariant `R0`, which is `Hart.qWW` at mpCheck, plus hart 1's label half).  `mpc_h0` is `Hart.hartWW`'s proof
   redone with `wp_swN` / `wp_fenceN` / `wp_swN` / `wp_spinPN`; each obligation is `Q0C_step`, which pairs the old
   `qWW` step with the label facts `ok_ins` / `ok_st` / `ok_fence` / `ok_jal`.  `Hart.hartWW` and `mp_h0` are
   untouched (`hartWW` stays live through mpFFrr, isa2F, w22F).
3. `QsC 0 := Q0C (memEvS τ) (nsl τ)`, so the RAW `sail_adequacy` call at `guarded txt (EsC ∨ QsC)` is unchanged, and
   hart 0's `wp_iff` too.
4. Escape branch: `mpc_noEsc` takes `.1` (`R0`) of hart 0's invariant; `mpc_hart0`'s `frozen_below` still runs at
   `Q0 := R0 ∘ memEvS`, with the text-off fact `R0_off` (`QsC_off`'s old hart-0 arm).
5. No-escape branch: `unguard_of` gives `QsC h` of each whole trace, and `O_mpCheck` is refuted at `h = 0` (`Q0C`'s
   label half) and at `h = 1` (`QC`'s) by the same `QC_noBad`.

Hart 0 is straight-line code that ends at `j .`, so no new run-level reasoning was needed: each leaf's labels pass
`okL` (`ok_ins`, `ok_st`, `ok_fence`, `ok_jal`): its fetches are at `codeBase 0 + 0, 4, 8, 12`, not `mpCheckBad`
(hart 1's index 6), and none is an `LRegW 34`.

**What still holds from §5**: the trap window (now for either hart: a run stopped between a trap entry's `mstatus` and
`mepc` writes extends by that hart's own register writes), the check-not-MP note, the pass-path-only witness, the
decoder note.  Not done: Q2 (b) (a hart fetches ONLY its legal words), `mpCheck_rvwmo` (§10).

**Acceptance** (lane3's VM tree, IMPL change; its description has the lines): `vb.sh … Weak.Litmus.MessagePassing`
`Build completed successfully (470 jobs).` / `VB EXIT 0`; `vb.sh … Weak` `Build completed successfully (484 jobs).` /
`VB EXIT 0`; `tools/ci/lint.sh` `lint.sh: all lints passed` (`roots: ok (157 Weak top theorems, the audited ones)`,
`roots: 87 verdict roots checked for the reservation-policy binder`, `delgrep: 116 files, 466 tokens, 0 code
hit(s)`); `audit.sh --weak` `AUDIT EXIT 0` (20018 declarations, 0 depend on `sorryAx`, 548 certificates; the row
`Weak.Litmus.mpCheck_forbidden | Classical.choice, Quot.sound, propext | 154 | none | LeanRV64D.Functions.xv6_resv_is_valid`,
the baseline unchanged); `cone_weak.sh` `PASS` (`consts=6519`); the runner typechecks.  The roots, the baseline and the
dead-allow list needed no change; no frozen module was touched (I3.md §10); no `sorry`, `admit`, `axiom` or
`native_decide`.  DOCS: `tools/ci/lint.sh` all lints passed (the change's description).
