# S-0 progress — `mpFF` end to end on Sail ([OWN.P20], [OWN.P21]; brief `~/dev/weak-orch/promising/SailS0_prompt.txt`)

## Status (top, 2026-11-19): RUN 2 DONE, GREEN — `sail_mpFF` PROVED (Weak/Prom/SailS0Mp.lean:537), no premise; no kill fires. See "Run 2 (Ziccid)" below.

## Run 1 status: GREEN, STOPPED — KILL "fetch-doom rule unprovable" FIRES (2026-11-18)

The target `sail_mpFF` as briefed is FALSE in machine v2: the assembled `mpFF` has a VALID run (all promises
fulfilled) in which hart 1's flag load returns 1 and its data load returns 0.  Cause: machine v2's fetch arm admits
OUT-OF-THIN-AIR INSTRUCTION FETCH — a hart may fetch the bytes of a message it (or another hart) has only PROMISED,
execute them, and fulfil that promise later in a computation steered by the fetched code.  So no fetch rule of the
form "a fetch returns the image's bytes, or the run is invalid (doom)" can be proved, and the frozen-text doom of
SailScope §1 L3 (b) is unsound for doomed continuations.  Stopped before building the walker, the emission lemmas
and the target (nothing to measure for them; see "What was not built").

Build: `lake build Weak.Prom.SailS0Fetch` and `lake build Weak.Prom.SailS0Check` green.
`#print axioms Weak.Prom.SailS0.fetch_own_then_fulfil`: propext, Classical.choice, Quot.sound.
No sorry/axiom/native_decide/opaque/implemented_by.  New files only; no existing file edited; no root edit.

## Kills
* R1 (quiet platform): PASS by inspection, no premise beyond the boot state.  Boot of hart 0 (`bootX 0`,
  SailS0Check.lean:26): `mstatus = 0x0000000a00000000` (MIE = 0), `mie = 0`, privilege M.  `getPendingSet`
  (model SysControl.lean:690–717) at priv M gives `mIE = (MIE = 1)`, `sIE = false`, so `dispatchInterrupt` returns
  `none` for EVERY `mip`; `tick_clock`/`clint_dispatch` (Platform.lean:550, :381) write only `mcycle`/`mtime`/`mip`;
  no mpFF class writes `mstatus`/`mie`/`cur_privilege`.  Not proved in Lean (stopped first).
* R2 (class lemma size/time): NOT MEASURED (walker not built).
* R7 (target ≤ 2× `mp_verdict` + `lit_mpFF` = 2 × 43 lines, CoreLitMP.lean:98–140): NOT APPLICABLE (target false).
* FETCH-DOOM: FIRES (below).

## The finding (Lean: Weak/Prom/SailS0Fetch.lean)
* `memStep.fetch` (Machine.lean:696–703) admits any byte of the CURRENT log above the FENCE.I floor `wIfl`
  (`fetchByteOk`), including outstanding promises (also the fetching hart's own); it orders nothing after the fetch
  except the current instruction's own accesses (`wIfv`, PA-1f), which `memStep.instr` resets at the next `LInstr`;
  register writes and control labels carry only SYNTACTIC sources (Emit.lean `regSrcs`, `depsCtrl`), never the fetch
  view.  Data loads cannot do this (a read raises `coh`, so a later own write of the same message fails COH); a fetch
  moves no `coh`.
* `fetch_own_then_fulfil` (SailS0Fetch.lean:73): from `psInit`, a hart holding the outstanding promise `t` of a plain
  write `m` fetches `m`'s bytes from `t`, retires (`LInstr`), and fulfils `t` with a plain store in a later
  instruction (EXT `stPreA … < t` and COH hold).  The `example` at :95 instantiates it at mpFF's first text word
  `0x80400000` with `addi x5,x5,1`.

## The counterexample run (assembled mpFF, 2 active harts; harts 2–7 never step)
Text (SailS0Check.lean:21–25): H0 at `0x80400000`: `0x00532023` sw x5,0(x6); `0x0110000f` fence w,w; `0x0053a023`
sw x5,0(x7); `0x0000006f` j . (end idiom at `0x8040000c`; `asmInstr (.jmp _)` rejects a non-forward target, so it is
encoded directly).  H1 at `0x80410000`: `0x00032283` lw x5,0(x6); `0x0230000f` fence r,rw; `0x00042383` lw x7,0(x8);
j .  Registers: H0 x5=1, x6=0x80001000 (x), x7=0x80002000 (y); H1 x6=y, x8=x — set directly, no `li`.
1. H0 promises six TEXT messages (timestamps 1–6, this order): N0 = (A0, nop 0x13), P5 = (A0, `addi x5,x5,1`
   0x00128293), N1 = (A0+4, nop), P6 = (A0+4, `addi x6,x6,4` 0x00430313), N2 = (A0+8, nop), J = (A0+12,
   `jal x0,-12` 0xFF5FF06F); A0 = 0x80400000.
2. Pass 1: H0 fetches N0 at A0 (nop), the image fence (vwOld = 0 ⇒ vwNew stays 0), the image `sw x5,0(x7)`: y := 1
   (promise + fulfil, ts 7), then J at A0+12 (back to A0).
3. H1 runs its real text: `lw y` reads ts 7 (value 1); `fence r,rw` (vrNew = 7); `lw x` reads the image 0 — nobody
   ever writes x.  Outcome x5 = 1, x7 = 0 (the forbidden one).
4. H0 loops A0 → A0+12 → A0, each fetch choosing image or message (no FENCE.I, `wIfl = 0`): slot 0 ∈ {N0, P5, image
   sw x5,0(x6)}, slot 1 ∈ {N1, P6} (never the image fence again), slot 2 = N2, slot 3 = J.  P6 moves x6 to A0, A0+4,
   A0+8, A0+12; P5 moves x5's low 32 bits (mod 2^32) to each message's word; at each point the image `sw x5,0(x6)`
   fulfils N0, P5, N1, P6, N2, J in timestamp order (COH per address).  EXT: H0 never loads, so every register view,
   `vcap` and `vwNew` stay 0 and every pre-view is 0 < ts.  ~10^10 instructions, finite; then no promise is left.
The MachSail explorer (4,068 tests) cannot see such runs: its fetch domain is the least fixed point of what its trees
write from the image, and a hart stops at its code end.  `lit_*` theorems (`litStep`, no fetch) are unaffected.

## Owner question (blocks S-0..S-4 of the Sail direction)
Every FORBIDDEN verdict over `pstepV2` is false as the machine stands (a hart that can loop through its text, or any
of the 6 spare harts of `adequacyS`, can run thin-air code).  Options, RVWMO-first: the text is silent on fetch
ordering beyond Zifencei PA-1f ("an instruction fetch is always ordered before any explicit memory accesses that
instruction gives rise to", zifencei.adoc:107–108) and PA-0 (fetched values are values the location held).
* (A) FETCH DEPENDENCY: an instruction's register writes and its control label also carry its fetch view (the
  fetched word determines every effect).  Kills single- and multi-hart cycles (a hart's later stores are above every
  message it fetched; a cycle of authors would need strictly decreasing timestamps).  Reading: FAITHFUL in spirit
  (physical causality), not stated by the text.  The fetch rule then needs a minimal-witness doom (+0.5–1k, est.).
* (B) a fetch reads only the image or FULFILLED messages: STRONGER (loses LB through code: a fetch of an independent
  store promised by another hart), but makes the frozen-text rule trivial (no doom: fetched `t ≥ 1` is shot,
  contradicting the frozen `pend t`); needs a configuration-level premise (memStep sees one agent's promises only).
* (C) keep the machine and state Sail headlines under a visible run premise "no fetch returns a non-image byte":
  weakens every headline.

## What was not built (stopped at the kill)
Trace-recording walker + bridge, emission lemmas (sw/sd, lw/ld, fence, jal x0, li classes), fetch rule, RAM leaves,
target, cone.  Measurements requested in (7) do not exist.

## Measurements
| item | lines | time |
|---|---|---|
| SailS0Fetch.lean (finding, `fetch_own_then_fulfil`) | 106 | elaboration 0.3 s |
| SailS0Check.lean (`#eval`: binary, boot facts) | 31 | 0.7 s (closure 401 jobs, cached) |
| total new | 137 | |

## Increment log
1. SailS0Fetch.lean — `tvsAt`, `memByte_msg`, `fetch_msg_ok`, `cohBelow_empty`, `fetch_own_then_fulfil`, example.
2. SailS0Check.lean — `mpLocs`, `endIdiom`, four `#eval`s (assembled words, end PCs, end idiom, boot mstatus/mie/priv).

---

# Run 2 (Ziccid) — brief `~/dev/weak-orch/promising/SailS0b_prompt.txt` (resume; [OWN.P22], [OWN.P23])

## Status (run 2): DONE, GREEN (2026-11-19)
* THE TARGET `sail_mpFF` (Weak/Prom/SailS0Mp.lean:537): ∀ d0 M run, `PF.validRun pstepV2 mpImg d0 mpPs M run` →
  ¬ (run.obsLoad 1 0 = some 1 ∧ run.obsLoad 1 1 = some 0).  `mpPs` = the two harts of the assembled mpFF at their
  power-on file with PC := codeBase h and the test's GPRs; `mpImg` = assembled text, zero elsewhere; any device
  fabric.  NO premise.  `#print axioms`: propext, Classical.choice, Quot.sound (also `frozen`).
* Route: neither `adequacyS`/`wpHP` nor A0's logic.  A DIRECT machine-level proof over A0's machine-half exports
  (CoreRun.lean `validRun_soloD`, `validRun_partition`, `validRun_traceWf`), the run-2 bridge `run_spec`, and
  CoreLitMP.lean's program-agnostic `mp_core`.  Why not `adequacyS`: it fixes 8 harts (`psOf` over `cpus`), so the
  6 spare harts would need a `wpLoopP` from code that is not in the image; and the RAM leaves over `wpHP`/`swpP`
  (S5b-lite, 1.5–3k est.) do not fit the 3.5k budget.  The RAM leaves are stated at machine level instead
  (SailS0Solo.lean; `ld_leaf`, store/fence at their use sites).
* "No Sail error node reached": every solo-run step of either hart lies inside a SUCCESSFUL walk (`run_spec`; `wk`
  is `none` at `.error`), so no error node is reachable; nothing is vacuous (no `wpHP_error`).
* Hygiene: no sorry/axiom/native_decide/opaque/implemented_by; new files only; no existing file edited; no root
  edit.  Scratch: SailS0Probe.lean (green, replayed), SailS0ProbeE.lean (the free-variable stall experiment,
  NOT built — it is the >400 s measurement; nothing imports it).

## Kills (run 2)
* R1 quiet platform: PASS, no premise.  The pins `pinAt` (SailS0Emit.lean:115) ARE the invariant (mstatus.MIE = 0,
  mie = 0, M-mode, mtimecmp = 0, mip ∈ {0, 0x80}); `boot_pins` (kernel) shows they are the power-on values; every
  emission lemma re-establishes them incl. the tick.
* R2 class lemmas: PASS.  Largest per-position lemma 4 head + 8 tail lines + ~12 lines of dispatch in em0/em1;
  kernel: the four hart-1 LOAD heads 47.7 s, 48.0 s, 86.5 s, 86.9 s (symbolic loaded data); all 44 other checks
  < 0.5 s each (profiler threshold 0.5 s; names of the four inferred: they are the only declarations above it and
  the loads are the only heads with symbolic data).  Whole SailS0Emit: 4 min 42 s (279 s type checking).
* R7: PASS on the brief's measure — `sail_mpFF`'s proof is 58 lines (SailS0Mp.lean:537–594) vs 2 × 43 = 86.  BUT
  the mpFF-specific hart reasoning outside it is NOT reusable kit as written: hart 0 (68 lines), hart 1 (164),
  template classification (88), `runs_wr` (30), frozen-text instantiation (~120): ~470 program-specific lines vs
  `lit_mpFF`'s 43 (+ shared `mp_glue`), i.e. ~10× before an LP-view instruction kit exists.
* FETCH (amended): frozen-text invariant PROVED, no premise (`frozen`, SailS0Mp.lean:485).

## Measurements (run 2)
| item | file | lines | build |
|---|---|---|---|
| walker + bridge | SailS0Walk.lean | 575 | (cached) |
| polymorphic walker, bind, transfer | SailS0WalkX.lean | 423 | (cached) |
| binary, images, pins (= quiet invariant), compose, 48 kernel checks | SailS0Emit.lean | 574 | 4 min 42 s |
| per-position emission lemmas, `Runs`, `run_spec` | SailS0Run.lean | 227 | 2.0 s |
| machine-level RAM leaves (views, fwd, fetch src), template lemmas | SailS0Solo.lean | 260 | 0.8 s |
| classification 88, runs_wr 30, hart 0 68, hart 1 164, frozen text + fetch rule 122, target 58, header/defs 70 | SailS0Mp.lean | 600 | 1.1 s |
| scratch probes | SailS0Probe/ProbeE.lean | 172 | |
| run-2 total new lines | | 2,831 (< 3.5k) | |
* Quiet invariant: the pins (cfgPin/gprPin/pinAt, ~35 lines of Emit) + `boot_pins` (13); no separate proof.
* Fetch rule: `solo_fetch_src` (12) + `fetch_text` (23) + the induction `frozen` (41).
* Per-position emission lemma: head check 4 lines + 4 tail checks 24 lines + 12 lines in em0/em1 ≈ 40 lines.
* VETTING SURFACE of `sail_mpFF` (`lake env lean --run tools/cone/Cone.lean Weak.Prom.SailS0Mp
  Weak.Prom.SailS0.sail_mpFF`): 54,006 lines, 3,320 decls.  Weak.* 1,597 (Machine 705, Emit 361, WeakDeps 294,
  SailS0Mp 65, SailS0Emit 55, WeakEvLang 61, CoreDefs 32, WeakMem 20, rest 4); MachCSL 1,163 (Dev.* 978 — the
  device fabric type `DevStates` in the statement: Virtio 458, Uart 183, Plic 146, DevLang 121, Fabric 41, DevIds
  29 —, Platform 64, ArchReset 35, TsoMem 32, BootRun 25, Lang 16, URunRW 6, Stdpp 7); Vtest 6; Lean core
  Init/Std 7,388; Iris 22; the Sail model (LeanRV64D.* + Sail.*) ≈ 43.8k trusted by name — largest modules
  ZicsrInsts 22,000 (the decode/execute cone), InstsEnd 9,298, PlatformConfig 3,833, ValidateConfig 1,061, Defs 970,
  SysControl 688, Platform 498, Callbacks 398, Mem 370, Vmem 341, SysRegs 336, Step 261, …
Increment log (run 2):
1. Weak/Prom/SailS0Walk.lean (GREEN): trace-recording walker `wk` (+ write list), `wk_frame`, inversions of the RAM
   arms, label-list vocabulary (`Tm.ok`, `okL`, `pfxL`, `nsl`, `fetchOk`), THE BRIDGE `wk_bridge` (any solo run of
   `pstepV2` from a walked state: prefix of the templates, or all of them and the walk's end state).
   Probe (Weak/Prom/SailS0Probe.lean, scratch): kernel walk of a whole `riscvStep false` cycle of mpFF's first
   instruction at the boot file: 0.7 s kernel.
2. Weak/Prom/SailS0WalkX.lean (GREEN): polymorphic walker `wkX` (value, reads-before-write, rest of the answers),
   `wk_eq_wkX`, `wkX_bind`, `wkX_frame`, `wkX_transfer`.  WHY: the kernel walks a whole cycle in 0.7 s at a CLOSED
   file but does not finish (>400 s, measured 5×) as soon as the file contains ONE free variable — even an unread one
   (`(file).set .x9 (rs .x9)`), and even with cheap literal pins: no sharing of intermediate results under a free
   variable.  So a cycle is cut `riscvStep tick = cyHead >>= cyTail tick` (MachCSL `uc_tryStep_eq`): the head is
   walked at a closed REPRESENTATIVE of the pins and transferred; the tail (`tick_pc`, `minstret`, tick) is walked
   at a symbolic file (fast: <0.1 s).
3. Weak/Prom/SailS0Emit.lean (GREEN, 4 min 42 s whole file): binary (`mpCode`, assembler check `mpCode_asm0/1`),
   images `mpText`/`mpImg`, start state `mpRegs h` = power-on file + PC + GPRs (`boot_pins`), boundary pins
   `pinAt` (= the quiet-platform invariant), `em_compose`, 16 head + 32 tail kernel checks.
   (Resume 2026-11-19, after the login expiry: `lake build` of SailS0Walk/WalkX/Emit/Fetch/Check REPLAYED green
   from cache, no rebuild needed.)
4. Weak/Prom/SailS0Run.lean (GREEN after a one-line fix, 2.0 s): `em0`/`em1`/`emH` (the emission lemma of each
   position, every `mt`/tick/stream/file), `ixE_clean`, `Runs` and `run_spec` (EVERY solo run of hart 0/1 from a
   clean boundary agreeing with the pins, whose fetches return the text, is a sequence of complete instructions
   `LInstr :: templates` then a prefix of one).  The previous worker's last edit failed only in `ixE_clean`
   (`decide` cannot synthesize `Decidable (bndClean …)`); fixed to `⟨Or.inl (by decide), …⟩`.
5. Weak/Prom/SailS0Solo.lean (GREEN, 0.8 s): `solo_split`, `solo_at`, `memStep_vle` (vrOld/vwOld/vrNew/vwNew never
   decrease, every arm), `solo_vle`, `memStep_none_fwd`/`solo_fwd`, `memStep_some_wr`, `solo_fetch_src` (the RAM
   fetch leaf under Ziccid), template lemmas `pfxL_all`, `okL_ex`, `mem_nsl`, `nsl_mem`, `loadsOf_nsl`, `pfxL_one`.
6. Weak/Prom/SailS0Mp.lean (GREEN, 1.1 s): `mpPs`, labels/messages, `tm0_cls`/`tm1_cls`, `runs_wr`, hart 0
   `seg0`/`h0_runs`, hart 1 `ld_leaf`/`seg1`/`h1_runs`, `fetch_text`, `frozen`, `mp_full`, THE TARGET `sail_mpFF`.

## Projection S-1…S-4 (from these numbers)
* The emission lemmas here are CLOSED PER PROGRAM POSITION (pc, encoding and address registers pinned; only loaded
  data symbolic), because the kernel walk stalls (>400 s) with any free variable in the file.  Symbolic per-CLASS
  leaves (S-1 as SailScope planned) need a finer cut (transfer per register read, or a decode-level cut) — unproven;
  this is the main risk.  Per position: ~40 lines, <0.5 s (no data) to ~90 s (symbolic load data).
* Per-program hart reasoning by hand is ~10× `lit_*`; an LP-view kit (S-1) must turn `Runs` + the machine leaves
  into instruction rules to bring S-2 near SailScope's 8–14k; without it S-2 (≈40 theorems) projects 25–40k.
* S-3 completeness needs symbolic data in the simulation: the same free-variable issue (hart 1's load heads already
  cost 48–87 s each); S-4 (Mini under (iii)) inherits the 44k-line Sail cone + 1.2k of device types.
