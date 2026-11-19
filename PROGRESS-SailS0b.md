# S-0b progress — ONE symbolic class lemma (`lw`) over Sail ([OWN.P24]; brief `~/dev/weak-orch/promising/SailS0c_prompt.txt`)

## Status (top, 2026-11-19): DONE, GREEN — `lw_class` PROVED (Weak/Prom/SailS0bLwC.lean:81); NO KILL FIRES

* THE LEMMA `lw_class F mt tick la f imm rs1 rd` (SailS0bLwC.lean:81–90): from a boundary whose file `f` agrees with
  the M-mode boot pins `mPin mt` (= SailS0Emit's `cfgPin` + `mip := mipv mt`), with PC 4-aligned and in RAM
  (`0x80000000 ≤ PC`, `PC+4 ≤ 0x88000000`), the image holding `lwEnc imm rs1 rd` at PC, and the address
  `lwA = x[rs1] + sext imm` 4-aligned and in RAM:
  `∃ g W, wk F la f ixNone (riscvStep tick) = some (lwTm (f .PC) (lwA f imm rs1) imm rs1 rd la ++ tickTm tick, g,
  ixL (lwEnc imm rs1 rd), W) ∧ g .PC = f .PC + 4 ∧ g .mip = mipv (mt || tick) ∧ ∀ r ∉ lwW, g r = wrX f rd
  (sext64 (wordOf (la 0) 4)) r`, where `lwTm` = `[LIFetch pc enc, LCtrl [], LLoad (paZ lwA) tvs (dsrcOfNum rs1),
  LRegW rd (DLdRes :: dsrcOfNum rs1) unless rd = x0]` (templates) and `lwW` = PC, nextPC, minstret,
  minstret_increment, mcycle, mtime, mip.  PC, rd, rs1, imm, x[rs1] (hence the address) and the loaded value
  (stream `la`) are all SYMBOLIC.  No other premise.
* `#print axioms lw_class`: propext, Classical.choice, Quot.sound + 19 `bv_decide` certificates
  (`lw_class._native.bv_decide.ax_*` ×16, `lwF_11_0`/`lwF_14_0`/`pageIn` ×1 each) — the audit's allowed,
  counted kind (tools/audit/Audit.lean:28).  No sorry/axiom/native_decide/opaque/implemented_by.
* New files only; no existing file edited; no root edit; no git/jj.

## Kills
* > 1.2k new lines: PASS — 1,018 total (SailS0bWalk 602, SailS0bLw 246, SailS0bLwC 112, probes 58).
* > 5 min elaboration for the lemma: PASS — `lw_class` 168 s whole file build (tactic 160 s: the four case walks
  15.8 / 35.0 / 15.7 / 30.1 s, four `refine`s ~15 s each (defeq of the walk's end file/channel), kernel 1.2 s).
* case split > 32 ways: PASS — widest 32 (the GPR index in `xk_rX`, `xk_wX`, `lw_wrTm`); the lemma itself splits
  4 ways (`mip` × tick).
* premise beyond alignment / RAM range / encoding-at-PC / boot pins: PASS (none).

## Measurements
| piece | file | lines |
|---|---|---|
| walker additions: wkX step lemmas (~130) + stepper (~470, reusing UWalkRun's side-condition engine) | SailS0bWalk | 602 |
| decode half: `lwEnc`, roles, `lw_split`/`lw_isSC`, 21 field lemmas, `regM`, label lemmas | SailS0bLw | ~110 |
| fetch/memory path at M-mode (PMP: no lemma needed; PMA `pmaRam`, CLINT `clintRam`, alignment `accAl`/`alV`/`alP`, page `pageIn`, `ule0`, `updFull`) | SailS0bLw | ~75 |
| GPR leaves `xk_rX`/`xk_wX` (32 cases), `wrX`, `uxaXget_*` | SailS0bLw/Walk | ~60 |
| the lemma: templates, finisher macro, 4 case walks | SailS0bLwC | 112 |
* Walk sizes: 4168 / 4291 / 4168 / 4253 steps per (mip, tick) case (head alone 4119 steps, 8.8 s, kernel 0.5 s;
  M-mode fetch alone 1918 steps, 0.7 s).  maxHeartbeats: the head walk runs under 3,000,000; the lemma is set at
  40,000,000 (not tuned).
* Plugging into SailS0's `Runs` (SailS0Run.lean:184–189): `em1 k` for k ∈ {0, 2} (mpFF's two loads) becomes
  `lw_class mpText mt tick la f 0 6 5` / `… 0 8 7` plus closed side conditions (image word, address = pinned
  x6/x8 + 0 in RAM, alignment: `decide`), the template equation `tm1 k la ++ tickTm tick = lwTm …` (closed
  but for `la`: `rfl`), and `agree (pinAt 1 pc' (mt||tick)) g` from the frame (x6/x8/config untouched, rd = x5/x7
  unpinned), ~20 lines per position; this REPLACES the four load heads (47.7–86.9 s each) and their 8 tails.
  Not refactored (as briefed).

Class chosen: `lw` (the class of mpFF's two load positions; sign-extension 32 → 64).

## Sizing of S-1 (14 classes) from these numbers
* Shared, now paid: the stepper (602), the M-mode load path side facts and GPR leaves (~135).  Shared, still to add:
  `memWrite` step lemma + store path side facts (`mem_write_ea`, write PMA) ~80; a `barrier` step (fences) ~20;
  CSR-capture labels (the `rdLab` capture arm) ~30; a branch/jump target fact (symbolic `nextPC`) ~40.
* Per class: statement + finisher ~60–110 lines (`lw_class` 112 incl. the shared macro), class encoding/fields
  ~30–60 (most of `lw`'s 21 field lemmas turned out unused: only 2 are in the cone), elaboration ~1.5–3 min
  (4 case walks of ~4.2k steps; could halve by walking the head once and the short tail per tick).
* Estimate S-1 ≈ 0.25k shared + 14 × (100–170) ≈ 1.7–2.6k lines, ~25–40 min CI; branch classes (`beq`/`bne` with
  symbolic operands) need the outcome as a case (2 walks) or `+merge`; the widest split stays 32 (register index).
* Risks met and fixed here, to expect again: model terms with Int/lambda-typed widths (`normNat`), and the
  KERNEL "deep recursion" on a `bv_decide` proof over model mask terms (fix: a clean program equation).

## Plan
1. Isolating probe (review §1 item 1): head-only kernel walk (`cyHead`) at a symbolic file `pf P rs`, counters
   unpinned (`SailS0bProbeU.lean`) vs pinned (`SailS0bProbeP.lean`), for the `sw` head (no symbolic data) and the
   `lw` head (symbolic loaded data).
2. `xk_walk` (`SailS0bWalk.lean`): `uwk_run` retargeted at `wkX` (the trace-recording walker), reusing
   `MachCSL.UWalkRun`'s side-condition machinery.
3. The class lemma (`SailS0bLw.lean`).

## Isolating probe (review §1 item 1) — RESULT
Head-only kernel walk (`cyHead`, the cycle minus `tick_pc`/`minstret`/tick) at `pf P rs` (rs a free file, every
register the head reads pinned by `P`):
* counters UNPINNED (`SailS0bProbeU.lean`: `probeU_sw` = mpFF hart 0 position 0, no symbolic data; `probeU_lw` =
  hart 1 position 0, symbolic loaded data): NOT FINISHED in 1500 s (timeout; neither theorem completed).
* counters PINNED too (`SailS0bProbeP.lean`, `cntPin` = + minstret, mcycle, mtime, nextPC, minstret_increment):
  NOT FINISHED in 1500 s.
(both modules built in parallel, same 25-min wall clock.)  Versus run 2: the SAME heads at the closed
representative `rep P` = `pf P zeroRegs`: < 0.5 s (sw) / 48–87 s (lw).  So the kernel stall is NOT caused by the
counters nor by symbolic data alone: ONE free variable in the (unread) file suffices, even for the data-free `sw`
head.  Pinning the counters changes nothing measurable.  (The kernel-only method stays per-position; the symbolic
method below does not use kernel evaluation of the cycle at all.)

## Increment log
1. Probes (U / P): both > 1500 s (above).
2. `SailS0bWalk.lean` (GREEN): `xk_walk`/`xk_run` = `uwk_run` retargeted at `wkX` (reuses UWalkRun's Cfg,
   decideProp/prove/evalTo/simpProp/mkCtx).  Additions found necessary: register reads through `RegFile.set`/`pf`/
   `wrX`; channel normal form; the announce banks the `simp`-normal word; the fetched word (assembled by the
   model's split-access loop: setWidth/updateSubrange over `(fun x y => x*y) 8 1`-typed widths) normalised once
   (`normNat` + two `simp` passes) at the `FetchResult` bind; the decoded instruction's fields normalised at the
   `instruction` bind; a register value from a sub-fact normalised; match discriminants by `simp` then unfolding
   (`bootPMA[2]?`); simp-only lemmas separated from walk facts (a fact like `regM` unifies with anything that
   reduces to `true` and leaked metavariables); optional auxiliary-theorem splitting (`xkAux`, off).
3. `SailS0bLw.lean` (GREEN): encoding `lwEnc`, channel `ixL`, M-mode pins `mPin`, `lw_roles` (the dependency
   decoder on the symbolic word), `lw_split`, label/channel lemmas, 21 field lemmas `lwF_*` (bv_decide), `regM`,
   side facts `accAl`/`alV`/`alP`/`pmaRam`/`clintRam`/`pageIn`, GPR leaves `xk_rX`/`xk_wX` (32 closed cases each:
   the widest split).
5. `SailS0bLwC.lean` (GREEN): `lwTm`, `lw_wrTm`, `wrX_cong`, finisher `lw_fin`, THE LEMMA `lw_class` (4 walks of
   the whole `riscvStep tick`).  Scratch dev files (SailS0bLwH/LwT/Scr) deleted; probes kept (not imported).
4. (dev, deleted) THE WHOLE CYCLE HEAD (`cyHead`: prelude, interrupt dispatch, M-mode fetch at symbolic
   PC, decode of the symbolic word, execute `lw` with symbolic address and answer, write-back, step arm) WALKS:
   4119 steps, 8.75 s walk + 0.5 s kernel.  Kernel pitfall found and fixed: a `bv_decide` proof over the model's
   page-mask term (`ones (n := length addr)`, Int-typed widths) makes the KERNEL hit "deep recursion" (84 s) —
   replaced by the program equation `pageIn` proved on a clean literal form.
