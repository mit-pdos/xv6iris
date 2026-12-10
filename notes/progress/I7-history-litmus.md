# Item 7: the process history of the litmus group
Every comment block of the litmus group's files that carried a process token (a stage, lane, plan or decision reference, review, repository archaeology, before-and-after narration, count of past work: the rules H1-H6 of `notes/progress/I7.md`) at jj change `yxzvxplktzyu`, quoted verbatim before item 7 moved the history out of the code comments; and every other comment block that the move edited (its token list reads "no token hit").  Lines are those at `yxzvxplktzyu` (`jj file show -r yxzvxplktzyu <file>`); names are the pre-item-7 names.  163 blocks in 11 files (generated from histgrep.py's archive, on B).

## Weak/Prom/SailLLb.lean

### Weak/Prom/SailLLb.lean:1-26 (block comment; tokens: `CoreLit`, `CoreLitBase`, `Mini`, `S-2 P4`, `U-base`, `deleted`, `item 1`, `item 2`, `jj`, `lane D1a`, `plan of record rev 2 §`, `uvsxwtovlovs`, `weak-archive`)

```text
/-
Weak/Prom: **THE LB ROWS over Sail, through the one base logic: `sail_lbdd`, `sail_oota42`, `sail_lbCtrls`**
(plan of record rev 2 §1.7, §2 lane D1a; `sail_lbdd` was S-2 P4's, the template Mini's `mini_lit_lbdd`, on the jj
bookmark `weak-archive`; the machine-level argument is the deleted CoreLitBase `lb_side`/CoreLit `lit_lbdd`,
`lit_oota42`, `lit_lbCtrls`, U-base `uvsxwtovlovs`).

Each row is `sail_<row> (Pr) : Prog.SailForbidden Pr Prog.Lit.<prog> O_<row>` (SRow.lean): at every reservation
policy `Pr` (item 2), over every valid run of machine v2 over the Sail emission of the program, the outcome does not
hold of the label streams; and no hart of a valid run is at a Sail error node (`NoHavoc`).
* The programs (SLitmus.lean; the model's own instructions, encoded by `enc`, `x = locX`, `y = locY` physical RAM):
  `Prog.Lit.lbdd` — `lw x5,0(x6); sw x5,0(x8); j .` on both harts, `x6`/`x8` = `x`/`y` and swapped;
  `Prog.Lit.lbCtrls` — `lw x5,0(x6); bne x5,x0,+4; sw x7,0(x8); j .`, the same addresses, `x7 = 1`.
* Every hart proves `qLD` (SailLRowKit: a load, then a store above EVERY byte's source of the load) through the
  generic harts `hartLD` (the data dependency) and `hartLC` (the control dependency) of SailLHart.lean.
* `lb_verdict`: `adeq_row` (`sail_adequacy_textF`, `noCmo`, the exports), then the generalised `lb_core` (any
  non-zero values): a non-zero byte's source is the other hart's store, `s₀ = ts₁ > s₁ = ts₀ > s₀`.
  `sail_lbdd` (both loads 1) and `sail_oota42` (both loads 42; over `Prog.Lit.lbdd`) are its two instances.
* The `NoHavoc` halves (item 1): from the logic, through the same `adeq_row` call (its `NoHavocRun` export, carried
  by `lb_verdict` and `lbdd_nz` into `SailForbidden.intro`): the hart wp is false at an error node unless the hart's
  invariant is already vacuous there, and in a valid run of a row's program no started hart is doomed.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavoc` halves are about
VALID runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question; SRow.lean); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>`
program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLLb.lean:44 (docstring; tokens: `plan §`)

```text
/-- **`O_lbdd`** (plan §1.7): both harts' first loads return 1. -/
```

### Weak/Prom/SailLLb.lean:47 (docstring; tokens: `plan §`)

```text
/-- **`O_oota42`** (plan §1.7, over `Prog.Lit.lbdd`): both harts' first loads return 42 (out of thin air). -/
```

### Weak/Prom/SailLLb.lean:50 (docstring; tokens: `plan §`)

```text
/-- **`O_lbCtrls`** (plan §1.7): both harts' first loads return 1. -/
```

### Weak/Prom/SailLLb.lean:66-68 (docstring; tokens: `CoreLitBase`, `item 1`)

```text
/-- **THE LB VERDICT** of a two-hart program with no initial bytes whose harts prove `RLB` (CoreLitBase `lb_side`
twice, through `lb_core`): not both first loads return non-zero values; and (item 1) no started hart ends at a Sail
error node (`NoHavocRun`, from `adeq_row`). -/
```

### Weak/Prom/SailLLb.lean:100-101 (docstring; tokens: `item 1`)

```text
/-- **LB+data+data for any non-zero values**: over every valid run of `Prog.Lit.lbdd`, not both first loads return
non-zero values; and (item 1) no started hart ends at a Sail error node (`hartLD` on both harts, `lb_verdict`). -/
```

### Weak/Prom/SailLLb.lean:116-120 (docstring; tokens: `S-2 P4`, `lane D1a`, `plan of record rev 2 §`)

```text
/-- **ROW 2, `sail_lbdd`** (VETTED as S-2 P4's verdict; plan of record rev 2 §1.7 `O_lbdd`, lane D1a): LB+data+data is
FORBIDDEN END TO END ON SAIL, through the one base logic: at every reservation policy `Pr`, over every initial device
fabric, every final memory and every valid run of machine v2 over the real Sail emission of `Prog.Lit.lbdd`, not both
harts' first loads return 1; and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement:
M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLLb.lean:125-128 (docstring; tokens: `plan §`)

```text
/-- **ROW 2′, `sail_oota42`** (plan §1.7 `O_oota42`, over `Prog.Lit.lbdd`: a corollary of the generalised `lb_core`): no
value comes out of thin air: at every reservation policy `Pr`, over every valid run of machine v2 over the Sail emission
of `Prog.Lit.lbdd`, not both first loads return 42; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLLb.lean:135-139 (docstring; tokens: `plan §`)

```text
/-- **ROW 4, `sail_lbCtrls`: LB+ctrls is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_lbCtrls`), through the one base
logic: each hart's store is control dependent on its load (`bne x5,x0,+4` to the next instruction either way: the
branch's `LCtrl` raises the capture view, rule 11), so at every reservation policy `Pr`, over every valid run of machine
v2 over the Sail emission of `Prog.Lit.lbCtrls` not both first loads return 1; and no hart of a valid run is at a Sail
error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

## Weak/Prom/SailLLoop.lean

### Weak/Prom/SailLLoop.lean:1-31 (block comment; tokens: `CoreLitLoop`, `Mini`, `S-2 P4`, `S2_plan`, `item 1`, `item 2`, `jj`, `lane D1a`, `plan of record rev 2 §`, `rev 3`, `weak-archive`)

```text
/-
Weak/Prom: **S-2 P4, `sail_mpLoop` — MP FOREVER END TO END ON SAIL, through the one base logic, by Löb** (plan
`S2_plan.md` rev 3, P4: "`sail_mpLoop` (Löb)", §1: "`tLoop` (every trace, no done premise, Löb)"; the template was
Mini's `mini_lit_mpLoop`, on the jj bookmark `weak-archive`).

The program is `Prog.Lit.mpLoop` (SLitmus.lean; the model's own instructions, encoded by `enc`, `x = locX`,
`y = locY` physical RAM):
  hart 0:  `sw x6,0(x12); fence w,w; sw x6,0(x13); beq x0,x0,-12`     (x6 = 1, x12 = x, x13 = y)
  hart 1:  `lw x10,0(x13); fence r,r; lw x11,0(x12); beq x0,x0,-12`   (x12 = x, x13 = y)
Both harts loop forever through the BACKWARD branch (`beq_classP`: taken, the model's `x0 == x0`).  Each
instruction's class lemma is applied at its encoding (SEnc.lean's `enc_<class>U`), its `KPre` from the program
(`kpreT`, SProg.lean `kpreP`).
* `sail_mpLoop`: over every valid run, every hart's trace satisfies `qLoopP`: among its memory entries, a data load
  immediately after a flag load that returned 1 returned 1.  No done premise (Sail harts never finish).
* Each hart's wp is a Löb induction at the loop head (`lp_h0`, `lp_h1`).  Hart 0's Ψ: every memory entry is a
  data store, or a flag store above a data store of the hart.  Hart 1's Ψ: every memory entry is a flag or data load;
  a data load right after a flag load sees (no CMO ⇒) no data write between their byte-0 sources.  Hart 1's loop
  invariant: its forward bank stays empty (it never stores).
The trace patterns are the full stack's (CoreLitLoop.lean), at the program's addresses, over `memEvS`.
* Its form (plan of record rev 2 §1.7, lane D1a; item 2): `sail_mpLoop (Pr) : Prog.SailForbidden Pr Prog.Lit.mpLoop
  O_mpLoop` at every reservation policy `Pr`, the outcome "some hart's label stream breaks `qLoopL`" (`qLoopP` over the
  label streams, `qLoopL_trace`), through ONE adequacy call, `sail_adequacy_textF` (both harts' writes are outside the
  text); the `NoHavoc` half (item 1) from the logic, through the same call (its `NoHavocRun` export, given a text byte,
  `Prog.text_start`) and `SailForbidden.intro`: the hart wp is false at an error node unless the hart's invariant is
  already vacuous there, and in a valid run of a row's program no started hart is doomed.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavoc` half is about VALID
runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question; SRow.lean); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>`
program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLLoop.lean:65 (docstring; tokens: `CoreLitLoop`)

```text
/-- `R` of every adjacent pair (CoreLitLoop.lean `adj`). -/
```

### Weak/Prom/SailLLoop.lean:145-146 (docstring; tokens: `plan §`)

```text
/-- **`O_mpLoop`** (plan §1.7: `sail_mpLoop`'s outcome is its invariant over all runs): some hart's label stream
breaks `qLoopL`. -/
```

### Weak/Prom/SailLLoop.lean:482-488 (docstring; tokens: `lane A1a`, `lane D1a`, `plan of record rev 2 §`)

```text
/-- **`sail_mpLoop`** (VETTED, plan P4/P5; retargeted, plan of record rev 2 §2 lane A1a; restated as `SailForbidden`,
§1.7, lane D1a): MP FOREVER END TO END ON SAIL, proved through the one base logic by Löb induction at the loop heads. At
every reservation policy `Pr`, over every initial device fabric, every final memory and every valid run of machine v2
over the real Sail emission of `Prog.Lit.mpLoop` (its image and its harts at their boundaries, SProg.lean) — no hart
ever finishes, and no done premise is needed — every hart's label stream satisfies `qLoopL`: among its memory labels,
every data load immediately after a flag load that returned 1 returned 1 (`O_mpLoop` never holds); and no hart of a
valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

## Weak/Prom/SailLMp.lean

### Weak/Prom/SailLMp.lean:1-27 (block comment; tokens: `Mini`, `S-2 P4`, `S2_plan`, `deleted`, `item 1`, `item 2`, `jj`, `lane D1a`, `plan of record rev 2 §`, `rev 3`, `spike`, `weak-archive`)

```text
/-
Weak/Prom: **S-2 P4, `sail_mpFF` — MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL, through the one base
logic** (plan `S2_plan.md` rev 3, P4: "`sail_mpFF` (through the logic — replacing the spike's direct proof)"; the
template was Mini's `mini_lit_mpFF`, on the jj bookmark `weak-archive`).

The program is `Prog.Lit.mpFF` (SLitmus.lean; plan of record rev 2 §1.1: the model's own instructions, encoded by
`enc`, at physical RAM addresses, `x = locX`, `y = locY`): hart 0 `sw x5,0(x6); fence w,w; sw x5,0(x7); j .`, hart 1
`lw x5,0(x6); fence r,rw; lw x7,0(x8); j .`.  Each instruction's class lemma is applied at its encoding (SEnc.lean's
`enc_<class>U`), its `KPre` from the program (`kpreT`, SProg.lean `kpreP`).
* Hart 0 proves `qWW` of its memory entries (TraceKit.lean): a prefix of `st x 1 @tx; st y 1 @ty` with `tx < ty`
  (store post `vwOld ≥ tx`, `fence w,w` `vwNew ≥ vwOld`, EXT of the second store).
* Hart 1 proves `qRR` (TraceKit.lean): a prefix of `ld y @s0; ld x @s1` with (no CMO ⇒) no write to `x` in
  `(s1, s0]` (load post `vrOld ≥ s0`, `fence r,rw` `vrNew ≥ vrOld`, the second load's `loadOk` at `ldPre ≥ vrNew`).
* The verdict: `sail_adequacy_textF` (both harts' writes are outside the text), then the full stack's
  program-agnostic `mp_core` (TraceKit.lean) on the exports.
* Its form (plan of record rev 2 §1.7, lane D1a; item 2): `sail_mpFF (Pr) : Prog.SailForbidden Pr Prog.Lit.mpFF O_mpFF`
  at every reservation policy `Pr`; the `NoHavoc` half (item 1) from the logic, through the same `sail_adequacy_textF`
  call (its `NoHavocRun` export, given a text byte, `Prog.text_start`) and `SailForbidden.intro`: the hart wp is false
  at an error node unless the hart's invariant is already vacuous there, and in a valid run of a row's program no
  started hart is doomed. (The previous statement over `run.obsLoad`, `sail_mpFF_run`, was an unused corollary and is
  deleted.)
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavoc` half is about VALID
runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question; SRow.lean); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>`
program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLMp.lean:240 (docstring; tokens: `plan §`)

```text
/-- **`O_mpFF`** (plan §1.7): hart 1's flag load returns 1 and its data load 0. -/
```

### Weak/Prom/SailLMp.lean:245-250 (docstring; tokens: `item 2`, `lane A1a`, `lane D1a`, `plan of record rev 2 §`)

```text
/-- **ROW 8, `sail_mpFF`** (VETTED, plan P4/P5; retargeted, plan of record rev 2 §2 lane A1a; restated as
`SailForbidden`, §1.7 `O_mpFF`, lane D1a): MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL, proved through the
one base logic. Over every initial device fabric, every final memory and every valid run of machine v2 over the real
Sail emission `pstepV2P Pr` of `Prog.Lit.mpFF` (its image and its harts at their boundaries, SProg.lean), at every
reservation policy `Pr` (item 2): not (hart 1's flag load returned 1 and its data load returned 0); and no hart of a
valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

## Weak/Prom/SailLRowA.lean

### Weak/Prom/SailLRowA.lean:1-31 (block comment; tokens: `CoreLitA`, `CoreLitPI`, `M0`, `U-base`, `deleted`, `item 1`, `item 2`, `lane D3`, `plan §`, `rev 2`, `series U`)

```text
/-
Weak/Prom: **THE AMO ROWS over Sail, through the one base logic** (plan of record rev 2, series U, §1.7 rows
mpAmoRlAq, mpFAmo, mpAmoCtrl, amoStorePart, mpAmoData, parInc; §2 lane D3; item 1).

Every row is `sail_<row> (Pr) : Prog.SailForbidden Pr Prog.Lit.<row> Prog.O_<row>` (SRow.lean), at every reservation
policy `Pr` (item 2), with `O_<row>` (defined next to the row, as `Weak.Prom.Prog.O_<row>`) exactly plan §1.7's outcome,
proved THROUGH THE SAIL LOGIC: each hart's wp over the row's Sail program (the leaves of SailLLeaf.lean and
SailLExcl.lean's `wp_amo` at the instructions' encodings, `kpreT`), the verdict from `sail_adequacy_textF`
(`Hart.adeq_row`, SailLHart's row toolkit) and the exclusive glue of SailLExcl.lean §6 (`amoRel_glue`, `amoW_glue`,
`pi_writer`).  The havoc half `NoHavoc` (no hart of a valid run is at a Sail error node) comes from the SAME adequacy
call (item 1): `Hart.adeq_row`'s `NoHavocRun` export, through `SailForbidden.intro`.  The machine-level arguments are
those of the deleted U-base proofs (CoreLitA.lean `lit_mpAmoRlAq`, `lit_mpFAmo`, `lit_amoStorePart`, `lit_mpAmoData`,
`lit_mpAmoCtrl`; CoreLitPI.lean `lit_parInc`), re-derived over machine v2's SPLIT AMO (`LAmoLd` then `LAmoSt`,
SailLExcl `AmoOk`) in the logic:
* rule 6 (row 10): a release AMO's write is above the store view (`amoOk_lt`); rule 5: an acquire AMO raises the
  load floor to its write timestamp (`amoStPost_ts`);
* rule 4 (row 11): a `fence rw,w` raises the store floor; a `fence r,rw` after an AMO covers it as a load (its post
  holds the write timestamp in `vrOld`, M0 (i), (iv));
* row 11b: the AMO as a load, then `fence r,rw`, puts a later store above the AMO's write;
* M0 (v), rows 28/28c: the AMO's result register carries its write timestamp (`wLdv`), so a data (`addi`) or a
  control (`bne`, `LCtrl`, rule 11's capture view) dependency puts a later store above it;
* row 23, ATOMICITY (`exclOk`, rvwmo.adoc's Atomicity Axiom): no other hart writes between an AMO's read and its
  write, so of two increments the later one reads the earlier one's result, and the final value is 2.
An AMO is TWO memory entries (`LAmoLd`, `LAmoSt`: plan §1.7, parInc's `dn h 2`).
* §1 the toolkit: the AMO read below its write without the no-CMO premise (`amoOk_src0F`), the written labels'
  patterns (`lowW_q*`, over SailLHart's `LowW`; the adequacy is `Hart.adeq_row`), small facts.
* §2–§7 the rows.
Scope of every verdict here: M-mode programs (the boot pins); the havoc half is about VALID runs (`Prog.NoHavoc`)
(the spec-level scope, `Ref.InScope`, is proved per program in CplRows).
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates).
-/
```

### Weak/Prom/SailLRowA.lean:141 (docstring; tokens: `CoreLitA`)

```text
/-- Hart 0's pattern (CoreLitA `qSA`): `sw x6,(x8)` of 1, then the release swap of 1 at `y` above it. -/
```

### Weak/Prom/SailLRowA.lean:145-146 (docstring; tokens: `CoreLitA`)

```text
/-- Hart 1's pattern (CoreLitA `qAR`): the acquire swap of 0 at `y` reading below its write, then `lw x11,(x8)`
with no write to `x` between its source and the swap's write. -/
```

### Weak/Prom/SailLRowA.lean:296 (docstring; tokens: `plan §`)

```text
/-- **`O_mpAmoRlAq`** (plan §1.7): hart 1's acquire swap read 1 and its data load 0. -/
```

### Weak/Prom/SailLRowA.lean:309-312 (docstring; tokens: `CoreLitA`, `plan §`)

```text
/-- **ROW 10, `sail_mpAmoRlAq`: MP+amo.rl+amo.aq is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpAmoRlAq`; CoreLitA
`lit_mpAmoRlAq`), through the one base logic: at every reservation policy `Pr`, over every valid run of machine v2 over
the Sail emission of `Prog.Lit.mpAmoRlAq`, not (hart 1's acquire swap read 1 and its data load read 0); and no hart of a
valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowA.lean:444-446 (docstring; tokens: `M0`)

```text
/-- **Row 11's reader** `li x7,2; amoswap.w x10,x7,(x9); fence r,rw; lw x11,0(x8); j .` proves `RFA1` (the AMO
reads below its write; M0 (i): its post holds the write timestamp in `vrOld`, which the fence raises the load floor
to, so the load's pre-view is above it). -/
```

### Weak/Prom/SailLRowA.lean:511 (line comments; tokens: `M0`)

```text
-- M0 (i) + the fence: the AMO's write timestamp is below the load floor
```

### Weak/Prom/SailLRowA.lean:543 (docstring; tokens: `plan §`)

```text
/-- **`O_mpFAmo`** (plan §1.7, as mpFF): hart 1's swap read 1 and its data load 0. -/
```

### Weak/Prom/SailLRowA.lean:556-559 (docstring; tokens: `CoreLitA`, `plan §`)

```text
/-- **ROW 11, `sail_mpFAmo`: MP+fence.rw.w-amo+amo-fence.r.rw is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpFAmo`;
CoreLitA `lit_mpFAmo`), through the one base logic: at every reservation policy `Pr`, over every valid run of machine v2
over the Sail emission of `Prog.Lit.mpFAmo`, not (hart 1's swap read 1 and its data load read 0); and no hart of a valid
run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowA.lean:594 (docstring; tokens: `CoreLitA`)

```text
/-- Hart 0's pattern (CoreLitA `qAW`): the swap of 1 at `y`, then `sw x28,(x18)` of 2 at `z` above its write. -/
```

### Weak/Prom/SailLRowA.lean:598-599 (docstring; tokens: `M0`)

```text
/-- **Row 11b's writer** `li x5,1; amoswap.w x10,x5,(x9); fence r,rw; li x28,2; sw x28,0(x18); j .` proves `RAS0`
(M0 (i): the AMO's post holds its write timestamp in `vrOld`; the fence raises the store floor to it). -/
```

### Weak/Prom/SailLRowA.lean:707 (docstring; tokens: `plan §`)

```text
/-- **`O_amoStorePart`** (plan §1.7): hart 1's load of `z` read 2 and its load of `y` read 0. -/
```

### Weak/Prom/SailLRowA.lean:720-724 (docstring; tokens: `CoreLitA`, `plan §`)

```text
/-- **ROW 11b, `sail_amoStorePart`: AMO-store-part+fence.r.rw is FORBIDDEN END TO END ON SAIL** (plan §1.7
`O_amoStorePart`; CoreLitA `lit_amoStorePart`), through the one base logic: at every reservation policy `Pr`, over every
valid run of machine v2 over the Sail emission of `Prog.Lit.amoStorePart`, not (hart 1's load of `z` read 2 and its load
of `y` read 0); and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs
(the boot pins). -/
```

### Weak/Prom/SailLRowA.lean:767-769 (docstring; tokens: `M0`)

```text
/-- **Row 28's writer** `li x7,2; amoswap.w x10,x7,(x8); addi x5,x10,5; sw x5,0(x9); j .` proves `RAD0` (M0 (v): the
AMO's result register holds its write timestamp; the data dependency `addi` carries it into the store's data view,
which its write is above). -/
```

### Weak/Prom/SailLRowA.lean:819 (line comments; tokens: `M0`)

```text
-- M0 (v): the result register holds the AMO's write timestamp
```

### Weak/Prom/SailLRowA.lean:865 (docstring; tokens: `plan §`)

```text
/-- **`O_mpAmoData`** (plan §1.7): hart 1's load of `y` read 5 and its load of `x` read 0. -/
```

### Weak/Prom/SailLRowA.lean:878-881 (docstring; tokens: `CoreLitA`, `plan §`)

```text
/-- **ROW 28, `sail_mpAmoData`: MP+amo-data+fence.r.r is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpAmoData`;
CoreLitA `lit_mpAmoData`), through the one base logic: at every reservation policy `Pr`, over every valid run of machine
v2 over the Sail emission of `Prog.Lit.mpAmoData`, not (hart 1's load of `y` read 5 and its load of `x` read 0); and no
hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowA.lean:923-925 (docstring; tokens: `M0`)

```text
/-- **Row 28c's writer** `li x5,2; amoswap.w x10,x5,(x8); bne x10,x0,+4; li x6,1; sw x6,0(x9); j .` proves `RAC0`
(M0 (v): the AMO's result register holds its write timestamp; the branch's `LCtrl [x10]` raises the capture view to
it (rule 11), and the store's write is above the capture view). -/
```

### Weak/Prom/SailLRowA.lean:976 (line comments; tokens: `M0`)

```text
-- M0 (v): the result register holds the AMO's write timestamp
```

### Weak/Prom/SailLRowA.lean:1041 (docstring; tokens: `plan §`)

```text
/-- **`O_mpAmoCtrl`** (plan §1.7, as mpFF): hart 1's load of `y` read 1 and its load of `x` read 0. -/
```

### Weak/Prom/SailLRowA.lean:1054-1057 (docstring; tokens: `CoreLitA`, `plan §`)

```text
/-- **ROW 28c, `sail_mpAmoCtrl`: MP+amo-ctrl+fence.r.r is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_mpAmoCtrl`;
CoreLitA `lit_mpAmoCtrl`), through the one base logic: at every reservation policy `Pr`, over every valid run of machine
v2 over the Sail emission of `Prog.Lit.mpAmoCtrl`, not (hart 1's load of `y` read 1 and its load of `x` read 0); and no
hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowA.lean:1184 (docstring; tokens: `A0`)

```text
/-- The message of a fulfilling write entry of hart `h`'s trace: its base, data and AUTHOR `h` (A0 (v)). -/
```

### Weak/Prom/SailLRowA.lean:1213-1216 (docstring; tokens: `CoreLitPI`)

```text
/-- **The Par-Inc contradiction, for one order of the two AMO writes** (CoreLitPI `parInc_case`, on the split pair):
`ka < kb`, A by hart `i`, B by hart `j ≠ i`.  B's atomicity window excludes A's write, and the only writes to `x` are
the two AMOs, so B read A's result; A read below `ka + 1`, so it read the image's 0; byte 0: A writes 1, B writes 2,
and B is the last write to `x`. -/
```

### Weak/Prom/SailLRowA.lean:1283-1284 (docstring; tokens: `plan §`)

```text
/-- **`O_parInc`** (plan §1.7): both harts done (an AMO is 2 memory entries: `dn h 2`) and the final 4-byte value of
`x` is 1. -/
```

### Weak/Prom/SailLRowA.lean:1297-1301 (docstring; tokens: `CoreLitPI`, `plan §`)

```text
/-- **ROW 23, `sail_parInc`: Par-Inc is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_parInc`, atomicity `exclOk`;
CoreLitPI `lit_parInc`), through the one base logic: at every reservation policy `Pr`, over every valid run of machine
v2 over the Sail emission of `Prog.Lit.parInc` in which both harts made their two memory entries (the AMO's read and
write halves), the final 4-byte value of `x` is not 1; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
```

## Weak/Prom/SailLRowCo.lean

### Weak/Prom/SailLRowCo.lean:1-32 (block comment; tokens: `CoreLitCo`, `CoreLitH`, `U-base`, `deleted`, `item 1`, `item 2`, `lane D1b`, `plan §`, `rev 2`, `series U`, `uvsxwtovlovs`)

```text
/-
Weak/Prom: **ROW 22, THE COHERENCE ROWS WITH THEIR FULL CONDITIONS, over the Sail model through the SailL logic**
(plan of record rev 2, series U, §1.7 rows coWW … coRR2, the rows marked **full** at RefTests.lean:211-230 of U-base
`uvsxwtovlovs`; lane D1b).

Programs (SLitmus.lean, `x = locX`): `Prog.Lit.coWW`, `coWR0`, `coWR`, `coRW1`, `coRW2`, `coRR`, `coRR2` — the model's
own instructions, encoded by `enc`, at physical RAM addresses.  Each row is `sail_<row> (Pr) : Prog.SailForbidden Pr
Prog.Lit.<row> O_<row>` at every reservation policy `Pr` (item 2), with `O_<row>` exactly plan §1.7's outcome (over the
label streams `T` and the final bytes `B`; `ob h k v := obsL (T h) k = some v`, `dn h n := doneL n (T h)`, `mv a n :=
memVal B a n`):
* the OUTCOME half through `sail_adequacy_textF` (SailLAdeq.lean): one SailL wp proof per hart (§3, the leaves
  `wp_store`/`wp_load`/`wp_addi` of SailLLeaf.lean and the end idiom `wp_spinP`), whose trace invariant over the
  memory entries records the hart's COHERENCE fact — the machine facts are the deleted CoreLitH/CoreLitCo's
  (U-base): COH (`cohBelow` at a store) above the coherence floor `coh`, which a store (`stPost`) or a load
  (`ldPost`) raises at its byte 0, and the coherence floor in `loadOk`; the row then reads the exports with the
  row kit (SailLRowKit.lean: the q-shapes, `writer_cases`, value domains `LocDom`, the `lastByte` read-back);
* the HAVOC half `NoHavoc` (SRow.lean: no hart of a valid run is at a Sail error node) from the SAME adequacy call,
  its `NoHavocRun` export (given a text byte, `Prog.text_start`): the hart wp is false at an error node unless the
  hart's invariant is already vacuous there (`doomed`, SailLLogic.lean).  No program cover is left in this file
  (item 1 deleted `CoI`/`covCo`/`cover_co` and the `<row>_noErrF` theorems).
The FULL conditions (coWR0, coRW1, coRW2, coRR) are discharged from the VALUE DOMAIN of `x` (every value read or left
at `x` is 0 or a stored value: `LocDom`) and coherence. §2 holds the location `x6 = locX` and the PCs; §4 also holds
the read-back shared by the rows: the writer of a read byte (`src_entry`/`src_st`, `src_zero`), stores of different
values have different timestamps (`ts_ne`, `st_val`), and THE FINAL VALUE of `x` is the store fulfilled at the top
timestamp `|M|` (`final_x`: every message writes `x`). Rows: §5 coWW, §6 coWR0, §7 coRW1, §8 coWR, §9 coRW2, §10 coRR,
§11 coRR2.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and their havoc half is about VALID
runs (a run in which a hart errs with its own promise outstanding is not one: HAVOC-PROM, an open owner question); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>`
program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLRowCo.lean:77-82 (module doc; tokens: `CoreLitH`, `U-base`, `deleted`)

```text
/-! ## 3. The harts, in the logic

Each lemma is ONE HART'S SailL wp proof over its Sail program (the leaves `wp_store`, `wp_load`, `wp_addi`, then the
end idiom `wp_spinP`), at a program `P` whose hart `h` is the given instruction list; its trace invariant over the
memory entries records the hart's COHERENCE fact (the deleted CoreLitH's `hWWc_hart`, `hWRc_hart`, `hRWc_hart`,
`hRRc_hart`, `hW_hart`, `hLW_hart`, U-base). -/
```

### Weak/Prom/SailLRowCo.lean:98 (docstring; tokens: `item 4`)

```text
/-- **One store** `s{w,d} r, 0(x6)` proves `qS` (item 4: SailLHart's width-generic `Hart.hartS` at `x6 = locX`). -/
```

### Weak/Prom/SailLRowCo.lean:424 (docstring; tokens: `CoreLitF`)

```text
/-- **A zero byte 0 read at `x` is the image's** (no message holds 0 there; CoreLitF `src_img0`). -/
```

### Weak/Prom/SailLRowCo.lean:605-606 (docstring; tokens: `plan §`)

```text
/-- **`O_coWW`** (plan §1.7; RefTests `coWW`, repo `CO/CoWW` `exists (not (x=2))`): hart 0 made both its memory
accesses, and `x` (4 bytes) is not 2 finally. -/
```

### Weak/Prom/SailLRowCo.lean:667-669 (docstring; tokens: `plan §`)

```text
/-- **`O_coWR0`** (plan §1.7, FULL condition, RefTests.lean:213-214; repo `CO/CoWR0`,
`exists (not (0:x7=1 /\ x=1))`): hart 0 made both its memory accesses, and not (its load returned 1 and `x` is 1
finally). -/
```

### Weak/Prom/SailLRowCo.lean:747-749 (docstring; tokens: `plan §`)

```text
/-- **`O_coRW1`** (plan §1.7, FULL condition, RefTests.lean:220-221; repo `CO/CoRW1`,
`exists (not (0:x5=0 /\ x=1))`): hart 0 made both its memory accesses, and not (its load returned 0 and `x` is 1
finally). -/
```

### Weak/Prom/SailLRowCo.lean:839-840 (docstring; tokens: `plan §`)

```text
/-- **`O_coWR`** (plan §1.7; RefTests `coWR`, repo `HAND/CoWR` `~exists (x=1 /\ 0:x7=2)`, doublewords): `x` (8 bytes)
is 1 finally and hart 0's load returned 2. -/
```

### Weak/Prom/SailLRowCo.lean:916-917 (docstring; tokens: `plan §`)

```text
/-- **`O_coRW2`** (plan §1.7, FULL condition, RefTests.lean:223-225; repo `CO/CoRW2`): both harts made all their
memory accesses, and not ((hart 1's load returned 0 and `x` is 2 or 1 finally) or (it returned 1 and `x` is 2)). -/
```

### Weak/Prom/SailLRowCo.lean:1040-1041 (docstring; tokens: `plan §`)

```text
/-- **`O_coRR`** (plan §1.7, FULL condition, RefTests.lean:227-229; repo `CO/CoRR`): both harts made all their
memory accesses, and not (`x` is 1 finally and hart 1's loads returned (0, 0), (0, 1) or (1, 1)). -/
```

### Weak/Prom/SailLRowCo.lean:1128-1129 (docstring; tokens: `plan §`)

```text
/-- **`O_coRR2`** (plan §1.7; RefTests `coRR2`, SLR §2.3): with `x := 1 ‖ x := 2`, reader 2 sees 1 then 2 and reader
3 sees 2 then 1. -/
```

## Weak/Prom/SailLRowD.lean

### Weak/Prom/SailLRowD.lean:1-37 (block comment; tokens: `A1c`, `CoreLit`, `CoreLitAd`, `CoreLitDR`, `CoreLitM`, `CoreLitMP`, `M2`, `M9`, `Rev 3`, `U-base`, `U-final`, `decisions`, `deleted`, `delta 3`, `item 1`, `item 2`, `lane D2`, `plan §`, `rev 2`, `review`, `series U`)

```text
/-
Weak/Prom: **THE DEPENDENCY ROWS** (plan of record rev 2, series U, §1.7 rows lbDatas, mpFAddr, datarfi, addrpo,
mixSca; §1.6 "Pointer rows"; §2 lane D2; decisions Q5, Q13/Q14, Rev 3 delta 3; item 1).

Every row is `sail_<row> (Pr) : Prog.SailForbidden Pr Prog.Lit.<row> O_<row>` (SRow.lean), at every reservation policy
`Pr` (item 2), with `O_<row>` (defined next to the row, as `Weak.Prom.Prog.O_<row>`) exactly plan §1.7's outcome, proved
THROUGH THE SAIL LOGIC: each hart's wp over the row's Sail program (the leaves of SailLLeaf.lean at the instructions'
encodings, `kpreT`), the verdict from `sail_adequacy_textF` / `sail_adequacy_g` (the escape of addrpo) and the row kit
(SailLRowKit.lean: `lb_core`, `mp_glue`, `src_writer`, `writer_cases`, `last_order`, `qLW_out`; TraceKit's `mp_core`).
The havoc half `NoHavoc` (no hart of a valid run is at a Sail error node) comes from the SAME adequacy call (item 1):
`sail_adequacy_textF`'s `NoHavocRun` export, given the text byte `Prog.text_start`, through `SailForbidden.intro`.  The
machine-level arguments are those of the deleted U-base proofs (CoreLit.lean, CoreLitMP.lean `lit_mpFAddr`,
CoreLitDR.lean `lit_datarfi`, CoreLitAd.lean `lit_addrpo`, CoreLitM.lean `lit_mixSca`), re-derived over machine v2's
views in the logic.
* §1 the toolkit: `pc_next` (the next PC of a straight-line hart), the view facts the dependencies need
  (`alu_regv` — an ALU instruction's syntactic dependency —, `ld_winA` — the address view in a load's pre-view,
  rule 9 —, `loadOk_sp2` — M9's single read point —, `fwdView_ge_of` — the forwarded-or-later read, rule 12 / M2),
  and the written-label facts (`lowSt_off`, `noCmo_low`: SailLHart's row toolkit, `Hart.LowSt`, at its store-only
  case).
* §2 lbDatas (LB+datas: `xor; ori` fake data dependency; `lb_core`).
* §3 mpFAddr (MP+fence.w.w+addr: `xor; add` fake address dependency; `mp_glue`).
* §4 datarfi (rule 12: `rfi_ldv`, a load reading its hart's own store carries the store's data view; `mp_core`).
* §5 addrpo (rule 13 through the capture view `vcap`; the escape `EAd`, `wp_doom`): **`sail_addrpo_valid` only**.
* §6 mixSca (mixed sizes, M9's single read point and `last_order`; no `ref_`, decisions Q5).
**`NoHavoc addrpo` is NOT PROVED (not known false)**: valid runs dereference `y`'s initial value 0, a PMA fault whose
trap path the walker cannot follow (the A1c arms, U-final §8 item 2).  (`y` holds the image's 0 byte, `SProg.img`;
address 0 is outside `bootPMA`, MachCSL/Platform.lean; the trap goes to `mtvec = 0`, `Prog.file_mtvec_eq`.  A trap
is not an error node, and no error node is known to be reachable.)  The row ships as `sail_addrpo_valid`
(`SailForbidden`'s first component, plan §1.7's fallback name), through `sail_adequacy_g` with the escape "hart 1's
first load answer is not `locZ`", which refutes the outcome directly.
Scope of every verdict here: M-mode programs (the boot pins); the havoc half is about VALID runs (`Prog.NoHavoc`).
mixSca states its mixed-size outcome over the machine's byte-wise memory only, and has no `ref_` (NA-6 is spec-level
scope, `Ref.InScope`, proved per program in CplRows); mixSca has no machine witness (no `mixSca_mach`: no valid run
in which every hart ran to its end is exhibited), so both of its halves rest on valid runs that are not witnessed
(item 1, owner question Q6: accepted and disclosed, provisional, open for owner review).
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates).
-/
```

### Weak/Prom/SailLRowD.lean:83-84 (docstring; tokens: `CoreKitV`, `M9`)

```text
/-- **THE SINGLE READ POINT (M9) of a 2-byte load whose bytes are not forwarded** (CoreKitV `loadOk_sp2`): no write
to byte 0 lies between its source and byte 1's. -/
```

### Weak/Prom/SailLRowD.lean:97-99 (docstring; tokens: `CoreKitV`, `M2`)

```text
/-- **A FORWARDED-OR-LATER READ** (rule 12's view, M2; CoreKitV `fwdView_ge_of`): after an own store `tf` with
forward view `vf` to `base` (its bank entry, its coherence floor, its message), a load's byte 0 either forwards (view
`vf`) or reads above `tf`, so its view is at least `min vf tf`. -/
```

### Weak/Prom/SailLRowD.lean:139 (docstring; tokens: `plan §`)

```text
/-- **`O_lbDatas`** (plan §1.7): both harts' first loads return 1. -/
```

### Weak/Prom/SailLRowD.lean:286-289 (docstring; tokens: `plan §`)

```text
/-- **`sail_lbDatas`** (plan §1.7 row 3, `BASIC_2_THREAD/LB+datas`): LB with the fake data dependency `xor t,a,a; ori
t,t,1` is FORBIDDEN on Sail at every reservation policy `Pr`, through the logic (`lbDatas_hart`, `lb_core`), and no hart
of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call). Scope of the statement: M-mode programs
(the boot pins). -/
```

### Weak/Prom/SailLRowD.lean:355 (docstring; tokens: `plan §`)

```text
/-- **`O_mpFAddr`** (plan §1.7, "as mpFF"): hart 1's flag load returns 1 and its data load 0. -/
```

### Weak/Prom/SailLRowD.lean:566-569 (docstring; tokens: `plan §`)

```text
/-- **`sail_mpFAddr`** (plan §1.7 row 9, `SAFE/MP+fence.w.w+addr`): MP with the writer's `fence w,w` and the reader's
fake address dependency `xor t,a,a; add q,p,t` is FORBIDDEN on Sail at every reservation policy `Pr`, through the logic
(`mpFAddr_h0`, `mpFAddr_h1`, `mp_glue`), and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same
adequacy call). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowD.lean:626-627 (docstring; tokens: `plan §`)

```text
/-- **`O_datarfi`** (plan §1.7): hart 1's first load (`y`) returns 1 and its third (`x`, address-dependent on the
read of its own store) returns 0. -/
```

### Weak/Prom/SailLRowD.lean:634-637 (docstring; tokens: `CoreLitDR`, `M2`)

```text
/-- **RULE 12 (M2): A LOAD READING ITS HART'S OWN STORE CARRIES THE STORE'S DATA VIEW** (CoreLitDR's argument).  A
plain store of `dat` at `a` (its `StOk` at `ws`), its tick, then a plain load at `a` at the next instruction's front
`fr`: with no CMO, every view below the store's data view is below the load-result view — byte 0 either forwards
(view `fv ≥ vd`) or reads at or above the store's timestamp `ts > vd` (`fwdView_ge_of`). -/
```

### Weak/Prom/SailLRowD.lean:971-974 (docstring; tokens: `plan §`)

```text
/-- **`sail_datarfi`** (plan §1.7 row 16, manual `litmus_datarfi`): MP whose reader reads its own store `sw a0,(z); lw
a1,(z)` and makes the data load address-dependent on that read is FORBIDDEN on Sail at every reservation policy `Pr`
(rule 12), through the logic (`datarfi_h0`, `datarfi_h1`, `rfi_ldv`, `mp_core`), and no hart of a valid run is at a Sail
error node (`NoHavoc`, from the same adequacy call). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowD.lean:1077 (docstring; tokens: `plan §`)

```text
/-- **`O_addrpo`** (plan §1.7): hart 0's load of `x` returns 1 and hart 1's pointer load of `y` returns `&z`. -/
```

### Weak/Prom/SailLRowD.lean:1081-1082 (docstring; tokens: `plan §`)

```text
/-- **THE ESCAPE of addrpo** (plan §1.6 "Pointer rows"): the first load-like answer of the memory entries is not
`locZ`. -/
```

### Weak/Prom/SailLRowD.lean:1363-1371 (docstring; tokens: `A1c`, `U-final`, `item 2`, `plan §`)

```text
/-- **`sail_addrpo_valid`** (plan §1.7 row 18, manual `litmus:addrdatarfi_no`; the fallback `sail_<row>_valid`,
`SailForbidden`'s first component): at every reservation policy `Pr`, over every valid run of machine v2 over the Sail
emission of `Prog.Lit.addrpo`, not (hart 0's `x` load returns 1 and hart 1's pointer load returns `&z`), through the
logic and `sail_adequacy_g` with the escape `EAd` (hart 1's pointer is not `&z`), which refutes the outcome directly;
outside it, rule 13 (`addrpo_h1`) and the fence (`addrpo_h0`) give `ts_x > s_y1 = ts_y > s_x = ts_x`. `NoHavoc addrpo`
is NOT PROVED (not known false): valid runs dereference `y`'s initial value 0, a PMA fault whose trap path the walker
cannot follow (the A1c arms, U-final §8 item 2). (`y` holds the image's 0 byte, `SProg.img`; address 0 is outside
`bootPMA`; the trap goes to `mtvec = 0`, `Prog.file_mtvec_eq`. A trap is not an error node, and no error node is known
to be reachable.) Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowD.lean:1473-1474 (docstring; tokens: `decisions`, `plan §`)

```text
/-- **`O_mixSca`** (plan §1.7): hart 2's halfword load returns `0x0201` and the final byte at `x` is 2 (mixed sizes:
stated over the machine's byte-wise memory only; no `ref_`, decisions Q5). -/
```

### Weak/Prom/SailLRowD.lean:1478-1479 (docstring; tokens: `M9`)

```text
/-- Hart 2's pattern: one 2-byte load at `x` whose bytes come from ONE read point (M9): no write to byte 0
between byte 0's and byte 1's sources. -/
```

### Weak/Prom/SailLRowD.lean:1553-1554 (docstring; tokens: `M9`)

```text
/-- **Hart C in the logic**: `lh x10,0(x8); j .` proves `qL2` (M9, `loadOk_sp2`: the two non-forwarded bytes have
one read point). -/
```

### Weak/Prom/SailLRowD.lean:1597-1604 (docstring; tokens: `M9`, `decisions`, `item 1`, `plan §`, `review`)

```text
/-- **`sail_mixSca`** (plan §1.7 row 32 = 26j, mixed-size SCA; no `ref_`, decisions Q5): A `sb 1,(x)` ‖ B `sh
0x0202,(x)` ‖ C `lh a0,(x)` — C reading `0x0201` with the final byte at `x` being 2 is FORBIDDEN on Sail at every
reservation policy `Pr`, through the logic: C's byte 0 is A's store and byte 1 is B's (the load value), B is the last
writer of `x` (`last_order`), so B's write to `x` lies between C's two sources, against C's single read point (M9,
`mixSca_h2`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call). Scope of the
statement: M-mode programs (the boot pins); the outcome is MIXED-SIZE (outside NA-6, so no `ref_`), stated over machine
v2's byte-wise memory only. mixSca has no machine witness (no `mixSca_mach`), so both halves rest on valid runs that are
not witnessed (item 1, owner question Q6: accepted and disclosed, provisional, open for owner review). -/
```

## Weak/Prom/SailLRowF.lean

### Weak/Prom/SailLRowF.lean:1-29 (block comment; tokens: `CoreLitF`, `H1`, `U-base`, `deleted`, `item 1`, `item 2`, `lane D1a`, `plan §`, `ported`, `rev 2`, `uvsxwtovlovs`)

```text
/-
Weak/Prom: **ROWS (fences and multi-copy atomicity) over Sail, through the one base logic** (plan of record rev 2
§1.7, §2 lane D1a): `sail_<row> (Pr) : Prog.SailForbidden Pr Prog.Lit.<row> O_<row>`, at every reservation policy
`Pr` (item 2), for mpFFrr, sbFF, isa2F, wrcF, iriwF, w22F.

Each row's program is `Prog.Lit.<row>` (SLitmus.lean: the model's own instructions, encoded by `enc`, physical RAM
addresses `x = locX`, `y = locY`, `z = locZ`, every hart ending in `j .`).  Its two halves:
* the FORBIDDEN half: every hart is one of the generic harts of SailLHart.lean (its Ψ and its order fact from one
  fence / EXT view fact, proved in the logic over the hart's Sail instructions), `adeq_row` (`sail_adequacy_textF`,
  `noCmo`, the exports), then the logic-free contradiction of the deleted CoreLitF.lean (U-base `uvsxwtovlovs`),
  ported to the memory entries `memEvS` and SailLRowKit's read-back;
* the NO-HAVOC half `NoHavoc` (item 1): from the logic, through the same `adeq_row` call (its `NoHavocRun` export)
  and `SailForbidden.intro`: the hart wp is false at an error node unless the hart's invariant is already vacuous
  there, and in a valid run of a row's program no started hart is doomed.
The outcomes `O_<row>` are plan §1.7's, over the label streams `T` and the final bytes `B` (SRow.lean's `obsL`,
`doneL`, `memVal`); each is erase-invariant (`<row>_eraseInv`, the `hO` of `CplCor.refForbidden_of`).
* MP+F (r,r reader): `mp_glue` (SailLRowKit).
* SB+F: `st x @t0; fence; ld y` reads 0 ⇒ no write to y in `(0, t0]` ⇒ `t1 > t0` (H1's `st y`); symmetrically.
* ISA2+F, WRC+F: a timestamp chain through the harts' fences; the last load's floor is above `tx`, so it cannot read
  the image at x.  Multi-copy atomicity is the single global timestamp order of machine v2.
* IRIW+F: each reader's fence puts the other store above its first read: `ty > tx` and `tx > ty`.
* 2+2W+F: both harts done (`doneL 2`) puts both stores in memory, the fences give `t0x < t0y`, `t1y < t1x`; the final
  values (`memVal`) make `t0x` the last write to x and `t1y` the last to y (`lastByte`), so `t1x < t0x`, `t0y < t1y`.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavoc` halves are about
VALID runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question; SRow.lean); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>`
program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLRowF.lean:52 (docstring; tokens: `plan §`)

```text
/-- **`O_mpFFrr`** (plan §1.7, "as mpFF"): hart 1's flag load returns 1 and its data load 0. -/
```

### Weak/Prom/SailLRowF.lean:63-65 (docstring; tokens: `plan §`)

```text
/-- **ROW 8′, `sail_mpFFrr`: MP+fence.w.w+fence.r.r is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(plan §1.7), through the one base logic; and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the
statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowF.lean:100 (docstring; tokens: `plan §`)

```text
/-- **`O_sbFF`** (plan §1.7): both loads return 0. -/
```

### Weak/Prom/SailLRowF.lean:111-114 (docstring; tokens: `plan §`)

```text
/-- **ROW 13, `sail_sbFF`: SB+fence.rw.rws is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_sbFF`), through the one base
logic: at every reservation policy `Pr`, over every valid run of machine v2 over the Sail emission of `Prog.Lit.sbFF`,
not both loads return 0; and no hart of a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode
programs (the boot pins). -/
```

### Weak/Prom/SailLRowF.lean:168 (docstring; tokens: `plan §`)

```text
/-- **`O_isa2F`** (plan §1.7): hart 1 reads `y = 1`, hart 2 reads `z = 1` then `x = 0`. -/
```

### Weak/Prom/SailLRowF.lean:181-183 (docstring; no token hit; edited by the move)

```text
/-- **ROW 24, `sail_isa2F`: ISA2+fence.rw.rws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (plan
§1.7; multi-copy atomicity), through the one base logic; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowF.lean:219 (line comments; tokens: `H1`)

```text
-- `sz`: H1's `st z` (the only write of 1 to z), above `sy`
```

### Weak/Prom/SailLRowF.lean:232 (line comments; tokens: `H0`)

```text
-- `sy`: H0's `st y`, above H0's `st x`
```

### Weak/Prom/SailLRowF.lean:264 (docstring; tokens: `plan §`)

```text
/-- **`O_wrcF`** (plan §1.7): hart 1 reads `x = 1`, hart 2 reads `y = 1` then `x = 0`. -/
```

### Weak/Prom/SailLRowF.lean:277-279 (docstring; no token hit; edited by the move)

```text
/-- **ROW 24, `sail_wrcF`: WRC+fence.rw.rws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (plan
§1.7; multi-copy atomicity), through the one base logic; and no hart of a valid run is at a Sail error node (`NoHavoc`).
Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowF.lean:313 (line comments; tokens: `H1`)

```text
-- `sy`: H1's `st y`, above `sx1`
```

### Weak/Prom/SailLRowF.lean:326 (line comments; tokens: `H0`)

```text
-- `sx1`: H0's `st x`
```

### Weak/Prom/SailLRowF.lean:352 (docstring; tokens: `plan §`)

```text
/-- **`O_iriwF`** (plan §1.7): the two readers see the two stores in opposite orders. -/
```

### Weak/Prom/SailLRowF.lean:366-368 (docstring; no token hit; edited by the move)

```text
/-- **ROW 25, `sail_iriwF`: IRIW+fence.r.rws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (plan
§1.7; multi-copy atomicity): the two readers cannot disagree on the order of the two independent stores; and no hart of
a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowF.lean:447 (docstring; tokens: `plan §`)

```text
/-- **`O_w22F`** (plan §1.7): both harts made their two memory entries and the final values are `x = 2`, `y = 2`. -/
```

### Weak/Prom/SailLRowF.lean:474-476 (docstring; no token hit; edited by the move)

```text
/-- **ROW 21′, `sail_w22F`: 2+2W+fence.w.ws is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (plan
§1.7): in every valid run in which both harts made their two memory entries, not both final values are 2; and no hart of
a valid run is at a Sail error node (`NoHavoc`). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowF.lean:517 (line comments; tokens: `H0`, `H1`)

```text
-- the only message holding 2 at `x` is H0's first store, at `y` H1's first store
```

## Weak/Prom/SailLRowH.lean

### Weak/Prom/SailLRowH.lean:1-32 (block comment; tokens: `U-base`, `decisions`, `item 1`, `plan of record rev 2 §`, `uvsxwtovlovs`)

```text
/-
Weak/Prom: **LANE H: TEN MORE ROWS over Sail, through the one base logic** (plan of record rev 2 §2 row lanes "H", §1.7;
decisions Q7): `sail_<row> (Pr) : Prog.SailForbidden Pr Prog.Lit.<row> O_<row>`, at every reservation policy `Pr` (item
2), for lbCtrlsBeq, wsub, armWeak, coh, seqT, lbfd59, rng, lbAcq, lbRel, ramAq.  Each `O_<row>` is the herd condition of
the original test (RefTests.lean / RefLitmus2.lean at U-base `uvsxwtovlovs`) over the label streams `T` and the final
bytes `B` (SRow.lean's `obsL`, `doneL`, `memVal`); a final-memory condition is read once the harts whose writes it
constrains are done (`doneL`).

Each row's two halves, from ONE adequacy call per valid run (`Prog.SailForbidden.intro`):
* the FORBIDDEN half: one SailL wp proof per hart over its Sail instructions (the leaves of SailLLeaf/SailLExcl, the
  end idiom `wp_spinP`), its trace invariant over the memory entries a q-shape recording the hart's order fact (a
  data/control dependency, a fence, coherence, an AMO's acquire/release or atomicity), then `Hart.adeq_row`
  (`sail_adequacy_textF`, `noCmo`, the exports; over SailLHart's write predicate `LowW`) and a logic-free
  contradiction over the exports;
* the NO-HAVOC half `Prog.NoHavoc` (no hart of a valid run is at a Sail error node, item 1): the last export of the
  same call (`Hart.adeq_row`'s `SailL.NoHavocRun`), from the logic: the hart wp is false at an error node
  unless the hart's invariant is already vacuous there (`doomed`), and in a valid run no started hart is doomed.
The machine arguments (none of these rows had a `lit_` proof at U-base):
* VALUE-COPY LB (`lbv_core`): hart `a` read a non-zero byte at `x` from source `s`, every write of `a` is above `s`;
  the only other writer of `x` is the copy hart `b` (`lw r,(y); sw r,(x)`, `qLDv`: its store's data IS its load's
  bytes); so `b` read that byte at `y` from a write of `a` below `s` — rng, seqT, lbfd59, lbAcq, lbRel;
* lbCtrlsBeq: `lb_core` (control dependencies through `beq`, SailLHart's op-generic `hartLC`); armWeak: the copy
  chain through two copy harts;
* coh: coherence of a store then a load of the same location on both harts; wsub: the fence and the data dependency put
  hart 1's first store to `x` above hart 0's, so `x` is not finally 3; ramAq: `amoW_glue` (the AMO's acquire orders its
  write before the later store).
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and `NoHavoc` is about VALID runs
(a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question: SRow.lean); no FENCE.I, no
devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>` program in
CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLRowH.lean:1014-1016 (docstring; tokens: `lane D1b`)

```text
/-- **COH's hart** `li x5,v; sw x5,0(x8); lw x10,0(x8); j .` proves `qWR x x` (COH: the store raised the coherence
floor of `x` to its timestamp, the load's byte-0 source sees no write to `x` between it and the store; lane D1b's
`hart_SL` with the `li`). -/
```

### Weak/Prom/SailLRowH.lean:1462-1466 (docstring; tokens: `H0`, `H1`)

```text
/-- **ROW 60, `sail_rng`: RNG is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `rng`, SLR;
herd `exists (not (0:x10=0))`): H0 `lw a,(x); addi t,a,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: hart 0's load cannot
return a non-zero value — a non-zero byte comes from hart 1's store, which copied it from hart 0's store, which is above
the byte's source (`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of
the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowH.lean:1508-1513 (docstring; tokens: `H0`, `H1`)

```text
/-- **ROW 59, `sail_lbfd59`: LBfd is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbfd`,
XMM/Promising'17; herd `exists (0:x10=1 /\ 1:x11=1)`): H0 `lw a,(x); bnez a,L1; li t,1; sw t,(y); j L2; L1: li t,1; sw
t,(y); L2:` ‖ H1 `lw b,(y); sw b,(x)`: both paths store 1 to `y`, but the store is control dependent on the load (rule
11's syntactic dependency), so hart 0's load cannot see hart 1's copy of its own store (`lbv_row`); and no hart of a
valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins).
-/
```

### Weak/Prom/SailLRowH.lean:1554-1558 (docstring; tokens: `H0`, `H1`)

```text
/-- **ROW 58, `sail_seqT`: SEQ is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `seqT`, XMM;
herd `exists (0:x10=1)`): H0 `lw a,(x); li t,1; beq a,t,L; sw t,(x); L: lw u,(x); sw u,(y)` ‖ H1 `lw v,(y); sw v,(x)`:
every store of hart 0 follows the branch on `a` (rule 11), so the 1 hart 0's first load reads is no store of its own and
comes from hart 1's copy of a store of hart 0 above it (`lbv_row`); and no hart of a valid run is at a Sail error node
(`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowH.lean:1599-1603 (docstring; tokens: `H0`, `H1`)

```text
/-- **ROW 54, `sail_lbAcq`: LBa is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbAcq`,
Promising'17; herd `exists (0:x10=1)`): H0 `amoor.w.aq a0,x0,(x); li t,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the AMO's
write is above its read, and its acquire orders it before the store (rule 5), so the 1 the AMO reads comes from hart 1's
copy of a later store (`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope
of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowH.lean:1644-1648 (docstring; tokens: `H0`, `H1`)

```text
/-- **ROW 55, `sail_lbRel`: LBr is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbRel`,
Promising'17; herd `exists (0:x10=1)`): H0 `lw a0,(x); li t,1; amoswap.w.rl x0,t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the
release AMO's write is above the load (rule 7), so the 1 the load reads comes from hart 1's copy of a later write
(`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowH.lean:1691-1696 (docstring; tokens: `H0`, `H1`, `H2`)

```text
/-- **ROW 53, `sail_armWeak`: ARM-weak is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests
`armWeak`, Promising'17; herd `exists (0:x10=1)`): H0 `lw a0,(x); li t,1; sw t,(x)` ‖ H1 `lw a1,(x); sw a1,(y)` ‖ H2 `lw
a2,(y); sw a2,(x)`: the 1 hart 0 reads is not its own later store (COH), so it is hart 2's copy of hart 1's copy of a
write to `x` below it — which is neither hart 0's store (above the read) nor hart 2's (above the copies); and no hart of
a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot
pins). -/
```

### Weak/Prom/SailLRowH.lean:1832-1836 (docstring; tokens: `H0`, `H1`)

```text
/-- **RAM-AQ, `sail_ramAq`: FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefLitmus2 `ramAq`, the
same-class contrast of IO-AQ; herd `exists (1:x10=1 /\ 1:x11=0)`): H0 `li t,1; amoswap.w.aq a0,t,(x); li t2,1; sw
t2,(y)` ‖ H1 `lw b0,(y); fence r,r; lw b1,(x)`: the AMO's acquire orders its write before the store to `y` (rule 5), so
a reader that sees the store and fences sees the AMO's write (`amoW_glue`); and no hart of a valid run is at a Sail
error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowH.lean:1887-1892 (docstring; tokens: `H0`, `H1`)

```text
/-- **ROW 52, `sail_wsub`: write subsumption is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(RefTests `wsub`, mm-explanatory.adoc:1724–1755; herd `exists (1:x10=1 /\ x=3)`): H0 `li t1,3; li t2,1; sw t1,(x); fence
w,w; sw t2,(y)` ‖ H1 `li t3,2; lw a0,(y); sw a0,(x); sw t3,(x)`: hart 1 reading 1 from `y` puts hart 0's store of 3
below the fence's store of 1, below hart 1's copy to `x` (its data dependency), so the 3 is not the last write to `x`
(`last_order`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
```

## Weak/Prom/SailLRowX.lean

### Weak/Prom/SailLRowX.lean:1-30 (block comment; tokens: `CoreLit5`, `CoreLitBase`, `CoreLitM`, `Rev 3`, `U-base`, `decisions`, `deleted`, `delta 2`, `item 1`, `item 2`, `lane D4`, `plan of record rev 2 §`, `plan §`, `uvsxwtovlovs`)

```text
/-
Weak/Prom: **THE LR/SC ROWS over Sail, through the one base logic** (plan of record rev 2 §1.7 rows lbLrsc and
lrScSc, §2 lane D4): `sail_lbLrsc (Pr) : Prog.SailForbidden Pr Prog.Lit.lbLrsc O_lbLrsc` and
`sail_lrScSc (Pr) : Prog.SailForbidden Pr Prog.Lit.lrScSc O_lrScSc`, at every reservation policy `Pr`.

Each row's program is `Prog.Lit.<row>` (SLitmus.lean: the model's own instructions, encoded by `enc`, physical RAM
addresses `x = locX`, `y = locY`, `z = locZ`, every hart ending in `j .`).  Its two halves come from ONE adequacy
call, `sail_adequacy_textF` (the instance `E := False` of `sail_adequacy_g`):
* the FORBIDDEN half: each hart proves its trace invariant in the logic over its Sail instructions (SailLLeaf's
  `wp_load`/`wp_store`, SailLExcl's `wp_lr`/`wp_sc`, SailLView's `wp_spinP`), the adequacy exports it for every valid
  run, and the logic-free contradiction of the deleted CoreLit5.lean / CoreLitM.lean (U-base `uvsxwtovlovs`)
  concludes;
* the HAVOC half `NoHavoc` (SRow.lean): no hart of a valid run is at a Sail error node, from the same call's
  `NoHavocRun` export (given a text byte, `Prog.text_start`): the hart wp is false at an error node unless the hart's
  invariant is already vacuous there (`doomed`, SailLLogic.lean).  No program cover is left in this file (item 1
  deleted the SC-aware cover `covX` and the no-error theorems `<row>_noErrFP`/`<row>_noErrF`).
* the outcomes `O_lrScSc`, `O_lbLrsc` are plan §1.7's, over the label streams `T` (SRow.lean's `memL`, `obsL`; the
  label classifiers `PLabel.isExLoad`/`isExStore` of §0); each is erase-invariant (`<row>_eraseInv`, the `hO` of
  `CplCor.refForbidden_of`).
* §1 lrScSc; §2 lbLrsc (`lrsc_contra`, SailLExcl's port of CoreLitBase; `qLD`, SailLRowKit).

THE RESERVATION POLICY (item 2; decisions Rev 3 delta 2): both rows, both halves, are stated at EVERY reservation
policy `Pr : BitVec 64 → Bool` (the SC's platform hook, a predicate of the physical address), over `pstepV2P Pr`: the
logic's world carries the policy (`HW.Pr`).  The proofs never inspect the policy's value: every SC's gate
`b := Pr x[rs1]` is a free Boolean (each of its values is handled), and the three `wp_sc` calls name the hart's world
(`(w := ⟨Pr, <prog>.img, M, 0⟩)`), so the gate's policy is the theorem's own `Pr`.
Scope of the statement: M-mode programs (the boot pins); the havoc half is about VALID runs (a run in which a hart
errs with its own promise outstanding is not one: HAVOC-PROM, an open owner question).
No `sorry`, no axiom, no `native_decide`.
-/
```

### Weak/Prom/SailLRowX.lean:69-71 (docstring; tokens: `plan §`)

```text
/-- **`O_lrScSc`** (plan §1.7): hart 0's memory labels are the LR, then `LExFail` (the first SC failed: its
memory-level failure answer, or no reservation match and its end), and later some `LExStore` (the second SC
succeeded).  Through `sc_match`/`sc_nomatch` (SailKSc.lean) this is the manual's `a1 = 1 ∧ a3 = 0`. -/
```

### Weak/Prom/SailLRowX.lean:236-243 (docstring; tokens: `item 2`, `plan §`)

```text
/-- **ROW 37, `sail_lrScSc`: LR;SC-fail;SC is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_lrScSc`; zalrsc.adoc
"Regardless of success or failure, executing an SC.W instruction invalidates any reservation held by this hart"),
through the one base logic: over every valid run of machine v2 over the Sail emission of `Prog.Lit.lrScSc`, hart 0's
memory labels are never the LR, `LExFail`, then a later `LExStore`; and no hart of a valid run is at a Sail error node
(`NoHavoc`, from the same adequacy call's `NoHavocRun`). The first SC's every branch ends with the end-of-SC `LExFail`
(`wp_bndSC`: the reservation cleared), so the second SC's success needs a reservation the state does not hold. Both
halves hold at every reservation policy `Pr` (item 2): the proof never inspects it (each SC's gate is a free Boolean).
Scope of the statement: M-mode programs (the boot pins); the havoc half is about valid runs (HAVOC-PROM open). -/
```

### Weak/Prom/SailLRowX.lean:263 (docstring; tokens: `plan §`)

```text
/-- **`O_lbLrsc`** (plan §1.7): both harts' first loads (`ld a0,(x)`, `ld a3,(z)`) return 0. -/
```

### Weak/Prom/SailLRowX.lean:346 (docstring; tokens: `M4`)

```text
/-- After a SUCCESSFUL SC and its end, `rd`'s view is the SC's result view (M4: `rd := [DLdRes]`). -/
```

### Weak/Prom/SailLRowX.lean:355-359 (docstring; tokens: `M4`)

```text
/-- **The LB+lrsc hart 0 in the logic** (`ld x10,(x8); lr.d x11,(x9); sc.d x12,x10,(x9); sd x12,(x18)`): `qLS` at
every step.  The SC's dependency (M4): on its success branch its EXT puts its write above `x10`'s view, which is
above every byte's source of the `ld` (the load's register write); the success register `x12`'s view is the SC's
timestamp, and the `sd`'s EXT puts its write above it.  On every other branch `x12 = 1`, so the `sd` writes 1 at
byte 0. -/
```

### Weak/Prom/SailLRowX.lean:563-570 (docstring; tokens: `CoreLitBase`, `M4`, `item 2`, `plan §`)

```text
/-- **ROW 5, `sail_lbLrsc`: LB+lrsc (the manual's `litmus_lb_lrsc`, mm-explanatory.adoc) is FORBIDDEN END TO END ON
SAIL** (plan §1.7 `O_lbLrsc`), through the one base logic: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.lbLrsc` (init `x = z = 1`), not both first loads return 0; and no hart of a valid run is at a Sail error
node (`NoHavoc`, from the same adequacy call's `NoHavocRun`). The dependency is through the SUCCESSFUL SC's result
register (M4): hart 0 proves `qLS`, hart 1 `qLD`, and `lrsc_contra` (SailLExcl, CoreLitBase's) closes the cycle
`t₁ = s₀ < t_z = s₁ < t₁`. Both halves hold at every reservation policy `Pr` (item 2): the proof never inspects it
(the SC's gate is a free Boolean). Scope of the statement: M-mode programs (the boot pins); the
havoc half is about valid runs (HAVOC-PROM open). -/
```

## Weak/Prom/SailOracle.lean

### Weak/Prom/SailOracle.lean:1-67 (block comment; tokens: `U-base`, `U-ledger`, `decisions`, `item 2`, `lane G`, `plan Q1`, `rev 2`, `series U`)

```text
/-
Weak/Prom: **THE ALLOWED-VERDICT ORACLE** (plan of record rev 2, series U, §1.8 item 2, §2 lane G; decisions Q8, Q12,
Q14).  A DRIVER, not a proof module: it is not imported by `Weak.lean` and is listed in `tools/ci/lint_allow.txt`.
Its verdicts are DIFFERENTIAL EVIDENCE, NOT THEOREMS.  Run it as

  `lake env lean --run Weak/Prom/SailOracle.lean <repo> <herd.logs> <shard> <shards> [cap=8] [only=<substr>]
     [nopr] [rows | ledger] [bytewise] [seed] [budget=<n>] [paths=<n>] [walkonly] [prof] [xlog=<log>]`

where `<repo>` is a checkout of `litmus-tests-riscv` (`08728edc`; kept OUT of the committed tree) and `<herd.logs>`
a herd log (`Observation <name> <Never|Sometimes|Always>` lines).

## The pipeline (one construct per step, nothing else)

1. PARSE (§1–§3, rewritten from U-base `LitmusParse`): a herd `.litmus` file into the model's own instructions through
   THE label resolver `Prog.Asm.assemble` (SAsm.lean), then THE program `Prog.SProg` (locations at the RAM addresses
   `locX` … `locD`, others at `0x80010000 + 0x1000·k`; initial GPRs and bytes as declared).  Scope selection as
   `notes/progress/S0P3.md:14-17` (the U-base parser's scope, then at most `cap` memory instructions, then no Zalasr
   `l*.aq`/`s*.rl`: the model has no such instruction, Mem.lean:222–255).
2. WALK (§5): each hart is driven ONE INSTRUCTION AT A TIME by THE walker `SailS0.wkX` over the model's cycle
   `riscvStepP Pr false` (SailExec.lean; compiled through `subst_cone%` and `Vtest.Model`'s `compile_cone%`), from
   `SProg.start`, against the image `SProg.img` (fetches) and a load-answer stream.  A step's labels are `LInstr`, the
   instances of the walk's templates (a read's answer bytes with timestamp 0), and the boundary's `LExFail` after an
   SC (Emit `bndStepP`): by `walk_run` (SailS0WalkRun.lean) every such stream IS a program-half run
   `progRun (PF.anyFab (pstepV2P Pr))` at every platform, with faithful fetches (every one: the walker tests Emit's
   exclusive-access guards, so a memory-level SC failure is included).  A walk failure (`none`), a trap, an
   `amocas` or a CMO STOPS the path (counted; a stop reachable by a consistent execution makes the test intractable).
   FENCE.TSO: the walker's barrier arm emits `barLabel tso` and then the parked half (`parkTm (ebarPark tso)`, the
   `LFence rw w` that `hstepP`'s parked arm emits at the next step), and `walk_inv_park`/`walk_run` cover it, so a
   FENCE.TSO program is walked like any other.  Such tests are flagged `tso` in the output.  A walk is a function of
   the hart's choices so far (answers, SC outcomes): walks are cached on them (`walkC`), across answers and across
   the domain's rounds.
3. ENUMERATE (§4–§5): every load-like read (`LLoad`/`LExLoad`/`LAmoLd`) branches over the ANSWER DOMAIN: the initial
   bytes and every store value seen (byte-wise when stores overlap partially); every SC write over the SC OUTCOME
   `sc ∈ {true, false}`; the reservation platform is `Pr := fun _ => true` (with `Pr a = false` an SC only fails
   without a write: the same events as `sc = false`, a failed SC being one `scFail` with no dependency).  The domain is
   a fixpoint over rounds, stopped at convergence or after `N + 1` rounds, `N` the store-like instructions: a value of
   a consistent execution is written by a chain of at most `N` stores (data, address and control dependencies and
   rf only go forward in gmo, rules 9–12), so the last round's domain holds every value a consistent execution reads.
4. CHECK (§6): for every combination of per-hart complete paths, `Ref.execOf img Ls g` over the gmo candidates `g`
   of `Ref.lins` (the value-independent `Ref.staticOrd`) and THE reference's decidable check `Ref.refCoreB`
   (`refCoreB_sound`/`_complete`: `refCoreB X = true ↔ rvwmoRef X`).  The candidates are enumerated depth-first
   exactly as `lins` lists them; a prefix is cut when a load's bytes differ from what the load value axiom gives
   whatever the rest of gmo (`valOk`: the gmo-latest earlier store, or the po-latest po-earlier store not yet
   placed, which rule 1 puts later in gmo), so a cut candidate fails `refCoreB` (switch `nopr` disables the cut).
   Every surviving candidate is decided by `refCoreB` itself.  The verdict on the condition's body is herd's:
   `Never` (no consistent execution satisfies it), `Always` (all do, and one exists), `Sometimes`.  A hart with no
   complete path, or no consistent execution at all, makes the test INTRACTABLE (never a verdict).
5. COMPARE (driver output; aggregation and the U-base comparison by `notes/progress/U-G.md`'s script): with herd's
   verdict for the test.

`rows` mode: the SLitmus programs against their repository files (the same encoded words, registers and bytes, or
the deviation of plan Q14), each run under the file's condition (plan Q14: deviated programs against herd's verdict
for the original).

`ledger` mode (§8; notes/progress/I5.md): the U-base tests whose U-ledger entries the litmus runner closes, each run
under its U-base condition and compared with U-base's verdict (FORBIDDEN: `Never`; ALLOWED: `Sometimes`/`Always`),
twice: over every execution, and over the executions in THE completeness scope only (`inScopeB`: `Ref.InScope`
decided; `rvwmo_completeP` would make a consistent one a machine-v2 run, no witness is kernel-checked here); a row
with a repository file (under `tests/`, mixed-size ones included) also runs the file and checks it equal to the row;
lane G's six `mach_` files run the same two ways (`GFILE`); and the DSL self-checks (against SLitmus; against the
parser).  `only=<name>` selects one row by name; `bytewise` makes the answer domain byte-wise everywhere (a check of
the whole-store shortcut, as `nopr` checks the cut); `seed` adds the condition's constants to every read's domain (a
check that the domain fixpoint, not the reference, does not decide a verdict); `xlog=<log>` adds a second
`Observation` log.  The corpus and `rows` modes are unchanged by the three switches' defaults.

No `sorry`, no axiom, no `native_decide`, no `implemented_by` (nothing here is proved; nothing proved depends on it).
-/
```

### Weak/Prom/SailOracle.lean:79 (module doc; tokens: `U-base`)

```text
/-! ## 1. Text utilities (from U-base `LitmusParse`) -/
```

### Weak/Prom/SailOracle.lean:425 (docstring; tokens: `U-base`)

```text
/-- The U-base parser's scope: a branch or jump to a label at or before it is out of scope ("backward branch"). -/
```

### Weak/Prom/SailOracle.lean:976-989 (module doc; tokens: `U-base`, `U-final`, `U-ledger`, `item 8`, `lane G`, `plan Q7`, `plan item`, `uvsxwtovlovs`)

```text
/-! ## 8. THE LEDGER ROWS (plan item 5: the oracle rows U-ledger §13 planned and lane G did not run)

U-final §8 item 8's 27 tests (7 of plan Q7's forbidden rows, 20 allowed tests), two U-base tests whose theorems are
recorded losses but whose SPEC-level claim this driver decides (`mixSca`, Q5; `tornT`, Q9: evidence only, their
classification is unchanged; tornT always with the byte-wise answer domain, since its whole-store domain has no torn
value), one row that is NOT U-base's (`lbMisaObs`, evidence only: lbMisa with hart 0's first load kept, the outcome
U-base's docstring states), and ten DSL SELF-CHECKS (U-base bodies whose SLitmus translation exists).  Every body
below is U-base's `Weak/Prom/RefTests.lean` (`tornT`: `MachTornWit.lean`) VERBATIM at `uvsxwtovlovs`, under the DSL
of this section, which maps U-base's small ISA (its `RefProg.lean` `Instr`) to the model's own instructions through
`Prog.Asm`, and U-base's addresses `X = 0x1000` … `D = 0x7000` to `locX` … `locD` (SLitmus's deviation; the parser
puts the litmus names `x` … `d` at the same addresses).  Two DEVIATIONS, both in lbMisa: U-base's small-ISA read
`.csrr 10 misaV` is `csrr 10 misaV`, the model's `csrrs a0, misa, x0`; and `misaV` is the model's boot `misa`
(MachCSL/BootReset.lean:77), checked against the start file at run time (U-base chose `0x101105`).  The verdict a
row expects is U-base's: FORBIDDEN (`forbiddenRef`) is `Never`; ALLOWED (`allowedRef`) is `Sometimes` or `Always`. -/
```

### Weak/Prom/SailOracle.lean:1000 (docstring; tokens: `U-base`)

```text
/-- A U-base test as data (U-base `RefProg.lean` `Test`, without its I/O regions: none of these has one). -/
```

### Weak/Prom/SailOracle.lean:1010 (docstring; tokens: `U-base`)

```text
/-- `n`-byte little-endian initial value `v` at `a` (U-base `ini`). -/
```

### Weak/Prom/SailOracle.lean:1019 (module doc; tokens: `U-base`)

```text
/-! The small ISA as the model's instructions (U-base RefTests.lean:31–57; U-base's loads sign-extend, as `Asm`'s). -/
```

### Weak/Prom/SailOracle.lean:1041-1042 (docstring; tokens: `U-base`)

```text
/-- U-base's `.csrr rd v` (a read of a CSR no instruction writes): the model's `csrrs rd, misa, x0`; its value is the
model's (`_v` is U-base's, unused). -/
```

### Weak/Prom/SailOracle.lean:1044 (docstring; tokens: `U-base`)

```text
/-- DEVIATION: the model's boot `misa` (MachCSL/BootReset.lean:77, MachCSL/HwConfig.lean:50); U-base `0x101105`. -/
```

### Weak/Prom/SailOracle.lean:1050 (module doc; tokens: `U-base`)

```text
/-! ### The bodies (U-base, verbatim; `ledger_diff.py` checks them) -/
```

### Weak/Prom/SailOracle.lean:1052 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:84
```

### Weak/Prom/SailOracle.lean:1056 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:98
```

### Weak/Prom/SailOracle.lean:1060 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:124
```

### Weak/Prom/SailOracle.lean:1064 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:146
```

### Weak/Prom/SailOracle.lean:1068 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:161
```

### Weak/Prom/SailOracle.lean:1073 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:167
```

### Weak/Prom/SailOracle.lean:1079 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:190
```

### Weak/Prom/SailOracle.lean:1084 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:237
```

### Weak/Prom/SailOracle.lean:1088 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:245
```

### Weak/Prom/SailOracle.lean:1092 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:253
```

### Weak/Prom/SailOracle.lean:1096 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:263
```

### Weak/Prom/SailOracle.lean:1102 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:278
```

### Weak/Prom/SailOracle.lean:1106 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:289
```

### Weak/Prom/SailOracle.lean:1110 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:294
```

### Weak/Prom/SailOracle.lean:1114 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:298
```

### Weak/Prom/SailOracle.lean:1117 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:301
```

### Weak/Prom/SailOracle.lean:1120 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:305
```

### Weak/Prom/SailOracle.lean:1124 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:309
```

### Weak/Prom/SailOracle.lean:1127 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:310
```

### Weak/Prom/SailOracle.lean:1130 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:311
```

### Weak/Prom/SailOracle.lean:1133 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:312
```

### Weak/Prom/SailOracle.lean:1136 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:315
```

### Weak/Prom/SailOracle.lean:1140 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:319
```

### Weak/Prom/SailOracle.lean:1144 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:325
```

### Weak/Prom/SailOracle.lean:1148-1151 (line comments; tokens: `U-base`, `item 5`)

```text
-- NOT U-base (item 5): lbMisa with hart 0's loaded value kept (`mv a5, a0` before the `csrr`), under the outcome
-- U-base's docstring states, "both loads = M" (U-base RefTests.lean:322-323), which its condition cannot observe
-- (`a0` is overwritten).  ALLOWED iff the `csrr`'s write of `a0` carries no dependency on the load (misa is outside
-- THE CSR table, Base.lean `csrReg`: role D-4), so hart 0's store is not ordered after its load.
```

### Weak/Prom/SailOracle.lean:1155 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:346
```

### Weak/Prom/SailOracle.lean:1159 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:351
```

### Weak/Prom/SailOracle.lean:1165 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:377
```

### Weak/Prom/SailOracle.lean:1169 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:383
```

### Weak/Prom/SailOracle.lean:1172 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:386
```

### Weak/Prom/SailOracle.lean:1176 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:390
```

### Weak/Prom/SailOracle.lean:1180 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:395
```

### Weak/Prom/SailOracle.lean:1183 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:396
```

### Weak/Prom/SailOracle.lean:1186 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:399
```

### Weak/Prom/SailOracle.lean:1193 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:406
```

### Weak/Prom/SailOracle.lean:1198 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:411
```

### Weak/Prom/SailOracle.lean:1203 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:416
```

### Weak/Prom/SailOracle.lean:1208 (line comments; tokens: `U-base`)

```text
-- U-base RefTests.lean:421
```

### Weak/Prom/SailOracle.lean:1214 (line comments; tokens: `U-base`)

```text
-- U-base MachTornWit.lean:32
```

### Weak/Prom/SailOracle.lean:1218-1220 (docstring; tokens: `U-base`, `U-ledger`)

```text
/-- A ledger row: U-base's name, the test, U-base's verdict (`true`: FORBIDDEN), and the repository file (relative to
`tests/`) it was structurally equal to at U-base (U-verdicts.md §1: 31/31), or the nearest corpus test (isa2, wrc;
U-ledger §13.2). -/
```

### Weak/Prom/SailOracle.lean:1226 (docstring; tokens: `U-ledger`)

```text
/-- Evidence only: no U-ledger entry takes this row as its successor (mixSca: Q5; tornT: Q9; lbMisaObs). -/
```

### Weak/Prom/SailOracle.lean:1267-1270 (docstring; tokens: `U-base`)

```text
/-- THE DSL SELF-CHECK: U-base bodies with a reviewed SLitmus translation (`prog_wf`); each must give the same words,
registers and bytes as its `Prog.Lit` row.  Every DSL helper above is exercised: `li`, `lw`/`sw`, `ld`/`sd`,
`lh`/`sh`/`sb`, `ori`, `addi`, `xor`, `add`, the three fences, `amoswapW` with aq and with rl, `amoaddW`,
`lrW`/`scW`, `lrD`/`scD`, `ini`. -/
```

### Weak/Prom/SailOracle.lean:1293-1295 (docstring; tokens: `U-ledger`, `lane F`)

```text
/-- Lane G's six `mach_` oracle rows (U-ledger §13.4), whose MACHINE level lane F argued without the completeness
scope ("a verdict implies a consistent execution", U-ledger.md:997): their files, run over every execution and over
the in-scope ones, so that every `mach_` oracle row's level is decided by one rule.  Evidence only. -/
```

### Weak/Prom/SailOracle.lean:1327 (docstring; tokens: `plan Q1`)

```text
/-- The catalogue rows against their repository files (plan Q14). -/
```

### Weak/Prom/SailOracle.lean:1338-1339 (docstring; tokens: `plan Q1`)

```text
/-- The deviated rows (plan Q14): addrpo under its forbidden outcome `ob 0 0 1 ∧ ob 1 0 locZ` (as final registers
`0:a0 = 1 ∧ 1:a1 = locZ`), mpPtr under `true` (every run; a stop reachable by a consistent execution is reported). -/
```

### Weak/Prom/SailOracle.lean:1379-1380 (docstring; tokens: `U-base`)

```text
/-- ONE LEDGER ROW: its verdict under U-base's condition over every execution and over the in-scope ones (`in=`), the
expectation from U-base's verdict, its file, its flags; one `LEDGER` line (notes/progress/I5.md, the record). -/
```

### Weak/Prom/SailOracle.lean:1415-1416 (docstring; no token hit; edited by the move)

```text
/-- ONE LANE-G FILE (`Ledger.gFiles`) over every execution and over the in-scope ones: the level of a lane-G `mach_`
oracle row (one `GFILE` line, under the file's own condition). -/
```

### Weak/Prom/SailOracle.lean:1487 (line comments; tokens: `plan Q1`)

```text
-- the two deviated rows of plan Q14 (manual tests, no herd verdict): addrpo's forbidden outcome, mpPtr's runs
```

## Weak.lean

### Weak.lean:91 (module doc; tokens: `jj`, `weak-archive`)

```text
/-! # Weak — the weak-memory (RVWMO) development over the Sail RISC-V model: machine v2 (Weak/Prom/Machine.lean), its Sail emission, the Sail-level logic and examples, and the RVWMO spec over label streams with the completeness proof. Earlier lines are on the jj bookmark `weak-archive`. -/
```

## The allow-listed rephrasings in protected blocks (OLD at `yxzvxplktzyu` / NEW; quoted for `notes/progress/I7.md`)

In a protected block (the docstring of a row root or of a trusted declaration) the move only deleted provenance spans, except in these two blocks, each an allow row of the lane's `allow-litmus.txt`.  The first is the I6 Q16 hand-on: item 6's recorded wording for why `NoHavoc addrpo` is not proved (the kit, not the walker, cannot follow the trap path); the file header of SailLRowD.lean says the same, with the pointer `notes/progress/U-final.md §8, entry 2`.  Both disclosures ("NOT PROVED (not known false)"; "accepted and disclosed, provisional, open for owner review") are unchanged.

### Weak/Prom/SailLRowD.lean `sail_addrpo_valid` (B lines 1363-1371)

OLD:
```text
/-- **`sail_addrpo_valid`** (plan §1.7 row 18, manual `litmus:addrdatarfi_no`; the fallback `sail_<row>_valid`,
`SailForbidden`'s first component): at every reservation policy `Pr`, over every valid run of machine v2 over the Sail
emission of `Prog.Lit.addrpo`, not (hart 0's `x` load returns 1 and hart 1's pointer load returns `&z`), through the
logic and `sail_adequacy_g` with the escape `EAd` (hart 1's pointer is not `&z`), which refutes the outcome directly;
outside it, rule 13 (`addrpo_h1`) and the fence (`addrpo_h0`) give `ts_x > s_y1 = ts_y > s_x = ts_x`. `NoHavoc addrpo`
is NOT PROVED (not known false): valid runs dereference `y`'s initial value 0, a PMA fault whose trap path the walker
cannot follow (the A1c arms, U-final §8 item 2). (`y` holds the image's 0 byte, `SProg.img`; address 0 is outside
`bootPMA`; the trap goes to `mtvec = 0`, `Prog.file_mtvec_eq`. A trap is not an error node, and no error node is known
to be reachable.) Scope of the statement: M-mode programs (the boot pins). -/
```
NEW (lines 1362-1371):
```text
/-- **`sail_addrpo_valid`** (row 18, manual `litmus:addrdatarfi_no`; the fallback `sail_<row>_valid`,
`SailForbidden`'s first component): at every reservation policy `Pr`, over every valid run of machine v2 over the Sail
emission of `Prog.Lit.addrpo`, not (hart 0's `x` load returns 1 and hart 1's pointer load returns `&z`), through the
logic and `sail_adequacy_g` with the escape `EAd` (hart 1's pointer is not `&z`), which refutes the outcome directly;
outside it, rule 13 (`addrpo_h1`) and the fence (`addrpo_h0`) give `ts_x > s_y1 = ts_y > s_x = ts_x`. `NoHavoc addrpo`
is NOT PROVED (not known false): valid runs dereference `y`'s initial value 0, a PMA fault whose trap path the KIT
cannot follow (no class lemma for a faulting access or a CSR write, and the M-mode trap breaks the pins; the
walker itself walks a trap cycle: the closed runs of CplClosed.lean). (`y` holds the image's 0 byte, `SProg.img`;
address 0 is outside `bootPMA`; the trap goes to `mtvec = 0`, `Prog.file_mtvec_eq`. A trap is not an error node, and
no error node is known to be reachable.) Scope of the statement: M-mode programs (the boot pins). -/
```

### Weak/Prom/SailLRowD.lean `sail_mixSca` (B lines 1597-1604)

OLD:
```text
/-- **`sail_mixSca`** (plan §1.7 row 32 = 26j, mixed-size SCA; no `ref_`, decisions Q5): A `sb 1,(x)` ‖ B `sh
0x0202,(x)` ‖ C `lh a0,(x)` — C reading `0x0201` with the final byte at `x` being 2 is FORBIDDEN on Sail at every
reservation policy `Pr`, through the logic: C's byte 0 is A's store and byte 1 is B's (the load value), B is the last
writer of `x` (`last_order`), so B's write to `x` lies between C's two sources, against C's single read point (M9,
`mixSca_h2`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call). Scope of the
statement: M-mode programs (the boot pins); the outcome is MIXED-SIZE (outside NA-6, so no `ref_`), stated over machine
v2's byte-wise memory only. mixSca has no machine witness (no `mixSca_mach`), so both halves rest on valid runs that are
not witnessed (item 1, owner question Q6: accepted and disclosed, provisional, open for owner review). -/
```
NEW (lines 1597-1605):
```text
/-- **`sail_mixSca`** (row 32 = 26j, mixed-size SCA; no `ref_`): A `sb 1,(x)` ‖ B `sh
0x0202,(x)` ‖ C `lh a0,(x)` — C reading `0x0201` with the final byte at `x` being 2 is FORBIDDEN on Sail at every
reservation policy `Pr`, through the logic: C's byte 0 is A's store and byte 1 is B's (the load value), B is the last
writer of `x` (`last_order`), so B's write to `x` lies between C's two sources, against C's single read point (M9,
`mixSca_h2`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call). Scope of the
statement: M-mode programs (the boot pins); the outcome is MIXED-SIZE (outside NA-6, so no `ref_`), stated over machine
v2's byte-wise memory only. mixSca has no machine witness (no `mixSca_mach`), so both halves rest on valid runs that are
not witnessed (owner question Q6 of notes/progress/I1.md: accepted and disclosed, provisional, open
for owner review). -/
```
