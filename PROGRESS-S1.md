# S-1 progress — the Sail hart kit for the fragment (plan `~/dev/weak-orch/promising/S1_plan.md` rev 3; brief `S1_prompt.txt`)

## Status (top, 2026-11-20 16:00): DONE, GREEN — every §2 core class + the widths; acceptance (b) green; NO KILL FIRES

`lake build Weak.Prom.SailKAll` green (all 15 SailK files).  49 class lemmas + `sail_mpFF_K`, each `#print axioms` =
propext, Classical.choice, Quot.sound + counted `bv_decide` certificates (6–23 per lemma; 320 distinct in all, 19 of
them S-0b's).  No sorry/axiom/native_decide/opaque/implemented_by; new files only; no existing file edited; no root
edit; no git/jj.
* C1 `lw_k` SailKLd:77, `ld_class` :106, `lb/lh/lbu/lhu/lwu_class` SailKWid:91/97/103/109/115.
* C2 `sw_class` SailKSt:102, `sd_class` SailKSd:20, `sb/sh_class` SailKWid:121/130.
* C5 `fence_ww/_r_rw/_rw_rw/_r_r` SailKFence:158/166/174/182.   C7 `jal_class` SailKJal:124.
* C3 `addi/slti/sltiu/xori/andi/slli/srli/srai_class` SailKAlu:249–298, `ori_class` SailKOri:126 (Zicbop prefetch
  words covered, no premise: 14 walks).
* C4 `sub/sll/slt/sltu/xor/srl/sra/or/and_class` SailKAluR:108–156, `add_class` :181 (Zihintntl `ntl.*` covered).
* C6 `b{eq,ne,lt,ge,ltu,geu}_{t,n}` SailKBr:173–269.   C8 `lui_class` SailKLui:116, C9 `addiw_class` :131.
* (a) value functions `ldVal`, `aluVal`, `brCond`, `luiVal`, `addiwVal`, `stBytes`; Sail-free ties
  `aluVal_ref_{add,sub,xor,or,and,sll,srl,sltu,slt,mul}`, `brCond_ref`.  OPEN: `aluVal_ref_sra`, `ldVal`'s and
  `luiVal`/`addiwVal`'s RefProg ties.
* NOT DONE (optional rest): `mul` (`execute_MUL` via `mult_to_bits_half`; needs an Int-product tie).
* Measurements: 2,811 new lines (budget 3k; hard 4.5k).  S-1 CI total (sum of the 15 files' build times on the VM)
  ≈ 613 s ≈ 10.2 min (kill 60 min): Gpr 4.7, Kit 4.2, St 42, Sd 42, Fence 14, Jal 6.6, Ld 16, Mp 1.4, Alu 26, AluR 40,
  Br 57, Lui 7.6, Ori 170, Wid 181 s.  Slowest LEMMA `ori_class` 170 s (14 walks) < 5 min; per class: C3 196 s,
  C1 197 s, C2 ≈ 110 s, C6 57 s — all < 20 min.  maxHeartbeats 4,000,000 everywhere.

## CHECKPOINT REPORT (1.5k lines, 2026-11-20 13:00) — GREEN, NO KILL FIRES

Classes done (plan §3 shape `KStep`, SailKKit.lean:44; premises `KPre` + `KAddr` for C1/C2 only):
* C2 `sw_class` SailKSt.lean:102, `sd_class` SailKSd.lean:20.
* C5 `fence_ww` SailKFence.lean:158, `fence_r_rw` :166, `fence_rw_rw` :174, `fence_r_r` :182 (i/o bits symbolic).
* C7 `jal_class` SailKJal.lean:124 (`jal x0`, any 20-bit offset; two `LCtrl []`; next PC `PC + sext (off ++ 0)`).
* C1 `lw_k` SailKLd.lean:77 (S-0b `lw_class` restated, no walk), `ld_class` SailKLd.lean:106 (walked).

ACCEPTANCE (b): `sail_mpFF_K` (SailKMp.lean:307) — the statement of `sail_mpFF` (SailS0Mp.lean:537), re-derived with
the per-position emission lemmas `em0K`/`em1K` (SailKMp.lean:113, :154) as INSTANCES of `sw_class`, `fence_ww`,
`fence_r_rw`, `jal_class`, `lw_k` (via the program-agnostic converter `kToPin`, :58).  The old proof is untouched.
`#print axioms sail_mpFF_K`: propext, Classical.choice, Quot.sound + 49 `bv_decide` certificates.
* mpFF-SPECIFIC emission lines: OLD 415 (SailS0Emit §4's 48 head/tail kernel checks, 275 lines; SailS0Run
  `em0`/`em1`/`emH`, ~140) → NEW 100 (SailKMp §2: `pinv`, `em0K`, `em1K`, `emHK`), −76 %.  (Not counted as
  mpFF-specific: the converter §1, 74 lines, program-agnostic; §3, 165 lines = SailS0Run `run_spec` + SailS0Mp
  `mp_runs`/`frozen`/`mp_full`/`sail_mpFF` copied verbatim with the new emission lemma — a proof term fixes its
  lemmas, so they cannot be shared without editing existing files.)
* ELABORATION of the mpFF-specific emission: OLD 4 min 42 s (SailS0Emit) + 2.0 s (SailS0Run) → NEW 1.4 s (all of
  SailKMp.lean).  The class lemmas it instantiates are one-time, program-agnostic costs: `sw_class` 27 s (file),
  4 fences 15 s, `jal_class` 6.5 s, `lw_k` 0 s (S-0b's `lw_class`, 168 s, built once in S-0b).

## Measurements (checkpoint)
| lemma | file:line | lines (statement+proof) | elaboration | bv_decide certificates |
|---|---|---|---|---|
| `sw_class` | SailKSt:102 | 6 (+ shared `st_proof` 26) | walk 23.7 s, file 27 s | 7 |
| `sd_class` | SailKSd:20 | 6 | walk 24.1 s, file 26 s | 7 |
| `fence_ww`/`r_rw`/`rw_rw`/`r_r` | SailKFence:158–188 | 4 each (+ shared `fn_proof`/`fn_fin` 22) | file 15 s (≈ 2.5 s each) | 8 each |
| `jal_class` | SailKJal:124 | 12 (+ `jl_fin` 14) | 2 walks × 1.5 s, file 6.5 s | 14 |
| `lw_k` | SailKLd:77 | 10 | < 1 s (reuses `lw_class`) | 19 (= `lw_class`'s) |
| `ld_class` | SailKLd:106 | 32 | walk 14.4 s, file 17 s | 8 |
| `sail_mpFF_K` (+ `em0K`/`em1K`) | SailKMp:307 | 100 mpFF-specific | file 1.4 s | 49 (all inherited) |
* Shared kit: SailKGpr 93 lines (4.7 s; the 32-case GPR leaves `kxRX`/`kxWX`, `kWrTm`), SailKKit 411 lines (3.9 s;
  statement shape, store/barrier sub-facts, field lemmas of the R/I shapes, 8-byte path, `kTail`, `kCompose`,
  `kStep_of`).
* S-1 CI total so far (sum of the 8 files' build times on the VM): ≈ 102 s (kill: 60 min).
* maxHeartbeats TUNED at the checkpoint: 40,000,000 (S-0b) → 4,000,000 for every lemma (all green at 4 M).
* CONE (§4 (c)) of `sw_class` (`lake env lean --run tools/cone/Cone.lean Weak.Prom.SailKSt Weak.Prom.SailK.sw_class`):
  48,891 lines, 2,492 decls: the Sail model (LeanRV64D.* + Sail.*) 42,573 lines / 1,549 decls trusted by name, Lean core
  Init 5,379, MachCSL 154, Weak.* 785 (WeakDeps 294, Emit 173, SailS0Walk 88, WeakEvLang 61, Machine 52, SailS0Emit
  31, HartLift 27, WeakMem 20, SailKKit 16, SailKSt 15, SailS0bLw 5, WeakInterp(Proj) 3).
* Lines: 1,481 new (8 files) at the checkpoint (budget 3k, hard stop 4.5k).

## Kills (§5) at the checkpoint: NONE FIRES
* per lemma > 400 lines / > 5 min: largest `ld_class` 32 lines; slowest walk 24.1 s (`sd_class`).
* per class > 20 min: C2 53 s, C5 15 s, C7 6.5 s, C1 17 s.  S-1 CI 102 s.  Total 1,481 lines.
* premise beyond §3's kinds: none (`KPre` = pins + PC aligned in RAM + encoding at PC; `KAddr` for C1/C2 only).
  `jal`: no target premise (`jump_to`'s bit-1 test is split inside the proof, both arms no trap: Zca enabled).

## Method (as planned, §5)
* ONE head walk per lemma (`cyHead`, at SYMBOLIC `mt`: the file agrees with `cfgPin` only, `mip` free; `mstatus.MIE = 0`
  makes the dispatch `none` for any `mip` — the walker decides it by `simp`, no lemma needed) + the ONE shared tail
  `kTail` (2 × 2 closed cases, walked at a symbolic file, < 1 s) + `kCompose`/`kStep_of` (pins DERIVED once,
  `agree_of_frame`).
* The S-0b stepper `xk_walk` is reused UNCHANGED (no copy): the two events it does not walk are given to it as
  SUB-FACTS through its existing hook — `kxStore` (the request's value/kind read off by evaluation) and `kxBarO`
  (a barrier behind an irreducible `kBarO`, so the stepper's `whnf` never exposes the bare event); FENCE's pair
  discriminant is split by the program equation `exFence_eq` (same program, proved by 16 closed cases).
* Instruction fields by FORMAT, not by class: R-shape `rF_*`/`rG_*` (R/S/B-type), I-shape `iF_*`/`iG_*`, J-shape
  `jF_*`, FENCE-shape `fF_*` — one `bv_decide` each, shared by every class of the format.
* Pitfalls found: (1) `binrel%` coerces `x ++ y = z` (widths `7+5` vs `12`) through `setWidth`: every field lemma
  carries explicit width ascriptions (else `bv_decide` "counterexamples" a true statement).  (2) A walk's lemma list
  must not hold NEAR-MISS lemmas (`sw_split` while walking `sd`): the side-condition engine's `isDefEq` then unfolds
  `BitVec.append` on symbolic words and never returns (22 min, `sd` at 40 M heartbeats); fixed by passing the
  split lemma as a macro argument.

## Increment log
1. Weak/Prom/SailKGpr.lean — `capFree`, `kRdLab`/`kRdIx`, `kxRX`/`kxWX` (32 cases, at `ixL w`), `kWrTm`, `okW`.
2. Weak/Prom/SailKKit.lean — shared kit (above).
3. Weak/Prom/SailKSt.lean — C2 `sw_class`; Weak/Prom/SailKSd.lean — C2 `sd_class`.
4. Weak/Prom/SailKFence.lean — C5 four combinations.
5. Weak/Prom/SailKJal.lean — C7 `jal_class`.
6. Weak/Prom/SailKLd.lean — C1 `lw_k`, `ld_class`, `ldVal`, `ldTm`.
7. Weak/Prom/SailKMp.lean — acceptance (b) `sail_mpFF_K`.
Next: C3 (alu-imm), C4 (alu-reg), C6 (branches), C8/C9 (lui, addiw), (a)'s Sail-free value lemmas.

## After the checkpoint (2026-11-20 14:00)
8. Weak/Prom/SailKAlu.lean — C3 `addi`/`slti`/`sltiu`/`xori`/`andi`/`slli`/`srli`/`srai` GREEN (file 26 s; 7–8
   certificates each); `aluVal` + Sail-free `aluVal_ref_{add,sub,xor,or,and,sll,srl,sltu,mul,slt}` (`sra`: open).
   `ori` NOT DONE: `ori x0, rs1, imm` with `imm[4:0] ∈ {0,1,3}` is Zicbop's `prefetch.{i,r,w}` in the pinned
   configuration (`Zicbop.supported = true`); the decoder's test is symbolic in `rd`/`imm`, and the prefetch arm's
   execution (`execute_ZICBOP`, InstsEnd.lean:17600) runs `translateAddr` + `phys_access_check` on a SYMBOLIC block
   address (PMA region matching).  Both arms end in `pure ()` with no label and no write, so the §3 statement is true
   for `ori` with no extra premise, but the prefetch case needs a walk of the PMA check at a symbolic address (case
   split per region) — not attempted yet.
9. Weak/Prom/SailKAluR.lean — C4 `add`/`sub`/`sll`/`slt`/`sltu`/`xor`/`srl`/`sra`/`or`/`and` GREEN (file 40 s).
   `add x0, x0, x2..x5` is Zihintntl's `ntl.*` (supported): covered by case split (4 closed walks + `add x0,x0,rs2`).
10. Weak/Prom/SailKBr.lean — C6, 12 lemmas GREEN (file 57 s); `brCond`, `brCond_ref` (Sail-free).
11. Weak/Prom/SailKLui.lean — C8 `lui`, C9 `addiw` GREEN (7.6 s); `luiVal`, `addiwVal`.
12. Weak/Prom/SailKOri.lean — C3 `ori` GREEN (170 s): the prefetch arm walked per PMA region of the 64-byte block
    (`pmaIdx`, `pmaB0/1/2`, `pmaN`, `maskAl`, `addSubC`) — the earlier "not done" note (item 8) is superseded.
13. Weak/Prom/SailKWid.lean — `lb`, `lh`, `lbu`, `lhu`, `lwu`, `sb`, `sh` GREEN (181 s); the 1/2-byte path
    (`pmaRam1/2`, `pageIn1/2`) moved into SailKKit; SailKSt's walk list extended (`sw`/`sd` re-checked green).
14. Weak/Prom/SailKAll.lean — the S-1 import closure (CI target).
