# S-2 progress — the examples over Sail through ONE base logic (plan `~/dev/weak-orch/promising/S2_plan.md` rev 3; brief `S2_prompt.txt`)

## Status (top, 2026-11-20): DONE, GREEN — P1–P5 delivered; NO KILL FIRES
`lake build Weak.Prom.SailLAll` green (all 11 SailL files).  New files only (Weak/Prom/SailL*.lean); no existing file
edited (Machine.lean, Emit.lean, Mini, Prom untouched); Weak/Mini stays Sail-free; no root edit; no git/jj.
No sorry/axiom/native_decide/opaque/implemented_by.

### The vetted statements (P5) and their axioms
* `sail_adequacy` SailLAdeq.lean:118 — over `PF.validRun pstepV2 img d0 ps M run`, given `∀ h s, ps[h]? = some s →
  ⊢ wp img M h (Ψ h) s` and `∀ h, Ψ h []`: (ii) `∀ h k, Ψ h ((run.trace h).take k)` ∧ (iii) partition ∧ (iii') no
  fulfil twice ∧ (v) `run.traceWf M`.  Axioms: propext, Classical.choice, Quot.sound (0 bv_decide).
* `sail_adequacy_text` SailLAdeq.lean:258 — the same with `Ψ h := guarded (textOf img T) (Q h)` and `hQT : ∀ h τ, Q h τ →
  ∀ e ∈ τ, e.2.isSome → wrOff T e.1` ⟹ (ii) `Q h` UNGUARDED at every prefix ∧ (iii) ∧ (iii') ∧ (v).  0 bv_decide.
* `sail_mpFF` SailLMp.lean:218 — `∀ d0 M run, PF.validRun pstepV2 (imgF mpFFP locsMP) d0 (psF mpFFP locsMP) M run →
  ¬ (run.obsLoad 1 0 = some 1 ∧ run.obsLoad 1 1 = some 0)`.  No premise.  49 bv_decide certificates (= `sail_mpFF_K`).
* `sail_lbdd` SailLLb.lean:198 — `… (imgF lbddP locsLB) d0 (psF lbddP locsLB) M run → ¬ (run.obsLoad 0 0 = some 1 ∧
  run.obsLoad 1 0 = some 1)`.  No premise.  39 certificates.
* `sail_mpLoop` SailLLoop.lean:406 — `… (imgF loopP locsLP) d0 (psF loopP locsLP) M run → ∀ h, qLoopP (run.trace h)`
  (every data load right after a flag load of 1 returns 1).  No premise, no done premise (Löb).  45 certificates.
The programs are Mini's own (`mpFFP`, `lbddP`, `loopP`, Weak/Mini/Lit*.lean) as Sail binaries (P1).

### Cones (`lake env lean --run tools/cone/Cone.lean Weak.Prom.SailLAll <Decl>`; statement cones, lines)
| statement | total | Sail model (LeanRV64D+Sail, by name) | Lean core | Iris | MachCSL | Weak.* |
|---|---|---|---|---|---|---|
| `sail_adequacy` | 56,242 | 42,573 | 7,867 | 3,186 | 1,038 | 1,578 |
| `sail_adequacy_text` | 56,254 | 42,573 | 7,867 | 3,186 | 1,038 | 1,590 |
| `sail_mpFF` | 54,199 | 43,830 | 7,408 | 22 | 1,202 | 1,731 |
| `sail_lbdd` | 54,191 | 43,830 | 7,408 | 22 | 1,202 | 1,723 |
| `sail_mpLoop` | 54,201 | 43,830 | 7,387 | 22 | 1,202 | 1,754 |
* Weak.* of `sail_adequacy`: Machine 737, Emit 359, WeakDeps 294, WeakEvLang 61, SailLLogic 48, CoreDefs 30, SailLAdeq 26,
  WeakMem 20, rest 3.  `_text` adds SailLAdeq 8 (guard, textOf, wrOff), SailS0Walk 4 (`fetchOk`).
* Weak.* of `sail_mpFF`: Machine 705, Emit 361, WeakDeps 294, SailLMp 66, WeakEvLang 61, Mini.Prog 56, SailLProg 55 (P1),
  CoreDefs 32, SailS0Emit 30 (`bootF`, pins), WeakMem 20, Mini.LitMpFF 10, Mini.Val 8, MachSail 5, SailK* encodings 20,
  rest 8.  (Spike's `sail_mpFF`: Weak.* 1,597.)  `sail_lbdd`: SailLLb 62, Mini.LitLbdd 6.  `sail_mpLoop`: SailLLoop 87
  (`qLoopP` + Q-shapes), SailLRules 13 (`memEvS`, `isMemL`), Mini.LitLoop 9.
* MachCSL = the device-fabric type `DevStates` (Dev.Virtio 458, Uart 183, Plic 146, DevLang 121, Fabric 41, DevIds 29),
  TsoMem 32, Lang 16; the examples add Platform 64, UExecAluGpr 39, ArchReset 35, BootRun 25 (boot file).
* The Sail model: ZicsrInsts 22,000, InstsEnd 9,298, PlatformConfig 3,833, ValidateConfig 1,061, Defs 970, …

### Measurements
* Lines (new): Logic 168, Adeq 284, Walk 353, Rules 600, Leaf 186, Prog 133, View 334, Mp 281, Lb 258, Loop 478, All 11
  = 3,086 (budget 4k, hard stop 6k).
* Files' elaboration (VM, cached deps): Logic 0.8 s, Adeq 0.7 s, Walk 1.2 s, Rules 2.6 s, Leaf 5.7 s, Prog 0.9 s,
  View 0.9 s, Mp 1.0 s, Lb 1.2 s, Loop 1.5 s.
* `wp_walk` SailLWalk.lean:169 (the theorem 185 lines, its file 353 with `walk_step`/`walk_sil`/`walk_doom`), 1.2 s.

### Kills (§4): NONE FIRES
* Premise beyond the test's own: none (the three verdicts have no premise; the adequacies only the logic's own).
* Leaf premise beyond `KPre`/`KAddr`: none on the instruction.  Every leaf rule also takes `bndClean ix` — the hart's
  state is at a clean boundary (the analogue of Mini's `f.q = []`; `hartInit` has `ixNone`, `bndClean_none`, and every
  class step returns `bndClean (ixL w)` in its `KEnd`) — and the client's Ψ obligation (Mini's rules have it too).
* `wp_walk` 353-line file / 1.2 s (kill 700 / 5 min).  Examples vs Mini: Mp 281/480, Lb 258/304, Loop 478/718.
* Headline Ψ naming `RegFile`/`Ix`: no — the Ψ's are `QsMPS`/`QsLBS`/`QsLP`, trace patterns of `memEvS`.
* Total 3,086 < 6k.

### Design notes (as built)
* P2/P3: the hart state IS `HState` (no front end, no LP view); `wp_walk` follows `wk` event by event with one `wpH_lift`
  per event; an unfaithful fetch goes to `wp_doom` (`walk_doom`, D := ¬ fetchesOk F).  `WObl`/`WK` = the walk's
  obligation (Q of every walk-consistent prefix) and continuation (complete template instances, `mrun`).
* The rules' Ψ is `ΨR F R := guarded F (R ∘ memEvS)` (Mini's `fun τ => Q (memEv τ)`); memory entries `memEvS` = every
  load-like/write label (fetches, LSilent, LRegW, LCtrl, LInstr, LFence are not memory entries).
* Quiet-post calculus (SailLRules §2–3b): `qdet`/`qpost`/`qWs` (silent, regW, ctrl, instr, fence: deterministic),
  `fpost` (fetch; `vf` existential), `fr` (the front: LInstr, fetch, LCtrl []), `stPost`/`ldPost`; continuations name the
  post state `ws'` with an equation (`⌜ws' = …⌝`).
* Loads: the obligations needing the load window are stated under `noCmo M →` (a CMO in `M` could make a load cite an
  invalidate, `invalCite`); `noCmo M` is derived at the end from the Q's (`noCmo_of`: every message's fulfilling entry
  is one of the harts' stores).
* P1: the assembler `encF` IS the S-1 class encodings (`asm = xxEnc` by `rfl`); backward targets are PC-relative
  offsets `2 (tgt - k)` halfwords; `j .` (`jEnc 0`) after every text (`wp_spin`, Löb); start file `regsF` = power-on
  file, GPRs from F's `regs0` (relocated `reloc locs`), `PC := codeBase h`, the M-mode pins `mPin false` over it.
* The examples reuse the full stack's trace patterns (CoreKitQ `q2`, CoreLitH `qWW`/`qRR`, CoreLitMP `mp_core`) over
  `memEvS`, and their read-back via `memEv_of_memEvS`.

## CHECKPOINT REPORT (2,022 lines, 2026-11-20) — GREEN, NO KILL FIRES
Condition (plan §4): `wp_walk`, `wp_doom`, `wp_sw` green and mpFF hart 0's wp re-derived through them — MET.
* `wp_walk` Weak/Prom/SailLWalk.lean:(theorem `wp_walk`) — the logic-level twin of `wk_bridge`: induction on the residual
  Sail computation, ONE `wpH_lift` per event, the same `pstepV2` inversions (HartLift §4, SailS0Walk `inv_*`); an
  unfaithful fetch goes to `wp_doom` (`walk_doom`).  File 353 lines (kill 700), file elaboration 1.2 s (kill 5 min).
* `wp_doom` Weak/Prom/SailLLogic.lean (Löb, 17 lines).
* `wp_sw` Weak/Prom/SailLLeaf.lean = `wp_Kst` (SailLRules.lean) at S-1's `sw_class`; premises `bndClean`, `KPre`, `KAddr`
  + the client's obligation (R with the new store entry) — no premise beyond `KPre`/`KAddr`.
* mpFF hart 0: `mp_h0` Weak/Prom/SailLMp.lean — `sw x5,0(x6); fence w,w; sw x5,0(x7); j .` over the P1 binary of Mini's
  `mpFFP` proves `qWW x y` of its memory entries, guarded by faithful fetches; 50 lines; file 0.9 s.
* Axioms (all so far): propext, Classical.choice, Quot.sound; the leaf rules inherit S-1's counted bv_decide certificates
  (to be counted per vetted statement at P5).
* Lines: Logic 168, Adeq 284, Walk 353, Rules 600, Leaf 186, Prog 133, View 179, Mp (hart 0) 119 = 2,022.

## Increment log
1. Weak/Prom/SailLLogic.lean — HW/HE/hstep (`d d'`, `pr pr'` constructor args), `V := Empty`, hartSt/hartInterp/hartGS,
   `wpH`, `wp`, `wpH_lift`, `wp_doom` (Löb).
2. Weak/Prom/SailLAdeq.lean — `solo_nsteps`, `hart_adequate`, `sail_adequacy`; `fetchesOk`, `guarded`, `textOf`,
   `wrOff`, `offText`, `fetch_textT`, `frozen_of`, `sail_adequacy_text`.
3. Weak/Prom/SailLWalk.lean — `mrun`, `WObl`, `WK`, `walk_step`/`walk_sil`/`walk_doom`, `wp_walk`.
4. Weak/Prom/SailLRules.lean — `isMemL`/`memEvS`/`ΨR`, `KEnd`, quiet-post calculus, template splits, `front_run`,
   `cls_cut`, `wp_bnd`, `wp_K`, `wp_Kq`, `wp_Kst`, `wp_Kld`.
5. Weak/Prom/SailLLeaf.lean — leaf rules `wp_sw`, `wp_sd`, `wp_lw`, `wp_ld`, `wp_fence`, `wp_jal`, `wp_br`, `wp_addi`.
6. Weak/Prom/SailLProg.lean — P1: `encF`, `codeF`, `textT`, `imgF`, `regsF`, `psF` + start-state facts.
7. Weak/Prom/SailLView.lean — `sailGF`, view lemmas, `wp_spin`, `kpre`, `uxaXget_frame`, memEvS adapters, `ld_b0`,
   `ld_ldv`, `ld_win`, `qRR_outS`, `noCmo_of`, `psF_get`.
8. Weak/Prom/SailLMp.lean — `mp_h0` (checkpoint), `mp_h1`, `sail_mpFF`.
9. Weak/Prom/SailLLb.lean — `qLB`, `lb_hart`, `lbS_side`, `sail_lbdd`.
10. Weak/Prom/SailLLoop.lean — `Q0P`/`Q1P`/`qLoopP`, `lp_h0`/`lp_h1` (Löb), `msg_shapeP`, `byteXP`, `reader_okP`,
    `sail_mpLoop`.
11. Weak/Prom/SailLAll.lean — the import closure + `#print axioms` of the five vetted statements.

---

# EARLIER CONTENT OF THIS FILE (stage "S2" of plan rev 7, 2026-11-03; kept verbatim, not this stage)

# S2 progress — ownership-free core (plan rev 7 §2, §8 S2)

## Status (top): GREEN; no kill criterion fired (S2b increment, 2026-11-03)
- K2a: no forbidden row needed a program hypothesis: every `lit_` uses only A0's exports (i)–(v) + Ψ/π/Φ proved
  step by step by each hart's wp (none uses a `mach_` enumeration checker).
- K2b: A0 `Weak.Prom.PF.adequacy` proved with NO named assumption (unchanged); every `lit_` theorem's
  `#print axioms`: propext, Classical.choice, Quot.sound.
- K2c: rows 2, 3, 4, 5 all closed in the logic (row 5 non-vacuous: `mach_lrsc`, row 31).
- K2d: 10.2k lines in `Core*.lean` (bound 15k).
- Build: `lake build Weak.Prom.CoreLitDR Weak.Prom.CoreFwdRel` green (closure = all Core files); lint: only the
  expected drift findings (Weak/Prom files are not imported from the roots, by design).
- All FORBIDDEN rows of plan §8 S2 that machine v2 / RefTests cover are now closed in the logic, plus row 38:
  2, 3, 4, 5, 6, 8, 8′, 9, 10, 11, 11b, 13, 16, 18, 21′, 22 (×7), 23, 24 (×2), 25, 28, 28c, 32, 37, 38.
  Out of scope (phase 1, [OWN.P3] translation deferred; machine v2 has no walks / A/D): 46, 48.

## Files (Weak/Prom/)
1. `CoreDefs.lean` — `PFRun.trace/fulfils/traceWf/obsLoad/done`, `PF.validRun`, `Proto`, `Valid`, guard `grd`
   (⟦V⟧) + rules, `protoOk`, `validInduction`, A/D vocabulary (vacuous on v2: no A/D class), `devFreeProg`/`reachP`.
2. `CoreRun.lean` — machine lemmas: device-general hart separation `validRun_soloD`, `solo_fulfils`,
   A0 (iii) `validRun_partition`, A0 (v) `validRun_traceWf`.
3. `CoreFwd.lean` — forward-bank knowledge invariant FK, fetch bound FI, `fulPv` (EXT pre-view), `fwd_step`;
   `stFloor`/`floors_mono` (moved from CoreRules).
4. `CoreWp.lean` — hart language (one machine-v2 state step per label), `hartSt`, state interpretation with the
   guarded step invariant (Ψ guard, protoOk, FI, FK), `wpH`/`wpPF`, `wpH_liftF`/`wpH_lift` (▷ + £1 per step),
   ⟦·⟧ᵢ (`validUpTo`, `grdI`) + rules.
5. `CoreAdeq.lean` — A0 `PF.adequacy` (exports (i)–(vi)) via iris-lean `wp_strong_adequacy_gen`.
6. `CoreRules.lean` — leaf rules LOAD (+ `wpH_load_fwd`), REGW, INSTR, CTRL, FENCE, FULFIL, LR, SC, EXFAIL, any,
   done; (X4) `loadRun_ldv`, (X5) `regv_regW`/`regv_instr`, (X6) `store_ext`; `fwdRead`, `fwdMono`, `fwdMono_bound`.
7. `CoreLitBase.lean` — closed functor bundle `pfGF`; litmus program-half lemmas; Ψ (P0)–(P4) `ΨLB`, row-5 Ψ
   `ΨLS`; contradictions `lb_contra`, `lrsc_contra` (from exports (ii), (iii), (v) only).
8. `CoreLit.lean` — `lit_lbdd` (row 2), `lit_lbfd` (row 3), `lit_lbctrl` (row 4), `lit_lb_allowed` (row 1 =
   `mach_lb` + remark).
9. `CoreLit5.lean` — `lit_lbLrsc` (row 5).
10. `CoreLit6.lean` — `lit_oota42` (row 6, through the ⟦·⟧ protocol "every byte is 0"; Ψ = True; exports (iv), (v)).

## S2b increment (forbidden rows beyond the LB family) — done
- New kit (no new rule of the logic; every lemma composes CoreRules' leaf rules):
  `CoreKit.lean` (memory entries `memEv`, `wrOk`, `ΨK`, `lh`; one-label rules `wpK_q1/drain/load1/store1/rmw1/lr1/sc1`;
  instruction rules `wpK_ld/sw/alu/alui/fence/br/amo/lr/sc/end`), `CoreKitV.lean` (view facts: `loadRun_b0`,
  `loadRun_mono`, `storeRun_mono`, `ldPre_ge`, `stPreA_ge`, `loadOk_b0nc`, `loadOk_sp2`, field simp set; A0 wrapper
  `kitAdeq`; toolkit `kit_writer`, `kit_read`, `lastByte`, `finalMem_b0`, `lastByte_cases`), `CoreKitQ.lean`
  (prefix patterns `q1..q4`, entry shapes `isLd/isSt/isRmw`, `progs_get`, `LPstep_at`).
- Generic harts `CoreLitH.lean` (each hart's wp proof by the kit; Ψ records the order fact of one view fact):
  `hWW/hWWc` (fence w / COH), `hRR/hRRc` (fence r / coherence floor), `hRW/hRWc`, `hWR/hWRc`, `hW`, `hLW`; writer
  and outcome lemmas of their Ψ's; `writer_cases`.
- Rows closed in the logic (axioms of each: propext, Classical.choice, Quot.sound):
  8 `lit_mpFF`, 8′ `lit_mpFFrr` (CoreLitMP.lean); 13 `lit_sbFF`, 21′ `lit_w22F` (needs both harts finished,
  A0 (i)), 24 `lit_isa2F`, `lit_wrcF`, 25 `lit_iriwF` (CoreLitF.lean); 22 `lit_coWW` (H0 finished ⇒ x = 2),
  `lit_coWR0`, `lit_coWR`, `lit_coRW1`, `lit_coRW2` (H1 finished), `lit_coRR`, `lit_coRR2` (CoreLitCo.lean; each
  states the row's coherence-violating outcome, see the file header for the map to the repository conditions);
  9 `lit_mpFAddr` (CoreLitMP.lean, address dependency through `xor; add`); 10 `lit_mpAmoRlAq`, 11 `lit_mpFAmo`,
  11b `lit_amoStorePart`, 28 `lit_mpAmoData`, 28c `lit_mpAmoCtrl` (CoreLitA.lean, the fused AMO's view facts);
  37 `lit_lrScSc` (final registers of the finished hart, A0 (i), value map `litFin`), 32 `lit_mixSca` (M9 single
  read point) (CoreLitM.lean); 38 `lit_mpPtr` (CoreLitP.lean: faulting front end `litStepF acc` = `litStep` plus a
  load-access fault event `LSilent` at an address outside the PMA set `acc`; protocol "p ∈ {&x, &z}" byte-wise;
  the doomed branch's fault step is proved from `⟦|M|⟧False`; A0 (ii) + (iv): no valid run has a fault);
  18 `lit_addrpo` (CoreLitAd.lean, rule 13 through a loaded pointer; a misaligned loaded address is stuck);
  23 `lit_parInc` (CoreLitPI.lean, `exclOk` atomicity window; both harts finished, A0 (i)); 16 `lit_datarfi`
  (CoreLitDR.lean, rule 12 through the forward bank: `fwdView_ge_of`).
- Outcome forms: load outcomes via `run.obsLoad` (no termination needed); final-memory outcomes via `finalMem` of
  `M` plus `run.done` of the storing harts (A0 (i): a finished hart's stores are in `M`, `wwDone`/`wDone`/`piDone`);
  row 37's register outcome via the value map `litFin` (a finished hart's final registers).
- Row 38's front end `litStepF acc` is the one extension (new definitions only; Machine.lean / MachCert.lean
  untouched).  Not modelled (needs the Sail-level front end): trap side effects / handler, misaligned and
  store/fetch faults.

## fwdMono for Zalasr release/acquire stores (settled, CoreFwdRel.lean)
- The forwarded-read RULE needs no side condition: `fwdRead` gives `⟦pv_f⟧ proto(M[t_f])` at the forwarding store's
  own pre-view for EVERY store (FK holds of release/acquire stores too).
- The dischargeability lemma depends on the kinds: plain/exclusive forwarder → any consumer covering the forward
  view (`fwdMono`, `fwdMono_bound`); release forwarder → release consumer (`fwdMono_rel`, proved); release
  forwarder → plain consumer FAILS (`fwdMono_rel_fails`, a concrete counterexample).  This is RVWMO's verdict, not
  a machine artefact: in `ld z; sw.rl 1,(x); lw b,(x); sw b,(y)` nothing orders `ld z` before `sw y` (rule 6 stops
  at the `sw.rl`; the rfi is not ppo; rule 12 needs a dependency into the `sw.rl`).  So the knowledge cannot be
  re-indexed; FK's `isRelAcq` disjunct is exactly this exception, not a weakening.

## Open items
- Rows 46, 48 (BOOT-sfence, A-lost): need walks / A/D (machine v2 extension points, [OWN.P3]); not attempted.
  Row 50 negative lemma skipped (translation deferred, [OWN.P3]).
- Not attempted (variants outside the §8 S2 list): 18r `addrpoR`, 26 mixed-size subrows (S3c), 52–61.
- `devFreeProg` is a premise of A0 as stated but unused by the proof (the per-hart wp is over every fabric value).
