<!-- Copied by lane F (2026-12-03) from /tmp/xv6iris-unify/U-plan.md, the plan of record (rev 2) of stage series U. Its "Rev 3 deltas" are in U-decisions.md and override it; what was actually built is in U-final.md. -->

# Plan of record, rev 2: rebuild Weak/Prom on RISC-V through the Sail model only (stage series "U")

Rev 2 revises the plan of record to answer the three reviews: soundness, feasibility and simplicity. It accepts both blockers. It accepts every major issue, and one of them only in part. The reasons are in §7, Review dispositions.

How this revision was made:
- No file was edited, nothing was built, and git was not run.
- Facts carry `file:line`, relative to `/home/bsdinis/dev/xv6iris-sail`.
- Facts I re-read for rev 2 are listed in §0.2. All other anchors come from rev 1 or from the reader reports.
- Every Lean block is a **design signature**: the names are final, and the spike (§3) confirms that they elaborate.
- **UNVERIFIED** marks anything not confirmed.

What changed from rev 1:
1. **One encoder.** The image is built by `encdec_forwards`, run by `runRead (mPin false)`. The kit's `*Enc` builders are deleted.
2. **One walker.** `wkX` stays; `wk` and `wk_eq_wkX` are deleted.
3. **One completeness theorem.** It is generic over any timestamp-blind `pstep`, with one Sail instance. `streamStep` and `validRun_lift` are gone.
4. **One final-memory tie,** `memF_eq`.
5. **One adequacy construct,** `sail_adequacy_g`, which adds escapes. `sail_adequacy_text` is its instance.
6. **"Done" is a memory-entry count,** `doneL`. `atEnd` is gone. `LExFail` becomes a memory entry.
7. **Emit gets an AMO write guard,** so `pstepV2_shape` can be proved.
8. **`LRmw`/`rmw` are removed** in an early PURGE merge, before any completeness simulation starts.
9. **F5′ is dropped.**
10. **Havoc semantics are kept.** Each row carries `NoErr P`, discharged through one program-cover construct.
11. **Validation is mandatory:**
    - lane G, the oracle;
    - lane H, ten more rows;
    - `<row>_exec` non-vacuity witnesses;
    - three kernel-checked allowed witnesses;
    - an evidence ledger pinned to a jj revision `U-base`.
12. **Kills are measured in lines, CI seconds or attempts,** and the calendar is in agent-days.

---

## 0. Ground truth

### 0.1 Facts from rev 1 (unchanged)

- **Zalasr is not in the model.**
  - `instruction` (`Defs.lean:345`) has only `AMO` :373, `LOADRES` :374 and `STORECON` :375 as atomics.
  - Unreserved aq/rl is unreachable: such instructions trap as illegal (`notes/riscv-model-bugs.md:45`).
  - Owner ruling [OWN.P9] (same line): *"keep the trap; Zalasr covered by `rvwmoRef` + label level"*.
- **The 32 `lit_*` theorems** are 30 forbidden outcomes, plus `lit_mpPtr` (`CoreLitP.lean:391`, a safety claim) and `lit_lb_allowed` (`CoreLit.lean:660`).
  - `lit_lbfd` (`CoreLit.lean:608`) proves `Lit.lbDatas` (`RefTests.lean:84`).
- **Reference verdicts:** 126 `ref_` theorems, of which 48 are forbidden, 48 are `_exec`, 29 are allowed, plus `ref_ioAq`. 18 forbidden rows have no `lit_` proof.
- **Encoder.** `encdec_forwards : instruction → SailM (BitVec 32)` is `noncomputable` (`PlatformConfig.lean:3355`).
- **Reservation:**
  - `opaque xv6_resv_matches` is at `Xv6Extras.lean:90`.
  - `riscvStepP P` is at `SailExec.lean:95`, and `riscvStepP_opaque` holds by `rfl` (:100).
- **FENCE.I:** machine v2 is STRONGER than RVWMO+Zifencei (`notes/progress/MachZiccid.md:100-111`).

### 0.2 Facts re-read for rev 2

- **The root file.** `Weak.lean` has 122 lines and 119 imports. Relevant lines: :4 `LitProg`, :12 `CmpMain`, :96 `SailKMp`, :108 `SailLProg`, :112-114 `SailS0Emit/Mp/Run`.
- **Emit:**
  - The AMO write arm has **no `amoRd` precondition** (`Emit.lean:370-373`). The read arm only sets `amoRd` (`Emit.lean:343-345`).
  - `bndStep`'s first arm emits `LExFail` whenever `isSC ∧ ¬trapped ∧ ¬scEnd` (`Emit.lean:313-315`). The SC write arm can also emit `LExFail` with `.Err ()` (`Emit.lean:366-369`).
  - `Ix.racc : List (Nat × BitVec 8)` is at `Emit.lean:268`.
  - The error arm is `.impure (.error _) _ => False` (`Emit.lean:399`). Its comment says this is HAVOC per [OWN.P8]/[OWN.P9] (`Emit.lean:396-398`).
- **The havoc modules are gone.** The modules the havoc fix cites, `MachHavoc.lean`, `EmitHavoc.lean` (`sailErr`) and `CoreHavoc.lean` (`notes/progress/MachFix.md:45-57`), are **absent** from `Weak/Prom` (`ls | grep -i havoc` is empty).
- **The walker refuses errors.** `SailS0Walk.wk` maps `.impure (.error _) _` to `none` (`SailS0Walk.lean:158`), so a walk that succeeds never passes an error node.
- **Machine v2:**
  - `stClass rl` is at `Machine.lean:464`. The store arm needs `log[ts-1] = ⟨base, data, some i, stClass rl⟩` (:588-594).
  - `LRmw` is at :535 and `rmw` at :604.
  - `amoLd` :619 and `amoSt` :628 (which needs `ws.wRmw = some R`, `R.rmBase = base`, `R.rmTs.length = data.length`).
  - `instr` (:659) resets `wRmw`. `sc` is at :685 and `scFail` at :700.
  - `LRmw` is used in 19 files. Outside the families deleted here, its users are `Machine`, `MachInval`, `Base` and `SailLRules` (grep count).
- **The spec's message class.** `Cmp.skCls` reads `rlSc || rlPc` (`CmpDefs.lean:116-119`); `msgOf` uses `bv8` (:122).
- **Final memory, three different types:**
  - `Mach.finalMem img M a sz : Nat` (`MachLitmus.lean:432-439`)
  - `PF.lastByte img M (a : Int) : Nat` (`CoreKitV.lean:345`)
  - `Ref.finalByte (X : Exec) (x : Nat) : Nat` (`Ref.lean:440`)
  - `Cmp.refFinalMem` (`CmpDefs.lean:162`). There is no `finalMemOf` anywhere.
- **Run vocabulary.** `PF.obsOf` is a little-endian `foldr` (`CoreDefs.lean:74`). `PFRun.done` reads `run.cfg.pcAgs[h]?`/`ag.paSt` (`CoreDefs.lean:61-62`).
- **SailL logic:**
  - `isMemL` covers LLoad/LStore/LRmw/LAmoLd/LAmoSt/LExLoad/LExStore/LCmo, **not** `LExFail` or `LIFetch` (`SailLRules.lean:39-49`).
  - `ΨR` is at :55. `KEnd` hard-codes `bndClean (ixL wd)` (:68).
  - `qdet`/`qpost` are at :74-91, and `qpost`'s `LRegW` arm repeats `CoreKit.regWP` (`CoreKit.lean:125`).
  - `SailLRules` calls `wk` and `wp_walk` directly (:405, :415).
  - `sail_adequacy_text` needs an unconditional `hQT` (`SailLAdeq.lean:258-263`). `wp_doom` is at `SailLLogic.lean:150`.
- **Devices.** `devBound := 0x80000000` and `devAddr` (`MachCSL/Dev/Fabric.lean:125-126`).
- **The CoreKitV simp block.** `CoreKitV.lean:469-588` holds `instrR_*` :469-480, `regWP_*` :482-493, `ctrlP_*` :500-510, `fence_*` :512-525, `storeRun_*`/`acqPost_false'` :527-550, `loadRun_*` :555-568, `amoPost_*` :571-583, `qPosts_*`/`qPost_*` :585-588. The remainder to :615 comes from the review (UNVERIFIED).
- **HartLift.** `quietLab` is at `HartLift.lean:55`. `rdLab_q`/`wrLab_q`/`barLabel_q` are at :325-335 and depend on it.
- **`wk_eq_wkX`** is at `SailS0WalkX.lean:124`, used at `SailKKit.lean:449`, `SailS0bLwC.lean:98` and `SailS0Emit.lean:231`.
- **Encoder plumbing.** `runRead`'s `dref` has type `(r : Register) → Option (RegisterType r)` (`MachCSL/DecodeBridge.lean:38`), which is `RegPin` (`MachCSL/URunRW.lean:268`). `mPin mt : RegPin` (`SailS0bLw.lean:28`). So `runRead (mPin false)` type-checks.
- **Coherence-row conditions** (full herd conditions): `RefTests.lean:211-230`. CoWR0 is `exists not (x7=1 ∧ x=1)`; CoRW1, CoRW2 and CoRR follow at :221-229.
- **Fidelity evidence today:**
  - The reference agrees with herd on 7863 tests (`notes/riscv-model-bugs.md:59-60`).
  - The Sail level, the label level and the reference agree on 4068 tests (`notes/progress/S0P3.md:14-17`).
  - The Sail driver and `sNext` are uncertified (`S0P3.md:89`).
- **Measured throughput** (basis for the calendar):
  - S-1: 2,811 lines, DONE 2026-11-20 16:00, with a 1.5k-line checkpoint at 13:00 the same day (`notes/progress/S1.md:3, :25`). Kit CI ≈ 613 s (`S1.md:20-23`).
  - S-2: 3,086 lines, DONE the same day (`notes/progress/S2.md:3`). Example files take 1.0–1.5 s to elaborate (`S2.md:43-44`).
- **CI hooks:**
  - `audit.sh:46` names 4 modules.
  - The roots ↔ baseline check is at `tools/ci/lint.sh:48-58`.

---

## 1. Target architecture: one construct per concept

| Concept | THE construct | Home | What is deleted |
|---|---|---|---|
| Program | `Prog.SProg` (per-hart `List LeanRV64D.instruction`, GPRs, bytes) | `SProg.lean` | `Weak.Mini.MI`/`MProg`, `Ref.Instr`/`Test`, `XI` |
| Encoding | `Prog.enc i := (runRead (mPin false) (encdec_forwards i)).map (·.1)`. `enc_C` lemmas are **unfoldings to the model's own arm** | `SEnc.lean` | `encF`, `asmInstr`/`asmProg`, `lEnc`/`sEnc`/`aEnc`/`rEnc`/`bEnc`/`jEnc`/`uEnc`/`wEnc`/`fenceEnc`/`lwEnc`, `ldF3`/`stF3`, `drefM` uses in Weak |
| Semantics | `Emit.pstepV2`, plus three edits: `racc : List (BitVec 8)`, the AMO write guard, F5′ dropped | `Emit.lean`, `Base.lean` | `litStep`, `litStepF`, `stepI`/`symRun`, `MachSail.sNext`, `reachH`, `translationOff` |
| Walker | `SailS0.wkX` (the only one) | `SailS0WalkX.lean` | `wk`, `wk_eq_wkX`, `wk_bridge`/`bridge_cont`/`bridge_sil` |
| Per-instruction facts | `SailK.KStepX`, with `KStep` as its clean-boundary instance; one class lemma per class, stated over `enc i = some w` | `SailKKit.lean` + `SailK*.lean` | `aluVal`/`brCond` indexed by `Ref.Alu`/`Ref.BrC`, `*_ref` ties, the four specific fence lemmas |
| Program-level stream facts | `SailK.ProgCover` + `cover_runs` (a pure fold of `progRun_walk`); `walk_run` (the converse) | `SailKCover.lean` | — |
| Havoc | `HL.sailErr`; `Prog.NoErr P` | `PInv.lean`, `SRow.lean` | — (restores [OWN.P8]/[OWN.P9]) |
| Memory model | machine v2 `memStep`/`pmStep`/`validRun` **without `LRmw`/`rmw`** | `Machine.lean` | `LRmw`, `memStep.rmw` (PURGE merge) |
| Runs, observations | `PF.PFRun`, `PF.validRun`, `obsLoad`, `exU`, `anyFab`, `PF.lastByte`, `leVal` | `Run.lean`, `ProgRun.lean` | `Mach.finalMem`, `MachSolo.sep`/`validRun_solo`, `Ref.bytesVal`/`byteList`, `Mach.toBytes`/`bv8` |
| Stream vocabulary | `progRun`, `PLabel.erase`, `TsBlind`, `cmpOk` | `ProgRun.lean` (imports `Machine` only) | — |
| Spec | `Ref.rvwmoRef` (`Ref.lean:437`, unchanged) over `Ref.execOf img Ls g` | `Ref.lean`, `RefStream.lean`, `RefSail.lean` | RefProg/RefCheck/RefX front ends, `Cmp.refFinalMem`/`refRow`/`refObsLoad`/`machRow` |
| Completeness | `Ref.rvwmo_complete` (generic over a `TsBlind` pstep) and `rvwmo_complete_sail` (its instance) | `CplMain.lean`, `CplSail.lean` | `CmpMain.rvwmo_complete`, all `sim_<instr>`, `streamStep`, `validRun_lift` |
| Verdict shape | `Prog.SailForbidden P O` / `Prog.RefForbidden P O`, with **one** outcome `O_<row>` per row | `SRow.lean`, `CplCor.lean` | `lit_*`, `refFromLit_*`, duplicate `sail_mpFF` proofs |
| Logic | SailL: `wp`, `wpH_lift`, `wp_doom`, `sail_adequacy`, **`sail_adequacy_g`** (`sail_adequacy_text` is its instance), `wp_walk`, shape rules | `SailL*.lean` | Core `wpPF`/`PF.adequacy`, track (a), OwnA\*, HartLift §1-3 |
| Memory entries | `SailL.memEvS`, with `isMemL` extended by `LExFail` | `SailLRules.lean` | `memEv`/`keepE`/`quietL`, `memEv_of_memEvS` |
| Quiet posts | `SailL.qpost`/`qWs` | `SailLRules.lean` | `PF.regWP`/`instrR`/`ctrlP`/`qPost`/`qPosts`, `HL.quietLab` |
| "Hart done" | `Prog.doneL n L := n ≤ (L.filter isMemL).length` | `SRow.lean` | `PFRun.done`, rev 1's `atEnd`/`wp_spinE` |
| Final memory | machine `PF.lastByte img M : Int → Nat`; spec `Ref.finalByte X : Nat → Nat`; one tie `memF_eq`; multi-byte through `memVal` | `Run.lean`, `CplCor.lean` | `Mach.finalMem`, `Cmp.refFinalMem` |
| Allowed verdicts | an executable oracle that drives `wkX` (lane G), plus 3 kernel witnesses | `SailOracle.lean` (driver) | MachCerts, `exists_sound` rows, MachExplore/Sound/Complete/Sail |

### 1.1 Programs (`SEnc`, `SProg`, `SAsm`, `SLitmus`; namespace `Weak.Prom.Prog`)

```lean
-- SEnc.lean (imports the model, MachCSL.DecodeBridge, SailCyc). THE ENCODER, one pin set (the kit's).
def enc (i : LeanRV64D.instruction) : Option (BitVec 32) :=
  (MachCSL.runRead (SailS0.mPin false) (LeanRV64D.Functions.encdec_forwards i)).map (·.1)
-- One UNFOLDING lemma per class. The RHS is the encdec_forwards arm itself with encdec_reg_forwards,
-- width_enc_forwards, encdec_iop/bop/amoop_forwards unfolded (schematic below; U0.1 copies the exact arm):
theorem enc_store (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
  enc (.STORE (imm, .Regidx rs2, .Regidx rs1, w)) =
    some (imm.extractLsb' 5 7 +++ zero_extend rs2 +++ zero_extend rs1 +++ width_enc_forwards w.toNat ++ … +++ 0b0100011#7)
theorem enc_load (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ (w = 8 ∧ u = false)) : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, u, w)) = some (…)
theorem enc_itype, enc_shift, enc_rtype, enc_btype, enc_jal, enc_lui, enc_addiw, enc_fence, enc_fence_tso,
        enc_amo (hop : op ≠ .AMOCAS) (hw : w = 4 ∨ w = 8), enc_lr (hw), enc_sc (hw), enc_jSelf
```

- **No builder function remains.** The class lemmas (§1.2) take `he : enc i = some w`, and their proofs `rw [enc_C] at he`. The field lemmas `iF_*`/`rF_*`/`fF_*` are re-proved on the arm form (lane A1a).
- **Fallback, decided by U0.1.** If the arm form makes walks more than 1.5× slower, the builder form is kept as normal forms. That would be recorded in `U-final.md` as the *single* sanctioned exception (§5 Q11).

```lean
-- SProg.lean: THE PROGRAM (no relocation; every address is a physical RAM address)
def codeBase (h : Nat) : Nat := 0x80400000 + 0x10000 * h
def maxCode : Nat := 0x4000
structure SProg where
  harts : List (List LeanRV64D.instruction)
  regs  : List (List (BitVec 5 × BitVec 64)) := []
  mem   : List (Nat × BitVec 8) := []
namespace SProg
def prog (P : SProg) (h : Nat) : List instruction := (P.harts[h]?).getD []
def jSelf : instruction := .JAL (0#21, .Regidx 0#5)
def code (P : SProg) (h : Nat) : List instruction := P.prog h ++ [jSelf]
def endPC (P : SProg) (h : Nat) : Nat := codeBase h + 4 * (P.prog h).length
def img (P : SProg) : Image                 -- text = bytes of `enc`, else `mem`, else 0 (total)
def text (P : SProg) : Int → Bool
def file (P : SProg) (c : CPU) : RegFile     -- MachCSL.bootLand (Lang.lean:373) + 31 GPRs + PC := codeBase; NO `pf` overwrite
def start (P : SProg) : List HState := ((List.finRange NCPU).take P.harts.length).map fun c => hartInit c (P.file c)
structure wf (P : SProg) : Prop where
  harts : P.harts.length ≤ NCPU
  size : ∀ h, (P.code h).length ≤ maxCode
  enc : ∀ h, ∀ i ∈ P.code h, (enc i).isSome
  data : ∀ p ∈ P.mem, 0x80000000 ≤ p.1 ∧ p.1 < codeBase 0
end SProg
theorem img_word (hP : P.wf) (hh : h < P.harts.length) (hk : (P.code h)[k]? = some i) :
  imgWord P.img ((codeBase h + 4*k : Nat) : Int) 4 = enc i
theorem text_iff, text_data, img_mem, file_pc, file_gpr, start_get
theorem file_agree (c : CPU) : SailS0.agree (SailS0.mPin false) (P.file c)   -- REQUIRED for all 8 CPUs (U0.3)
theorem file_mtvec (c : CPU) : ∀ h, ¬ (codeBase h ≤ (P.file c .mtvec).toNat ∧ (P.file c .mtvec).toNat < codeBase h + 4 * maxCode)
theorem kpreP (hP : P.wf) (hh) (hk : (P.code h)[k]? = some i) (he : enc i = some w)
  (hag : agree (mPin mt) f) (hpc : f .PC = BitVec.ofNat 64 (codeBase h + 4*k)) : SailK.KPre P.img mt f w
```

**`SAsm.lean` (the mnemonics):**
- `abbrev`s that build model values: `lw`, `lwu`, `ld`, `lh`, `lb`, `sw`, `sd`, `sh`, `sb`, `addi`, `ori`, `xor`, `add`, `slli`, `srli`, `lui`, `addiw`, `beq`, `bne`, `j`, `fence`, `fenceTso`, `lr`, `sc`, `amo`.
- Location constants: `locX = 0x80001000` … `locD = 0x80007000`, plus `locW = 0x80004000` for the pointer deviation in Q14.
- One label resolver, `assemble : List Item → Except String (List instruction)`. The hand rows and lane G's herd parser both use it.

**`SLitmus.lean` (the catalogue):**
- `Prog.Lit.<test> : SProg` for exactly the programs a theorem uses: the 31 rows (oota42 is stated over `Prog.Lit.lbdd`), `mpLoop`, the 10 lane-H rows, and `mp`, `lb`, `sb` for the allowed witnesses.
- Every other test is produced by lane G from herd files.
- Every deviation from RefTests is a doc comment: RAM addresses, `lwu` for addrpo's pointer, `j .`, and Q14.

### 1.2 Instruction semantics and the kit

**Emit edits** (Emit is owned by lane E, except F5′, which is in `Base.lean` and owned by A1a):

1. `Ix.racc : List (BitVec 8)`, with `:349-355` adjusted, so that `TsBlind pstepV2` holds.
2. **The AMO write guard** (feasibility blocker). The AMO arm at `Emit.lean:370-373` becomes:
   ```lean
   (∃ old, h.ix.amoRd = some (paZ pa, old) ∧ old.length = n) ∧ h.ix.amoWr = false ∧
   l = LAmoSt (akAcq ak) (paZ pa) bs asrc vsrc ∧ h' = { h with m := k (.Ok (some true)), ix := { h.ix with amoWr := true } }
   ```
   - This is **emission assumption A-AMO** and is listed in the TCB (§1.8).
   - It is faithful because `execute_AMO` reads, then reads `rs2`, then writes, at the same `addr` and `width` (`InstsEnd.lean` ≈18699, 18750, per kit report). It removes no Sail behaviour.
   - Each walked AMO class lemma (A3) re-confirms the guard for its op.
   - The failed-amocas write-back (`Emit.lean:316-319`) already demands the same slot.
3. **F5′ dropped.** `depsRd (ORload rd rs1)` becomes `[.DLdRes]` (`Base.lean:130-149`). The label already carries the address sources (D-8 fixed, `Emit.lean:40`), and the stale comment at `Base.lean:114-115, :132` is fixed.
4. **Unused declarations deleted:** `reachH` (`Emit.lean:469`) and `translationOff` (:476).

**The walker and the step predicate.** `wkX` is the only walker. `wk_eq_wkX` and `wk` are deleted (A1a), and every statement is moved onto `wkX`:

```lean
-- sc : the SC outcome input, consumed only by the exclusive-write SC arm
def KStepX (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile) (w : BitVec 32)
    (ixE : Ix) (tm : List Tm) (pc' : BitVec 64) (fC : RegFile) : Prop :=
  ∃ g W wd la', wkX F la sc f ixNone [] (riscvStep tick) = some ((), tm ++ tickTm tick, g, ixE, W, wd, la') ∧
    g .PC = pc' ∧ agree (mPin (mt || tick)) g ∧ ∀ r, r ∉ cycW → g r = fC r
def KStep F mt tick la f w tm pc' fC : Prop := (∀ sc, KStepX F mt tick la sc f w (ixL w) tm pc' fC) ∧ bndClean (ixL w)
```

- The shape of `wkX`'s result tuple follows `SailS0WalkX.lean:59` (UNVERIFIED exact arity).
- There is no `bndLabs` table. The rules invert `bndStep` through a generalised `pstepV2_bnd`.

**Class lemmas** (all restated in A1a over `enc`; the value expressions are copied from the `execute_*` arms):

```lean
theorem sw_class (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 4)) = some w) (hp : KPre F mt f w)
    (ha : KAddr (uxaXget f rs1 + sign_extend imm) 4) : KStep F mt tick la f w (stTm …) (f .PC + 4) f
abbrev KAluI F mt tick la f w (rd : BitVec 5) (v : BitVec 64) : Prop := KStep F mt tick la f w (aluTm …) (f .PC + 4) (wrX f rd v)
theorem addi_class (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) = some w) (hp : KPre F mt f w) :
    KAluI F mt tick la f w rd (uxaXget f rs1 + sign_extend imm)     -- InstsEnd.lean:18275-18286 (rev 1)
def fence_class (pred succ : BitVec 4) …   -- ONE fence lemma; the rows use instances
```

`KAluR` and `KBr` are kept the same way, as abbreviations with a value or condition parameter. `fence_ww`, `fence_r_rw`, `fence_rw_rw` and `fence_r_r` (`SailKFence.lean:158-182`) are deleted.

**Program cover.** One construct serves three purposes: `NoErr`, the `InScope` discharge and non-vacuity witnesses. It lives in `SailKCover.lean` (lane A1b):

```lean
-- progRun_walk (pure; replaces wk_bridge): every anyFab-progRun from a walk start is a template prefix or a
-- complete instance, and NEVER ends at a Sail error node (the walker refuses `.error`, SailS0Walk.lean:158)
theorem progRun_walk … : progRun (PF.anyFab pstepV2) () s L q → (pfxL … ∨ okL …) ∧ ¬ HL.sailErr q
-- the converse (soundness blocker fix (2)): a template instance IS a progRun
theorem walk_run … : okL res.1 L → ∃ q, progRun (PF.anyFab pstepV2) () s L q
-- KStepI: by match on the constructor, each arm IS the conclusion of that class's lemma (no new semantics)
def KStepI (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) : instruction → BitVec 32 → … → Prop
theorem kstepI_sound : enc i = some w → KPre F mt f w → KSide i f → KStepI F mt tick la f i w …
-- a per-hart cover: boundary states closed under every instruction's walk, for EVERY answer stream
structure ProgCover (P : SProg) (h : Nat) (Cov : HState → Prop) : Prop where
  start : ∀ s, P.start[h]? = some s → Cov s
  step  : ∀ s, Cov s → atBoundary s ∧ ∃ i w, (P.code h)[pcIdx s]? = some i ∧ enc i = some w ∧
            ∀ tick la, ∃ …, KStepI … ∧ Cov (endState …)
theorem cover_runs (hC : ProgCover P h Cov) : P.start[h]? = some s → progRun (PF.anyFab pstepV2) () s L q →
  ¬ HL.sailErr q ∧ ∀ l ∈ L, l ∈ templateLabels P h Cov
```

**Class inventory** (as rev 1, plus): LR (A2); AMO (A3); SC `sc_nomatch`/`sc_match` (A4); `fence_tso_class` (A6, optional); Zalasr is impossible (§0.1). `lw` is deduplicated to the `SailKWid` path, and S-0b's 168 s four-walk `lw_class` is deleted.

### 1.3 Machine v2

- **`LRmw` and `memStep.rmw` are removed in the PURGE merge** (§4), before any C2 simulation.
- After the PURGE, the surviving users needing edits are `Machine.lean:535, 604, 838, 847`, `MachInval`, `Run.loadLikeTvs` and `SailLRules.isMemL`.
- Nothing else in machine v2 changes.

### 1.4 The spec over label streams

**`ProgRun.lean`** (lane C0, merged first as M0; imports `Machine` only):

```lean
namespace Weak.Prom
def PLabel.erase : PLabel → PLabel      -- answer timestamps to 0 in LLoad/LExLoad/LAmoLd/LIFetch
def TsBlind {P D} (pstep : P → D → PLabel → P → D → Prop) : Prop :=
  ∀ p d l p' d' l', l'.erase = l.erase → pstep p d l p' d' → pstep p d l' p' d'
inductive progRun {P D} (pstep : P → D → PLabel → P → D → Prop) (d : D) : P → List PLabel → P → Prop
  | nil (p) : progRun pstep d p [] p
  | cons (p l p' L q) : pstep p d l p' d → progRun pstep d p' L q → progRun pstep d p (l :: L) q
def PLabel.cmpOk : PLabel → Bool        -- false on LDev, LCmo, LFenceI (LRmw no longer exists)
def leVal (bs : List Nat) : Nat := bs.foldr (fun b acc => b + 256 * acc) 0   -- THE little-endian decoder
end Weak.Prom
```

**`RefStream.lean`** (lane C0; imports `Ref`, `Machine` and `ProgRun`; **no Sail**):

```lean
namespace Weak.Prom.Ref
structure BSt where ii : Nat; evs : List Ev; taint : Nat → List Nat; ldres ctl : List Nat
  amo : Option (Bool × Nat × List Nat × List Nat); scSeen : Bool
def bStep : BSt → PLabel → BSt
def bClose : BSt → BSt                  -- a pending AMO read at stream end becomes an `ld` (aqSc := its aq)
def evsOf (L : List PLabel) : List Ev := (bClose (L.foldl bStep {})).evs
def execOf (img : Image) (Ls : List (List PLabel)) (g : List EvId) : Exec :=
  ⟨fun x => ((img (x : Int)).map BitVec.toNat).getD 0, [], Ls.map evsOf, g⟩
-- each LAmoSt is preceded, in its LInstr-window, by an LAmoLd of the same base with |tvs| = |data| and no
-- LAmoSt in between (LSilent/LRegW/LCtrl may intervene); write data ≠ []; bases ≥ 0
def shapeOk (L : List PLabel) : Prop
def StreamOk (img : Image) (L : List PLabel) : Prop := (∀ l ∈ L, l.cmpOk = true ∧ fetchOk img l) ∧ shapeOk L
end Weak.Prom.Ref
```

**`RefSail.lean`** (lane C0b, after M1 and M3; imports `RefStream`, `Run`, `PInv`, `Emit`, `CplBase`):

```lean
def RvwmoExec (img : Image) (ps : List HState) (Ls : List (List PLabel)) (g : List EvId) : Prop :=
  Ls.length = ps.length ∧
  (∀ h s L, ps[h]? = some s → Ls[h]? = some L → (∃ q, progRun (PF.anyFab pstepV2) () s L q) ∧ ∀ l ∈ L, fetchOk img l) ∧
  rvwmoRef (execOf img Ls g)
def InScope (img : Image) (Ls : List (List PLabel)) (g : List EvId) : Prop :=
  (∀ L ∈ Ls, ∀ l ∈ L, l.cmpOk = true) ∧ Cmp.singleSize (execOf img Ls g)   -- shapeOk is DERIVED (pstepV2_shape)
```

**What `bStep` does with each label.** The annotations are explicit, per the soundness review. `T(srcs)` is the union over the sources: `taint r` for `DReg r`, and `ldres` for `DLdRes`.

| Label | Builder action |
|---|---|
| `LLoad aq rl b tvs asrc` | push `ld` {aqSc := aq, rlSc := rl, sz := \|tvs\|, adep := T(asrc), cdep := ctl}; `ldres += [i]` |
| `LStore aq rl b d asrc vsrc` | push `st` {aqSc := aq, rlSc := rl, adep := T(asrc), ddep := T(vsrc), cdep := ctl} |
| `LExLoad aq rl …` | push `lr` {aqSc := aq, rlSc := rl, …}; `ldres += [i]` |
| `LExStore aq rl …` | push `sc` {aqSc := aq, rlSc := rl, …}; `ldres += [i]`; `scSeen := true` |
| `LExFail` | if `¬scSeen`, push `scFail`. In every case set `scSeen := true` |
| `LAmoLd aq b tvs a` | if `amo` is pending, close it as `ld`; then set `amo := some (aq, b, rdat, adep)` |
| `LAmoSt rl b d a v` | push **one** `amo` event {aqSc := pending aq, rlSc := rl, ddep := T(v), …}; `ldres ∋` it; `amo := none` |
| `LFence pr pw sr sw` | push `fence ⟨pr,pw,false,false,sr,sw,false,false⟩` |
| `LRegW rd srcs` | `taint rd := T(srcs)` |
| `LCtrl srcs` | `ctl ++= T(srcs)` |
| `LInstr` | close a pending `amo` as `ld`; `ii += 1`; `ldres := []`; `scSeen := false` |
| `LIFetch`, `LSilent` | nothing |

On Sail streams, `LLoad`/`LStore` always have `aq = rl = false` (Zalasr is absent). The generic theorem still needs the mapping, because it quantifies over **all** streams: per [OWN.P9], Zalasr stays covered at the label level (§5 Q1).

**Builder lemmas** (C0):
- `evsOf_prefix`;
- `bStep_deps_lt` (taint, ldres and ctl only ever hold earlier memory events);
- `bStep_ii_mono`;
- `evsOf_deps_fixed`;
- **`bStep_oneSc`**: exactly one `sc` or `scFail` per SC instruction window.

`lins`, `respects` and `lins_complete` (RefCheck :80, :337, :340) move here. The 7 RefCheck lemmas listed in rev 1 move into `Ref.lean`.

### 1.5 The theorems

```lean
-- CplMain.lean: THE THEOREM (Sail-free; its cone must contain no LeanRV64D constant — CI check, §4)
theorem Ref.rvwmo_complete {P D : Type} {pstep : P → D → PLabel → P → D → Prop} (hblind : TsBlind pstep)
    {img : Image} (himg : ∀ a, (img a).isSome) {d0 : D} {ps : List P} {Ls : List (List PLabel)} {g : List EvId}
    (hlen : Ls.length = ps.length) (hrun : ∀ h p L, ps[h]? = some p → Ls[h]? = some L → ∃ q, progRun pstep d0 p L q)
    (hok : ∀ L ∈ Ls, StreamOk img L) (hX : rvwmoRef (execOf img Ls g)) (hss : Cmp.singleSize (execOf img Ls g)) :
    ∃ run : PF.PFRun P D, PF.validRun pstep img d0 ps (Cmp.memOf (execOf img Ls g)) run ∧
      ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase
-- private: mem_complete (memory only), the zip lemma, the generalised statePhase/solo_lift
-- CplSail.lean: the instance
theorem pstepV2_tsBlind : TsBlind pstepV2
theorem pstepV2_fab : pstepV2 s d l s' d' → l.cmpOk = true → d' = d ∧ ∀ e, pstepV2 s e l s' e
theorem pstepV2_shape : progRun (PF.anyFab pstepV2) () s L q → atBoundary s → shapeOk L     -- from A-AMO
theorem rvwmo_complete_sail {img} (himg) {ps : List HState} (hps : ∀ s ∈ ps, atBoundary s) {Ls g}
    (hE : RvwmoExec img ps Ls g) (hin : InScope img Ls g) (d0 : DevStates) :
    ∃ run : PF.PFRun HState DevStates, PF.validRun pstepV2 img d0 ps (Cmp.memOf (execOf img Ls g)) run ∧
      ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase
-- CplCor.lean
theorem memF_eq (himg : ∀ a, (img a).isSome) (x : Nat) : PF.lastByte img (Cmp.memOf (execOf img Ls g)) x = Ref.finalByte (execOf img Ls g) x
theorem rvwmo_forbid_of_sail {img} (himg) {ps} (hps) (O : (Nat → List PLabel) → (Nat → Nat) → Prop)
    (hO : ∀ T T' B, (∀ h, (T h).map PLabel.erase = (T' h).map PLabel.erase) → O T B → O T' B)
    (hmach : ∀ d0 M run, PF.validRun pstepV2 img d0 ps M run →
       ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte img M x)) :
    ∀ Ls g, RvwmoExec img ps Ls g → InScope img Ls g → ¬ O (fun h => Ls.getD h []) (Ref.finalByte (execOf img Ls g))
```

**`SRow.lean`: the verdict shapes** (lane D0a, with `NoErr` from A1b):

```lean
def NoErr (P : SProg) : Prop :=
  ∀ h s L q, P.start[h]? = some s → progRun (PF.anyFab pstepV2) () s L q → ¬ HL.sailErr q
def SailForbidden (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  (∀ d0 M run, PF.validRun pstepV2 P.img d0 P.start M run →
     ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x)) ∧ NoErr P
-- CplCor.lean
def RefForbidden (P : SProg) (O) : Prop :=
  (∀ Ls g, RvwmoExec P.img P.start Ls g → ¬ O (fun h => Ls.getD h []) (Ref.finalByte (execOf P.img Ls g))) ∧ NoErr P
theorem refForbidden_of (hS : SailForbidden P O) (hO : erase-invariant) (hin : ∀ Ls g, RvwmoExec … → O … → InScope …) :
  RefForbidden P O
```

- `NoErr` is over the program half alone, with any answers. It implies that no valid machine run and no `RvwmoExec` stream ever reaches an error node.
- So `SailForbidden` and `RefForbidden` mean "forbidden" under the owner's havoc semantics: no valid run satisfies O, and nothing havocs (`MachFix.md:45-57`).
- `refForbidden_of`'s `hin` is the soundness review's `inScope_of_O`. `InScope` is needed only on the executions where the outcome holds.

**Observation helpers** (`SRow.lean`):
- `obsL L k := ((L.filterMap PF.loadLikeTvs)[k]?).map PF.obsOf`, with `run.obsLoad h k = obsL ((run.trace h).map (·.1)) k` by `rfl`;
- `memL L := L.filter SailL.isMemL`;
- `doneL n L := n ≤ (memL L).length`;
- `memVal (B : Nat → Nat) a n := leVal ((List.range n).map (fun k => B (a + k)))`.

Each is invariant under `erase`, by a lemma.

### 1.6 The logic

**Kept unchanged:** `HW`, `HSt`, `hstep`, `wpH`, `wp` (`SailLLogic.lean:34-96`), `wpH_lift` (:107), `wp_doom` (:150), `sail_adequacy` (`SailLAdeq.lean:118`), `guarded`/`frozen_of`, `ΨR`, `qpost`/`qWs`/`fpost`/`fr`, `StOk`/`LdOk`, `wp_spin` (the only spin rule).

**New in D0a: `sail_adequacy_g`, one generalised adequacy.** It adds per-hart persistent escape predicates `E h`. `sail_adequacy_text` becomes its instance at `E := fun _ _ => False`, with its statement and root name unchanged.

```lean
theorem sail_adequacy_g … (hv : PF.validRun pstepV2 img d0 ps M run) (T : Int → Bool)
    (E Q : Nat → Trace → Prop) (hEp : ∀ h τ e, E h τ → E h (τ ++ [e])) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hwp : ∀ h s, ps[h]? = some s → ∀ [InvGS_gen hlc GF], ⊢ wp img M h (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) s) :
    ((∃ h, E h (run.trace h)) ∨ ∀ h k, Q h ((run.trace h).take k)) ∧ (exports (iii), (iii'), (v) as today)
```

**Edits:**
- `isMemL` gains `LExFail`, so the machine-visible `scFail` becomes a memory entry. `LExFail` is not in `qdet`, so `wp_Kq` is unaffected (`SailLRules.lean:74-80`).
- `qpost` is THE quiet post. `PF.regWP` and its simp lemmas are not moved; `SailLView.qpost_regv` is restated directly.

**Rules:**
- `wp_K` is restated as `wp_KX` at end channel `ixL w`, with `KEnd` generalised to an end channel.
- D0b adds `wp_Klr`, `wp_Ksc` and `wp_bndSC` (inverting `bndStep` through the generalised `pstepV2_bnd`), and `wp_Kamo`.

**Leaves:**
- D0a: `wp_load`, `wp_store`, `wp_alu`, `wp_br`, `wp_jal`, `wp_fence`, all stated over `enc i`.
- D0b: `wp_lr`, `wp_sc`, `wp_amo`.
- A6: `wp_fenceTso`.

**Pointer rows:**
- addrpo uses `sail_adequacy_g` with `E 1 τ :=` "hart 1's first load-like answer is not `locZ`". That escape directly refutes the outcome.
- mpPtr needs a value domain; see D2-P in §2.

### 1.7 Rows: one outcome `O_<row>` each

The template: `sail_<row> : SailForbidden Prog.Lit.<row> O_<row>`, and `ref_<row> : RefForbidden Prog.Lit.<row> O_<row>`, the latter by `refForbidden_of … sail_<row>`.

Notation: `ob h k v := obsL (T h) k = some v`, `dn h n := doneL n (T h)`, `mv a n := memVal B a n`.

| Lane | Row | `O_<row> T B` (the forbidden outcome) | Classes beyond base |
|---|---|---|---|
| B (A1a) | lbdd | `ob 0 0 1 ∧ ob 1 0 1` | — |
| B (A1a) | mpFF | `ob 1 0 1 ∧ ob 1 1 0` | — |
| D1a | oota42 (over `Prog.Lit.lbdd`) | `ob 0 0 42 ∧ ob 1 0 42`, a corollary of the generalised `lb_core` | — |
| D1a | lbCtrls | `ob 0 0 1 ∧ ob 1 0 1` | bne t/n |
| D1a | mpFFrr | as mpFF | — |
| D1a | sbFF | `ob 0 0 0 ∧ ob 1 0 0` | — |
| D1a | isa2F, wrcF | `ob 1 0 1 ∧ ob 2 0 1 ∧ ob 2 1 0` | — |
| D1a | iriwF | `ob 1 0 1 ∧ ob 1 1 0 ∧ ob 3 0 1 ∧ ob 3 1 0` | — |
| D1a | w22F | `dn 0 2 ∧ dn 1 2 ∧ mv X 4 = 2 ∧ mv Y 4 = 2` | — |
| D1b | coWW | `dn 0 2 ∧ mv X 4 ≠ 2` | — |
| D1b | coWR0 (**full**, `RefTests.lean:213-214`) | `dn 0 2 ∧ ¬(ob 0 0 1 ∧ mv X 4 = 1)` | — |
| D1b | coWR | `mv X 8 = 1 ∧ ob 0 0 2` | — |
| D1b | coRW1 (**full**, :220-221) | `dn 0 2 ∧ ¬(ob 0 0 0 ∧ mv X 4 = 1)` | — |
| D1b | coRW2 (**full**, :223-225) | `dn 0 1 ∧ dn 1 2 ∧ ¬((ob 1 0 0 ∧ (mv X 4 = 2 ∨ mv X 4 = 1)) ∨ (ob 1 0 1 ∧ mv X 4 = 2))` | — |
| D1b | coRR (**full**, :227-229) | `dn 0 1 ∧ dn 1 2 ∧ ¬(mv X 4 = 1 ∧ ((ob 1 0 0 ∧ (ob 1 1 0 ∨ ob 1 1 1)) ∨ (ob 1 0 1 ∧ ob 1 1 1)))` | — |
| D1b | coRR2 | `ob 2 0 1 ∧ ob 2 1 2 ∧ ob 3 0 2 ∧ ob 3 1 1` | — |
| D2 | lbDatas | `ob 0 0 1 ∧ ob 1 0 1` | xor, ori |
| D2 | mpFAddr | as mpFF | xor, add |
| D2 | datarfi | `ob 1 0 1 ∧ ob 1 2 0` | xor, add |
| D2 | addrpo | `ob 0 0 1 ∧ ob 1 0 locZ` | `lwu` pointer; escape (§1.6) |
| D2 | mixSca | `ob 2 0 0x0201 ∧ mv X 1 = 2` (no `ref_`: mixed size) | sb, sh, lh |
| D2-P | mpPtr | `∃ h < 2, ∃ l ∈ T h, ∃ b tvs, l = LIFetch b tvs ∧ ¬(codeBase h ≤ b ∧ b ≤ endPC h)` | ld, sd; value domain; `file_mtvec` |
| D3 | mpAmoRlAq, mpFAmo, mpAmoCtrl | `ob 1 0 1 ∧ ob 1 1 0` | AMO swap (.rl/.aq/plain); `fence_class` rw,w |
| D3 | amoStorePart | `ob 1 0 2 ∧ ob 1 1 0` | AMO swap |
| D3 | mpAmoData | `ob 1 0 5 ∧ ob 1 1 0` | AMO swap |
| D3 | parInc | `dn 0 2 ∧ dn 1 2 ∧ mv X 4 = 1` (an AMO is 2 entries) | AMO add |
| D4 | lbLrsc | `ob 0 0 0 ∧ ob 1 0 0` | lr.d, sc.d |
| D4 | lrScSc | `∃ l rest, memL (T 0) = l :: LExFail :: rest ∧ l.isExLoad ∧ ∃ l' ∈ rest, l'.isExStore` | lr.w, sc.w ×2 |

**Notes on the table:**
- **lrScSc.** SC₁ failed iff the entry after the LR is `LExFail`. That covers the memory `.Err` path and the no-match path; on success the next entry is `LExStore` (`Emit.lean:313-315, 366-369`). SC₂ succeeded iff some `LExStore` follows. The docstring cites `sc_match`/`sc_nomatch` for the bridge to `x11 = 1 ∧ x13 = 0`.
- **Count.** 31 rows plus `sail_mpLoop`. That gives **30** `ref_<row>` (all except mixSca); `ref_mpPtr` is promoted only if D2-P lands.
- **Fallback name.** A row whose `InScope` discharge exceeds its cap ships as `ref_<row>_inScope`. A row whose `NoErr` fails ships as `sail_<row>_valid` (the first component only). Every such row is listed in `U-final.md`.

### 1.8 Validation and trusted base (soundness blocker)

The following are mandatory, and each one gates lane F (§4):

1. **`U-base`.** U0.8 pins the jj revision where the old tree is green. It captures `notes/progress/U-ledger.md`, which lists every old verdict theorem (`lit_*`, `ref_*`, `mach_*`, `refFromLit_*`/`refLit_*`, MachTornWit's) with its statement and axioms, plus the old herd comparison (§3 U0.8).
2. **Lane G is mandatory.** It runs the herd comparison through the NEW pipeline (Sail streams from `wkX` → `execOf` → `lins` → `refCoreB`) on the Sail-scope corpus (4068 tests, `S0P3.md:16`). It must agree with the U-base verdicts and with herd; every difference is explained in `U-G.md`.
3. **Non-vacuity, kernel-checked:**
   - `<row>_exec : ∃ Ls g, RvwmoExec P.img P.start Ls g ∧ InScope P.img Ls g ∧ ∀ h < P.harts.length, doneL (nMem P h) (Ls.getD h [])` for every `ref_` row, built by `walk_run` plus `refCoreB` by `decide +kernel`. It is fed to `rvwmo_complete_sail`, which also yields a machine run where every hart is done (machine non-vacuity).
   - Three spec-level allowed witnesses: `ref_mp_allowed`, `ref_lb_allowed`, `ref_sb_allowed`.
   - The C0 sanity streams are re-derived from templates in C4.
4. **TCB section of `U-final.md`.** Each item lists its evidence:
   - the Sail model and the lean-sail runtime;
   - MachCSL boot and platform;
   - Emit, including A-AMO, `v2Roles`/`depsOfBits` and `bndStep`;
   - `SProg.img`/`start`/`enc`;
   - the `RefStream` builder;
   - `Ref.rvwmoRef`;
   - the opaques `xv6_resv_*`;
   - the `bv_decide` checker (`tools/audit/Audit.lean`; exact lines UNVERIFIED).

   It also states the scope disclosures: fetch-image-only, NA-6, no FENCE.I, no devices or CMOs, and the reservation caveat (Q3).

---

## 2. Lanes

**Rules (revised):**
- One jj workspace per lane.
- **A lane applies its own root delta, import lines only, to `Weak.lean`, `SailKAll.lean` and `SailLAll.lean`.** The integrator resolves line conflicts at merge.
- `tools/ci/*`, `tools/audit/*`, `tools/cone/*`, `lakefile.toml` and `Weak/README.md` are integrator-only.
- Moved declarations keep their fully qualified names.
- **Seeding caches.** A lane workspace starts by copying `.lake`, `model/Lean_RV64D/.lake` and `vendor/lean-sail/.lake` from a built workspace (`/home/bsdinis/dev/xv6iris` has them, per the feasibility review). The cap of 2 concurrent cold builds then applies only to Weak rebuilds.
- **Every kill is one pass/kill threshold,** in lines, CI seconds or attempts.

**File ownership, in order:**

| File | Owners |
|---|---|
| `Emit.lean` | E |
| `Base.lean` | A1a |
| `Machine.lean`, `MachInval`, `MachSolo` | PURGE |
| `Ref.lean`, `RefCheck.lean` | C0 (cuts) |
| Cmp\* | C1 (cuts), then PURGE |
| `SailS0Walk`, `SailS0WalkX`, `SailS0bWalk`, `SailKKit`, `SailKGpr`, `SailKFence`, `SailS0bLw*`, `SailKLd`, `SailKAlu*`, `SailKBr`, `SailLWalk`, `PInv` | E → A1a → A1b → A6 |
| `SailLRules`, `SailLLeaf`, `SailLAdeq` | E (imports) → A1a → D0a → D0b |
| `SailLView`, `SailLMp`, `SailLLb`, `SailLLoop` | E → A1a → D0a (call sites) → D1a (`SailLLb`) |
| `CplInv.lean` | C2b, frozen at C2b slice 1 |

### Lane C0-pre: `ProgRun.lean` (merge M0, first)

- **Deliverable:** §1.4 `ProgRun.lean`. About 0.1k lines.
- **Pass:** it builds, it imports only `Machine`, and it uses ≤ 150 lines.

### Lane E: re-home and cut loose (sequential gate)

**Goal.**
- The Sail line's import closure is free of the old families.
- Emit gets `racc`, the A-AMO guard, and the deletion of `reachH`/`translationOff`.
- Mechanical moves only. The ALU/branch re-key moves to A1a.

**Create:**
- **`Run.lean`** (namespace `Weak.Prom.PF`; imports `ProgRun`):
  - `CoreDefs.lean:28-91`;
  - all of `CoreRun.lean`;
  - `fetchOk` (`SailS0Walk.lean:275`);
  - `lastByte` (`CoreKitV.lean:345`);
  - `obsOf` restated as `leVal ∘ map (·.2.toNat)`.
- **`PInv.lean`** (namespace `Weak.Prom.HL`):
  - `HartLift.lean:297-473` **minus** `rdLab_q`/`wrLab_q`/`barLabel_q` (:325-335);
  - `pstepV2_park`/`_getCycleCount`/`_choose`;
  - `SailS0Walk.inv_memRead`/`inv_memWrite`/`inv_sil` (:246-265);
  - the new `def sailErr (s : HState) : Prop := ∃ e k, s.m = .impure (.error e) k`.
- **`SailCyc.lean`:** the generic part of SailS0Emit (`mipv`, `cfgPin`, `pf`, `agree`, `pf_eq`, `agree_pf`, `bootF`, `cyHead`, `cyTail`, `riscvStep_split`, `RegPin.set_*`, `rep`, `tickTm`, `fetchTm`) **plus `mPin`** (from `SailS0bLw.lean:28`).
- **`TraceKit.lean`:**
  - CoreKitQ `q2`…`memByte_succ` (rev 1 list);
  - `notCmo`, `noCmo`, `noInval`;
  - CoreLitBase `src_msg`, `fulfil_entry`, `write_msg`;
  - CoreLitH `qWW`, `qRR`, `tvs_cons`, `qWW_writer`, `qRR_nots`;
  - CoreLitMP `mp_core`;
  - Mach `readsOf`;
  - **`kit_read`/`kit_read0` restated over `e ∈ run.trace h`**.
  - Not moved: `quietL`, `keepE`, `memEv`, `mem_of_memEv`, `regWP`.
- **`ViewKit.lean`:**
  - the CoreKitV view lemmas (rev 1 list);
  - `CoreFwd.storeBytes_fwd'`;
  - MachNota `loadRunV_fwd`, `loadBytes_fields`;
  - **only the simp lemmas whose head is a Machine function**: `fence_*`, `storeRun_*`, `acqPost_false'`, `loadRun_*`, `amoPost_*`, and the `psInit_*`/`srcsView_*`/`dsrcView_*` ones at :589-615 (UNVERIFIED exact set).
  - Not moved: `instrR_*`, `regWP_*`, `ctrlP_*`, `qPost*`, `srcR_*`, `toBytes`, `bv8`, `byteList`, `bytesVal`.

**Modify:**
- the cut-from files;
- `Emit.lean`;
- the racc uses (`SailS0Walk.lean:173-176, 523-535`, `SailS0WalkX.lean:76-79, 343`, `SailS0bWalk.lean:112-116, 505-520`, `SailLWalk.lean:299-311`);
- move `codeBase`/`OFF`/`isLoc`/`reloc` into `SailLProg` (temporary; deleted in A1a);
- replace `Mach.toBytes` with `SailK.stBytes` in `SailLMp:45` and `SailLLoop:45`;
- `memEv_of_memEvS` call sites become `mem_of_memEvS`, and `memEv_of_memEvS` is deleted;
- `SailLView.qpost_regv` is restated;
- import lines.

**Delete:** `SailS0Emit` (after the split), `SailS0Run`, `SailS0Mp`, `SailKMp`.

**Acceptance:**
1. `lake build Weak` is green.
2. `lint.sh` and `audit.sh --weak --build` are green with the 5 roots and their axioms unchanged.
3. The import closure of `SailLAll`/`SailKAll` has no Core\*, OwnA\*, HartLift, Mach{Cert,Certs,Nota,Complete,Explore,Sound,TornWit,Litmus,Sail}, LitNoCmo, Ref{Prog,Check,Tests,Litmus\*,X}, Cmp\*. Only `LitProg` and `SailLProg` remain until A1a. Checked by a script in `/tmp/xv6iris-unify/`.

**Kill:** more than 25 KEEP proofs need non-mechanical repair, or more than 400 edited non-move lines. Then fall back to moving CoreKitV §§1–5 (the view facts) plus the Machine-function simp lemmas wholesale (never `kitAdeq`, `CoreKitV.lean:296`). If the fallback also exceeds this, stop and report.

**Size:** about 3k lines moved, ≤ 0.4k edited. Est. 1.5–2 agent-days.

### Lane C0: the spec over streams (in parallel with E)

**Deliverables:**
- `RefStream.lean` (§1.4) and its builder lemmas;
- the 7-lemma RefCheck → `Ref.lean` cut;
- `lins`/`respects`/`lins_complete`;
- sanity theorems over hand-written streams, `rs_mpFF_forbidden` and `rs_mp_allowed`, by `decide +kernel`;
- C0b (after M1, M3): `RefSail.lean`.

**Pass:** ≤ 1.2k lines, and each sanity theorem ≤ 120 s.

### Lane C1: the generic kernel move (after C0's Ref cut; P1)

**Into `CplBase`/`CplRef`/`CplRun`:**
- CmpDefs generic (`singleSize`, `skCls`, `msgOf` with `bv8` replaced by `BitVec.ofNat 8`, `stCnt`/`voG`/`memG`/`memOf`/`vo`, `memOf_noInval`, `domF*`/`memG*`);
- all of CmpRef;
- CmpStep, CmpInvB and CmpCtx generic parts;
- CmpMain `filter_memOf`, `obsLoad_eq`;
- CmpRun `set_self_of`, `traceOf_st`, and `solo_lift`/`statePhase` generalised over `pstep` and `D`.

**Not moved:** `refRow`, `refObsLoad`, `refFinalMem`, `machRow`, `promisesFirst`.

**New:** `msgOf_stClass`. For each write label, `msgOf`'s class is the class the machine arm demands: `stClass rl` for `st`, `.excl` for `amo`/`sc` (`Machine.lean:464, 588-594`).

**Pass:** ≤ 2k lines. Est. 1–2 agent-days.

### Lane B1: programs (new files only; after U0.1, U0.3)

**Deliverables:**
- `SEnc`, `SProg`, `SAsm`, `SLitmus` (§1.1);
- every `enc_C` in unfolding form;
- `img_word`, `text_iff`, `text_data`, `img_mem`, `file_agree` (all `c : CPU`), `file_pc`, `file_gpr`, `file_mtvec`, `start_get`, `kpreP`;
- a `prog_wf` macro (simp with `enc_C`, never kernel evaluation of `enc`).

**Pass:** each `enc_C` ≤ 60 s, and the encoder lemma file ≤ 300 lines after at most 2 proof strategies.

**Kill:** fall back to per-row concrete `enc` lemmas by kernel `rfl`. If `file_agree` fails for CPUs 2–7 after 1 attempt per route (`boot_pins` extension, `resetRegsRun_of_run`), use the `pf (mPin false)` start, together with a lemma `pf_id : pf (mPin false) (bootLand c …) = bootLand c …` (soundness minor (d)). If that lemma fails too, stop.

**Size:** 0.9–1.4k lines. Est. 1–2 agent-days.

### PURGE (integrator-run lane; merge M5, after M1–M4 and U0.8)

**Delete:**
- Core\*, OwnA\*, HartLift, LitNoCmo;
- Mach{Cert,Certs,Nota,Complete,Explore,Sound,TornWit,Litmus,Sail};
- all Cmp\*;
- Ref{Prog,Check,Tests,Litmus,Litmus2,X}, LitmusParse, LitmusOracle;
- `MachSolo.sep`/`validRun_solo` (:39, :107).

**Remove:** `LRmw`/`rmw` (§1.3). Fold `SailS0Fetch` into `MachZiccidCyc` and trim `fetch_image_psInit_mpFF` (:290-316).

**CI:** roots unchanged (5); remove the LitmusOracle row from `lint_allow.txt`.

**Precondition:** U-ledger complete at U-base. Old proofs remain readable and checkable at U-base.

**Pass:** ≤ 200 lines of repair in KEEP files.

### Lane A1a: kit interface, encoder statements, examples on `SProg` (after M5)

**Deliverables:**
- `wkX` is the only walker: `wk` and `wk_eq_wkX` are deleted, and `WObl`/`WK`/`wp_walk` are re-proved over `wkX`;
- `KStepX`/`KStep` (§1.2);
- `sc : Bool` threaded through `wkX`;
- `wk_bridge`/`bridge_cont`/`bridge_sil` deleted;
- all 49 class lemmas restated over `enc i = some w`, with field lemmas re-proved on the arm form;
- the ALU/branch re-key (`KAluI`/`KAluR`/`KBr` with a value parameter; `aluVal`, `brCond`, `*_ref` deleted);
- the `lw` dedup;
- `fence_class`;
- F5′ dropped (`Base.lean`), with `l_roles` re-proved;
- `SailLRules`/`SailLLeaf` adapted;
- the three examples retargeted to `Prog.Lit.{mpFF,lbdd,mpLoop}` through `kpreP` + `enc_C`;
- `LitProg`, `SailLProg` and every `*Enc` builder deleted.

**Pass:**
- kit CI ≤ 920 s (1.5 × 613 s);
- ≤ 300 changed lines in `SailS0bWalk`;
- the 3 roots green with the same names and axioms;
- `grep "Weak.Mini\|encF\|MProg\|reloc\|lEnc\|sEnc\|aEnc\|rEnc\|bEnc\|jEnc\|uEnc\|wEnc\|fenceEnc" Weak/Prom/*.lean` (code only) empty.

**Kill:** either threshold exceeded. If the arm form is the cause (U0.1 decides beforehand), take the Q11 fallback.

**Size:** 1–1.6k changed lines. Est. 2–3 agent-days.

### Lane A1b: exclusive arms, stepper, cover (after A1a; in parallel with D0a)

**Deliverables:**
- `wkX` arms:
  - the `akExcl` read: LR gives `LExLoad`; AMO gives `LAmoLd` and sets `amoRd`;
  - the `akExcl` write: SC gives `LExStore`/`scOk` if `sc`, else `LExFail`/`.Err ()`; AMO gives `LAmoSt` under A-AMO;
- `wkX_bind`/`_frame`/`_transfer` re-proved;
- stepper: `xk_exload` added at `SailS0bWalk.lean:466`; sub-facts `kxAmoSt`, `kxScW`; `kClean` variants on funct5; GPR leaves over a channel family;
- `progRun_walk` (with `¬ sailErr`), `walk_run`, `KStepI`/`kstepI_sound`, `ProgCover`/`cover_runs` (§1.2);
- `wp_walk` is derived from `progRun_walk` through a generic `wp_of_progRun` (one Löb argument).

**Pass:**
- each lemma ≤ 300 s, total kit CI ≤ 2700 s;
- `wp_of_progRun` ≤ 250 lines;
- the walker refuses only error, cycle-count, choose, raw RAM, device, splittable, partial `racc`, `woff ≠ 0` and parked-barrier events.

**Kill:**
- If `wp_of_progRun` exceeds its cap, keep `wp_walk`/`progRun_walk` as a sanctioned pair, recorded in `U-final.md`.
- If threading `sc` needs more than 300 lines of stepper repair, switch to "SC outcome as a stream answer" and report.

**Size:** 1.2–2k lines. Est. 2–3 agent-days.

### Lanes A2, A3, A4, A6: new classes (after A1b)

| Lane | File | Deliverable | Required combinations | Pass (per class) |
|---|---|---|---|---|
| A2 | `SailKLr.lean` | `lr_class (aq rl) (hn : n = 4 ∨ n = 8) (he : enc (.LOADRES …) = some w) …` | (W, D) at aq = rl = false | ≤ 1200 s; each walk ≤ 300 s |
| A3 | `SailKAmo.lean` | `amo_class (op) (hop : op ≠ .AMOCAS) …`, value from `exAmo_eq`; the walk confirms A-AMO | swap.w at (aq,rl) ∈ {00, 01, 10}; add.w at 00; or.w at 10 (for H) | ≤ 1200 s. If symbolic `op` stalls (U0.2b), use per-op lemmas; still ≤ 1200 s per op |
| A4 | `SailKSc.lean` | `sc_nomatch (hm : xv6_resv_matches … = false)`, `sc_match (hm : … = true) (sc : Bool)`, end channel `{ixL w with scOk := sc}` | (W, D) with rl = false | ≤ 1200 s. If the gate cannot be decided in-walk, use a dedicated sub-fact `kxScGate`, proved by a separate small walk under `hm` |
| A6 | `SailKFenceTso.lean`, `SailLTso.lean` | `fence_tso_class` (closed word `0x8330000F`); parked arms in `wkX`/`wp_walk`; `wp_fenceTso` | 1 walk | ≤ 600 lines total; else report (item 7 partially unmet) |

### Lane C2b, then C2a: per-label simulations (after M5; GInv single owner)

- **C2b slice 1 (freezes `CplInv`):** `GCtx`, `GInv` with its AMO-slot and reservation conjuncts, `ginv_init`, `simAmoLd`, `simAmoSt`, `simExStore`.
- **C2b rest:** `simStore`, `simExFail`, and the Zalasr-annotated load/store simulation (ported from the `loadAq`/`storeRl` cases of the old `sim_*`, read from U-base).
- **C2a (after the freeze):** `simLoad` (aq/rl), `simExLoad`, `simFetch`, `simFence`, `simRegW`, `simCtrl`, `simInstr`, `simSilent`.
- **`GInv` changes after the freeze** are integrator-reviewed, and both lanes rebase.

**Pass:** the AMO split simulation ≤ 800 lines; C2 total ≤ 6k.

**Kill (stop at once):** any simulation that would need a `memStep` arm changed. That is a fidelity bug, and the owner decides.

### Lane C3: assembly (after C2)

- `CplMain.lean`: `mem_complete` (private) and `Ref.rvwmo_complete`.
- `CplSail.lean`: `pstepV2_tsBlind`, `pstepV2_fab`, `pstepV2_shape`, `rvwmo_complete_sail`.

**Pass:** ≤ 1.1k lines, and the cone check of `rvwmo_complete` shows no `LeanRV64D` constant.

### Lane C4: corollaries and non-vacuity (after C3, the rows, and A1b's cover)

**Deliverables:**
- `CplCor.lean`: `memF_eq`, `rvwmo_forbid_of_sail`, `RefForbidden`, `refForbidden_of`;
- `CplRows.lean`: 30 `ref_<row>`, with `inScope` discharged from the row's `ProgCover` (`cover_runs`) or `inScope_of_O`; 30 `<row>_exec`; `ref_{mp,lb,sb}_allowed`; the C0 sanity streams re-derived through `walk_run`.

**Pass:** per row ≤ 150 lines of discharge (else ship `ref_<row>_inScope` and list it); C4 total ≤ 4k.

**Size:** 2.5–4k lines. Est. 3–4 agent-days.

### Lane D0a: SailL generalisation and the row kit (after A1a)

**Deliverables:**
- `sail_adequacy_g`, with `sail_adequacy_text` as its instance;
- `isMemL += LExFail`;
- `SRow.lean` (§1.5 minus `NoErr`'s proof, which comes from A1b);
- `wp_KX`, with `wp_K` as its instance; `KEnd` generalised;
- leaves `wp_load`/`store`/`alu`/`br`/`jal`/`fence`;
- `SailLRowKit.lean`:
  - `q1`–`q4`, `q0` and their `_cases`;
  - `isLd`, `isSt`, `isLr`, `isSc`, `isAmoLd`, `isAmoSt`, `isExFail`;
  - `qLW`, `qWR`, `qS` with their writer/out lemmas, `writer_cases`, `lw_st`;
  - **value-domain lemmas** for the full coherence conditions;
  - `lb_core` (any non-zero value; covers oota42);
  - `mp_glue` re-typed;
  - `doneL`/`memVal` lemmas;
  - `memF` read-back over `lastByte`.

**Pass:** ≤ 1.5k lines; API milestone after `sail_adequacy_g` + leaves + `SRow`.

### Lane D0b: exclusive rules (after A1b, D0a)

**Deliverables:**
- `wp_Klr`, `wp_Ksc`, `wp_bndSC`, `wp_Kamo`;
- leaves `wp_lr`, `wp_sc`, `wp_amo`;
- `LrOk`, `ScOk`, `AmoOk` with `amoPost_*` view facts;
- `lrsc_contra`, `amoRel_glue`, `amoW_glue`, `pi_writer` ported to the split pair.

**Pass:** ≤ 0.8k lines.

### Row lanes

Every row needs `SailForbidden` (including `NoErr` via `ProgCover`), `#print axioms` within the baseline set plus counted `bv_decide`, no `sorry`, ≤ 600 lines, and a file build ≤ 180 s.

| Lane | File | Starts after | Rows | Size |
|---|---|---|---|---|
| D1a | `SailLRowF.lean` (+ `SailLLb` for oota42, lbCtrls) | D0a milestone | 8 | 2–2.5k |
| D1b | `SailLRowCo.lean` | D0a milestone | 7 (full conditions) | 1.8–2.4k |
| D2 | `SailLRowD.lean` | D0a milestone | lbDatas, mpFAddr, datarfi, addrpo, mixSca | 1.5–2.2k |
| D2-P | `SailLRowP.lean` | D0a | mpPtr | ≤ 600 |
| D3 | `SailLRowA.lean` | A3 + D0b | 6 | 1.8–2.5k |
| D4 | `SailLRowX.lean` | A2 + A4 + D0b | 2 | 0.6–1k |
| H | `SailLRowH.lean` | D0b + A3 | lbCtrlsBeq, wsub, armWeak, coh, seqT, lbfd59, rng, lbAcq, lbRel, ramAq (`sail_` + `ref_` + `_exec`) | ≤ 300 per row |

**D2-P (mpPtr).** It extends `sail_adequacy_g` with a byte-protocol parameter `π`, keeping the *same* theorem with `sail_adequacy_text` still an instance.
- The obligation is per fulfilled write: `π` holds of the write's bytes, given `π` for every read with a smaller timestamp in the same prefix.
- The soundness induction is a port of `validInduction` (`CoreDefs.lean:206`), strong induction on timestamps.
- It also needs the machine fact `no_read_own_then_fulfil`, the coherence analogue of `MachZiccidCyc.no_fetch_own_then_fulfil` (:213) (UNVERIFIED).
- It yields `ptrDom_mpPtr` (pointer ∈ {locX, locZ}), and then `NoErr` and the verdict.
- **Kill (> 600 lines):** mpPtr becomes an owner-approved evidence loss (`lit_mpPtr` stays checked at U-base). addrpo keeps its escape-based verdict, and `NoErr_addrpo` falls back per Q13.

### Lane G: allowed-verdict oracle (mandatory; after A1b and C0)

- **`SailOracle.lean`:** a driver, not imported, listed in `lint_allow`.
- **How it works:**
  - it drives **`wkX`** one instruction at a time (compiled through `compile_cone%`; UNVERIFIED);
  - it enumerates load answers (initial bytes plus every store value) and the SC bit;
  - then `lins`, then `refCoreB (execOf …)`.
- It has one `assemble`, and a herd parser retargeted to `SProg` (rewritten from U-base `LitmusParse`).
- **No `sNext`**, and no MachExplore, MachSound, MachComplete or MachSail.
- **Fallback if `wkX` does not compile:** an executable emitter, used only with a proved `sNext_sound : sNext s = some (l, s') → pstepV2 s d l s' d`.

**Deliverable:** a verdict table on the Sail-scope corpus, compared with U-base and with herd. Allowed rows become oracle rows, labelled "differential evidence, not theorems".

**Pass:** ≤ 2k lines, and ≤ 10% of tests intractable.

### Lane F: deletion gate, docs, CI (last)

**Gate:**
- `U-ledger.md` is complete. Every old verdict maps to a new theorem, or an oracle row plus an owner sign-off, or an explicit owner-approved loss.
- G agrees with U-base.

**Docs:**
- `Weak/README.md` :7-8, :16-20, :24-42;
- `U-final.md`: the one-construct table, the TCB (§1.8), the fallback-named rows, the grep evidence;
- the stale comments (migration report §8);
- MachTornWit is cited from U-base (Q9).

**CI:**
- `roots-weak.txt`/`baseline-weak.json`;
- `audit.sh:46, :53`;
- `lint_allow.txt`;
- `Cone.lean:9-10, :40, :62`;
- the `lakefile.toml:36-41` comment;
- `Audit.lean:86-98`;
- **a cone check that `Ref.rvwmo_complete`'s cone has no `LeanRV64D.*` constant and no `bv_decide` certificate.**

**Pass:** ≤ 200 lines of repair.

---

## 3. The spike (U0): first, small, decisive

The spike works in its own workspace, with scratch files `Weak/Prom/SpikeU*.lean` that are never merged. Only `notes/progress/U0.md`, `U-ledger.md` and `U-verdicts.md` merge. Each item is capped at 1 agent-day; the total is capped at 5.

**U0.1 Encoder.**
- `enc` via `runRead (mPin false)`.
- `enc_store`, `enc_amo` (AMOSWAP, symbolic aq/rl/regs, W) and `enc_sc` in **arm form**.
- Re-walk `sw_class` stated over `enc i`.
- Time everything. `#eval enc …` must equal the old `MachSail.asmInstr` words.
- **Outcome:**
  - Arm-form walk ≤ 1.5× today's 23.7 s (`S1.md` walk times): A1a as designed.
  - Otherwise: the Q11 fallback.

**U0.2 Reservation.**
- Walk the SC head at a symbolic file with `hm : xv6_resv_matches (uxaXget f rs1) = b`, for (b, sc) ∈ {(false, _), (true, true), (true, false)}.
- **U0.2b:** walk the `amoswap.w` head with symbolic `op`.
- **U0.2c (new):** re-walk `sw_class` and the SC head over `riscvStepP P` with `P` free (`SailExec.lean:95`).
  - If the cost is ≤ 1.25×, parametrise Emit as `pstepV2P P`, with `pstepV2 := pstepV2P xv6_resv_matches` by `rfl`. The LR/SC rows are then stated `∀ P`, and `<row>_exec` can show SC success at `P := fun _ => true`.
  - Otherwise: Q3 fallback (a)–(c).

**U0.3 One row end to end.**
- `spike_mpFF : SailForbidden mpFF O_mpFF` over `SProg`.
- `file_agree` for all 8 CPUs.
- A toy `ProgCover` for mpFF, giving `NoErr`.

**U0.4 Completeness statements.**
- (a) Measure the racc blast radius.
- (b) §1.4–§1.5 with `sorry` bodies; they must elaborate.
- (c) `pstepV2_tsBlind`.
- (d) The sanity streams by `decide`.

**U0.5 (new) Split AMO.**
- On the current tree, prove `rmw_split`: a fused `rmw` step equals `amoLd`, then silent steps, then `amoSt`, with equal `PState` up to `wRmw` (`Machine.lean:604-640`).
- **Outcome:** it holds, so C2b ports `CmpSimA.sim_amo` mechanically; or it names the premise that differs, which is then flagged before PURGE removes `rmw`.

**U0.6 (new)** Apply A-AMO in scratch and prove `pstepV2_shape`, or name the obstacle.

**U0.7 (new)** A two-hart toy with `sail_adequacy_g` (escape), in the addrpo shape.

**U0.8 (new) Evidence capture at U-base.**
- The integrator records the jj change id (a local `jj log`, no remote) of the green old tree.
- Write `U-ledger.md`: every old verdict theorem, its statement and its axioms (`audit.sh --weak` over a temporary roots list, in scratch).
- Write `U-verdicts.md`: re-run the old `LitmusOracle` driver if the herd corpus is reachable from the workspace (UNVERIFIED). Otherwise record the existing numbers (`riscv-model-bugs.md:59-60`, `S0P3.md:14-17`) as the baseline.

**Exit.** `U0.md` records the results, and the owner answers Q1–Q14.

---

## 4. Ordering, integration and acceptance

**Phases** (one integrator; at most 2 concurrent cold Weak builds, each about 23 min):

| Phase | In parallel | Merges |
|---|---|---|
| P0 | U0 | U0.md, U-ledger, U-verdicts |
| P1 | C0-pre → (E ∥ C0 ∥ B1); C1 after C0's Ref cut | M0 ProgRun → M1 E → M2 C0 → M3 C1 → M4 B1 |
| P2 | PURGE | M5 |
| P3 | A1a ∥ C0b ∥ C2b slice 1 | M6 A1a, C0b |
| P4 | A1b ∥ D0a ∥ C2b rest → C2a; then D1a ∥ D1b ∥ D2 ∥ D2-P; A2 ∥ A3 ∥ A4; D0b | rows as they turn green; A2–A4; D0b |
| P5 | D3 ∥ D4 ∥ H ∥ C3 → C4 ∥ A6 ∥ G | C merge, rows, G |
| P6 | F (ledger and G gate) | final |

**Calendar** (in agent-days, from measured throughput: 1.5–3k lines per agent-day for kit and logic work, `S1.md:3, :25`, `S2.md:3`; completeness porting is assumed at 1k per agent-day, UNVERIFIED):
- Critical path: U0 (≤ 5) → E (2) → C1 (1–2) → PURGE (0.5) → C2 (4–6) → C3 (1) → C4 (3–4) → G gate → F (1). That is ≈ **17–22 agent-days**.
- Rows path: E → A1a (2–3) → A1b (2–3) → A3/A4 (1–2) → D0b (1) → D3/D4/H (3) ≈ 14–17 agent-days.
- Wall clock is dominated by about 25 integrations (each a cold build plus lint and audit). Estimate 5–8 weeks with one integrator (UNVERIFIED).
- New code is about 22–30k lines; deletions about 20k.

**Root and CI evolution** (integrator):

| Merge | `roots-weak.txt` / baseline | `audit.sh` | Other |
|---|---|---|---|
| M1–M4 | unchanged (5) | unchanged | lanes edit `Weak.lean` import lines |
| M5 PURGE | unchanged | unchanged | `lint_allow`: LitmusOracle row removed |
| M6 A1a | same 5 names, regenerated (statements over `SProg`) | unchanged | `Cone.lean` `Weak.Mini` allowlist removed |
| D0a | + `sail_adequacy_g` | + `SRow`, `SailLRowKit` | — |
| each row file | + `sail_<row>` | + module | `SailLAll` += |
| C merge | + `Ref.rvwmo_complete`, `rvwmo_complete_sail`, `rvwmo_forbid_of_sail`, `ref_<row>`, `<row>_exec`, `ref_{mp,lb,sb}_allowed` | + Cpl modules | cone check added |
| G | — | — | `lint_allow` + `SailOracle` |
| F | final (≈ 120 roots; exact list from the ledger) | final | — |

**Final acceptance:**
1. `lake build Xv6 MachCSL Weak` is green from cold.
2. `lint.sh` is green (roots ↔ baseline at `lint.sh:48-58`, plus the drift lint).
3. `audit.sh` and `audit.sh --weak` are green.
4. No `sorry`/`admit`/`native_decide` **token**, checked through `#print axioms` and the lint's token check; comments are excluded.
5. Every root's axioms are within {`propext`, `Classical.choice`, `Quot.sound`} plus the two `xv6_resv_*` opaques plus counted `bv_decide` certificates. `Ref.rvwmo_complete`'s cone has no Sail constant.
6. A grep list **generated from the "What is deleted" column of §1** finds nothing in code (comments and `.md` excluded). It includes at least: `litStep`, `Weak.Mini`, `Ref.Instr`, `RefProg`, `asmInstr`, `encF`, `MProg`, `wpPF`, `PF.adequacy`, `OwnA`, `HartLift`, `wpHP`, `aluVal`, `brCond`, `memEv_of_memEvS`, `memEv`, `keepE`, `quietL`, `quietLab`, `qPost`, `qPosts`, `instrR`, `ctrlP`, `regWP`, `ldF3`, `stF3`, `lEnc`/`sEnc`/`aEnc`/`rEnc`/`bEnc`/`jEnc`/`uEnc`/`wEnc`/`fenceEnc`/`lwEnc`, `def wk `, `wk_eq_wkX`, `wk_bridge`, `sNext`, `validRun_solo`, `theorem sep`, `reachH`, `refFinalMem`, `refRow`, `machRow`, `streamStep`, `validRun_lift`, `LRmw`, `finalMemOf`, `Mach.finalMem`, `toBytes`, `bytesVal`.
7. `U-final.md`: the one-construct table, the TCB, the fallback-named rows, the ledger closure, and G's agreement.

---

## 5. Owner questions, with recommendations

| # | Question | Recommendation |
|---|---|---|
| Q1 | Zalasr is impossible in the kit (§0.1) | Drop the kit classes. **Keep label-level coverage per [OWN.P9]:** the label fields stay, `bStep` maps aq/rl, and C2 ports the `loadAq`/`storeRl` simulations. Document this in `U-final.md`. Ref's `aqPc`/`rlPc` are recorded as unreachable spec generality, not twins |
| Q2 | Scope of the spec | No FENCE.I (the machine is stronger, `MachZiccid.md:100-111`); fetch-image-only (no self-modifying code); NA-6 (`singleSize`); no devices or CMOs. Put all of these in every headline docstring and in `U-final.md` |
| Q3 | Reservation opaque | U0.2c decides. If `P` is free and cheap: the LR/SC rows are stated `∀ P`, with an SC-success witness at `P := fun _ => true`. Otherwise: (a) a lint confining `xv6_resv_matches` to `hm` hypotheses in `SailKSc`; (b) a parametricity caveat in the 4 LR/SC docstrings and `U-final.md`; (c) the owner accepts that these rows are weaker than `lit_lbLrsc`/`lit_lrScSc` |
| Q4 | Fused `LRmw`/`rmw` | **Removed in PURGE** (before C2). Owner veto at U0 exit |
| Q5 | NA-6 | Accept as a hypothesis; mixSca has no `ref_` |
| Q6 | `v2Roles`/`depsOfBits` as a second, bit-level decoder | Keep it as THE trusted dependency table (TCB); defer re-keying it on `instruction`. F5′ is **dropped** |
| Q7 | The 18 forbidden rows without `lit_` | Lane H proves 10 (budgeted). The remaining 8 (addrpoR, mix26a/b/c/dNot/h/i, disjLists) become oracle rows **only with owner sign-off** in the ledger |
| Q8 | Executable emitter | `sNext` is deleted; the oracle drives `wkX`. Fallback: `sNext_sound` proved |
| Q9 | MachTornWit | Deleted at PURGE; evidence kept at U-base and cited in `U-final.md`. Restating it as a `pstepV2` run witness is future work |
| Q10 | RefX CMO/amocas/IO content | Delete; out of scope |
| Q11 | Encoder normal forms | Arm form (no builders). Fallback (U0.1 > 1.5×): builders as normal forms, the single recorded exception |
| Q12 | Allowed verdicts | G oracle rows plus 3 kernel witnesses `ref_{mp,lb,sb}_allowed` |
| Q13 (new) | Havoc semantics for Weak | Keep [OWN.P8]/[OWN.P9]: every row is `SailForbidden` (includes `NoErr`). For pointer rows, `NoErr` needs the value domain (D2-P). If D2-P is killed: either (a) extend `wkX` with device-read and trap arms so the cover closes for arbitrary pointers (≤ 500 lines, optional lane A1c), or (b) ship `sail_addrpo_valid` without the havoc half, listed. Recommend (a), and (b) if it is killed |
| Q14 (new) | Program deviations | RAM addresses; `lwu` for addrpo's pointer (`lw` would sign-extend `0x80003000`); and, only if D2-P is used for addrpo's `NoErr`, Y initialised to `locW` (which differs from `locZ` in one byte, so torn reads stay in {W, Z}). mpPtr's &X and Z already differ in one byte. G checks that each deviated program's verdict equals herd's for the original |

**Risks:**
- **R1:** C is the critical path; the split-AMO simulation is unproved (U0.5 de-risks it).
- **R2:** hidden `simp` dependencies (E's kill).
- **R3:** the stepper names lemmas through metaprogramming (`SailS0bWalk.lean:505-520`), so changes land only by build.
- **R4:** CI growth (kit ≤ 2700 s; rows about 1–2 s each per `S2.md:43-44`).
- **R5:** `InScope` discharge for pointer rows (`_inScope` fallback).
- **R6:** program deviations (Q14).
- **R7:** the D2-P induction (its kill).

---

## 6. UNVERIFIED register

- `encdec_forwards._vc` exists, and `runRead (mPin false)` returns `some` on the AMO/LR/SC arms (U0.1). The exact arm-form RHS of every `enc_C` (U0.1).
- Arm-form field lemmas walk within 1.5× (U0.1).
- `decideProp` finds `hm` at the SC gate; symbolic AMO `op`; the cost of a free `P` (U0.2/b/c).
- `file_agree` for CPUs 2–7; `bootLand`'s `mtvec` value (`file_mtvec`) (U0.3).
- `pstepV2_tsBlind` after the racc change; `pstepV2_shape` under A-AMO (U0.4c, U0.6).
- `rmw_split` (U0.5); `no_read_own_then_fulfil` (D2-P).
- `wkX` compiles through `compile_cone%` (G).
- The exact `wkX` result tuple arity used in `KStepX`.
- The CoreKitV simp lemmas at :589-615.
- Whether the herd corpus is reachable from the workspace (U0.8).
- `Audit.lean`'s `bv_decide` line anchors.
- All effort figures are extrapolations from `S1.md`/`S2.md`/`SailS0b.md` and the reader reports.
- Line anchors not re-read by me (§0.1, rev 1) come from the reader reports.

---

## 7. Review dispositions

**Soundness review**

| # | Severity | Issue | Disposition |
|---|---|---|---|
| S1 | blocker | No non-vacuity or fidelity evidence | **Accept.** §1.8: G is mandatory and gates F; U0.8 records U-base, the ledger and the old verdicts; A1b `walk_run`; C4 adds `<row>_exec` for 30 rows (machine non-vacuity via `rvwmo_complete_sail`), `ref_{mp,lb,sb}_allowed`, and template-derived sanity streams; `U-final.md` gets a TCB section |
| S2 | major | Havoc semantics dropped | **Accept.** `HL.sailErr` (PInv); `NoErr P` inside `SailForbidden`/`RefForbidden`; proved by `progRun_walk` (`¬ sailErr`, since the walker refuses `.error`, `SailS0Walk.lean:158`) through `ProgCover`. Pointer rows go to Q13 |
| S3 | major | Builder drops annotations; LRmw | **Accept.** §1.4 table maps aq/rl for LLoad/LStore/LExLoad/LExStore/AMO; C2b ports the Zalasr simulations ([OWN.P9]); LRmw removed at PURGE; pending `LAmoLd` handled by `bClose`; `msgOf_stClass` added in C1 |
| S4 | major | LR/SC rows parametric in the opaque | **Accept.** U0.2c decides the free-`P` route; otherwise lint plus docstrings plus an owner decision (Q3) |
| S5 | major | Coherence rows keep sub-outcomes | **Accept.** coWR0, coRW1, coRW2 and coRR use the full herd conditions (`RefTests.lean:213-229`), with `doneL` premises; value-domain lemmas in D0a |
| S6 | major | Deletion not gated on replacement | **Partly accept.** Accepted: the per-row replacement *ledger* and F's gate (every old verdict maps to a theorem, an oracle row with sign-off, or an approved loss), and G reproducing U-base before F. Rejected: "delete only in the same merge as the replacement". Keeping about 20k lines compiling blocks removing `LRmw` before C2 (simplicity P5/P6) and costs builds; the old proofs stay kernel-checkable at the pinned U-base revision, so no evidence is lost |
| S7 | minor | lrScSc encoding; double `scFail` | **Accept.** `LExFail ∈ isMemL`; the outcome is stated over `memL` (§1.7); `scSeen` is set on `LExFail`; `bStep_oneSc` |
| S8 | minor | InScope fallback | **Accept.** `refForbidden_of` needs `InScope` only where O holds (`inScope_of_O`); the fallback name is `ref_<row>_inScope` |
| S9 | minor | mpPtr statement | **Accept.** O covers harts 0 and 1, with fetches bounded by the code range; `file_mtvec`; `ref_mpPtr` attempted (30 `ref_` rows) |
| S10 | minor | Disclosures | **Accept.** (a) Q2 plus docstrings; (b) F5′ dropped and the `Base.lean` comment fixed; (c) RefStream (Sail-free) split from RefSail, plus the cone check; (d) `file_agree` is required, and the fallback needs `pf_id` |
| S11 | minor | Oracle uses uncertified `sNext` | **Accept.** The oracle drives `wkX`; `sNext` is deleted; fallback `sNext_sound`; oracle rows are labelled "differential evidence" |

**Feasibility review**

| # | Severity | Issue | Disposition |
|---|---|---|---|
| F1 | blocker | `pstepV2_shape` unprovable | **Accept, option (a).** The A-AMO guard in Emit (lane E), listed in the TCB; `shapeOk` allows LSilent/LRegW/LCtrl between the halves; `bClose` handles a pending read; U0.6 |
| F2 | major | Lanes cannot edit the root files | **Accept.** Lanes edit import lines in `Weak.lean`/`SailKAll`/`SailLAll` |
| F3 | major | Simp block under-specified | **Accept.** Only Machine-function field lemmas move; `instrR_`/`ctrlP_`/`qPost*`/`srcR_`/`regWP_` stay behind; the fallback never takes `kitAdeq` |
| F4 | major | A1 changes callers it does not own | **Accept.** Split into A1a (interface, including SailLRules/SailLLeaf and the examples) and A1b; the ownership chain is updated |
| F5 | major | Doom route against `hQT` | **Accept.** `sail_adequacy_g` (escapes) in D0a, with `sail_adequacy_text` as its instance; addrpo's escape refutes the outcome; the pointer-init idea is used only for D2-P/Q14 |
| F6 | major | `atEnd`/lrScSc not expressible in ΨR | **Accept.** `doneL` over `memEvS`; `LExFail ∈ isMemL`; `atEnd` and `wp_spinE` dropped |
| F7 | major | C4 too small, no design | **Accept.** C4 budget 2.5–4k; `KStepI` plus `ProgCover` (A1b) discharge `InScope`; `_inScope` is the default when the cap is exceeded |
| F8 | major | Calendar and kills about 10× off | **Accept.** Every kill is in lines, CI seconds or attempts; the calendar is in agent-days from S-1/S-2 |
| F9 | major | Spike misses the riskiest pieces | **Accept.** U0.5 (`rmw_split`), U0.6 (shape), U0.7 (escape toy) |
| F10 | major | C2a/C2b share GInv | **Accept.** C2b slice 1 owns and freezes `CplInv`; then C2a |
| F11 | major | G optional | **Accept.** G is mandatory; lane H is budgeted for 10 rows; the other 8 need owner sign-off |
| F12 | major | C0 depends on E's `progRun` | **Accept.** `ProgRun.lean` is owned by C0-pre (M0); `RvwmoExec` is in C0b after M1 and M3 |
| F13 | minor | Mistyped signatures | **Accept.** O is typed over `Nat → Nat`; `lastByte`/`finalByte`; `finalMemOf` is gone |
| F14 | minor | Greps hit comments | **Accept.** Token-level, code-only checks |
| F15 | minor | PInv `_q` lemmas; TraceKit `memEv` | **Accept.** `_q` lemmas excluded; `memEv`/`keepE`/`quietL` never moved (`kit_read*` restated in E) |
| F16 | minor | Cold builds per workspace | **Accept.** `.lake` caches are seeded |
| F17 | minor | Catalogue too large | **Accept.** SLitmus holds only theorem programs; G builds the rest from herd |
| F18 | minor | Re-key in the gate lane E | **Accept.** Moved to A1a |
| F19 | minor | Unsharp kills | **Accept.** One threshold per lane; A4 `kxScGate`; B1 capped at 2 strategies / 300 lines |

**Simplicity review**

| # | Severity | Issue | Disposition |
|---|---|---|---|
| P1 | major | Two encoders | **Accept.** `enc` via `mPin false`; builders, `ldF3`/`stF3`/`amoEnc` and `drefM` deleted; arm-form `enc_C`; class lemmas over `enc i`. Fallback recorded as the single exception (Q11) |
| P2 | major | Two walkers | **Accept.** `wkX` only (A1a) |
| P3 | major | Third emitter in G | **Accept.** `sNext` deleted; the Mach explorers may not be claimed |
| P4 | major | Validation removed | **Accept** (as S1) |
| P5 | major | LRmw alive during C | **Accept.** Removed at PURGE |
| P6 | major | 20k lines kept compiling | **Accept.** PURGE right after M1–M4; reconciled with S6 through U-base and the ledger |
| P7 | major | Three-layer completeness | **Accept.** One generic `rvwmo_complete` plus the Sail instance; `streamStep` and `validRun_lift` deleted; `mem_complete` private |
| P8 | major | Five final-memory constructs | **Accept.** `lastByte`/`finalByte`, one tie `memF_eq`, `memVal`; `Mach.finalMem`/`refFinalMem` deleted |
| P9 | major | F5′ kept without proof | **Accept.** Dropped (A1a re-walks `l_roles`) |
| P10 | major | E's move lists carry twins | **Accept.** `qpost` is the one quiet post; `regWP`, `qPost*`, `instrR`, `ctrlP` and `quietLab` are not moved; all are on the grep list |
| P11 | minor | `wp_walk`/`progRun_walk` twin | **Accept.** `wp_of_progRun` in A1b, with a sanctioned-pair fallback |
| P12 | minor | Catalogue / two sources | **Accept** (as F17); oota42 over `Prog.Lit.lbdd` |
| P13 | minor | KStep layers | **Accept.** `wp_K` is an instance of `wp_KX`; `KEnd` generalised; `bndLabs` dropped |
| P14 | minor | Six fence lemmas; ad hoc ALU shapes | **Accept.** One `fence_class`; `KAluI`/`KAluR`/`KBr` kept as value-parameter abbreviations |
| P15 | minor | Duplicate run constructs | **Partly accept.** `sep`/`validRun_solo`, `reachH` and `translationOff` deleted. Rejected: merging `PF.validRun` into `Machine.lean`. It packages the run object with its prophecy `M` over `Machine.validRun` (`CoreDefs.lean:85-87`); it is a wrapper, not a second semantics; and renaming it would churn every audited root statement. It is recorded as a sanctioned wrapper |
| P16 | minor | Byte helpers | **Accept, with a variant.** One LE decoder `leVal` serves both sides (`obsOf := leVal ∘ …`); `toBytes`/`bv8`/`byteList`/`bytesVal` deleted; examples use `stBytes` |
| P17 | minor | Obsolete observation constructs | **Accept.** `refRow`/`refObsLoad`/`machRow`/`promisesFirst` not moved; one scope predicate per side |
| P18 | minor | Outcome stated twice | **Accept.** One `O_<row>`; `ref_<row>` via `refForbidden_of` |
| P19 | minor | Two spin rules; split inversions | **Accept.** `wp_spin` only; `inv_*` moved to PInv |
| P20 | minor | Unreachable Zalasr annotation fields | **Reject.** [OWN.P9] (`riscv-model-bugs.md:45`) rules that Zalasr is covered at the label level. The generic theorem keeps that coverage only if the fields stay. They are recorded as deliberate generality in `U-final.md` |
| P21 | minor | Incomplete grep list | **Accept.** Generated from §1's deletion column (§4 item 6) |