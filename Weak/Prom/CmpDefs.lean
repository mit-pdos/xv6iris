/-
Weak/Prom: **completeness (reference ⊆ machine v2), stage S3a — definitions** (plan of record rev 7
`~/dev/weak-orch/promising/plan.md` §0 "(T-cmp)", §6 "Strategy, following Pulte AtoP.v", §8 "S3a").

What `rvwmo_complete` (Weak/Prom/CmpRun.lean) is about, and the vocabulary it is stated in:

* THE SCOPE (S3a, phase 1 [OWN.P3]).
  - `progS3aB T` — a SYNTACTIC check of the litmus program: no I/O regions; every instruction is one of the S3a
    subset (ALU, plain loads and stores of 1, 2, 4 or 8 bytes, FENCE, FENCE.TSO, branches, jumps, `csrr`,
    `fence.i`, `nop`; registers `< 32`; ALU immediates `< 2^64`, Ref.lean's "64-bit two's-complement naturals");
    initial memory bytes `< 256`.  NOT in S3a (plan §6 table): AMOs, LR/SC (S3b), Zalasr / RCpc annotations
    (rules 5–8 are S3b's), mixed-size (S3c), translation (deferred, [OWN.P3]).
  - S3b: `progS3bB T` — S3a's subset plus Zalasr `l*.aq[rl]`/`s*.[aq]rl`, `lr`, `sc`, AMOs (`instrS3b`); the
    hypothesis of `rvwmo_complete` since S3b.
  - `singleSize X` — NA-6 verbatim (plan §9: "every byte is always accessed at one width and alignment"), on the
    execution: two memory operations that access a common byte have the same address and the same size.
    Mixed-size completeness is S3c, deferred by [OWN.P5].
  - `platformOrd X` — plan §0's platform hypothesis.  With translation off and the litmus front end, the
    reference has no implicit-read events (no walks, no A/D pairs; fetches are not modelled by the litmus ISA),
    so PA-0/PA-1/PA-3/PA-5 have nothing to constrain: `platformOrd` is `True`.  Kept as a named hypothesis so the
    theorem has the plan's shape; the translation extension replaces it.
* THE MEMORY OF A REFERENCE EXECUTION (plan §6: "`mem_of_ex` takes the writes in ob order (AtoP.v:26–35). Our gmo
  is given, so M := writes in gmo order"): `memG X g` = the stores of `g`, in order, as machine messages
  (`msgOf`: address, written bytes, author, class `skCls`); `memOf X = memG X X.gmo`.
* THE VIEW OF AN EVENT (Pulte's `view_of_eid`, AtoP.v:61): `voG X g e` = the number of stores of `g` up to `e`,
  `e` included when it is a store.  So a store's view is its timestamp in `memOf X`, and a load's view is the
  number of stores before it in gmo.
* OBSERVATIONS (plan §0: "`rowObs` is a hart's label stream with every answered byte"; litmus level: the loads'
  answered bytes, in program order): `refRow X h` (reference) and `machRow τ` (machine trace).
* `domF` — Pulte's `sim_view` (AtoP.v:150–156): a view is `0` or below the view of some event in a set.

MOVED (plan of record rev 2, series U, lane C1): `singleSize`, the memory and the views (`isSt`, `skCls`, `msgOf`,
`stCnt`, `voG`, `memG`, `memOf`, `memOf_noInval`, `vo`), `domF` and the memory/view lemmas now live, under their
unchanged fully qualified names, in Weak/Prom/CplBase.lean (the generic completeness kernel).  What remains here is
the litmus front end: the scope, `platformOrd` and the observations.

No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.RefCheck
import Weak.Prom.MachCert
import Weak.Prom.CoreDefs
import Weak.Prom.CplBase

namespace Weak.Prom.Cmp

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Mach Weak.Prom.Mach.Cert
open Weak.Prom.Ref

/-! ## 1. Scope -/

/-- An access size of the litmus ISA's plain loads and stores (`lb/lh/lw/ld`, `sb/sh/sw/sd`). -/
def szOk (sz : Nat) : Bool := sz == 1 || sz == 2 || sz == 4 || sz == 8

/-- A register operand of RV64I. -/
def rOk (r : Nat) : Bool := decide (r < 32)

/-- THE S3a INSTRUCTION SUBSET (plan §6 table, row S3a: "single-size plain loads and stores, all fences incl.
FENCE.TSO, deps …, forwarding, rules 1–4 and 9–13"), with operand well-formedness. -/
def instrS3a : Instr → Bool
  | .alui _ rd rs1 imm => rOk rd && rOk rs1 && decide (imm < two64)
  | .alu _ rd rs1 rs2 => rOk rd && rOk rs1 && rOk rs2
  | .load sz _ rd rs1 _ => szOk sz && rOk rd && rOk rs1
  | .store sz rs2 rs1 _ => szOk sz && rOk rs2 && rOk rs1
  | .fence _ => true
  | .fenceTso => true
  | .br _ rs1 rs2 _ => rOk rs1 && rOk rs2
  | .jmp _ => true
  | .csrr rd _ => rOk rd
  | .fencei => true
  | .nop => true
  | _ => false

/-- THE S3a PROGRAM SCOPE, a Bool (checked by `decide` per test). -/
def progS3aB (T : Test) : Bool :=
  T.io.isEmpty && T.harts.all (fun p => p.all instrS3a) && T.img.all (fun xv => decide (xv.2 < 256))

/-- S3b: THE S3b INSTRUCTION SUBSET (plan §6 table, rows S3b-AMO and S3b-LRSC): S3a's, plus the Zalasr
load-acquire `l{b,h,w,d}.aq[rl]` and store-release `s{b,h,w,d}.[aq]rl` (unpriv_zalasr.adoc), `lr`, `sc` (Zalrsc) and
the AMOs (Zaamo), with every `aq`/`rl` combination, sizes `szOk` (a superset of the ISA's `.w`/`.d`; Zabha's byte and
halfword AMOs included).  Not in scope: the hypothetical RCpc `loadAqPc`/`storeRlPc` (not RISC-V instructions,
RefProg.lean; the machine front end has no label for them), I/O, mixed-size (S3c), translation ([OWN.P3]). -/
def instrS3b : Instr → Bool
  | .loadAq sz _ rd rs1 => szOk sz && rOk rd && rOk rs1
  | .storeRl sz _ rs2 rs1 => szOk sz && rOk rs2 && rOk rs1
  | .lr sz _ _ rd rs1 => szOk sz && rOk rd && rOk rs1
  | .sc sz _ _ rd rs2 rs1 => szOk sz && rOk rd && rOk rs2 && rOk rs1
  | .amo _ sz _ _ rd rs2 rs1 => szOk sz && rOk rd && rOk rs2 && rOk rs1
  | i => instrS3a i

/-- S3b: THE S3b PROGRAM SCOPE, a Bool (checked by `decide` per test). -/
def progS3bB (T : Test) : Bool :=
  T.io.isEmpty && T.harts.all (fun p => p.all instrS3b) && T.img.all (fun xv => decide (xv.2 < 256))

theorem instrS3b_of_S3a : ∀ {i : Instr}, instrS3a i = true → instrS3b i = true := by
  intro i h; cases i <;> first | exact h | simp [instrS3a] at h

/-- Every S3a program is an S3b program. -/
theorem progS3bB_of_S3a {T : Test} (h : progS3aB T = true) : progS3bB T = true := by
  simp only [progS3aB, progS3bB, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun p hp i hi => instrS3b_of_S3a (h.1.2 p hp i hi)⟩, h.2⟩

/-- Plan §0's `platformOrd G`: the quoted platform facts about implicit reads (PA-0, PA-1, PA-3, PA-5).  The
litmus reference has no implicit-read events (translation off, [OWN.P3]; no fetch events), so it is `True`. -/
def platformOrd (_ : Exec) : Prop := True

/-! ## 2. Observations -/

/-- THE REFERENCE ROW of hart `h`: the bytes each of its load operations returns, in program order. -/
def refRow (X : Exec) (h : Nat) : List (List Nat) :=
  (((X.evs[h]?).getD []).filter (fun v => v.sk.kind.isLoad)).map Ev.rdat

/-- The value of the `k`-th load of hart `h` (the reference counterpart of `PFRun.obsLoad`). -/
def refObsLoad (X : Exec) (h k : Nat) : Option Nat := ((refRow X h)[k]?).map bytesVal

/-- `sz` bytes of the final memory at `a`, little-endian (the reference counterpart of `finalMem`). -/
def refFinalMem (X : Exec) (a sz : Nat) : Nat := bytesVal ((List.range sz).map (fun k => finalByte X (a + k)))

/-- THE MACHINE ROW of a trace: the answered bytes of each load-like entry, in order (timestamps forgotten). -/
def machRow (τ : PF.Trace) : List (List Nat) := (PF.loadsOf τ).map (fun tvs => tvs.map (fun tv => tv.2.toNat))

/-- A run is PROMISES-FIRST (plan §0 `run'.promisesFirst`): its promise events precede its state events. -/
def promisesFirst (evs : List PEvt) : Prop :=
  ∃ k, (∀ e ∈ evs.take k, e.isSt = false) ∧ ∀ e ∈ evs.drop k, e.isSt = true

end Weak.Prom.Cmp
