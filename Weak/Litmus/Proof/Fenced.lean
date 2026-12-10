/-
Weak/Litmus: **ROWS (fences and multi-copy atomicity) over Sail, through the one base logic**:
`<row>_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.<row> O_<row>`, at every reservation policy
`Pr`, for mpFFrr, sbFF, isa2F, wrcF, iriwF, w22F.

Each row's program is `Program.Lit.<row>` (Program/Litmus.lean: the model's own instructions, encoded by `enc`, physical RAM
addresses `x = locX`, `y = locY`, `z = locZ`, every hart ending in `j .`).  Its two halves:
* the FORBIDDEN half: every hart is one of the generic harts of Litmus/Harts.lean (its Ψ and its order fact from one
  fence / EXT view fact, proved in the logic over the hart's Sail instructions), `adeq_row` (`sail_adequacy_textF`,
  `noCmo`, the exports), then a logic-free contradiction over
  the memory entries `memEvS` and Logic.RowKit's read-back;
* the NO-HAVOC half `NoHavoc`: from the logic, through the same `adeq_row` call (its `NoHavocRun` export)
  and `SailForbidden.intro`: the hart wp is false at an error node unless the hart's invariant is already vacuous
  there, and in a valid run of a row's program no started hart is doomed.
The outcomes `O_<row>` are over the label streams `T` and the final bytes `B` (Logic/Verdict.lean's `obsL`,
`doneL`, `memVal`); each is erase-invariant (`<row>_eraseInv`, the `hO` of `Complete.refForbidden_of`).
* MP+F (r,r reader): `mp_glue` (Logic.RowKit).
* SB+F: `st x @t0; fence; ld y` reads 0 ⇒ no write to y in `(0, t0]` ⇒ `t1 > t0` (H1's `st y`); symmetrically.
* ISA2+F, WRC+F: a timestamp chain through the harts' fences; the last load's floor is above `tx`, so it cannot read
  the image at x.  Multi-copy atomicity is the single global timestamp order of the promise machine.
* IRIW+F: each reader's fence puts the other store above its first read: `ty > tx` and `tx > ty`.
* 2+2W+F: both harts done (`doneL 2`) puts both stores in memory, the fences give `t0x < t0y`, `t1y < t1x`; the final
  values (`memVal`) make `t0x` the last write to x and `t1y` the last to y (`lastByte`), so `t1x < t0x`, `t0y < t1y`.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and the `NoHavoc` halves are about
VALID runs (a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question; Logic/Verdict.lean); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Spec.InScope`), proved for every `<row>_rvwmo`
program in Litmus/<Phenomenon>.lean.
The verdict theorems `<row>_forbidden` are in the phenomenon modules (Litmus/MessagePassing.lean: `mpFFrr_forbidden`;
Litmus/StoreBuffering.lean: `sbFF_forbidden`; Litmus/MultiCopy.lean: `isa2F_forbidden`, `wrcF_forbidden`,
`iriwF_forbidden`; Litmus/Coherence.lean: `w22F_forbidden`); this module holds their outcomes and the lemmas their
proofs use.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Harts

namespace Weak.Litmus

open Weak.Emit Weak.Logic Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Emit (paZ)
open Weak.Litmus.Hart
open Weak.PromiseMach (Trace PEv q2 q2_cases isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW qRR
    qWW_writer qRR_nots src_of_val byteAt_none_of byteAt_some_of validRun_img lastByte)
open Weak.Logic (q2_full qWR qLW qS q0 qWR_writer qLW_writer qS_writer qWW_first lw_st lastByte_lt last_order)
open Weak.Instr (stBytes)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL doneL memVal memVal_b0 doneL_trace SailForbidden EraseInv)
open Weak.Program.Lit (mpFFrr mpFFrr_wf sbFF sbFF_wf isa2F isa2F_wf wrcF wrcF_wf iriwF iriwF_wf w22F w22F_wf)
open PLabel

open Loc

/-! ## Row 8′, MP+fence.w.w+fence.r.r -/

/-- **`O_mpFFrr`** ("as mpFF"): hart 1's flag load returns 1 and its data load 0. -/
def O_mpFFrr (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem mpFFrr_eraseInv : EraseInv O_mpFFrr := EraseInv.of_self fun T B => by simp [O_mpFFrr]

/-- Ψ of MP+F (r,r): the writer `st x; st y`, the reader `ld y; ld x`. -/
def RMPrr (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWW lX lY (stBytes 4 1) (stBytes 4 1) (ds 6) (ds 5) (ds 7) (ds 5)
  | 1 => qRR M lY lX 4 (ds 6) (ds 8)
  | _ => q0

/-! ## Row 13, SB+fence.rw.rws -/

/-- **`O_sbFF`**: both loads return 0. -/
def O_sbFF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 0 ∧ obsL (T 1) 0 = some 0

theorem sbFF_eraseInv : EraseInv O_sbFF := EraseInv.of_self fun T B => by simp [O_sbFF]

/-- Ψ of SB+F: `st x; ld y` (hart 0), `st y; ld x` (hart 1), nothing else. -/
def RSB (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWR M lX lY 4 (stBytes 4 1) (ds 6) (ds 5) (ds 8)
  | 1 => qWR M lY lX 4 (stBytes 4 1) (ds 6) (ds 5) (ds 8)
  | _ => q0

/-! ## Row 24, ISA2+fence.rw.rws -/

/-- **`O_isa2F`**: hart 1 reads `y = 1`, hart 2 reads `z = 1` then `x = 0`. -/
def O_isa2F (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 2) 0 = some 1 ∧ obsL (T 2) 1 = some 0

theorem isa2F_eraseInv : EraseInv O_isa2F := EraseInv.of_self fun T B => by simp [O_isa2F]

/-- Ψ of ISA2+F: `st x; st y` ‖ `ld y; st z` ‖ `ld z; ld x`. -/
def RISA (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWW lX lY (stBytes 4 1) (stBytes 4 1) (ds 6) (ds 5) (ds 7) (ds 5)
  | 1 => qLW M lY lZ 4 (stBytes 4 1) (ds 6) (ds 8) (ds 7)
  | 2 => qRR M lZ lX 4 (ds 6) (ds 8)
  | _ => q0

/-! ## Row 24, WRC+fence.rw.rws -/

/-- **`O_wrcF`**: hart 1 reads `x = 1`, hart 2 reads `y = 1` then `x = 0`. -/
def O_wrcF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 2) 0 = some 1 ∧ obsL (T 2) 1 = some 0

theorem wrcF_eraseInv : EraseInv O_wrcF := EraseInv.of_self fun T B => by simp [O_wrcF]

/-- Ψ of WRC+F: `st x` ‖ `ld x; st y` ‖ `ld y; ld x`. -/
def RWRC (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS lX (stBytes 4 1) (ds 6) (ds 5)
  | 1 => qLW M lX lY 4 (stBytes 4 1) (ds 6) (ds 8) (ds 7)
  | 2 => qRR M lY lX 4 (ds 6) (ds 8)
  | _ => q0

/-! ## Row 25, IRIW+fence.r.rws -/

/-- **`O_iriwF`**: the two readers see the two stores in opposite orders. -/
def O_iriwF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0 ∧ obsL (T 3) 0 = some 1 ∧ obsL (T 3) 1 = some 0

theorem iriwF_eraseInv : EraseInv O_iriwF := EraseInv.of_self fun T B => by simp [O_iriwF]

/-- Ψ of IRIW+F: `st x` ‖ `ld x; ld y` ‖ `st y` ‖ `ld y; ld x`. -/
def RIRIW (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS lX (stBytes 4 1) (ds 6) (ds 5)
  | 1 => qRR M lX lY 4 (ds 6) (ds 8)
  | 2 => qS lY (stBytes 4 1) (ds 6) (ds 5)
  | 3 => qRR M lY lX 4 (ds 6) (ds 8)
  | _ => q0

/-! ## Row 21′, 2+2W+fence.w.ws -/

/-- **`O_w22F`**: both harts made their two memory entries and the final values are `x = 2`, `y = 2`. -/
def O_w22F (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ doneL 2 (T 1) ∧ memVal B 0x80001000 4 = 2 ∧ memVal B 0x80002000 4 = 2

theorem w22F_eraseInv : EraseInv O_w22F := EraseInv.of_self fun T B => by simp [O_w22F]

/-- Ψ of 2+2W+F: `st x 2; st y 1` ‖ `st y 2; st x 1`. -/
def RW22 : Nat → Trace → Prop
  | 0 => qWW lX lY (stBytes 4 2) (stBytes 4 1) (ds 6) (ds 5) (ds 8) (ds 7)
  | 1 => qWW lY lX (stBytes 4 2) (stBytes 4 1) (ds 6) (ds 5) (ds 8) (ds 7)
  | _ => q0

/-- A done 2+2W+F hart: both stores fulfilled, in order, with their messages. -/
theorem w22_done {run : PFRun HState DevStates} {M : List PMsg} (hwf : run.traceWf M) {h : Nat} {a0 a1 : Int}
    (hQ : qWW a0 a1 (stBytes 4 2) (stBytes 4 1) (ds 6) (ds 5) (ds 8) (ds 7) (memEvS (run.trace h)))
    (hd : 2 ≤ (memEvS (run.trace h)).length) :
    ∃ t0 t1, 0 < t0 ∧ t0 < t1 ∧
      (LStore false false a0 (stBytes 4 2) (ds 6) (ds 5), some t0) ∈ memEvS (run.trace h) ∧
      (∃ m, M[t0 - 1]? = some m ∧ m.pa = a0 ∧ m.data = stBytes 4 2) ∧
      ∃ m, M[t1 - 1]? = some m ∧ m.pa = a1 ∧ m.data = stBytes 4 1 := by
  obtain ⟨e0, e1, hev, ⟨t0, ht0, rfl⟩, ⟨⟨t1, _, rfl⟩, hlt⟩⟩ := q2_full hQ hd
  have h0 : (LStore false false a0 (stBytes 4 2) (ds 6) (ds 5), some t0) ∈ memEvS (run.trace h) := by
    rw [hev]; simp
  have h1 : (LStore false false a1 (stBytes 4 1) (ds 8) (ds 7), some t1) ∈ memEvS (run.trace h) := by
    rw [hev]; simp
  exact ⟨t0, t1, ht0, hlt, h0, st_msg hwf h0, st_msg hwf h1⟩

end Weak.Litmus
