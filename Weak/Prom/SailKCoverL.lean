/-
Weak/Prom: **THE LINE VOCABULARY** (plan of record rev 2 §1.2 "Program cover"; lane D1a; item 1).  Lane D1a's
straight-line program cover (`covL`, `progCover_line`, the line check `lineOk`/`linesOk`, `noErrF(P)_lines`: each
row's `NoErrF` from a `ProgCover` per hart) is deleted with the havoc half `NoErrF` (item 1: the havoc half is
`Prog.NoHavoc`, from the logic).  What is left is vocabulary that the scope cover `covS` (CplScope.lean, which also
holds the GPR read-back lemmas `Cor.uxaXget_wrX`/`uxaXget_fCI` over §1), the run builder (CplExec.lean) and the rows
(SailLHart, SailLRowA, SailLRowH) use:
* §1 GPR frame: `uxaXget_wrX_ne` (a GPR write leaves every other GPR), over `gprR` (index → register).
* §2 pins, addresses, indices: `pinV` (the value pinned for a register, `pinV_mem`), `kaddrB` (`KAddr` decided,
  `kaddr_of`), `pcAt` (the PC of instruction `k` of hart `h`, `pcAt_succ`), `atIdx` (a PC at an instruction index,
  `atIdx_of`).
Scope: the Sail-level statements here are about M-mode programs (the boot pins); no FENCE.I, no devices/CMOs, NA-6
and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI
import Weak.Prom.SailLView

namespace Weak.Prom.SailK.LineCov

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.SailK
open LeanRV64D
open Weak (Image paZ)
open Weak.Prom.Prog (SProg enc codeBase file_pc file_gpr file_agree start_get)
open Weak.Prom.SailL (kpreT uxaXget_frame)
open PLabel

/-! ## 1. The GPR frame of a GPR write -/

/-- GPR number `n` (`1`–`31`) as a register (anything else: `x31`). -/
def gprR : Nat → Register
  | 1 => .x1 | 2 => .x2 | 3 => .x3 | 4 => .x4 | 5 => .x5 | 6 => .x6 | 7 => .x7 | 8 => .x8 | 9 => .x9
  | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13 | 14 => .x14 | 15 => .x15 | 16 => .x16 | 17 => .x17
  | 18 => .x18 | 19 => .x19 | 20 => .x20 | 21 => .x21 | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25
  | 26 => .x26 | 27 => .x27 | 28 => .x28 | 29 => .x29 | 30 => .x30 | _ => .x31

/-- The number of a GPR (`0` for any other register). -/
def gprIdx : Register → Nat
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7 | .x8 => 8 | .x9 => 9
  | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17
  | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25
  | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31 | _ => 0

theorem gprIdx_gprR : ∀ n, n < 32 → n ≠ 0 → gprIdx (gprR n) = n := by decide

theorem gprR_mem (n : Nat) : gprR n ∈ uxaGprs := by
  unfold gprR; split <;> decide

/-- A GPR's value depends on its register only. -/
theorem uxaXget_dep (g g' : RegFile) (r : BitVec 5) (h : r.toNat ≠ 0 → g (gprR r.toNat) = g' (gprR r.toNat)) :
    uxaXget g r = uxaXget g' r := by
  rcases uxa_bv5_cases r with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals exact h (by decide)

/-- Pinning GPR `rd` pins nothing but `gprR rd`. -/
theorem uxaXset_none (rd : BitVec 5) (v : BitVec 64) (reg : Register) (h : rd.toNat = 0 ∨ reg ≠ gprR rd.toNat) :
    uxaXset (fun _ => none) rd v reg = none := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    have h' : reg ≠ gprR _ := h.resolve_left (by decide)
    simp only [uxaXset]
    exact dif_neg h'

/-- **A GPR write leaves every other GPR.** -/
theorem uxaXget_wrX_ne (f : RegFile) {rd r : BitVec 5} (v : BitVec 64) (hne : rd ≠ r) :
    uxaXget (wrX f rd v) r = uxaXget f r := by
  refine uxaXget_dep _ _ r (fun hr => ?_)
  unfold wrX
  rw [if_pos (gprR_mem _), pf, uxaXset_none]
  · rfl
  · by_cases h0 : rd.toNat = 0
    · exact .inl h0
    · refine .inr fun he => hne (BitVec.eq_of_toNat_eq ?_)
      have e := congrArg gprIdx he
      rw [gprIdx_gprR _ r.isLt hr, gprIdx_gprR _ rd.isLt h0] at e
      exact e.symm

/-! ## 2. Pins, addresses, instruction indices -/

/-- The value pinned for register `r` (the first entry). -/
def pinV : List (BitVec 5 × BitVec 64) → BitVec 5 → Option (BitVec 64)
  | [], _ => none
  | p :: G, r => if p.1 = r then some p.2 else pinV G r

theorem pinV_mem : ∀ {G : List (BitVec 5 × BitVec 64)} {r : BitVec 5} {v : BitVec 64}, pinV G r = some v →
    (r, v) ∈ G
  | [], _, _, h => by cases h
  | p :: G, r, v, h => by
    unfold pinV at h
    split at h
    · next he => cases h; subst he; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (pinV_mem h)

/-- `KAddr`, decided. -/
def kaddrB (a : BitVec 64) (n : Nat) : Bool :=
  a.toNat % n == 0 && decide (0x80000000 ≤ a.toNat) && decide (a.toNat + n ≤ 0x88000000)

theorem kaddr_of {a : BitVec 64} {n : Nat} (h : kaddrB a n = true) : KAddr a n := by
  simp only [kaddrB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The PC of instruction `k` of hart `h`. -/
abbrev pcAt (h k : Nat) : BitVec 64 := BitVec.ofNat 64 (codeBase h + 4 * k)

theorem pcAt_succ (h k : Nat) : pcAt h k + 4 = pcAt h (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]
  omega

/-- `t` is the PC of an instruction index below `n` of hart `h`. -/
def atIdx (h n : Nat) (t : BitVec 64) : Bool :=
  decide (codeBase h ≤ t.toNat) && (t.toNat - codeBase h) % 4 == 0 && decide ((t.toNat - codeBase h) / 4 < n)

theorem atIdx_of {h n : Nat} {t : BitVec 64} (ht : atIdx h n t = true) : ∃ k, k < n ∧ t = pcAt h k := by
  simp only [atIdx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  refine ⟨(t.toNat - codeBase h) / 4, h3, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_ofNat]
  have := t.isLt
  omega

end Weak.Prom.SailK.LineCov
