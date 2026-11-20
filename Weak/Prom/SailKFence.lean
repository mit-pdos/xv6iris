/-
Weak/Prom: **S-1 class C5, FENCE over the Sail model** (plan `S1_plan.md` rev 3, §2 C5).
One lemma per (pr, pw, sr, sw) BARRIER combination used now — `fence w,w`, `fence r,rw`, `fence rw,rw`,
`fence r,r` — with the i/o bits (`pi po si so`) SYMBOLIC and dropped: Sail's `execute_FENCE` (InstsEnd.lean:18300)
matches only `pred[1:0]`/`succ[1:0]` (`effective_fence_set` at M-mode: `is_fiom_active` is `false`, SysRegs.lean:1200),
SAIL-GAP-1.  The label is `LFence pr pw sr sw` (Emit `barLabel` via `ebarNow`, WeakEvLang.lean:741).  The non-barrier
combinations are silent nops in Sail (SAIL-GAP-1b: they order nothing — faithful; out of scope).  `fm`, `rs1`, `rd`
are 0 (the examples' encoding).  `fC = f`, next PC `PC + 4`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- The FENCE encoding `0000 pred succ 00000 000 00000 0001111`, `pred = pi po pr pw`, `succ = si so sr sw`. -/
def fenceEnc (pred succ : BitVec 4) : BitVec 32 := 0#4 ++ pred ++ succ ++ 0#5 ++ 0#3 ++ 0#5 ++ 15#7

/-- The fence set of a combination: the symbolic i/o bits, then the barrier bits. -/
abbrev fset (i o : BitVec 1) (r w : Bool) : BitVec 4 := i ++ o ++ BitVec.ofBool r ++ BitVec.ofBool w

/-- **C5's templates**. -/
def fenceTm (pc : BitVec 64) (w : BitVec 32) (pr pw sr sw : Bool) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []), .lab (LFence pr pw sr sw)]

section fields
variable (fm p s : BitVec 4) (c : BitVec 5) (d : BitVec 3) (e : BitVec 5) (op : BitVec 7)
/-! The FENCE shape `fm[31:28] pred[27:24] succ[23:20] rs1[19:15] f3[14:12] rd[11:7] op[6:0]`. -/
theorem fF_6_0 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 6 0 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem fF_11_7 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 11 7 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem fF_14_12 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 14 12 : BitVec 3) = (d : BitVec 3) := by bv_decide
theorem fF_19_15 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 19 15 : BitVec 5) = (c : BitVec 5) := by bv_decide
theorem fF_23_20 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 23 20 : BitVec 4) = (s : BitVec 4) := by bv_decide
theorem fF_27_24 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 27 24 : BitVec 4) = (p : BitVec 4) := by bv_decide
theorem fF_31_28 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 31 28 : BitVec 4) = (fm : BitVec 4) := by bv_decide
theorem fF_24_20 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 24 20 : BitVec 5) = (p.extractLsb' 0 1 ++ s : BitVec 5) := by bv_decide
theorem fF_31_25 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 31 25 : BitVec 7) = (fm ++ p.extractLsb' 1 3 : BitVec 7) := by bv_decide
theorem fF_31_20 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 31 20 : BitVec 12) = (fm ++ p ++ s : BitVec 12) := by bv_decide
theorem fF_31_12 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 31 12 : BitVec 20) = (fm ++ p ++ s ++ c ++ d : BitVec 20) := by bv_decide
theorem fF_14_0 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by bv_decide
theorem fF_11_0 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by bv_decide
theorem fF_19_0 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by bv_decide
theorem fG_0_2 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb' 0 2 : BitVec 2) = (op.extractLsb' 0 2 : BitVec 2) := by bv_decide
theorem fG_0_7 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb' 0 7 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem fG_12_3 : ((fm ++ p ++ s ++ c ++ d ++ e ++ op).extractLsb' 12 3 : BitVec 3) = (d : BitVec 3) := by bv_decide
end fields

/-- The barrier bits of a fence set. -/
theorem fset_lo (i o : BitVec 1) (r w : BitVec 1) : ((i ++ o ++ r ++ w).extractLsb 1 0 : BitVec 2) = (r ++ w : BitVec 2) := by
  bv_decide

/-- `execute_FENCE`'s barrier match (InstsEnd.lean:18304–18315) as a pure function: the barrier of the two fence-set
low halves, `none` for the non-barrier combinations (SAIL-GAP-1b). -/
def fenceB (a b : BitVec 2) : Option barrier_kind :=
  match a, b with
  | 3#2, 3#2 => some .Barrier_RISCV_rw_rw
  | 2#2, 3#2 => some .Barrier_RISCV_r_rw
  | 2#2, 2#2 => some .Barrier_RISCV_r_r
  | 3#2, 1#2 => some .Barrier_RISCV_rw_w
  | 1#2, 1#2 => some .Barrier_RISCV_w_w
  | 1#2, 3#2 => some .Barrier_RISCV_w_rw
  | 3#2, 2#2 => some .Barrier_RISCV_rw_r
  | 2#2, 1#2 => some .Barrier_RISCV_r_w
  | 1#2, 2#2 => some .Barrier_RISCV_w_r
  | _, _ => none

theorem bv2_cases (a : BitVec 2) : a = 0#2 ∨ a = 1#2 ∨ a = 2#2 ∨ a = 3#2 := by bv_omega

/-- **The program equation** of `execute_FENCE` (InstsEnd.lean:18300): the same program, its barrier match through
`fenceB`/`kBarO` (the stepper treats the model's pair discriminant as a value and would unfold a bare barrier). -/
theorem exFence_eq (fm p s : BitVec 4) (rs rd : regidx) : execute_FENCE fm p s rs rd =
    (is_fiom_active () >>= fun fiom => kBarO (fenceB (Sail.BitVec.extractLsb (effective_fence_set p fiom) 1 0)
      (Sail.BitVec.extractLsb (effective_fence_set s fiom) 1 0)) >>= fun _ => pure RETIRE_SUCCESS) := by
  unfold execute_FENCE
  congr 1; funext fiom
  dsimp only
  generalize Sail.BitVec.extractLsb (effective_fence_set p fiom) 1 0 = a
  generalize Sail.BitVec.extractLsb (effective_fence_set s fiom) 1 0 = b
  rcases bv2_cases a with rfl | rfl | rfl | rfl <;> rcases bv2_cases b with rfl | rfl | rfl | rfl <;>
    (unfold kBarO; rfl)

theorem fence_roles (pred succ : BitVec 4) : v2Roles (some (fenceEnc pred succ)) = .ORnone := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    fenceEnc, fG_0_2, fG_0_7]
  rfl

theorem fence_isSC (pred succ : BitVec 4) : isSC (some (fenceEnc pred succ)) = false := by
  simp [isSC, opc, ibits_ext, fenceEnc, fG_0_7]

theorem fence_cap (pred succ : BitVec 4) : capFree (fenceEnc pred succ) = true := by
  simp [capFree, fence_roles]

theorem fence_clean (pred succ : BitVec 4) : bndClean (ixL (fenceEnc pred succ)) := by
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · simp [isSC, opc, ibits_ext, fenceEnc, fG_0_7]
  · simp [cboKind, opc, fn3, ibits_ext, fenceEnc, fG_0_7, fG_12_3]
  · simp [isAmocas, opc, ibits_ext, fenceEnc, fG_0_7]

theorem fence_tick (pred succ : BitVec 4) :
    wrLab (ixL (fenceEnc pred succ)) .mtime = .LRegW 49 [] ∧ wrLab (ixL (fenceEnc pred succ)) .mip = .LRegW 41 [] :=
  kTickLab (fence_roles pred succ) (fence_isSC pred succ) (by intro p h; simp [Weak.depsRd] at h)
    (by simp [v2Rd2, fence_roles, Weak.depsRd2])

/-- The head walk of a fence (lemma lists of the walk). -/
local macro "fn_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, kxBarO, uc_runHartActive_eq, SailS0b.pageIn, exFence_eq]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, fenceEnc, fF_6_0, fF_11_7, fF_14_12, fF_19_15, fF_23_20, fF_27_24,
      fF_31_28, fF_24_20, fF_31_25, fF_31_20, fF_31_12, fF_14_0, fF_11_0, fF_19_0, fset_lo, effective_fence_set, fenceB, fset, BitVec.ofBool_false, BitVec.ofBool_true,
      ibOfBvn, BitVec.ofNat_toNat, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The end of a fence lemma. -/
local macro "fn_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (fence_tick _ _).1 (fence_tick _ _).2 ?_ ?_
    (fence_clean _ _) ?_
  · simp only [fenceTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA, ← fenceEnc.eq_1]
    simp [barLabel, Weak.ebarNow, labTm, isSil, wrLab, fence_roles, Weak.depsCtrl, fset]
  · simp [RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option hygiene false in
/-- The proof of a fence lemma. -/
local macro "fn_proof " p:term:max s:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := fence_cap $p $s
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  fn_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
  fn_fin))

/-- The fence lemma's statement for the barrier bits `(pr, pw, sr, sw)`. -/
abbrev KFence (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (pi po si so : BitVec 1)
    (pr pw sr sw : Bool) : Prop :=
  KPre F mt f (fenceEnc (fset pi po pr pw) (fset si so sr sw)) →
    KStep F mt tick la f (fenceEnc (fset pi po pr pw) (fset si so sr sw))
      (fenceTm (f .PC) (fenceEnc (fset pi po pr pw) (fset si so sr sw)) pr pw sr sw) (f .PC + 4) f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C5 `fence w,w`** (`pred = pi po 0 1`, `succ = si so 0 1`). -/
theorem fence_ww (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (pi po si so : BitVec 1) :
    KFence F mt tick la f pi po si so false true false true := by
  intro hp; fn_proof (fset pi po false true) (fset si so false true)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C5 `fence r,rw`** (`pred = pi po 1 0`, `succ = si so 1 1`). -/
theorem fence_r_rw (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (pi po si so : BitVec 1) :
    KFence F mt tick la f pi po si so true false true true := by
  intro hp; fn_proof (fset pi po true false) (fset si so true true)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C5 `fence rw,rw`** (`pred = pi po 1 1`, `succ = si so 1 1`). -/
theorem fence_rw_rw (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (pi po si so : BitVec 1) :
    KFence F mt tick la f pi po si so true true true true := by
  intro hp; fn_proof (fset pi po true true) (fset si so true true)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C5 `fence r,r`** (`pred = pi po 1 0`, `succ = si so 1 0`). -/
theorem fence_r_r (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (pi po si so : BitVec 1) :
    KFence F mt tick la f pi po si so true false true false := by
  intro hp; fn_proof (fset pi po true false) (fset si so true false)

#print axioms fence_ww
#print axioms fence_r_rw
#print axioms fence_rw_rw
#print axioms fence_r_r

end Weak.Prom.SailK
