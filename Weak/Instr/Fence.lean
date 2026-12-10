/-
Weak/Instr: **FENCE over the Sail model: ONE lemma**, `fence_class P (pred succ)`, stated over the model's own `FENCE`
through the encoder; the rows use instances.
`fence pred, succ` with `fm = 0`, `rs1 = rd = x0` (the mnemonic's encoding, Program/Asm.lean) and the sets SYMBOLIC.  Sail's
`execute_FENCE` (InstsEnd.lean:18300) matches only `pred[1:0]`/`succ[1:0]` (`effective_fence_set` at M-mode:
`is_fiom_active` is `false`, SysRegs.lean:1200), SAIL-GAP-1: the i/o bits order nothing here.  The cycle emits the
fetch, `LCtrl []`, then the barrier's label `LFence pr pw sr sw` (Emit `Emit.barLabel` via `Emit.ebarNow`) for the nine barrier
combinations, nothing for the others (SAIL-GAP-1b: they are silent nops in Sail; `fenceLs`).  `fC = f`, next PC
`PC + 4`.  Premise beyond `KPre`: the word is not `pause` (`fence w, 0` with `fm = 0` IS Zihintpause's `pause`,
which the pinned configuration decodes first, InstsEnd.lean:280).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Instr.Kit

namespace Weak.Instr

open Weak.PromiseMach

open MachCSL Weak.Emit Weak.Walk Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image dsrcOfNum)
open Weak.Emit (paZ ibOfBvn)
open PLabel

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

/-- A `fenceB` barrier is a fence label, never parked. -/
theorem fenceB_lab {a b : BitVec 2} {bk : barrier_kind} (h : fenceB a b = some bk) :
    (∃ pr pw sr sw, barLabel bk = LFence pr pw sr sw) ∧ ebarPark bk = none := by
  rcases bv2_cases a with rfl | rfl | rfl | rfl <;> rcases bv2_cases b with rfl | rfl | rfl | rfl <;> cases h <;>
    exact ⟨⟨_, _, _, _, rfl⟩, rfl⟩

/-- **The fence's labels** (after `LCtrl []`): the barrier of the two sets' low halves, if any. -/
def fenceLs (pred succ : BitVec 4) : List PLabel :=
  match fenceB (Sail.BitVec.extractLsb pred 1 0) (Sail.BitVec.extractLsb succ 1 0) with
  | some bk => [barLabel bk]
  | none => []

/-- **FENCE's templates**. -/
def fenceTm (pc : BitVec 64) (w : BitVec 32) (pred succ : BitVec 4) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl [])] ++ (fenceLs pred succ).map Tm.lab

theorem fenceLs_fence {pred succ : BitVec 4} : ∀ l ∈ fenceLs pred succ, ∃ pr pw sr sw, l = LFence pr pw sr sw := by
  intro l hl
  unfold fenceLs at hl
  split at hl
  · next bk h =>
    rw [List.mem_singleton] at hl; subst hl
    obtain ⟨⟨pr, pw, sr, sw, e⟩, _⟩ := fenceB_lab h
    exact ⟨pr, pw, sr, sw, e⟩
  · cases hl

/-- **THE BARRIER at M-mode** (the sub-fact of `execute_FENCE`'s barrier, `exFence_eq`, SYMBOLIC sets). -/
theorem kxFence (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (p s : BitVec 4)
    (fiom : Bool) (hf : fiom = false) (hq : amoBusy ix = false) :
    walk F la sc rs ix wd (kBarO (fenceB (Sail.BitVec.extractLsb (effective_fence_set p fiom) 1 0)
      (Sail.BitVec.extractLsb (effective_fence_set s fiom) 1 0))) =
      some ((), (fenceLs p s).map Tm.lab, rs, ix, [], [], la) := by
  subst hf
  show walk F la sc rs ix wd (kBarO (fenceB (Sail.BitVec.extractLsb p 1 0) (Sail.BitVec.extractLsb s 1 0))) = _
  unfold fenceLs
  cases ho : fenceB (Sail.BitVec.extractLsb p 1 0) (Sail.BitVec.extractLsb s 1 0) with
  | none => unfold kBarO; rfl
  | some bk =>
    rw [kxBarO F la sc rs ix wd (some bk) bk rfl (fenceB_lab ho).2 hq]
    obtain ⟨pr, pw, sr, sw, e⟩ := (fenceB_lab ho).1
    simp [e, labTm, isSil]

section fc
variable {pred succ : BitVec 4} {w : BitVec 32}
  (he : @Eq (BitVec 32) (0#4 +++ pred +++ succ +++ 0#5 +++ 0#3 +++ 0#5 +++ 15#7) w)
include he

theorem fence_roles : roles (some w) = .ORnone := by
  simp only [roles, PromiseMach.depsOfIb, PromiseMach.depsOfBits, PromiseMach.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    fWG_0_2 he, fWG_0_7 he]
  rfl

theorem fence_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, fWG_0_7 he]

theorem fence_cap : capFree w = true := by simp [capFree, fence_roles he]

theorem fence_clean : bndClean (ixL w) := by
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · simp [isSC, opc, ibits_ext, fWG_0_7 he]
  · simp [cboKind, opc, fn3, ibits_ext, fWG_0_7 he, fWG_12_3 he]
  · simp [isAmocas, opc, ibits_ext, fWG_0_7 he]

theorem fence_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] :=
  kTickLab (fence_roles he) (fence_isSC he) (by intro p h; simp [PromiseMach.depsRd] at h)
    (by simp [rolesRd2, fence_roles he, PromiseMach.depsRd2])

/-- The decoder's `pause` test (InstsEnd.lean:280) fails: the word is not `fence w, 0`. -/
theorem fW_pause (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4) : (w == 0x0100000F#32) = false := by
  subst he; simp only [beq_eq_false_iff_ne, ne_eq]; intro h
  rcases hnp with h1 | h1 <;> apply h1 <;> bv_decide

end fc

set_option hygiene false in
/-- The head walk of a fence (lemma lists of the walk; `he`, the word's field equation). -/
local macro "fn_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [Weak.Instr.alV, Weak.Instr.alP, Weak.Instr.pmaRam, Weak.Instr.clintRam, Weak.Instr.kRdLab, Weak.Instr.kRdIx, Weak.Instr.kxRX, Weak.Instr.kxWX, Weak.Instr.kxFence, Weak.Walk.uc_runHartActive_eqP,
      Weak.Instr.pageIn, Weak.Instr.exFence_eq]
    simp [Weak.Instr.regM, Weak.Instr.ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, Weak.Program.fW_6_0 he, Weak.Program.fW_11_7 he, Weak.Program.fW_14_12 he, Weak.Program.fW_19_15 he, Weak.Program.fW_23_20 he,
      Weak.Program.fW_27_24 he, Weak.Program.fW_31_28 he, Weak.Program.fW_24_20 he, Weak.Program.fW_31_25 he, Weak.Program.fW_31_20 he, Weak.Program.fW_31_12 he, Weak.Program.fW_14_0 he, Weak.Program.fW_11_0 he,
      Weak.Program.fW_19_0 he, Weak.Program.fW_tso he (by decide), Weak.Instr.fW_pause he hnp, Weak.Emit.ibOfBvn, BitVec.ofNat_toNat, uxaGprs, pm_transform_PA, sign_extend,
      Sail.BitVec.signExtend, Weak.Instr.ex63, Weak.Instr.ex4, Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones,
      Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat] $h:ident : $t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`fence pred, succ`** (`fm = 0`, `rs1 = rd = x0`; any sets but `pause`'s). -/
theorem fence_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {pred succ : BitVec 4} {w : BitVec 32}
    (he : enc (.FENCE (0#4, pred, succ, .Regidx 0#5, .Regidx 0#5)) = some w) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4)
    (hp : KPre F mt f w) : InstrStep P F mt tick la f w (fenceTm (f .PC) w pred succ) (f .PC + 4) f := by
  rw [enc_fenceU 0#5 0#5 0#4 pred succ, Option.some.injEq] at he
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := fence_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, fence_clean he⟩
  fn_walk h : walk F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) (fence_tick he).1 (fence_tick he).2 ?_ ?_
    ?_
  · simp only [fenceTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA]
    simp [labTm, isSil, wrLab, fence_roles he, PromiseMach.depsCtrl]
  · simp [RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]

end Weak.Instr
