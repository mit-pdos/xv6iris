/-
Weak/Instr: **class FENCE.TSO over the Sail model**.
`fence.tso` is the CLOSED word `0x8330000F` (Program.Encode `enc_fenceTsoU`; the decoder's exact word test,
InstsEnd.lean ≈1593).  Sail's `execute_FENCE_TSO` (InstsEnd.lean:18292) is ONE `sail_barrier Barrier_RISCV_tso`;
the emission splits it into its two RVWMO barriers (M6, Emit.Base `Emit.ebarNow`/`Emit.ebarPark`, Emit `Emit.barLabel`/`Emit.stepHart`): the
applied-now `r,r` half `LFence 1 0 1 0` at the barrier node, and the PARKED `rw,w` half `LFence 1 1 0 1`, which the
hart's next step emits before anything else.  THE walker `walk` follows both (its barrier arm, Walk.Walker `parkTm`);
the logic follows both (Logic.Walk `walk_park`, Walk.Run `walk_inv_park`).
* `kxFenceTso` — the stepper's sub-fact: the walk of `execute_FENCE_TSO ()` is the two barriers (no AMO read pending).
* `fence_tso_class` — THE CLASS LEMMA (`InstrStep P` at every reservation predicate `P`): the
  cycle's templates are the fetch, `LCtrl []`, then the two barriers; `fC = f`, next PC `PC + 4`. ONE walk.
Scope: the Sail-level statements here are about M-mode programs (the boot pins); no FENCE.I, no devices/CMOs, NA-6
and `amoSrcOk` are the SPEC-LEVEL scope (`Spec.InScope`), proved for every `<row>_rvwmo` program in Litmus/<Phenomenon>.lean.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Instr.Kit

namespace Weak.Instr

open Weak.PromiseMach

open MachCSL Weak.Emit Weak.Walk Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image)
open Weak.Emit (paZ ibOfBvn)
open PLabel

/-- **FENCE.TSO's two barriers** (M6): the applied-now `r,r` half (`barLabel .Barrier_RISCV_tso`), then the parked
`rw,w` half (`ebarPark .Barrier_RISCV_tso`). -/
def tsoLs : List PLabel := [LFence true false true false, LFence true true false true]

/-- **FENCE.TSO's templates**: the fetch, `LCtrl []` (the `nextPC` write), the two barriers. -/
def fenceTsoTm (pc : BitVec 64) (w : BitVec 32) : List Tm := fetchTm (paZ pc) w :: (LCtrl [] :: tsoLs).map Tm.lab

/-- **THE BARRIER PAIR** (the sub-fact of `execute_FENCE_TSO`, met by the stepper at its head constant). -/
theorem kxFenceTso (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (u : Unit)
    (hq : amoBusy ix = false) :
    walk F la sc rs ix wd (execute_FENCE_TSO u) = some (RETIRE_SUCCESS, tsoLs.map Tm.lab, rs, ix, [], [], la) := by
  have e : execute_FENCE_TSO u = (FreeM.impure (.ok (.barrier .Barrier_RISCV_tso))
      (fun _ => FreeM.pure RETIRE_SUCCESS) : SailM ExecutionResult) := rfl
  rw [e]
  simp only [walk, hq, Bool.false_eq_true, ↓reduceIte, xwrap_some]
  rfl

theorem tso_roles : roles (some 0x8330000F#32) = .ORnone := by decide

theorem tso_isSC : isSC (some 0x8330000F#32) = false := by decide

theorem tso_cap : capFree 0x8330000F#32 = true := by decide

theorem tso_clean : bndClean (ixL 0x8330000F#32) := ⟨Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

theorem tso_tick : wrLab (ixL 0x8330000F#32) .mtime = .LRegW 49 [] ∧ wrLab (ixL 0x8330000F#32) .mip = .LRegW 41 [] :=
  kTickLab tso_roles tso_isSC (by intro p h; simp [PromiseMach.depsRd] at h) (by simp [rolesRd2, tso_roles, PromiseMach.depsRd2])

set_option hygiene false in
/-- The head walk of `fence.tso` (lemma lists of the walk; the word is closed, no field lemmas). -/
local macro "tso_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [Weak.Instr.alV, Weak.Instr.alP, Weak.Instr.pmaRam, Weak.Instr.clintRam, Weak.Instr.kRdLab, Weak.Instr.kRdIx, Weak.Instr.kxRX, Weak.Instr.kxWX, Weak.Instr.kxFenceTso, Weak.Walk.uc_runHartActive_eqP,
      Weak.Instr.pageIn]
    simp [Weak.Instr.regM, Weak.Instr.ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, Weak.Emit.ibOfBvn, BitVec.ofNat_toNat, uxaGprs, pm_transform_PA, sign_extend,
      Sail.BitVec.signExtend, Weak.Instr.ex63, Weak.Instr.ex4, Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones,
      Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat] $h:ident : $t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`fence.tso`** (the closed word `0x8330000F`): the fetch, `LCtrl []`, then its two barriers (`tsoLs`: the
applied-now `r,r` half and the parked `rw,w` half); `fC = f`, next PC `PC + 4`, a clean boundary. -/
theorem fence_tso_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {w : BitVec 32} (he : enc (.FENCE_TSO ()) = some w) (hp : KPre F mt f w) :
    InstrStep P F mt tick la f w (fenceTsoTm (f .PC) w) (f .PC + 4) f := by
  rw [enc_fenceTsoU, Option.some.injEq] at he
  have hw : w = 0x8330000F#32 := by rw [← he]; decide
  subst hw
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf : capFree 0x8330000F#32 = true := tso_cap
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  refine ⟨fun sc => ?_, tso_clean⟩
  tso_walk h : walk F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [RegFile.set_other]) tso_tick.1 tso_tick.2 ?_ ?_ ?_
  · simp only [fenceTsoTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq]
    simp [wrLab, tso_roles, PromiseMach.depsCtrl, tsoLs]
  · simp [Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]

end Weak.Instr
