/-
Weak/Prom: **S-1 class C7, `jal x0, off` over the Sail model** (plan `S1_plan.md` rev 3, §2 C7, §3 (d)).
`jal x0` ONLY, any offset incl. 0 (`j .`) and negative.  The 20-bit `off` is `imm[20:1]` (the immediate's bit 0 is 0,
rv32i "Unconditional Jumps").  The cycle emits the fetch and TWO `LCtrl []` (Emit FC-4, Emit.lean:41–43: Sail's
`nextPC := PC + 4` after the announce, then `jump_to`'s `nextPC := target`); `x0`'s write is discarded (no label,
`gprR 0 = []`); next PC `PC + sext (off ++ 0)`, `fC = f`.  NO target premise: `jump_to`'s misalignment trap needs
`¬ currentlyEnabled Ext_Zca`, and the pinned `misa` has C (S1-review-R3 item 3); its `assert target[0] = 0` follows
from PC's alignment and the encoding.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- The J-type encoding of `jal x0, off`: `off[19] off[9:0] off[10] off[18:11] 00000 1101111`. -/
def jEnc (off : BitVec 20) : BitVec 32 :=
  off.extractLsb' 19 1 ++ off.extractLsb' 0 10 ++ off.extractLsb' 10 1 ++ off.extractLsb' 11 8 ++ 0#5 ++ 111#7

/-- The jump target `PC + sext(off ++ 0)`. -/
abbrev jTgt (pc : BitVec 64) (off : BitVec 20) : BitVec 64 := pc + BitVec.signExtend 64 (off ++ 0#1)

/-- **C7's templates**: the fetch and two `LCtrl []`. -/
def jalTm (pc : BitVec 64) (w : BitVec 32) : List Tm := [fetchTm (paZ pc) w, .lab (LCtrl []), .lab (LCtrl [])]

section fields
variable (p : BitVec 1) (q : BitVec 10) (r : BitVec 1) (s : BitVec 8) (e : BitVec 5) (op : BitVec 7)
/-! The J-shape `p[31] q[30:21] r[20] s[19:12] e[11:7] op[6:0]`. -/
theorem jF_6_0 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 6 0 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem jF_11_7 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 11 7 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem jF_31_31 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 31 31 : BitVec 1) = (p : BitVec 1) := by bv_decide
theorem jF_30_21 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 30 21 : BitVec 10) = (q : BitVec 10) := by bv_decide
theorem jF_20_20 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 20 20 : BitVec 1) = (r : BitVec 1) := by bv_decide
theorem jF_19_12 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 19 12 : BitVec 8) = (s : BitVec 8) := by bv_decide
theorem jF_31_12 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 31 12 : BitVec 20) = (p ++ q ++ r ++ s : BitVec 20) := by bv_decide
theorem jF_19_15 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 19 15 : BitVec 5) = (s.extractLsb' 3 5 : BitVec 5) := by bv_decide
theorem jF_24_20 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 24 20 : BitVec 5) = (q.extractLsb' 0 4 ++ r : BitVec 5) := by bv_decide
theorem jF_14_12 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 14 12 : BitVec 3) = (s.extractLsb' 0 3 : BitVec 3) := by bv_decide
theorem jF_31_25 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 31 25 : BitVec 7) = (p ++ q.extractLsb' 4 6 : BitVec 7) := by bv_decide
theorem jF_31_20 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 31 20 : BitVec 12) = (p ++ q ++ r : BitVec 12) := by bv_decide
theorem jF_14_0 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 14 0 : BitVec 15) = (s.extractLsb' 0 3 ++ e ++ op : BitVec 15) := by bv_decide
theorem jF_11_0 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by bv_decide
theorem jF_19_0 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb 19 0 : BitVec 20) = (s ++ e ++ op : BitVec 20) := by bv_decide
theorem jG_0_2 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb' 0 2 : BitVec 2) = (op.extractLsb' 0 2 : BitVec 2) := by bv_decide
theorem jG_0_7 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb' 0 7 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem jG_7_5 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb' 7 5 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem jG_12_3 : ((p ++ q ++ r ++ s ++ e ++ op).extractLsb' 12 3 : BitVec 3) = (s.extractLsb' 0 3 : BitVec 3) := by bv_decide
end fields

/-- The decoder's immediate is `off`. -/
theorem jImm (off : BitVec 20) :
    (off.extractLsb' 19 1 ++ off.extractLsb' 11 8 ++ off.extractLsb' 10 1 ++ off.extractLsb' 0 10 : BitVec 20) = off := by
  bv_decide

theorem jal_roles (off : BitVec 20) : v2Roles (some (jEnc off)) = .ORjal 0 := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, jEnc,
    jG_0_2, jG_0_7, jG_7_5]
  rfl

theorem jal_isSC (off : BitVec 20) : isSC (some (jEnc off)) = false := by
  simp [isSC, opc, ibits_ext, jEnc, jG_0_7]

theorem jal_cap (off : BitVec 20) : capFree (jEnc off) = true := by simp [capFree, jal_roles]

theorem jal_clean (off : BitVec 20) : bndClean (ixL (jEnc off)) := kClean (by simp [opc, ibits_ext, jEnc, jG_0_7])

theorem jal_tick (off : BitVec 20) :
    wrLab (ixL (jEnc off)) .mtime = .LRegW 49 [] ∧ wrLab (ixL (jEnc off)) .mip = .LRegW 41 [] :=
  kTickLab (jal_roles off) (jal_isSC off) (by intro p h; simp [Weak.depsRd, Weak.wregOfNum] at h)
    (by simp [v2Rd2, jal_roles, Weak.depsRd2])

theorem jal_ctrl (off : BitVec 20) : wrLab (ixL (jEnc off)) .nextPC = .LCtrl [] := by
  simp [wrLab, jal_roles, Weak.depsCtrl]

/-- The jump target's bit 0 (PC 4-aligned, the offset even). -/
theorem jTgt_b0 (pc : BitVec 64) (off : BitVec 20) (h : pc.toNat % 4 = 0) :
    Sail.BitVec.access (pc + BitVec.signExtend 64 (off ++ 0#1)) 0 = 0#1 := by
  have hp : pc % 4#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have : (pc + BitVec.signExtend 64 (off ++ 0#1)).getLsbD 0 = false := by bv_decide
  simp only [Sail.BitVec.access]
  rw [getElem!_pos _ 0 (by omega), ← BitVec.getLsbD_eq_getElem, this]; rfl

/-- A bit is `0` or `1`. -/
theorem bit_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_omega

/-- The head walk of `jal` (lemma lists of the walk). -/
local macro "jl_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eq, SailS0b.pageIn, jTgt_b0]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, jEnc, jF_6_0, jF_11_7, jF_31_31, jF_30_21, jF_20_20, jF_19_12,
      jF_31_12, jF_19_15, jF_24_20, jF_14_12, jF_31_25, jF_31_20, jF_14_0, jF_11_0, jF_19_0, jImm, ibOfBvn,
      BitVec.ofNat_toNat, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The end of each case. -/
local macro "jl_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [wrX_zero, RegFile.set_other]) (jal_tick _).1 (jal_tick _).2 ?_ ?_
    (jal_clean _) ?_
  · simp only [jalTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA, ← jEnc.eq_1]
    simp [jal_ctrl, labTm, isSil, gprR]
  · simp (config := { failIfUnchanged := false }) only [wrX_zero]
    simp [RegFile.set_other, sign_extend, Sail.BitVec.signExtend]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp (config := { failIfUnchanged := false }) only [wrX_zero]
    simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C7 `jal x0, off`** (plan §3 shape). -/
theorem jal_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (off : BitVec 20)
    (hp : KPre F mt f (jEnc off)) :
    KStep F mt tick la f (jEnc off) (jalTm (f .PC) (jEnc off)) (jTgt (f .PC) off) f := by
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := jal_cap off
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  -- `jump_to`'s misalignment test reads bit 1 of the target (either way no trap: Zca is enabled)
  rcases bit_cases (Sail.BitVec.access (f .PC + BitVec.signExtend 64 (off ++ 0#1)) 1) with hb | hb
  · jl_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
    jl_fin
  · jl_walk h : wkX F la (pf cfgPin f) ixNone [] cyHead
    jl_fin

#print axioms jal_class

end Weak.Prom.SailK
