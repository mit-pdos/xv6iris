/-
Weak/Prom: **S-1 class C7, `jal x0, off` over the Sail model** (plan `S1_plan.md` rev 3, §2 C7, §3 (d); plan of
record rev 2 §1.2: stated over the model's own `JAL` through the encoder).
`jal x0` ONLY, any offset incl. 0 (`j .`) and negative.  The 20-bit `off` is `imm[20:1]` (the immediate's bit 0 is 0,
rv32i "Unconditional Jumps"; the model's `JAL` arm encodes no other immediate).  The cycle emits the fetch and TWO
`LCtrl []` (Emit FC-4, Emit.lean:41–43: Sail's `nextPC := PC + 4` after the announce, then `jump_to`'s
`nextPC := target`); `x0`'s write is discarded (no label, `gprR 0 = []`); next PC `PC + sext (off ++ 0)`, `fC = f`.
NO target premise: `jump_to`'s misalignment trap needs `¬ currentlyEnabled Ext_Zca`, and the pinned `misa` has C
(S1-review-R3 item 3); its `assert target[0] = 0` follows from PC's alignment and the encoding.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKKit

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- The jump target `PC + sext(off ++ 0)`. -/
abbrev jTgt (pc : BitVec 64) (off : BitVec 20) : BitVec 64 := pc + BitVec.signExtend 64 (off ++ 0#1)

/-- **C7's templates**: the fetch and two `LCtrl []`. -/
def jalTm (pc : BitVec 64) (w : BitVec 32) : List Tm := [fetchTm (paZ pc) w, .lab (LCtrl []), .lab (LCtrl [])]

/-- The decoder's immediate is `off`. -/
theorem jImm (off : BitVec 20) :
    (off.extractLsb' 19 1 ++ off.extractLsb' 11 8 ++ off.extractLsb' 10 1 ++ off.extractLsb' 0 10 : BitVec 20) = off := by
  bv_decide

section j
variable {off : BitVec 20} {w : BitVec 32}
  (he : @Eq (BitVec 32) (off.extractLsb' 19 1 +++ off.extractLsb' 0 10 +++ off.extractLsb' 10 1 +++
    off.extractLsb' 11 8 +++ 0#5 +++ 111#7) w)
include he

theorem jal_roles : v2Roles (some w) = .ORjal 0 := by
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    jWG_0_2 he, jWG_0_7 he, jWG_7_5 he]
  rfl

theorem jal_isSC : isSC (some w) = false := by simp [isSC, opc, ibits_ext, jWG_0_7 he]

theorem jal_cap : capFree w = true := by simp [capFree, jal_roles he]

theorem jal_clean : bndClean (ixL w) := kClean (by simp [opc, ibits_ext, jWG_0_7 he])

theorem jal_tick : wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] :=
  kTickLab (jal_roles he) (jal_isSC he) (by intro p h; simp [Weak.depsRd, Weak.wregOfNum] at h)
    (by simp [v2Rd2, jal_roles he, Weak.depsRd2])

theorem jal_ctrl : wrLab (ixL w) .nextPC = .LCtrl [] := by
  simp [wrLab, jal_roles he, Weak.depsCtrl]

end j

/-- The jump target's bit 0 (PC 4-aligned, the offset even). -/
theorem jTgt_b0 (pc : BitVec 64) (off : BitVec 20) (h : pc.toNat % 4 = 0) :
    Sail.BitVec.access (pc + BitVec.signExtend 64 (off ++ 0#1)) 0 = 0#1 := by
  have hp : pc % 4#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have : (pc + BitVec.signExtend 64 (off ++ 0#1)).getLsbD 0 = false := by bv_decide
  simp only [Sail.BitVec.access]
  rw [getElem!_pos _ 0 (by omega), ← BitVec.getLsbD_eq_getElem, this]; rfl

/-- A bit is `0` or `1`. -/
theorem bit_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by bv_omega

set_option hygiene false in
/-- The head walk of `jal` (lemma lists of the walk; `he`, the word's field equation). -/
local macro "jl_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, kRdLab, kRdIx, kxRX, kxWX, uc_runHartActive_eqP, SailS0b.pageIn, jTgt_b0]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, jW_6_0 he, jW_11_7 he, jW_31_31 he, jW_30_21 he, jW_20_20 he,
      jW_19_12 he, jW_31_12 he, jW_19_15 he, jW_24_20 he, jW_14_12 he, jW_31_25 he, jW_31_20 he, jW_14_0 he,
      jW_11_0 he, jW_19_0 he, jImm, ibOfBvn,
      BitVec.ofNat_toNat, uxaGprs, pm_transform_PA, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The end of each case. -/
local macro "jl_fin" : tactic => `(tactic| (
  rw [e] at h
  refine kStep_of tick hf hcf h (by decide) (by simp [wrX_zero, RegFile.set_other]) (jal_tick he).1 (jal_tick he).2
    ?_ ?_ ?_
  · simp only [jalTm, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA]
    simp [jal_ctrl he, labTm, isSil, gprR]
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
theorem jal_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 20} {w : BitVec 32}
    (he : enc (.JAL (off ++ 0#1, .Regidx 0#5)) = some w) (hp : KPre F mt f w) :
    KStepP P F mt tick la f w (jalTm (f .PC) w) (jTgt (f .PC) off) f := by
  rw [enc_jalU 0#5 off, Option.some.injEq] at he
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  have hcf := jal_cap he
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  -- `jump_to`'s misalignment test reads bit 1 of the target (either way no trap: Zca is enabled)
  refine ⟨fun sc => ?_, jal_clean he⟩
  rcases bit_cases (Sail.BitVec.access (f .PC + BitVec.signExtend 64 (off ++ 0#1)) 1) with hb | hb
  · jl_walk h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
    jl_fin
  · jl_walk h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
    jl_fin
kfix% jal_classP jal_class

/-- THE END IDIOM `j .` (`SProg.jSelf`): `jal x0, 0` at its word `0x6f`. -/
theorem jSelf_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (hp : KPre F mt f 0x6f#32) :
    KStepP P F mt tick la f 0x6f#32 (jalTm (f .PC) 0x6f#32) (jTgt (f .PC) 0) f :=
  jal_classP P F mt tick la f (off := 0)
    (by rw [show ((0 : BitVec 20) ++ 0#1 : BitVec 21) = 0#21 by decide]; exact enc_jSelf) hp
kfix% jSelf_classP jSelf_class

#print axioms jal_class
#print axioms jSelf_class

end Weak.Prom.SailK
