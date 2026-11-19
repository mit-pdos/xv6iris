/-
Weak/Prom: **spike S-0b, THE SYMBOLIC CLASS LEMMA `lw_class`** (brief `~/dev/weak-orch/promising/SailS0c_prompt.txt`;
[OWN.P24]).  From an instruction boundary at M-mode (the power-on configuration pins `cfgPin` + `mip`, SailS0Emit.lean
`boot_pins`), translation off, with PC, `rd`, `rs1`, `imm`, the value of `rs1` and the memory answer (`la`) all
symbolic, the Sail cycle `riscvStep tick` emits exactly `lwTm … ++ tickTm tick` (fetch of the encoding at PC,
`LCtrl []`, the load at `x[rs1] + sext imm` with address source `rs1`, `LRegW rd [DLdRes, rs1]` unless `rd = x0`,
then the tick's two `LRegW`s), ends at `lw`'s channel, and lands at a boundary with `rd := sext (loaded word)`,
`PC + 4`, every other register but the counters unchanged, and the pins re-established (`mip` per the tick).
Premises: alignment and RAM range of PC and address, the encoding at PC in the image.  Proof: one `xk_walk` of the
whole cycle per (`mip`, tick) case (SailS0bWalk.lean), then `simp` on the walk's result.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0bLw

namespace Weak.Prom.SailS0b

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-- **`lw`'s label templates** at `pc`, loading from `a`, answer from the stream `la`. -/
def lwTm (pc a : BitVec 64) (imm : BitVec 12) (rs1 rd : BitVec 5) (la : LAns) : List Tm :=
  [fetchTm (paZ pc) (lwEnc imm rs1 rd), .lab (LCtrl []),
    .rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false (paZ a) tvs (dsrcOfNum rs1.toNat))] ++
  (if rd = 0 then [] else [.lab (LRegW rd.toNat (.DLdRes :: dsrcOfNum rs1.toNat))])

set_option maxHeartbeats 4000000 in
/-- The write-back's template (32 closed cases of `rd`). -/
theorem lw_wrTm (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (gprR rd).flatMap (fun r => labTm (wrLab (ixL (lwEnc imm rs1 rd)) r)) =
      (if rd = 0 then [] else [.lab (LRegW rd.toNat (.DLdRes :: dsrcOfNum rs1.toNat))]) := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [gprR, uxaGprs, labTm, isSil, wrLab, Weak.eregNum, Weak.eregCsrNum, Weak.eregGprNum, regSrcs,
    lw_roles, lw_isSC, Weak.depsRd, Weak.wregOfNum, Weak.depsAddr, v2Rd2]

/-- The walk of one cycle (lemma lists of the walk). -/
local macro "lw_walk " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [alV, alP, pmaRam, clintRam, lw_rdLab, lw_rdIx, xk_rX, xk_wX, uc_runHartActive_eq, lw_split, pageIn, riscvStep_split]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt, bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or, BitVec.shiftLeft_zero, isRVC, Functions.not, lwEnc, lwF_6_0, lwF_11_7, lwF_14_12, lwF_19_15, lwF_31_20, lwF_24_20, lwF_31_25, lwF_31_31, lwF_31_12, lwF_25_20, lwF_31_26, lwF_7_7, lwF_30_25, lwF_30_21, lwF_20_20, lwF_19_12, lwF_14_0, lwF_11_8, lwF_11_0, lwF_14_14, lwF_13_12, ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin, uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4, Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes, BitVec.ofInt_ofNat] $h:ident : $t)

/-- The load address `x[rs1] + sext(imm)`. -/
abbrev lwA (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) : BitVec 64 := uxaXget f rs1 + BitVec.signExtend 64 imm

/-- The registers a cycle of `lw` may change besides `rd`: the PC, the counters, `mip`, and the cycle's scratch. -/
def lwW : List Register := [.PC, .nextPC, .minstret, .minstret_increment, .mcycle, .mtime, .mip]

/-- A GPR write's file at `r` depends on the base file at `r` only. -/
theorem wrX_cong (b f : RegFile) (i : BitVec 5) (v : BitVec 64) (r : Register) (hb : b r = f r) :
    wrX b i v r = wrX f i v r := by
  unfold wrX pf; split <;> rw [hb]

set_option hygiene false in
/-- The end of each case: the walk's result is the statement's. -/
local macro "lw_fin" : tactic => `(tactic| (
  rw [e] at h
  rw [h]
  refine ⟨_, _, congrArg some (Prod.ext ?_ rfl), ?_, ?_, ?_⟩
  · simp only [xproj, lwTm, fetchTm, tickTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, lw_wrTm, akAcq, akStrong,
      lw_roles, Weak.depsAddr, lw_wrNext, (lw_wrTick imm rs1 rd).1, (lw_wrTick imm rs1 rd).2]
    simp [ex63, lwEnc]
  · simp [RegFile.set_other, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · simp [RegFile.set_other, hmip, mipv, ule0, bool_to_bit, bool_bit_forwards, wrX, uxaGprs]
    try decide
  · intro r hr
    simp only [lwW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp only [RegFile.set_other _ _ _ _ h1, RegFile.set_other _ _ _ _ h3, RegFile.set_other _ _ _ _ h5,
      RegFile.set_other _ _ _ _ h6, RegFile.set_other _ _ _ _ h7, updFull]
    exact wrX_cong _ _ _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **THE SYMBOLIC CLASS LEMMA `lw`** (see the header). -/
theorem lw_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs1 rd : BitVec 5)
    (hf : agree (mPin mt) f)
    (hal : (f .PC).toNat % 4 = 0) (hlo : 0x80000000 ≤ (f .PC).toNat) (hhi : (f .PC).toNat + 4 ≤ 0x88000000)
    (himg : imgWord F (paZ (f .PC)) 4 = some (lwEnc imm rs1 rd))
    (haal : (lwA f imm rs1).toNat % 4 = 0) (halo : 0x80000000 ≤ (lwA f imm rs1).toNat)
    (hahi : (lwA f imm rs1).toNat + 4 ≤ 0x88000000) :
    ∃ g W, wk F la f ixNone (riscvStep tick) =
        some (lwTm (f .PC) (lwA f imm rs1) imm rs1 rd la ++ tickTm tick, g, ixL (lwEnc imm rs1 rd), W) ∧
      g .PC = f .PC + 4 ∧ g .mip = mipv (mt || tick) ∧
      ∀ r, r ∉ lwW → g r = wrX f rd (BitVec.signExtend 64 (wordOf (la 0) 4)) r := by
  have e := pf_eq hf
  simp only [lwA] at haal halo hahi
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  have hA4 : (uxaXget f rs1 + BitVec.signExtend 64 imm) % 4#64 = 0#64 := by
    generalize uxaXget f rs1 + BitVec.signExtend 64 imm = a at haal ⊢
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using haal
  rw [wk_eq_wkX F _ la f ixNone []]
  have hmip : f .mip = mipv mt := hf .mip _ (by simp [mPin, RegPin.set_same'])
  cases mt <;> cases tick
  · lw_walk h : wkX F la (pf (mPin false) f) ixNone [] (riscvStep false)
    lw_fin
  · lw_walk h : wkX F la (pf (mPin false) f) ixNone [] (riscvStep true)
    lw_fin
  · lw_walk h : wkX F la (pf (mPin true) f) ixNone [] (riscvStep false)
    lw_fin
  · lw_walk h : wkX F la (pf (mPin true) f) ixNone [] (riscvStep true)
    lw_fin

#print axioms lw_class

end Weak.Prom.SailS0b
