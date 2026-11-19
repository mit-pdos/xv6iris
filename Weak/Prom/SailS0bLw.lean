/-
Weak/Prom: **spike S-0b, the `lw` CLASS KIT** (brief `~/dev/weak-orch/promising/SailS0c_prompt.txt`; [OWN.P24]):
the encoding `lwEnc` and its fields (the decode half: `lw_roles`, `lw_split`, `lw_isSC`, `lwF_*`), the channel `ixL`,
the M-mode boot pins `mPin`, the side facts of the M-mode memory path at a SYMBOLIC address (PMA `pmaRam`, CLINT
`clintRam`, alignment `accAl`/`alV`/`alP`, page `pageIn`), and the GPR leaves at a symbolic index (`xk_rX`, `xk_wX`:
32 closed cases each).  The lemma itself is `lw_class` (SailS0bLwC.lean).
No `sorry`, no axiom, no `native_decide` (`bv_decide` certificates only, the audit's allowed kind).
-/
import Weak.Prom.SailS0bWalk

namespace Weak.Prom.SailS0b

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn ibits depsOfIb depsOfBits OpRoles)

/-! ## 1. The class: encoding, channel, pins -/

/-- The encoding of `lw rd, imm(rs1)` (I-type: `imm[11:0] rs1 010 rd 0000011`, rv32i "Load and Store"). -/
def lwEnc (imm : BitVec 12) (rs1 rd : BitVec 5) : BitVec 32 := imm ++ rs1 ++ 2#3 ++ rd ++ 3#7

/-- The channel of an instruction after its announce (= `{ ixNone with bits := some w }`, spelled out so that the
walker's channel normal form matches it). -/
abbrev ixL (w : BitVec 32) : Ix := ⟨some w, false, false, false, none, false, false, [], 0, false, false⟩

/-- The boundary pins at M-mode: the power-on configuration (`cfgPin`, `boot_pins`) and `mip`. -/
def mPin (mt : Bool) : RegPin := cfgPin.set .mip (mipv mt)

/-- GPR `i` as a register list (none for `x0`). -/
def gprR (i : BitVec 5) : List Register := if i.toNat = 0 then [] else (uxaGprs[i.toNat - 1]?).toList

theorem ibits_ext (w : BitVec 32) (hi lo : Nat) : ibits w hi lo = ((w.extractLsb' lo (hi - lo + 1)).toNat : Int) := by
  simp [ibits, BitVec.extractLsb'_toNat]

/-- The decoder of the dependency tables reads `lw`'s roles off the symbolic word. -/
theorem lw_roles (imm : BitVec 12) (rs1 rd : BitVec 5) :
    v2Roles (some (lwEnc imm rs1 rd)) = .ORload rd.toNat rs1.toNat := by
  have e1 : (lwEnc imm rs1 rd).extractLsb' 0 2 = 3#2 := by unfold lwEnc; bv_decide
  have e2 : (lwEnc imm rs1 rd).extractLsb' 0 7 = 3#7 := by unfold lwEnc; bv_decide
  have e3 : (lwEnc imm rs1 rd).extractLsb' 7 5 = rd := by unfold lwEnc; bv_decide
  have e4 : (lwEnc imm rs1 rd).extractLsb' 15 5 = rs1 := by unfold lwEnc; bv_decide
  simp only [v2Roles, depsOfIb, depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd, e1, e2, e3, e4]
  rfl

/-- A `lw` request is never a decomposable piece (Emit.lean `splittable`: not `cbo.zero`, width 4). -/
theorem lw_split (imm : BitVec 12) (rs1 rd : BitVec 5) : splittable (some (lwEnc imm rs1 rd)) 4 = false := by
  have e1 : (lwEnc imm rs1 rd).extractLsb' 0 2 = 3#2 := by unfold lwEnc; bv_decide
  have e2 : (lwEnc imm rs1 rd).extractLsb' 0 7 = 3#7 := by unfold lwEnc; bv_decide
  have e3 : (lwEnc imm rs1 rd).extractLsb' 12 3 = 2#3 := by unfold lwEnc; bv_decide
  simp only [splittable, isCboZero, accWidth, opc, fn3, ibits_ext, Nat.reduceSub, Nat.reduceAdd, e1, e2, e3]
  simp

/-- `lw` is not an SC (Emit.lean `isSC`: opcode AMO). -/
theorem lw_isSC (imm : BitVec 12) (rs1 rd : BitVec 5) : isSC (some (lwEnc imm rs1 rd)) = false := by
  have e2 : (lwEnc imm rs1 rd).extractLsb' 0 7 = 3#7 := by unfold lwEnc; bv_decide
  simp [isSC, opc, ibits_ext, e2]

/-- The tick's comparison against `mtimecmp = 0` (a pin) always holds. -/
theorem ule0 (x : BitVec 64) : zopz0zIzJ_u (0#64) x = true := by
  simp [zopz0zIzJ_u, Sail.BitVec.toNatInt]

/-- A full-width update is the value (the model's load data assembly). -/
theorem updFull (y : BitVec 32) : Sail.BitVec.updateSubrange (0#32) 31 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide

theorem lw_rdLab (imm : BitVec 12) (rs1 rd : BitVec 5) (r : Register) :
    labTm (rdLab (ixL (lwEnc imm rs1 rd)) r) = [] := by
  simp [rdLab, csrCapture, ixL, ixNone, lw_roles, labTm, isSil]

theorem lw_rdIx (imm : BitVec 12) (rs1 rd : BitVec 5) (r : Register) :
    rdIx (ixL (lwEnc imm rs1 rd)) r = ixL (lwEnc imm rs1 rd) := by
  simp [rdIx, csrCapture, ixL, ixNone, lw_roles]

/-- The fields of `lw`'s encoding the decoder reads (`bv_decide`, one per field). -/
theorem lwF_6_0 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 6 0 = 3#7 := by bv_decide
theorem lwF_11_7 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 11 7 = rd := by bv_decide
theorem lwF_14_12 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 14 12 = 2#3 := by bv_decide
theorem lwF_19_15 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 19 15 = rs1 := by bv_decide
theorem lwF_31_20 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 31 20 = imm := by bv_decide
theorem lwF_24_20 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 24 20 = imm.extractLsb' 0 5 := by bv_decide
theorem lwF_31_25 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 31 25 = imm.extractLsb' 5 7 := by bv_decide
theorem lwF_31_31 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 31 31 = imm.extractLsb' 11 1 := by bv_decide
theorem lwF_31_12 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 31 12 = imm ++ rs1 ++ 2#3 := by bv_decide
theorem lwF_25_20 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 25 20 = imm.extractLsb' 0 6 := by bv_decide
theorem lwF_31_26 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 31 26 = imm.extractLsb' 6 6 := by bv_decide
theorem lwF_7_7 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 7 7 = rd.extractLsb' 0 1 := by bv_decide
theorem lwF_30_25 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 30 25 = imm.extractLsb' 5 6 := by bv_decide
theorem lwF_30_21 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 30 21 = imm.extractLsb' 1 10 := by bv_decide
theorem lwF_20_20 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 20 20 = imm.extractLsb' 0 1 := by bv_decide
theorem lwF_19_12 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 19 12 = rs1 ++ 2#3 := by bv_decide
theorem lwF_14_0 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 14 0 = 2#3 ++ rd ++ 3#7 := by bv_decide
theorem lwF_11_8 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 11 8 = rd.extractLsb' 1 4 := by bv_decide
theorem lwF_11_0 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 11 0 = rd ++ 3#7 := by bv_decide
theorem lwF_14_14 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 14 14 = 0#1 := by bv_decide
theorem lwF_13_12 (imm : BitVec 12) (rs1 rd : BitVec 5) :
    (imm ++ rs1 ++ 2#3 ++ rd ++ 3#7).extractLsb 13 12 = 2#2 := by bv_decide
/-- Every register field is a register (no RV32E). -/
theorem regM (x : BitVec 5) : encdec_reg_backwards_matches x = true := by
  revert x; decide

/-! ## 2. Side facts of the M-mode memory path (alignment, the RAM region, the CLINT) -/

theorem accAl (x : BitVec 64) (i : Nat) (hi : i < 2) (h : x.toNat % 4 = 0) : Sail.BitVec.access x i = 0#1 := by
  simp only [Sail.BitVec.access]
  rw [getElem!_pos x i (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have : x.toNat / 2 ^ i % 2 = 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> omega
  simp [this]

theorem alV (x : BitVec 64) (w : Nat) (h : x.toNat % w = 0) : is_aligned_vaddr (.Virtaddr x) w = true := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq, Int.ofNat_eq_natCast]
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega

theorem alP (x : BitVec 64) (w : Nat) (h : x.toNat % w = 0) : is_aligned_paddr (.Physaddr x) w = true := by
  simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq, Int.ofNat_eq_natCast]
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega

theorem pmaRam (x : BitVec 64) (h1 : 0x80000000 ≤ x.toNat) (h2 : x.toNat + 4 ≤ 0x88000000) :
    matching_pma_region bootPMA (.Physaddr x) 4 = bootPMA[2]? := by
  have hz : zero_extend (m := 64) (bits_of_physaddr (.Physaddr x)) = x := by
    simp [zero_extend, bits_of_physaddr, Sail.BitVec.zeroExtend]
  unfold matching_pma_region
  rw [hz]; clear hz
  simp only [bootPMA, matching_pma_region_bits_range]
  rw [if_neg, if_neg, if_pos]
  · rfl
  all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, Int.ofNat_le]
  all_goals (have e : to_bits (l := 64) (4 : Nat) = 4#64 := by decide); rw [e]
  all_goals bv_omega

theorem clintRam (x : BitVec 64) (w : Nat) (h1 : 0x80000000 ≤ x.toNat) : within_clint (.Physaddr x) w = pure false := by
  have e1 : plat_clint_base.toNat = 33554432 := by decide
  have e2 : plat_clint_size.toNat = 786432 := by decide
  have hp : plat_have_clint = true := by decide
  simp only [within_clint, hp, Sail.BitVec.toNatInt, e1, e2, Functions.not]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast]
  congr 1
  rw [Bool.and_eq_false_iff]; right; rw [decide_eq_false_iff_not]; omega


theorem ex63 (x : BitVec 64) : x.extractLsb 63 0 = x := by bv_decide
theorem ex4 (x : BitVec 5) : x.extractLsb 4 0 = x := by bv_decide

/-- The load address: `x[rs1] + sext(imm)`. -/
def lwAddr (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) : BitVec 64 := uxaXget f rs1 + BitVec.signExtend 64 imm

theorem uxaXget_set (rs : RegFile) (r : Register) (v : RegisterType r) (h : r ∉ uxaGprs) (i : BitVec 5) :
    uxaXget (rs.set r v) i = uxaXget rs i :=
  uxaXget_congr _ _ (fun r' hr' => RegFile.set_other _ _ _ _ (fun e => h (by subst e; exact hr'))) i

theorem uxaXget_mPin (mt : Bool) (f : RegFile) (i : BitVec 5) : uxaXget (pf (mPin mt) f) i = uxaXget f i := by
  refine uxaXget_congr _ _ (fun r hr => ?_) i
  simp only [uxaGprs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- An aligned 4-byte access stays inside its page (the model's `split_on_page_boundary`). -/
theorem pageIn (x : BitVec 64) (h : x.toNat % 4 = 0) : split_on_page_boundary x 4 = pure (4, 0) := by
  have hx : x % 4#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have key : (x &&& 0xFFFFFFFFFFFFF000#64) = (x + 4#64 - 1#64 &&& 0xFFFFFFFFFFFFF000#64) := by bv_decide
  unfold split_on_page_boundary
  rw [if_pos]
  · rfl
  have gen : ∀ M : BitVec 64, M = 0xFFFFFFFFFFFFF000#64 →
      (x &&& M == BitVec.subInt (BitVec.addInt x ((4 : Nat) : Int)) 1 &&& M) = true := by
    intro M hM
    rw [hM, Sail.BitVec.subInt, Sail.BitVec.addInt, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, ← key]
    exact beq_self_eq_true _
  simp only [Sail.BitVec.length]
  exact gen _ (by decide +kernel)

theorem lw_wrNext (imm : BitVec 12) (rs1 rd : BitVec 5) : wrLab (ixL (lwEnc imm rs1 rd)) .nextPC = .LCtrl [] := by
  simp [wrLab, lw_roles, Weak.depsCtrl]

theorem lw_wrTick (imm : BitVec 12) (rs1 rd : BitVec 5) :
    wrLab (ixL (lwEnc imm rs1 rd)) .mtime = .LRegW 49 [] ∧ wrLab (ixL (lwEnc imm rs1 rd)) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  constructor <;> simp [wrLab, Weak.eregNum, Weak.eregCsrNum, regSrcs, lw_roles, lw_isSC, Weak.depsRd,
    Weak.wregOfNum, v2Rd2, Weak.wcsr, Weak.TIME, Weak.MIP] <;>
    by_cases h0 : rd.toNat = 0 <;> simp [h0, Weak.depsRd2] <;> omega

/-! ## 3. The GPR leaves at a symbolic index (32 closed cases each, inside the leaf only) -/

/-- Writing a register is pinning it (`pf`, SailS0Emit.lean). -/
theorem set_pf (rs : RegFile) (r : Register) (v : RegisterType r) :
    rs.set r v = pf (RegPin.set (fun _ => none) r v) rs := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [pf, RegPin.set]
  · simp [pf, RegPin.set, h, BootRegs.set]


set_option maxHeartbeats 4000000 in
/-- **GPR read** at a symbolic index, inside `lw`'s channel. -/
theorem xk_rX (F : Image) (la : LAns) (rs : RegFile) (wd : List Register) (imm : BitVec 12) (rs1 rd i : BitVec 5) :
    wkX F la rs (ixL (lwEnc imm rs1 rd)) wd (rX_bits (.Regidx i)) =
      some (uxaXget rs i, [], rs, ixL (lwEnc imm rs1 rd), [], (gprR i).flatMap (rdRec wd), la) := by
  rcases uxa_bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (xk_run [lw_rdLab, lw_rdIx] <;> (try simp [gprR, uxaGprs]) <;> rfl)

set_option maxHeartbeats 4000000 in
/-- **GPR write** at a symbolic index, inside `lw`'s channel. -/
theorem xk_wX (F : Image) (la : LAns) (rs : RegFile) (wd : List Register) (imm : BitVec 12) (rs1 rd i : BitVec 5)
    (v : BitVec 64) :
    wkX F la rs (ixL (lwEnc imm rs1 rd)) wd (wX_bits (.Regidx i) v) =
      some ((), (gprR i).flatMap (fun r => labTm (wrLab (ixL (lwEnc imm rs1 rd)) r)), wrX rs i v,
        ixL (lwEnc imm rs1 rd), gprR i, [], la) := by
  rcases uxa_bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (xk_run <;> refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) <;> funext r <;>
    simp only [wrX] <;> split)
  all_goals first
    | rfl
    | (rw [set_pf]; rfl)
    | (next h => exact RegFile.set_other _ _ _ _ (by rintro rfl; simp [uxaGprs] at h))

end Weak.Prom.SailS0b
