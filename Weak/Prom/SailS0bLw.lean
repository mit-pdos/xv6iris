/-
Weak/Prom: **the M-mode SIDE FACTS of the kit** (spike S-0b, brief `~/dev/weak-orch/promising/SailS0c_prompt.txt`;
[OWN.P24]), shared by every class lemma (SailK*.lean): the channel of an instruction `ixL w`, the GPR register lists
`gprR`, the M-mode memory path at a SYMBOLIC address (PMA `pmaRam`, CLINT `clintRam`, alignment `accAl`/`alV`/`alP`,
page `pageIn`), the tick's comparison `ule0`, the GPR file facts (`uxaXget_set`, `uxaXget_mPin`, `set_pf`, `wrX_cong`).
(S-0b's `lw` class kit and its four-walk `lw` class lemma are deleted, plan of record rev 2 lane A1a: `lw` is a class of
SailKWid.lean.)
No `sorry`, no axiom, no `native_decide` (`bv_decide` certificates only, the audit's allowed kind).
-/
import Weak.Prom.SailS0bWalk

namespace Weak.Prom.SailS0b

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn ibits depsOfIb depsOfBits OpRoles)

/-! ## 1. The channel, the GPR lists -/

/-- The channel of an instruction after its announce (= `{ ixNone with bits := some w }`, spelled out so that the
walker's channel normal form matches it). -/
abbrev ixL (w : BitVec 32) : Ix := ⟨some w, false, false, false, none, false, false, [], 0, false, false⟩

/-- THE CHANNEL FAMILY of an instruction after its exclusive access (plan rev 2 §2 lane A1b): `ixL w` with the SC's
success `scOk := s`, the AMO slot `amoRd := a` and the exclusive-write mark `amoWr := b` (an LR ends at `ixL w`, an
AMO at `ixG w false (some (base, old)) true`, an SC at `ixG w sc none true`). -/
abbrev ixG (w : BitVec 32) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) : Ix :=
  ⟨some w, false, s, false, a, b, false, [], 0, false, false⟩

theorem ixG_L (w : BitVec 32) : ixG w false none false = ixL w := rfl

/-- GPR `i` as a register list (none for `x0`). -/
def gprR (i : BitVec 5) : List Register := if i.toNat = 0 then [] else (uxaGprs[i.toNat - 1]?).toList

theorem ibits_ext (w : BitVec 32) (hi lo : Nat) : ibits w hi lo = ((w.extractLsb' lo (hi - lo + 1)).toNat : Int) := by
  simp [ibits, BitVec.extractLsb'_toNat]

/-- The tick's comparison against `mtimecmp = 0` (a pin) always holds. -/
theorem ule0 (x : BitVec 64) : zopz0zIzJ_u (0#64) x = true := by
  simp [zopz0zIzJ_u, Sail.BitVec.toNatInt]

/-- A full-width update is the value (the model's load data assembly). -/
theorem updFull (y : BitVec 32) : Sail.BitVec.updateSubrange (0#32) 31 0 y = y := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide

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

/-! ## 3. GPR file facts -/

/-- Writing a register is pinning it (`pf`, SailCyc.lean). -/
theorem set_pf (rs : RegFile) (r : Register) (v : RegisterType r) :
    rs.set r v = pf (RegPin.set (fun _ => none) r v) rs := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [pf, RegPin.set]
  · simp [pf, RegPin.set, h, BootRegs.set]

/-- A GPR write's file at `r` depends on the base file at `r` only. -/
theorem wrX_cong (b f : RegFile) (i : BitVec 5) (v : BitVec 64) (r : Register) (hb : b r = f r) :
    wrX b i v r = wrX f i v r := by
  unfold wrX pf; split <;> rw [hb]

end Weak.Prom.SailS0b
