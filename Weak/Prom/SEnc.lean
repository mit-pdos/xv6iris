/-
Weak/Prom: **THE ENCODER** (plan of record rev 2, series U, §1.1 `SEnc`; decisions Rev 3 delta 1; spike U0.1,
change `rpqurzxlnyxl`, `SpikeU0Enc.lean`).

* `enc i := (runRead (mPin false) (encdec_forwards i)).map (·.1)`: the model's own encoder run against the kit's
  M-mode pins (it reads one register, `misa`, for the atomics).  It is computable (the csimp copy of
  `encdec_forwards` from `Vtest.Model`'s `compile_cone%`), so `#eval enc …` works.  No other encoder exists.
* §2 ONE ARM-FORM lemma `enc_<class>` per class: the right-hand side IS the `encdec_forwards` arm
  (PlatformConfig.lean :3395-3560) with the instruction's fields substituted and the helpers (`encdec_reg_forwards`,
  `width_enc_forwards`, …) left folded.  Kernel (`kernel_rfl`), after a case split on the widths/operations where the
  arm's guard or the model's per-operation arms need concrete values; the two arms guarded on an offset bit (`BTYPE`,
  `JAL`) go through `enc_guard`.  `RTYPE`/`SHIFTIOP` are one arm per operation in the model: `ropF7`/`ropF3`,
  `sopHi`/`sopF3` tabulate those arms' constant fields (checked against every arm by the kernel).
* §3 the HELPER-UNFOLDED arm per class (`enc_<class>U`, one `bv_decide` each): the arm in the kit's field shape
  (`encdec_reg_forwards` zero-extends from the model's `regidx` width `if false then 4 else 5`), the class's code
  pieces (funct3, funct7, funct5) named by an equation the caller closes by `rfl` at a concrete instruction.
* §4 THE FIELD LEMMAS in WORD FORM (route L of U0.1): `he : <shape> = w → w.extractLsb hi lo = …`, one per range the
  decoder `encdec_backwards` tests (the census of InstsEnd.lean:238-2200), per SHAPE.  The stepper takes them as
  lemma TERMS (`rW_6_0 he`), never as local hypotheses (decisions Rev 3 delta 1: hypotheses cost 1.4×).
  Class → U lemma → shape → field lemmas:
  - `sw/sd/sh/sb` `enc_storeU`, `RTYPE` `enc_rtypeU`, `BTYPE` `enc_btypeU` → R `a[31:25] b c d e op` → `rW_*`/`rWG_*`;
  - `LOAD` `enc_loadU`, `ITYPE` `enc_itypeU`, `SHIFTIOP` `enc_shiftU`, `ADDIW` `enc_addiwU` → I `imm c d e op` →
    `iW_*`/`iWG_*`;
  - `JAL` `enc_jalU`, `enc_jSelfU` → J `p q r s e op` → `jW_*`/`jWG_*`;
  - `LUI` `enc_luiU` → U `u e op` → `uW_*`/`uWG_*`;
  - `FENCE` `enc_fenceU`, `FENCE.TSO` `enc_fenceTsoU` → F `fm p s c d e op` → `fW_*`/`fWG_*`;
  - `AMO` `enc_amoU`, `LR` `enc_lrU`, `SC` `enc_scU` → A `f5 q r b c d e op` → `aW_*`/`aWG_*`.
  The R/I/J/U/F range lists copy the right-hand sides of the kit's former field lemmas (`rF_*`, `iF_*`, `jF_*`,
  `uF_*`, `fF_*`, deleted once every class lemma used these word forms), so the kit's simp normal forms (`sImm`,
  `jImm`, `bImm`, `shF_*`) still fire; the A
  list adds the six ranges of the arms between STORE and STORECON (31:28 27:24 23:20 of FENCE, 31:27 26 25 of AMO).
  USE (checked by re-walking S-1's `sw` class lemma over `enc`, lane B1: 5,777 steps, 38.7 s against 39.2 s for the
  builder walk): `rw [enc_storeU rs1 rs2 imm 4 2#3 rfl, Option.some.injEq] at he`, then hand the stepper
  `rW_6_0 he, rW_11_7 he, …`.
* The equations of §3/§4 are written `@Eq (BitVec n) (x +++ y …) z`: `+++` is `HAppend.hAppend` WITHOUT `binop%`;
  with `++` and `= z` in one `binop%` tree the elaborator coerces `z` to a width (`BitVec.setWidth`).  The terms are
  the same as `++`'s, so they match the arms' (and the kit's) `++` chains.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailCyc
import Vtest.Model

namespace Weak.Prom.Prog

open MachCSL LeanRV64D LeanRV64D.Functions

/-! ## 1. The encoder -/

/-- **THE ENCODER** (plan §1.1): the model's `encdec_forwards`, run by MachCSL's read-only walker `runRead` against
the kit's M-mode pins `mPin false` (a `RegPin` IS a `runRead` reference map). -/
def enc (i : instruction) : Option (BitVec 32) :=
  (MachCSL.runRead (SailS0b.mPin false) (encdec_forwards i)).map (·.1)

/-- A guarded arm `if g then pure x else …` runs to `x` when its guard holds. -/
theorem enc_guard {g : Bool} {x : BitVec 32} {e : SailM (BitVec 32)} (hg : g = true) :
    (MachCSL.runRead (SailS0b.mPin false) (if g then pure x else e)).map (·.1) = some x := by
  subst hg; rfl

/-- The constant fields of the model's ten `RTYPE` arms (:3437-3466): `funct7`, `funct3`. -/
def ropF7 : rop → BitVec 7
  | .SUB | .SRA => 0b0100000#7
  | _ => 0#7
def ropF3 : rop → BitVec 3
  | .ADD | .SUB => 0 | .SLL => 1 | .SLT => 2 | .SLTU => 3 | .XOR => 4 | .SRL | .SRA => 5 | .OR => 6 | .AND => 7
/-- The constant fields of the model's three `SHIFTIOP` arms (:3428-3436): `imm[11:6]`, `funct3`. -/
def sopHi : sop → BitVec 6
  | .SRAI => 0b010000#6
  | _ => 0#6
def sopF3 : sop → BitVec 3
  | .SLLI => 1
  | _ => 5

/-! ## 2. Arm-form lemmas (kernel) -/

section arms
variable (rs1 rs2 rd : BitVec 5)

/-- **STORE** (any width: the arm has no guard). -/
theorem enc_store (imm : BitVec 12) (w : Int) :
    enc (.STORE (imm, .Regidx rs2, .Regidx rs1, w)) =
      some (Sail.BitVec.extractLsb imm 11 5 ++ (encdec_reg_forwards (.Regidx rs2) ++
        (encdec_reg_forwards (.Regidx rs1) ++ (0#1 ++ (width_enc_forwards w.toNat ++
          (Sail.BitVec.extractLsb imm 4 0 ++ 0b0100011#7)))))) := by
  kernel_rfl

/-- **LOAD** (`l{b,h,w}[u]`, `ld`: the arm's guard `valid_load_encdec`). -/
theorem enc_load (imm : BitVec 12) (u : Bool) (w : Int) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ (w = 8 ∧ u = false)) :
    enc (.LOAD (imm, .Regidx rs1, .Regidx rd, u, w)) =
      some (imm ++ (encdec_reg_forwards (.Regidx rs1) ++ (bool_bit_forwards u ++ (width_enc_forwards w.toNat ++
        (encdec_reg_forwards (.Regidx rd) ++ 0b0000011#7))))) := by
  rcases hw with rfl | rfl | rfl | ⟨rfl, rfl⟩ <;> kernel_rfl

/-- **ITYPE** (`addi slti sltiu xori ori andi`). -/
theorem enc_itype (imm : BitVec 12) (op : iop) :
    enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)) =
      some (imm ++ (encdec_reg_forwards (.Regidx rs1) ++ (encdec_iop_forwards op ++
        (encdec_reg_forwards (.Regidx rd) ++ 0b0010011#7)))) := by
  kernel_rfl

/-- **SHIFTIOP** (`slli srli srai`: three arms). -/
theorem enc_shift (sh : BitVec 6) (op : sop) :
    enc (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op)) =
      some (sopHi op ++ (sh ++ (encdec_reg_forwards (.Regidx rs1) ++ (sopF3 op ++
        (encdec_reg_forwards (.Regidx rd) ++ 0b0010011#7))))) := by
  cases op <;> kernel_rfl

/-- **RTYPE** (`add sub sll slt sltu xor srl sra or and`: ten arms). -/
theorem enc_rtype (op : rop) :
    enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) =
      some (ropF7 op ++ (encdec_reg_forwards (.Regidx rs2) ++ (encdec_reg_forwards (.Regidx rs1) ++ (ropF3 op ++
        (encdec_reg_forwards (.Regidx rd) ++ 0b0110011#7))))) := by
  cases op <;> kernel_rfl

/-- **BTYPE** (`beq bne blt bge bltu bgeu`; the arm's guard: offset bit 0 clear). -/
theorem enc_btype (v : BitVec 13) (op : bop) (hv : Sail.BitVec.extractLsb v 0 0 = 0#1) :
    enc (.BTYPE (v, .Regidx rs2, .Regidx rs1, op)) =
      some (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 12 1) 11 11 ++
        (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 12 1) 9 4 ++ (encdec_reg_forwards (.Regidx rs2) ++
          (encdec_reg_forwards (.Regidx rs1) ++ (encdec_bop_forwards op ++
            (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 12 1) 3 0 ++
              (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 12 1) 10 10 ++ 0b1100011#7))))))) :=
  enc_guard (by rw [hv]; rfl)

/-- **JAL** (the arm's guard: offset bit 0 clear). -/
theorem enc_jal (v : BitVec 21) (hv : Sail.BitVec.extractLsb v 0 0 = 0#1) :
    enc (.JAL (v, .Regidx rd)) =
      some (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 20 1) 19 19 ++
        (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 20 1) 9 0 ++
          (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 20 1) 10 10 ++
            (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 20 1) 18 11 ++
              (encdec_reg_forwards (.Regidx rd) ++ 0b1101111#7))))) :=
  enc_guard (by rw [hv]; rfl)

/-- THE END IDIOM `j .` (`jal x0, 0`): `0x0000006f`. -/
theorem enc_jSelf : enc (.JAL (0#21, .Regidx 0#5)) = some 0x6f#32 := by kernel_rfl

/-- **LUI**. -/
theorem enc_lui (imm : BitVec 20) :
    enc (.UTYPE (imm, .Regidx rd, .LUI)) = some (imm ++ (encdec_reg_forwards (.Regidx rd) ++
      encdec_uop_forwards .LUI)) := by
  kernel_rfl

/-- **ADDIW**. -/
theorem enc_addiw (imm : BitVec 12) :
    enc (.ADDIW (imm, .Regidx rs1, .Regidx rd)) =
      some (imm ++ (encdec_reg_forwards (.Regidx rs1) ++ (0b000#3 ++ (encdec_reg_forwards (.Regidx rd) ++
        0b0011011#7)))) := by
  kernel_rfl

/-- **FENCE** (every field symbolic: `fm`, `pred`, `succ`, `rs1`, `rd`). -/
theorem enc_fence (fm pred succ : BitVec 4) :
    enc (.FENCE (fm, pred, succ, .Regidx rs1, .Regidx rd)) =
      some (fm ++ (pred ++ (succ ++ (encdec_reg_forwards (.Regidx rs1) ++ (0b000#3 ++
        (encdec_reg_forwards (.Regidx rd) ++ 0b0001111#7)))))) := by
  kernel_rfl

/-- **FENCE.TSO**: `0x8330000F`. -/
theorem enc_fenceTso :
    enc (.FENCE_TSO ()) = some (0b1000#4 ++ (0b0011#4 ++ (0b0011#4 ++ (0b00000#5 ++ (0b000#3 ++
      (0b00000#5 ++ 0b0001111#7)))))) := by
  kernel_rfl

/-- **AMO** (any operation but `AMOCAS`, `.w`/`.d`, `aq`/`rl` symbolic; the arm's guard reads `misa`). -/
theorem enc_amo (op : amoop) (aq rl : Bool) (w : Int) (hop : op ≠ .AMOCAS) (hw : w = 4 ∨ w = 8) :
    enc (.AMO (op, aq, rl, .Regidx rs2, .Regidx rs1, w, .Regidx rd)) =
      some (encdec_amoop_forwards op ++ (bool_bit_forwards aq ++ (bool_bit_forwards rl ++
        (encdec_reg_forwards (.Regidx rs2) ++ (encdec_reg_forwards (.Regidx rs1) ++
          (width_enc_wide_forwards w.toNat ++ (encdec_reg_forwards (.Regidx rd) ++ 0b0101111#7))))))) := by
  rcases hw with rfl | rfl <;> cases op <;> first | exact absurd rfl hop | kernel_rfl

/-- **LR** (`lr.w`/`lr.d`; the arm's guard reads `misa`). -/
theorem enc_lr (aq rl : Bool) (w : Int) (hw : w = 4 ∨ w = 8) :
    enc (.LOADRES (aq, rl, .Regidx rs1, w, .Regidx rd)) =
      some (0b00010#5 ++ (bool_bit_forwards aq ++ (bool_bit_forwards rl ++ (0b00000#5 ++
        (encdec_reg_forwards (.Regidx rs1) ++ (0#1 ++ (width_enc_forwards w.toNat ++
          (encdec_reg_forwards (.Regidx rd) ++ 0b0101111#7)))))))) := by
  rcases hw with rfl | rfl <;> kernel_rfl

/-- **SC** (`sc.w`/`sc.d`; the arm's guard reads `misa`). -/
theorem enc_sc (aq rl : Bool) (w : Int) (hw : w = 4 ∨ w = 8) :
    enc (.STORECON (aq, rl, .Regidx rs2, .Regidx rs1, w, .Regidx rd)) =
      some (0b00011#5 ++ (bool_bit_forwards aq ++ (bool_bit_forwards rl ++ (encdec_reg_forwards (.Regidx rs2) ++
        (encdec_reg_forwards (.Regidx rs1) ++ (0#1 ++ (width_enc_forwards w.toNat ++
          (encdec_reg_forwards (.Regidx rd) ++ 0b0101111#7)))))))) := by
  rcases hw with rfl | rfl <;> kernel_rfl

end arms

/-! ## 3. Helper-unfolded arms in the kit's field shapes (one `bv_decide` each) -/

theorem bool_bit_ofBool (b : Bool) : bool_bit_forwards b = BitVec.ofBool b := by cases b <;> rfl

/-- The helpers of every arm, unfolded (the zero-extension from the model's `regidx` width). -/
macro "enc_unf" : tactic => `(tactic| (simp only [encdec_reg_forwards, zero_extend, Sail.BitVec.zeroExtend,
  Sail.BitVec.extractLsb, bool_bit_ofBool]; bv_decide))

section shapes
variable (rs1 rs2 rd : BitVec 5)

theorem enc_storeU (imm : BitVec 12) (w : Int) (f3 : BitVec 3)
    (hf : @Eq (BitVec 3) (0#1 +++ width_enc_forwards w.toNat) f3) :
    enc (.STORE (imm, .Regidx rs2, .Regidx rs1, w)) =
      some (imm.extractLsb' 5 7 ++ rs2 ++ rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ 35#7) := by
  rw [enc_store, Option.some.injEq]; subst hf; enc_unf

theorem enc_loadU (imm : BitVec 12) (u : Bool) (w : Int) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ (w = 8 ∧ u = false))
    (f3 : BitVec 3) (hf : @Eq (BitVec 3) (bool_bit_forwards u +++ width_enc_forwards w.toNat) f3) :
    enc (.LOAD (imm, .Regidx rs1, .Regidx rd, u, w)) = some (imm ++ rs1 ++ f3 ++ rd ++ 3#7) := by
  rw [enc_load _ _ _ _ _ hw, Option.some.injEq]; subst hf; enc_unf

theorem enc_itypeU (imm : BitVec 12) (op : iop) (f3 : BitVec 3) (hf : encdec_iop_forwards op = f3) :
    enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)) = some (imm ++ rs1 ++ f3 ++ rd ++ 19#7) := by
  rw [enc_itype, Option.some.injEq]; subst hf; enc_unf

/-- The shift's immediate `f6 ++ sh` is the kit's `shImm f6 sh` (SailKAlu.lean), by definition. -/
theorem enc_shiftU (sh : BitVec 6) (op : sop) (f6 : BitVec 6) (f3 : BitVec 3) (h6 : sopHi op = f6)
    (hf : sopF3 op = f3) :
    enc (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op)) = some ((f6 ++ sh) ++ rs1 ++ f3 ++ rd ++ 19#7) := by
  rw [enc_shift, Option.some.injEq]; subst h6 hf; enc_unf

theorem enc_rtypeU (op : rop) (f7 : BitVec 7) (f3 : BitVec 3) (h7 : ropF7 op = f7) (hf : ropF3 op = f3) :
    enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) = some (f7 ++ rs2 ++ rs1 ++ f3 ++ rd ++ 51#7) := by
  rw [enc_rtype, Option.some.injEq]; subst h7 hf; enc_unf

/-- `off` is the halfword offset (the B-type immediate layout: `imm[12|10:5] … imm[4:1|11]`). -/
theorem enc_btypeU (off : BitVec 12) (op : bop) (f3 : BitVec 3) (hf : encdec_bop_forwards op = f3) :
    enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, op)) =
      some ((off.extractLsb' 11 1 ++ off.extractLsb' 4 6) ++ rs2 ++ rs1 ++ f3 ++
        (off.extractLsb' 0 4 ++ off.extractLsb' 10 1) ++ 99#7) := by
  rw [enc_btype _ _ _ _ (by simp only [Sail.BitVec.extractLsb]; bv_decide), Option.some.injEq]; subst hf; enc_unf

/-- `off` is the halfword offset (the J-type immediate layout, any `rd`). -/
theorem enc_jalU (off : BitVec 20) :
    enc (.JAL (off ++ 0#1, .Regidx rd)) =
      some (off.extractLsb' 19 1 ++ off.extractLsb' 0 10 ++ off.extractLsb' 10 1 ++ off.extractLsb' 11 8 ++ rd ++
        111#7) := by
  rw [enc_jal _ _ (by simp only [Sail.BitVec.extractLsb]; bv_decide), Option.some.injEq]; enc_unf

theorem enc_jSelfU : enc (.JAL (0#21, .Regidx 0#5)) = some (0#1 ++ 0#10 ++ 0#1 ++ 0#8 ++ 0#5 ++ 111#7) := by
  rw [enc_jSelf]; rfl

theorem enc_luiU (imm : BitVec 20) : enc (.UTYPE (imm, .Regidx rd, .LUI)) = some (imm ++ rd ++ 55#7) := by
  rw [enc_lui, Option.some.injEq]; simp only [encdec_uop_forwards]; enc_unf

theorem enc_addiwU (imm : BitVec 12) :
    enc (.ADDIW (imm, .Regidx rs1, .Regidx rd)) = some (imm ++ rs1 ++ 0#3 ++ rd ++ 27#7) := by
  rw [enc_addiw, Option.some.injEq]; enc_unf

theorem enc_fenceU (fm pred succ : BitVec 4) :
    enc (.FENCE (fm, pred, succ, .Regidx rs1, .Regidx rd)) = some (fm ++ pred ++ succ ++ rs1 ++ 0#3 ++ rd ++ 15#7) := by
  rw [enc_fence, Option.some.injEq]; enc_unf

theorem enc_fenceTsoU : enc (.FENCE_TSO ()) = some (8#4 ++ 3#4 ++ 3#4 ++ 0#5 ++ 0#3 ++ 0#5 ++ 15#7) := by
  rw [enc_fenceTso]; rfl

theorem enc_amoU (op : amoop) (aq rl : Bool) (w : Int) (hop : op ≠ .AMOCAS) (hw : w = 4 ∨ w = 8) (f5 : BitVec 5)
    (h5 : encdec_amoop_forwards op = f5) (f3 : BitVec 3) (hf : width_enc_wide_forwards w.toNat = f3) :
    enc (.AMO (op, aq, rl, .Regidx rs2, .Regidx rs1, w, .Regidx rd)) =
      some (f5 ++ BitVec.ofBool aq ++ BitVec.ofBool rl ++ rs2 ++ rs1 ++ f3 ++ rd ++ 47#7) := by
  rw [enc_amo _ _ _ _ _ _ _ hop hw, Option.some.injEq]; subst h5 hf; enc_unf

theorem enc_lrU (aq rl : Bool) (w : Int) (hw : w = 4 ∨ w = 8) (f3 : BitVec 3)
    (hf : @Eq (BitVec 3) (0#1 +++ width_enc_forwards w.toNat) f3) :
    enc (.LOADRES (aq, rl, .Regidx rs1, w, .Regidx rd)) =
      some (2#5 ++ BitVec.ofBool aq ++ BitVec.ofBool rl ++ 0#5 ++ rs1 ++ f3 ++ rd ++ 47#7) := by
  rw [enc_lr _ _ _ _ _ hw, Option.some.injEq]; subst hf; enc_unf

theorem enc_scU (aq rl : Bool) (w : Int) (hw : w = 4 ∨ w = 8) (f3 : BitVec 3)
    (hf : @Eq (BitVec 3) (0#1 +++ width_enc_forwards w.toNat) f3) :
    enc (.STORECON (aq, rl, .Regidx rs2, .Regidx rs1, w, .Regidx rd)) =
      some (3#5 ++ BitVec.ofBool aq ++ BitVec.ofBool rl ++ rs2 ++ rs1 ++ f3 ++ rd ++ 47#7) := by
  rw [enc_sc _ _ _ _ _ _ hw, Option.some.injEq]; subst hf; enc_unf

end shapes

/-! ## 4. The field lemmas, in word form (route L), per shape -/

/-! R-shape `a[31:25] b[24:20] c[19:15] d[14:12] e[11:7] op[6:0]` (STORE, RTYPE, BTYPE). -/
section rW
variable {a : BitVec 7} {b c : BitVec 5} {d : BitVec 3} {e : BitVec 5} {op : BitVec 7} {w : BitVec 32}
  (he : @Eq (BitVec 32) (a +++ b +++ c +++ d +++ e +++ op) w)
include he
theorem rW_6_0 : (w.extractLsb 6 0 : BitVec 7) = op := by subst he; bv_decide
theorem rW_11_7 : (w.extractLsb 11 7 : BitVec 5) = e := by subst he; bv_decide
theorem rW_14_12 : (w.extractLsb 14 12 : BitVec 3) = d := by subst he; bv_decide
theorem rW_19_15 : (w.extractLsb 19 15 : BitVec 5) = c := by subst he; bv_decide
theorem rW_24_20 : (w.extractLsb 24 20 : BitVec 5) = b := by subst he; bv_decide
theorem rW_31_25 : (w.extractLsb 31 25 : BitVec 7) = a := by subst he; bv_decide
theorem rW_31_20 : (w.extractLsb 31 20 : BitVec 12) = (a ++ b : BitVec 12) := by subst he; bv_decide
theorem rW_31_12 : (w.extractLsb 31 12 : BitVec 20) = (a ++ b ++ c ++ d : BitVec 20) := by subst he; bv_decide
theorem rW_31_31 : (w.extractLsb 31 31 : BitVec 1) = a.extractLsb' 6 1 := by subst he; bv_decide
theorem rW_25_20 : (w.extractLsb 25 20 : BitVec 6) = (a.extractLsb' 0 1 ++ b : BitVec 6) := by subst he; bv_decide
theorem rW_31_26 : (w.extractLsb 31 26 : BitVec 6) = a.extractLsb' 1 6 := by subst he; bv_decide
theorem rW_7_7 : (w.extractLsb 7 7 : BitVec 1) = e.extractLsb' 0 1 := by subst he; bv_decide
theorem rW_30_25 : (w.extractLsb 30 25 : BitVec 6) = a.extractLsb' 0 6 := by subst he; bv_decide
theorem rW_30_21 : (w.extractLsb 30 21 : BitVec 10) = (a.extractLsb' 0 6 ++ b.extractLsb' 1 4 : BitVec 10) := by
  subst he; bv_decide
theorem rW_20_20 : (w.extractLsb 20 20 : BitVec 1) = b.extractLsb' 0 1 := by subst he; bv_decide
theorem rW_19_12 : (w.extractLsb 19 12 : BitVec 8) = (c ++ d : BitVec 8) := by subst he; bv_decide
theorem rW_14_0 : (w.extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by subst he; bv_decide
theorem rW_11_8 : (w.extractLsb 11 8 : BitVec 4) = e.extractLsb' 1 4 := by subst he; bv_decide
theorem rW_13_12 : (w.extractLsb 13 12 : BitVec 2) = d.extractLsb' 0 2 := by subst he; bv_decide
theorem rW_14_14 : (w.extractLsb 14 14 : BitVec 1) = d.extractLsb' 2 1 := by subst he; bv_decide
theorem rW_19_0 : (w.extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by subst he; bv_decide
theorem rW_11_0 : (w.extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by subst he; bv_decide
theorem rWG_0_2 : (w.extractLsb' 0 2 : BitVec 2) = op.extractLsb' 0 2 := by subst he; bv_decide
theorem rWG_0_7 : (w.extractLsb' 0 7 : BitVec 7) = op := by subst he; bv_decide
theorem rWG_7_5 : (w.extractLsb' 7 5 : BitVec 5) = e := by subst he; bv_decide
theorem rWG_12_3 : (w.extractLsb' 12 3 : BitVec 3) = d := by subst he; bv_decide
theorem rWG_15_5 : (w.extractLsb' 15 5 : BitVec 5) = c := by subst he; bv_decide
theorem rWG_20_5 : (w.extractLsb' 20 5 : BitVec 5) = b := by subst he; bv_decide
theorem rWG_27_5 : (w.extractLsb' 27 5 : BitVec 5) = a.extractLsb' 2 5 := by subst he; bv_decide
end rW

/-! I-shape `imm[31:20] c[19:15] d[14:12] e[11:7] op[6:0]` (LOAD, ITYPE, SHIFTIOP, ADDIW). -/
section iW
variable {imm : BitVec 12} {c : BitVec 5} {d : BitVec 3} {e : BitVec 5} {op : BitVec 7} {w : BitVec 32}
  (he : @Eq (BitVec 32) (imm +++ c +++ d +++ e +++ op) w)
include he
theorem iW_6_0 : (w.extractLsb 6 0 : BitVec 7) = op := by subst he; bv_decide
theorem iW_11_7 : (w.extractLsb 11 7 : BitVec 5) = e := by subst he; bv_decide
theorem iW_14_12 : (w.extractLsb 14 12 : BitVec 3) = d := by subst he; bv_decide
theorem iW_19_15 : (w.extractLsb 19 15 : BitVec 5) = c := by subst he; bv_decide
theorem iW_24_20 : (w.extractLsb 24 20 : BitVec 5) = imm.extractLsb' 0 5 := by subst he; bv_decide
theorem iW_31_25 : (w.extractLsb 31 25 : BitVec 7) = imm.extractLsb' 5 7 := by subst he; bv_decide
theorem iW_31_20 : (w.extractLsb 31 20 : BitVec 12) = imm := by subst he; bv_decide
theorem iW_31_12 : (w.extractLsb 31 12 : BitVec 20) = (imm ++ c ++ d : BitVec 20) := by subst he; bv_decide
theorem iW_31_31 : (w.extractLsb 31 31 : BitVec 1) = imm.extractLsb' 11 1 := by subst he; bv_decide
theorem iW_25_20 : (w.extractLsb 25 20 : BitVec 6) = imm.extractLsb' 0 6 := by subst he; bv_decide
theorem iW_31_26 : (w.extractLsb 31 26 : BitVec 6) = imm.extractLsb' 6 6 := by subst he; bv_decide
theorem iW_7_7 : (w.extractLsb 7 7 : BitVec 1) = e.extractLsb' 0 1 := by subst he; bv_decide
theorem iW_30_25 : (w.extractLsb 30 25 : BitVec 6) = imm.extractLsb' 5 6 := by subst he; bv_decide
theorem iW_30_21 : (w.extractLsb 30 21 : BitVec 10) = imm.extractLsb' 1 10 := by subst he; bv_decide
theorem iW_20_20 : (w.extractLsb 20 20 : BitVec 1) = imm.extractLsb' 0 1 := by subst he; bv_decide
theorem iW_19_12 : (w.extractLsb 19 12 : BitVec 8) = (c ++ d : BitVec 8) := by subst he; bv_decide
theorem iW_14_0 : (w.extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by subst he; bv_decide
theorem iW_11_8 : (w.extractLsb 11 8 : BitVec 4) = e.extractLsb' 1 4 := by subst he; bv_decide
theorem iW_11_0 : (w.extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by subst he; bv_decide
theorem iW_13_12 : (w.extractLsb 13 12 : BitVec 2) = d.extractLsb' 0 2 := by subst he; bv_decide
theorem iW_14_14 : (w.extractLsb 14 14 : BitVec 1) = d.extractLsb' 2 1 := by subst he; bv_decide
theorem iW_19_0 : (w.extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by subst he; bv_decide
theorem iWG_0_2 : (w.extractLsb' 0 2 : BitVec 2) = op.extractLsb' 0 2 := by subst he; bv_decide
theorem iWG_0_7 : (w.extractLsb' 0 7 : BitVec 7) = op := by subst he; bv_decide
theorem iWG_7_5 : (w.extractLsb' 7 5 : BitVec 5) = e := by subst he; bv_decide
theorem iWG_12_3 : (w.extractLsb' 12 3 : BitVec 3) = d := by subst he; bv_decide
theorem iWG_15_5 : (w.extractLsb' 15 5 : BitVec 5) = c := by subst he; bv_decide
theorem iWG_20_5 : (w.extractLsb' 20 5 : BitVec 5) = imm.extractLsb' 0 5 := by subst he; bv_decide
theorem iWG_27_5 : (w.extractLsb' 27 5 : BitVec 5) = imm.extractLsb' 7 5 := by subst he; bv_decide
end iW

/-! J-shape `p[31] q[30:21] r[20] s[19:12] e[11:7] op[6:0]` (JAL). -/
section jW
variable {p : BitVec 1} {q : BitVec 10} {r : BitVec 1} {s : BitVec 8} {e : BitVec 5} {op : BitVec 7}
  {w : BitVec 32} (he : @Eq (BitVec 32) (p +++ q +++ r +++ s +++ e +++ op) w)
include he
theorem jW_6_0 : (w.extractLsb 6 0 : BitVec 7) = op := by subst he; bv_decide
theorem jW_11_7 : (w.extractLsb 11 7 : BitVec 5) = e := by subst he; bv_decide
theorem jW_31_31 : (w.extractLsb 31 31 : BitVec 1) = p := by subst he; bv_decide
theorem jW_30_21 : (w.extractLsb 30 21 : BitVec 10) = q := by subst he; bv_decide
theorem jW_20_20 : (w.extractLsb 20 20 : BitVec 1) = r := by subst he; bv_decide
theorem jW_19_12 : (w.extractLsb 19 12 : BitVec 8) = s := by subst he; bv_decide
theorem jW_31_12 : (w.extractLsb 31 12 : BitVec 20) = (p ++ q ++ r ++ s : BitVec 20) := by subst he; bv_decide
theorem jW_19_15 : (w.extractLsb 19 15 : BitVec 5) = s.extractLsb' 3 5 := by subst he; bv_decide
theorem jW_24_20 : (w.extractLsb 24 20 : BitVec 5) = (q.extractLsb' 0 4 ++ r : BitVec 5) := by subst he; bv_decide
theorem jW_14_12 : (w.extractLsb 14 12 : BitVec 3) = s.extractLsb' 0 3 := by subst he; bv_decide
theorem jW_31_25 : (w.extractLsb 31 25 : BitVec 7) = (p ++ q.extractLsb' 4 6 : BitVec 7) := by subst he; bv_decide
theorem jW_31_20 : (w.extractLsb 31 20 : BitVec 12) = (p ++ q ++ r : BitVec 12) := by subst he; bv_decide
theorem jW_14_0 : (w.extractLsb 14 0 : BitVec 15) = (s.extractLsb' 0 3 ++ e ++ op : BitVec 15) := by
  subst he; bv_decide
theorem jW_11_0 : (w.extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by subst he; bv_decide
theorem jW_19_0 : (w.extractLsb 19 0 : BitVec 20) = (s ++ e ++ op : BitVec 20) := by subst he; bv_decide
theorem jWG_0_2 : (w.extractLsb' 0 2 : BitVec 2) = op.extractLsb' 0 2 := by subst he; bv_decide
theorem jWG_0_7 : (w.extractLsb' 0 7 : BitVec 7) = op := by subst he; bv_decide
theorem jWG_7_5 : (w.extractLsb' 7 5 : BitVec 5) = e := by subst he; bv_decide
theorem jWG_12_3 : (w.extractLsb' 12 3 : BitVec 3) = s.extractLsb' 0 3 := by subst he; bv_decide
end jW

/-! U-shape `u[31:12] e[11:7] op[6:0]` (LUI). -/
section uW
variable {u : BitVec 20} {e : BitVec 5} {op : BitVec 7} {w : BitVec 32} (he : @Eq (BitVec 32) (u +++ e +++ op) w)
include he
theorem uW_6_0 : (w.extractLsb 6 0 : BitVec 7) = op := by subst he; bv_decide
theorem uW_11_7 : (w.extractLsb 11 7 : BitVec 5) = e := by subst he; bv_decide
theorem uW_31_12 : (w.extractLsb 31 12 : BitVec 20) = u := by subst he; bv_decide
theorem uW_14_12 : (w.extractLsb 14 12 : BitVec 3) = u.extractLsb' 0 3 := by subst he; bv_decide
theorem uW_19_15 : (w.extractLsb 19 15 : BitVec 5) = u.extractLsb' 3 5 := by subst he; bv_decide
theorem uW_24_20 : (w.extractLsb 24 20 : BitVec 5) = u.extractLsb' 8 5 := by subst he; bv_decide
theorem uW_31_25 : (w.extractLsb 31 25 : BitVec 7) = u.extractLsb' 13 7 := by subst he; bv_decide
theorem uW_31_20 : (w.extractLsb 31 20 : BitVec 12) = u.extractLsb' 8 12 := by subst he; bv_decide
theorem uW_14_0 : (w.extractLsb 14 0 : BitVec 15) = (u.extractLsb' 0 3 ++ e ++ op : BitVec 15) := by
  subst he; bv_decide
theorem uW_19_0 : (w.extractLsb 19 0 : BitVec 20) = (u.extractLsb' 0 8 ++ e ++ op : BitVec 20) := by
  subst he; bv_decide
theorem uW_11_0 : (w.extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by subst he; bv_decide
theorem uWG_0_2 : (w.extractLsb' 0 2 : BitVec 2) = op.extractLsb' 0 2 := by subst he; bv_decide
theorem uWG_0_7 : (w.extractLsb' 0 7 : BitVec 7) = op := by subst he; bv_decide
theorem uWG_7_5 : (w.extractLsb' 7 5 : BitVec 5) = e := by subst he; bv_decide
end uW

/-! F-shape `fm[31:28] p[27:24] s[23:20] c[19:15] d[14:12] e[11:7] op[6:0]` (FENCE, FENCE.TSO). -/
section fW
variable {fm p s : BitVec 4} {c : BitVec 5} {d : BitVec 3} {e : BitVec 5} {op : BitVec 7} {w : BitVec 32}
  (he : @Eq (BitVec 32) (fm +++ p +++ s +++ c +++ d +++ e +++ op) w)
include he
theorem fW_6_0 : (w.extractLsb 6 0 : BitVec 7) = op := by subst he; bv_decide
theorem fW_11_7 : (w.extractLsb 11 7 : BitVec 5) = e := by subst he; bv_decide
theorem fW_14_12 : (w.extractLsb 14 12 : BitVec 3) = d := by subst he; bv_decide
theorem fW_19_15 : (w.extractLsb 19 15 : BitVec 5) = c := by subst he; bv_decide
theorem fW_23_20 : (w.extractLsb 23 20 : BitVec 4) = s := by subst he; bv_decide
theorem fW_27_24 : (w.extractLsb 27 24 : BitVec 4) = p := by subst he; bv_decide
theorem fW_31_28 : (w.extractLsb 31 28 : BitVec 4) = fm := by subst he; bv_decide
theorem fW_24_20 : (w.extractLsb 24 20 : BitVec 5) = (p.extractLsb' 0 1 ++ s : BitVec 5) := by subst he; bv_decide
theorem fW_31_25 : (w.extractLsb 31 25 : BitVec 7) = (fm ++ p.extractLsb' 1 3 : BitVec 7) := by subst he; bv_decide
theorem fW_31_20 : (w.extractLsb 31 20 : BitVec 12) = (fm ++ p ++ s : BitVec 12) := by subst he; bv_decide
theorem fW_31_12 : (w.extractLsb 31 12 : BitVec 20) = (fm ++ p ++ s ++ c ++ d : BitVec 20) := by subst he; bv_decide
theorem fW_14_0 : (w.extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by subst he; bv_decide
theorem fW_11_0 : (w.extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by subst he; bv_decide
theorem fW_19_0 : (w.extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by subst he; bv_decide
theorem fWG_0_2 : (w.extractLsb' 0 2 : BitVec 2) = op.extractLsb' 0 2 := by subst he; bv_decide
theorem fWG_0_7 : (w.extractLsb' 0 7 : BitVec 7) = op := by subst he; bv_decide
theorem fWG_12_3 : (w.extractLsb' 12 3 : BitVec 3) = d := by subst he; bv_decide
/-- The decoder's exact FENCE.TSO word test (InstsEnd.lean ≈1596), for a fence with `fm ≠ 8`. -/
theorem fW_tso (hfm : fm ≠ 8#4) : (w == 0x8330000F#32) = false := by
  subst he; simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply hfm; bv_decide
end fW

/-! A-shape `f5[31:27] q[26] r[25] b[24:20] c[19:15] d[14:12] e[11:7] op[6:0]` (AMO, LR, SC): the R ranges plus
the six of the arms between STORE and STORECON. -/
section aW
variable {f5 : BitVec 5} {q r : BitVec 1} {b c : BitVec 5} {d : BitVec 3} {e : BitVec 5} {op : BitVec 7}
  {w : BitVec 32} (he : @Eq (BitVec 32) (f5 +++ q +++ r +++ b +++ c +++ d +++ e +++ op) w)
include he
theorem aW_6_0 : (w.extractLsb 6 0 : BitVec 7) = op := by subst he; bv_decide
theorem aW_11_7 : (w.extractLsb 11 7 : BitVec 5) = e := by subst he; bv_decide
theorem aW_14_12 : (w.extractLsb 14 12 : BitVec 3) = d := by subst he; bv_decide
theorem aW_19_15 : (w.extractLsb 19 15 : BitVec 5) = c := by subst he; bv_decide
theorem aW_24_20 : (w.extractLsb 24 20 : BitVec 5) = b := by subst he; bv_decide
theorem aW_25_25 : (w.extractLsb 25 25 : BitVec 1) = r := by subst he; bv_decide
theorem aW_26_26 : (w.extractLsb 26 26 : BitVec 1) = q := by subst he; bv_decide
theorem aW_31_27 : (w.extractLsb 31 27 : BitVec 5) = f5 := by subst he; bv_decide
theorem aW_31_25 : (w.extractLsb 31 25 : BitVec 7) = (f5 ++ q ++ r : BitVec 7) := by subst he; bv_decide
theorem aW_31_20 : (w.extractLsb 31 20 : BitVec 12) = (f5 ++ q ++ r ++ b : BitVec 12) := by subst he; bv_decide
theorem aW_31_12 : (w.extractLsb 31 12 : BitVec 20) = (f5 ++ q ++ r ++ b ++ c ++ d : BitVec 20) := by
  subst he; bv_decide
theorem aW_31_31 : (w.extractLsb 31 31 : BitVec 1) = f5.extractLsb' 4 1 := by subst he; bv_decide
theorem aW_31_28 : (w.extractLsb 31 28 : BitVec 4) = f5.extractLsb' 1 4 := by subst he; bv_decide
theorem aW_27_24 :
    (w.extractLsb 27 24 : BitVec 4) = (f5.extractLsb' 0 1 ++ q ++ r ++ b.extractLsb' 4 1 : BitVec 4) := by
  subst he; bv_decide
theorem aW_23_20 : (w.extractLsb 23 20 : BitVec 4) = b.extractLsb' 0 4 := by subst he; bv_decide
theorem aW_25_20 : (w.extractLsb 25 20 : BitVec 6) = (r ++ b : BitVec 6) := by subst he; bv_decide
theorem aW_31_26 : (w.extractLsb 31 26 : BitVec 6) = (f5 ++ q : BitVec 6) := by subst he; bv_decide
theorem aW_7_7 : (w.extractLsb 7 7 : BitVec 1) = e.extractLsb' 0 1 := by subst he; bv_decide
theorem aW_30_25 : (w.extractLsb 30 25 : BitVec 6) = (f5.extractLsb' 0 4 ++ q ++ r : BitVec 6) := by subst he; bv_decide
theorem aW_30_21 :
    (w.extractLsb 30 21 : BitVec 10) = (f5.extractLsb' 0 4 ++ q ++ r ++ b.extractLsb' 1 4 : BitVec 10) := by
  subst he; bv_decide
theorem aW_20_20 : (w.extractLsb 20 20 : BitVec 1) = b.extractLsb' 0 1 := by subst he; bv_decide
theorem aW_19_12 : (w.extractLsb 19 12 : BitVec 8) = (c ++ d : BitVec 8) := by subst he; bv_decide
theorem aW_14_0 : (w.extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by subst he; bv_decide
theorem aW_11_8 : (w.extractLsb 11 8 : BitVec 4) = e.extractLsb' 1 4 := by subst he; bv_decide
theorem aW_13_12 : (w.extractLsb 13 12 : BitVec 2) = d.extractLsb' 0 2 := by subst he; bv_decide
theorem aW_14_14 : (w.extractLsb 14 14 : BitVec 1) = d.extractLsb' 2 1 := by subst he; bv_decide
theorem aW_19_0 : (w.extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by subst he; bv_decide
theorem aW_11_0 : (w.extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by subst he; bv_decide
theorem aWG_0_2 : (w.extractLsb' 0 2 : BitVec 2) = op.extractLsb' 0 2 := by subst he; bv_decide
theorem aWG_0_7 : (w.extractLsb' 0 7 : BitVec 7) = op := by subst he; bv_decide
theorem aWG_7_5 : (w.extractLsb' 7 5 : BitVec 5) = e := by subst he; bv_decide
theorem aWG_12_3 : (w.extractLsb' 12 3 : BitVec 3) = d := by subst he; bv_decide
theorem aWG_15_5 : (w.extractLsb' 15 5 : BitVec 5) = c := by subst he; bv_decide
theorem aWG_20_5 : (w.extractLsb' 20 5 : BitVec 5) = b := by subst he; bv_decide
theorem aWG_27_5 : (w.extractLsb' 27 5 : BitVec 5) = f5 := by subst he; bv_decide
/-- The decoder's exact FENCE.TSO word test (InstsEnd.lean ≈1596), for a non-MISC-MEM opcode. -/
theorem aW_tso (hop : op ≠ 15#7) : (w == 0x8330000F#32) = false := by
  subst he; simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply hop; bv_decide
end aW

end Weak.Prom.Prog
