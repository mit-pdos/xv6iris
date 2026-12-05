/-
Weak/Prom: **THE PER-INSTRUCTION STEP `KStepI`** (plan of record rev 2 §1.2 "Program cover", §2 lane A1b).

`KStepI P F mt tick la f i w` dispatches on the MODEL'S OWN instruction `i` (the constructor and its operation):
each arm IS the conclusion of that class's lemma at platform `P` (`<class>_classP`, SailK*.lean) — no new semantics.
`KSide f i` is the class lemma's side condition beyond `enc i = some w` and `KPre` (an access's `KAddr`, a width the
kit covers, an even branch/jump offset, `jal`'s `x0` destination, a FENCE's encoding fields and the `pause`
exclusion), and `False` outside the kit's classes.  `kstepI_sound` is the dispatch of the class lemmas; its one
client is the uniform step `kstepU` (CplStep.lean), from which the scope cover `covS` (CplScope.lean) is built one
instruction at a time.  (The per-row program covers that also used it were deleted with `NoErrF`: item 1.)
Not in the dispatch: the exclusive classes (LR, SC, AMO: lanes A2–A4), FENCE.TSO (A6), `pause`, `jal` with a link
register, `auipc`, `jalr`, the W-forms other than `addiw`, CSR, M-extension and compressed instructions.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAll

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ dsrcsOfNums)
open Weak.Prom.Prog (enc)

/-- The value an OP-IMM instruction writes (the class lemmas' `execute_ITYPE` expressions). -/
def iVal (op : iop) (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  match op with
  | .ADDI => x + sign_extend (m := 64) imm
  | .SLTI => zero_extend (m := 64) (bool_to_bit (zopz0zI_s x (sign_extend (m := 64) imm)))
  | .SLTIU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u x (sign_extend (m := 64) imm)))
  | .XORI => x ^^^ sign_extend (m := 64) imm
  | .ORI => x ||| sign_extend (m := 64) imm
  | .ANDI => x &&& sign_extend (m := 64) imm

/-- The value a shift-immediate instruction writes (`execute_SHIFTIOP`). -/
def sVal (op : sop) (x : BitVec 64) (sh : BitVec 6) : BitVec 64 :=
  match op with
  | .SLLI => Sail.shift_bits_left x (Sail.BitVec.extractLsb sh 5 0)
  | .SRLI => Sail.shift_bits_right x (Sail.BitVec.extractLsb sh 5 0)
  | .SRAI => shift_bits_right_arith x (Sail.BitVec.extractLsb sh 5 0)

/-- The value an OP instruction writes (`execute_RTYPE`). -/
def rVal (op : rop) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .ADD => x + y
  | .SUB => x - y
  | .SLL => Sail.shift_bits_left x (Sail.BitVec.extractLsb y 5 0)
  | .SLT => zero_extend (m := 64) (bool_to_bit (zopz0zI_s x y))
  | .SLTU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y))
  | .XOR => x ^^^ y
  | .SRL => Sail.shift_bits_right x (Sail.BitVec.extractLsb y 5 0)
  | .SRA => shift_bits_right_arith x (Sail.BitVec.extractLsb y 5 0)
  | .OR => x ||| y
  | .AND => x &&& y

/-- Whether a branch is taken (`execute_BTYPE`). -/
def bCond (op : bop) (x y : BitVec 64) : Bool :=
  match op with
  | .BEQ => x == y
  | .BNE => x != y
  | .BLT => zopz0zI_s x y
  | .BGE => zopz0zKzJ_s x y
  | .BLTU => zopz0zI_u x y
  | .BGEU => zopz0zKzJ_u x y

/-- **THE SIDE CONDITION** of an instruction's class lemma (beyond `enc i = some w` and `KPre`); `False` outside the
classes `kstepI_sound` dispatches. -/
def KSide (f : RegFile) : instruction → Prop
  | .STORE (imm, .Regidx _, .Regidx rs1, n) =>
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ KAddr (memA f imm rs1) n.toNat
  | .LOAD (imm, .Regidx rs1, .Regidx _, u, n) =>
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 8 ∧ u = false)) ∧ KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) n.toNat
  | .ITYPE _ => True
  | .SHIFTIOP _ => True
  | .RTYPE _ => True
  | .BTYPE (imm, _, _, _) => imm.getLsbD 0 = false
  | .JAL (imm, .Regidx rd) => rd = 0 ∧ imm.getLsbD 0 = false
  | .UTYPE (_, _, op) => op = .LUI
  | .ADDIW _ => True
  | .FENCE (fm, pred, succ, .Regidx rs1, .Regidx rd) => fm = 0 ∧ rs1 = 0 ∧ rd = 0 ∧ (pred ≠ 1#4 ∨ succ ≠ 0#4)
  | _ => False

/-- **`KStepI`** (plan rev 2 §1.2): by the constructor, the class conclusion of the instruction's class lemma at
platform `P`. -/
def KStepI (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) :
    instruction → BitVec 32 → Prop
  | .STORE (imm, .Regidx rs2, .Regidx rs1, n), w => KStoreP P F mt tick la f w n.toNat imm rs2 rs1
  | .LOAD (imm, .Regidx rs1, .Regidx rd, u, n), w => KLoadP P F mt tick la f w n.toNat (!u) imm rs1 rd
  | .ITYPE (imm, .Regidx rs1, .Regidx rd, op), w => KAluIP P F mt tick la f w rs1 rd (iVal op (uxaXget f rs1) imm)
  | .SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op), w =>
      KAluIP P F mt tick la f w rs1 rd (sVal op (uxaXget f rs1) sh)
  | .RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op), w =>
      KAluRP P F mt tick la f w rs2 rs1 rd (rVal op (uxaXget f rs1) (uxaXget f rs2))
  | .BTYPE (imm, .Regidx rs2, .Regidx rs1, op), w =>
      KBrP P F mt tick la f w rs2 rs1 (imm.extractLsb' 1 12) (bCond op (uxaXget f rs1) (uxaXget f rs2))
  | .JAL (imm, _), w => KStepP P F mt tick la f w (jalTm (f .PC) w) (jTgt (f .PC) (imm.extractLsb' 1 20)) f
  | .UTYPE (imm, .Regidx rd, _), w => KStepP P F mt tick la f w (aluTm (f .PC) w rd (dsrcsOfNums [])) (f .PC + 4)
      (wrX f rd (sign_extend (m := 64) (imm ++ 0x000#12)))
  | .ADDIW (imm, .Regidx rs1, .Regidx rd), w => KAluIP P F mt tick la f w rs1 rd
      (sign_extend (m := 64) (Sail.BitVec.extractLsb (uxaXget f rs1 + sign_extend (m := 64) imm) 31 0))
  | .FENCE (_, pred, succ, _, _), w => KStepP P F mt tick la f w (fenceTm (f .PC) w pred succ) (f .PC + 4) f
  | _, _ => False

theorem even13 {imm : BitVec 13} (h : imm.getLsbD 0 = false) : imm = imm.extractLsb' 1 12 ++ 0#1 := by
  bv_decide

theorem even21 {imm : BitVec 21} (h : imm.getLsbD 0 = false) : imm = imm.extractLsb' 1 20 ++ 0#1 := by
  bv_decide

/-- **`kstepI_sound`** (plan rev 2 §1.2): the class lemmas, dispatched on the instruction. -/
theorem kstepI_sound (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {i : instruction} {w : BitVec 32} (he : enc i = some w) (hp : KPre F mt f w) (hs : KSide f i) :
    KStepI P F mt tick la f i w := by
  cases i with
  | STORE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
    obtain ⟨hn, ha⟩ := hs
    rcases hn with rfl | rfl | rfl | rfl
    · exact sb_classP P F mt tick la f he hp ha
    · exact sh_classP P F mt tick la f he hp ha
    · exact sw_classP P F mt tick la f he hp ha
    · exact sd_classP P F mt tick la f he hp ha
  | LOAD x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
    obtain ⟨hn, ha⟩ := hs
    rcases hn with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · cases u
      · exact lb_classP P F mt tick la f he hp ha
      · exact lbu_classP P F mt tick la f he hp ha
    · cases u
      · exact lh_classP P F mt tick la f he hp ha
      · exact lhu_classP P F mt tick la f he hp ha
    · cases u
      · exact lw_classP P F mt tick la f he hp ha
      · exact lwu_classP P F mt tick la f he hp ha
    · exact ld_classP P F mt tick la f he hp ha
  | ITYPE x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    cases op
    · exact addi_classP P F mt tick la f he hp
    · exact slti_classP P F mt tick la f he hp
    · exact sltiu_classP P F mt tick la f he hp
    · exact xori_classP P F mt tick la f he hp
    · exact ori_classP P F mt tick la f he hp
    · exact andi_classP P F mt tick la f he hp
  | SHIFTIOP x =>
    obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    cases op
    · exact slli_classP P F mt tick la f he hp
    · exact srli_classP P F mt tick la f he hp
    · exact srai_classP P F mt tick la f he hp
  | RTYPE x =>
    obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    cases op
    · exact add_classP P F mt tick la f he hp
    · exact sub_classP P F mt tick la f he hp
    · exact sll_classP P F mt tick la f he hp
    · exact slt_classP P F mt tick la f he hp
    · exact sltu_classP P F mt tick la f he hp
    · exact xor_classP P F mt tick la f he hp
    · exact srl_classP P F mt tick la f he hp
    · exact sra_classP P F mt tick la f he hp
    · exact or_classP P F mt tick la f he hp
    · exact and_classP P F mt tick la f he hp
  | BTYPE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
    have hb : imm.getLsbD 0 = false := hs
    rw [even13 hb] at he
    cases op
    · exact beq_classP P F mt tick la f he hp
    · exact bne_classP P F mt tick la f he hp
    · exact blt_classP P F mt tick la f he hp
    · exact bge_classP P F mt tick la f he hp
    · exact bltu_classP P F mt tick la f he hp
    · exact bgeu_classP P F mt tick la f he hp
  | JAL x =>
    obtain ⟨imm, ⟨rd⟩⟩ := x
    obtain ⟨hrd, hb⟩ := hs
    subst hrd
    rw [even21 hb] at he
    exact jal_classP P F mt tick la f he hp
  | UTYPE x =>
    obtain ⟨imm, ⟨rd⟩, op⟩ := x
    have hop : op = .LUI := hs
    subst hop
    exact lui_classP P F mt tick la f he hp
  | ADDIW x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := x
    exact addiw_classP P F mt tick la f he hp
  | FENCE x =>
    obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
    obtain ⟨hfm, hr1, hrd, hnp⟩ := hs
    subst hfm hr1 hrd
    exact fence_classP P F mt tick la f he hnp hp
  | _ => exact False.elim hs

end Weak.Prom.SailK
