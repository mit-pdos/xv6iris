/-
Weak/Prom: **THE PER-FORM DISPATCH of the class lemmas** (plan item 3; U-final §8 items 1, 17).

A form of the model's instruction (`STORE`, `LOAD`, `ITYPE`, `SHIFTIOP`, `RTYPE`, `BTYPE`) has one class lemma per
width or operation (SailK*.lean).  Each form is split here ONCE, at the instruction's own fields (`store_classP`,
`load_classP`, `itype_classP`, `shift_classP`, `rtype_classP`, `btype_classP`), concluding the form's statement with
the written value or branch condition as a function of the operation (`iVal`, `sVal`, `rVal`, `bCond`: the class
lemmas' `execute_*` arms) — no new semantics.  (The exclusive forms are split in their modules: `amo_classP`,
`lr_classP`, `sc_classP`.)  Clients: THE dispatch `Cor.kstepU` (CplStep.lean) and the logic's leaves (SailLLeaf), so a
row's cone holds only the classes its harts use.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKAll

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ dsrcsOfNums)
open Weak.Prom.Prog (enc)

/-! ## 1. The values (the class lemmas' `execute_*` expressions) -/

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

theorem even13 {imm : BitVec 13} (h : imm.getLsbD 0 = false) : imm = imm.extractLsb' 1 12 ++ 0#1 := by
  bv_decide

theorem even21 {imm : BitVec 21} (h : imm.getLsbD 0 = false) : imm = imm.extractLsb' 1 20 ++ 0#1 := by
  bv_decide

/-! ## 2. The per-form dispatch: each form split by width or operation once -/

/-- **EVERY STORE CLASS** (`sb`, `sh`, `sw`, `sd`; SailKSt/SailKSd/SailKWid) at its encoding. -/
theorem store_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5} {n : Int} {w : BitVec 32} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, n)) = some w) (hp : KPre F mt f w)
    (ha : KAddr (memA f imm rs1) n.toNat) : KStoreP P F mt tick la f w n.toNat imm rs2 rs1 := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact sb_classP P F mt tick la f he hp ha
  · exact sh_classP P F mt tick la f he hp ha
  · exact sw_classP P F mt tick la f he hp ha
  · exact sd_classP P F mt tick la f he hp ha

/-- **EVERY LOAD CLASS** (`lb`, `lh`, `lw`, `ld`, `lbu`, `lhu`, `lwu`; SailKLd/SailKWid) at its encoding: `rd` gets
the `n` answered bytes, sign-extended unless `u`. -/
theorem load_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5} {u : Bool} {n : Int} {w : BitVec 32}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 8 ∧ u = false))
    (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, u, n)) = some w) (hp : KPre F mt f w)
    (ha : KAddr (memA f imm rs1) n.toNat) : KLoadP P F mt tick la f w n.toNat (!u) imm rs1 rd := by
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

/-- **EVERY OP-IMM CLASS** (`addi`, `slti`, `sltiu`, `xori`, `ori`, `andi`; SailKAlu/SailKOri): `rd` gets `iVal`. -/
theorem itype_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5} {op : iop} {w : BitVec 32}
    (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (iVal op (uxaXget f rs1) imm) := by
  cases op
  · exact addi_classP P F mt tick la f he hp
  · exact slti_classP P F mt tick la f he hp
  · exact sltiu_classP P F mt tick la f he hp
  · exact xori_classP P F mt tick la f he hp
  · exact ori_classP P F mt tick la f he hp
  · exact andi_classP P F mt tick la f he hp

/-- **EVERY SHIFT-IMMEDIATE CLASS** (`slli`, `srli`, `srai`; SailKAlu): `rd` gets `sVal`. -/
theorem shift_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {sh : BitVec 6} {rs1 rd : BitVec 5} {op : sop} {w : BitVec 32}
    (he : enc (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op)) = some w) (hp : KPre F mt f w) :
    KAluIP P F mt tick la f w rs1 rd (sVal op (uxaXget f rs1) sh) := by
  cases op
  · exact slli_classP P F mt tick la f he hp
  · exact srli_classP P F mt tick la f he hp
  · exact srai_classP P F mt tick la f he hp

/-- **EVERY OP CLASS** (`add` … `and`; SailKAluR): `rd` gets `rVal`. -/
theorem rtype_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {rs2 rs1 rd : BitVec 5} {op : rop} {w : BitVec 32}
    (he : enc (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) = some w) (hp : KPre F mt f w) :
    KAluRP P F mt tick la f w rs2 rs1 rd (rVal op (uxaXget f rs1) (uxaXget f rs2)) := by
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

/-- **EVERY BRANCH CLASS** (`beq` … `bgeu`; SailKBr) at its encoding: taken iff `bCond`. -/
theorem btype_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {off : BitVec 12} {rs2 rs1 : BitVec 5} {op : bop} {w : BitVec 32}
    (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, op)) = some w) (hp : KPre F mt f w) :
    KBrP P F mt tick la f w rs2 rs1 off (bCond op (uxaXget f rs1) (uxaXget f rs2)) := by
  cases op
  · exact beq_classP P F mt tick la f he hp
  · exact bne_classP P F mt tick la f he hp
  · exact blt_classP P F mt tick la f he hp
  · exact bge_classP P F mt tick la f he hp
  · exact bltu_classP P F mt tick la f he hp
  · exact bgeu_classP P F mt tick la f he hp

end Weak.Prom.SailK
