/-
Weak/Prom: **S-2, THE LEAF RULES over Sail** (plan `S2_plan.md` rev 3, P3: "Leaf rules lw/ld, sw/sd, fence, beq/bne,
jal, addi from `wp_walk` + `KStep`"; plan of record rev 2 §1.6, lane D0a: `wp_load`/`store`/`alu`/`br`/`jal`/`fence`
over the model's own instructions through the encoder).
§1 every BASE CLASS over `enc i = some w`, one lemma per instruction FORM, dispatching to the kit's class lemmas:
`load_class` (every width, `LdW`), `store_class`, `alu_class` (`AluC`: OP-IMM, shift-immediate, OP, `lui`, `addiw`;
values `itypeV`/`shiftV`/`rtypeV`, the `execute_*` arms as the class lemmas state them), `br_class` (`btypeC`).
§2 the leaves, each a generic shape of SailLRules.lean (`wp_Kst`, `wp_Kld`, `wp_Kq`) at a class lemma: `wp_load`,
`wp_store`, `wp_alu`, `wp_btype`, `wp_fence` (`fence_class`), `wp_jal` (`jal_class`; the end idiom `j .` is
SailLView's `wp_spin`/`wp_spinP`), and the fixed instances the examples use (`wp_sw`, `wp_sd`, `wp_lw`, `wp_ld`,
`wp_addi`, `wp_br` over `KBr`).  Premises: `enc i = some w` and the class lemma's own (`KPre`, `KAddr` for loads and
stores, the width, `fence`'s not-`pause`), and a clean boundary; the obligation (memory classes only) is `R` of the
new memory entry.  Rules are symbolic in the registers (`rd rs1 rs2 : BitVec 5`, plan: no 32-way split).
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates, [OWN.P25]).
-/
import Weak.Prom.SailLRules
import Weak.Prom.SailKSt
import Weak.Prom.SailKSd
import Weak.Prom.SailKFence
import Weak.Prom.SailKJal
import Weak.Prom.SailKLd
import Weak.Prom.SailKBr
import Weak.Prom.SailKAlu
import Weak.Prom.SailKWid
import Weak.Prom.SailKAluR
import Weak.Prom.SailKOri
import Weak.Prom.SailKLui

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum dsrcsOfNums)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Weak.Prom.HL (bndClean)
open Weak.Prom.SailS0 (Tm LAns fetchTm wordOf)
open Weak.Prom.SailS0b (ixL wrX)
open Weak.Prom.Prog (enc)
open Weak.Prom.SailK (KStep KPre KAddr KLoad KStore KAluI KBr memA stTm stBytes ldTm ldVal fenceTm fenceLs
  fenceLs_fence jTgt jalTm bTgt brTm aluTm sw_class sd_class sb_class sh_class lw_class ld_class lb_class lh_class
  lbu_class lhu_class lwu_class fence_class jal_class addi_class slti_class sltiu_class xori_class ori_class andi_class
  slli_class srli_class srai_class add_class sub_class sll_class slt_class sltu_class xor_class srl_class sra_class
  or_class and_class lui_class addiw_class beq_class bne_class blt_class bge_class bltu_class bgeu_class)
open Sail (shift_bits_left shift_bits_right)
open LeanRV64D.Functions (sign_extend bool_to_bit zopz0zI_s zopz0zI_u zopz0zKzJ_s zopz0zKzJ_u shift_bits_right_arith)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Every base class over the encoder: the widths, the ALU and branch operations -/

/-- The load widths of RV64 (`lb`/`lh`/`lw` signed or not, `ld`; `u` is the model's "unsigned" flag). -/
abbrev LdW (u : Bool) (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 8 ∧ u = false)

/-- **EVERY LOAD CLASS** (`lb`, `lh`, `lw`, `ld`, `lbu`, `lhu`, `lwu`; SailKLd/SailKWid) at its encoding. -/
theorem load_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {imm : BitVec 12} {rs1 rd : BitVec 5}
    {u : Bool} {n : Nat} {w : BitVec 32} (hn : LdW u n)
    (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, u, n)) = some w) (hp : KPre F mt f w)
    (ha : KAddr (memA f imm rs1) n) : KLoad F mt tick la f w n (!u) imm rs1 rd := by
  cases u <;> rcases hn with rfl | rfl | rfl | ⟨rfl, ⟨⟩⟩
  · exact lb_class _ _ _ _ _ he hp ha
  · exact lh_class _ _ _ _ _ he hp ha
  · exact lw_class _ _ _ _ _ he hp ha
  · exact ld_class _ _ _ _ _ he hp ha
  · exact lbu_class _ _ _ _ _ he hp ha
  · exact lhu_class _ _ _ _ _ he hp ha
  · exact lwu_class _ _ _ _ _ he hp ha

/-- **EVERY STORE CLASS** (`sb`, `sh`, `sw`, `sd`; SailKSt/SailKSd/SailKWid) at its encoding. -/
theorem store_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {n : Nat} {w : BitVec 32} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, n)) = some w) (hp : KPre F mt f w)
    (ha : KAddr (memA f imm rs1) n) : KStore F mt tick la f w n imm rs2 rs1 := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact sb_class _ _ _ _ _ he hp ha
  · exact sh_class _ _ _ _ _ he hp ha
  · exact sw_class _ _ _ _ _ he hp ha
  · exact sd_class _ _ _ _ _ he hp ha

/-- The value an OP-IMM writes (`execute_ITYPE`'s arm, as the class lemmas SailKAlu/SailKOri state it). -/
def itypeV (op : iop) (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  match op with
  | .ADDI => x + sign_extend (m := 64) imm
  | .SLTI => zero_extend (m := 64) (bool_to_bit (zopz0zI_s x (sign_extend (m := 64) imm)))
  | .SLTIU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u x (sign_extend (m := 64) imm)))
  | .XORI => x ^^^ sign_extend (m := 64) imm | .ORI => x ||| sign_extend (m := 64) imm
  | .ANDI => x &&& sign_extend (m := 64) imm

/-- The value a shift-immediate writes (`execute_SHIFTIOP`'s arm, SailKAlu). -/
def shiftV (op : sop) (x : BitVec 64) (sh : BitVec 6) : BitVec 64 :=
  match op with
  | .SLLI => shift_bits_left x (Sail.BitVec.extractLsb sh 5 0)
  | .SRLI => shift_bits_right x (Sail.BitVec.extractLsb sh 5 0)
  | .SRAI => shift_bits_right_arith x (Sail.BitVec.extractLsb sh 5 0)

/-- The value an OP writes (`execute_RTYPE`'s arm, SailKAluR). -/
def rtypeV (op : rop) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .ADD => x + y | .SUB => x - y | .XOR => x ^^^ y | .OR => x ||| y | .AND => x &&& y
  | .SLL => shift_bits_left x (Sail.BitVec.extractLsb y 5 0)
  | .SLT => zero_extend (m := 64) (bool_to_bit (zopz0zI_s x y))
  | .SLTU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y))
  | .SRL => shift_bits_right x (Sail.BitVec.extractLsb y 5 0)
  | .SRA => shift_bits_right_arith x (Sail.BitVec.extractLsb y 5 0)

/-- A branch's condition (`execute_BTYPE`'s arm, SailKBr). -/
def btypeC (op : bop) (x y : BitVec 64) : Bool :=
  match op with
  | .BEQ => x == y | .BNE => x != y | .BLT => zopz0zI_s x y | .BGE => zopz0zKzJ_s x y
  | .BLTU => zopz0zI_u x y | .BGEU => zopz0zKzJ_u x y

/-- **THE ALU CLASSES over the encoder**: instruction `i` writes `v` to `rd`, the write's sources `srcs`
(OP-IMM, shift-immediate, OP, `lui`, `addiw`). -/
inductive AluC (f : RegFile) : instruction → BitVec 5 → List Dsrc → BitVec 64 → Prop
  | itype (op : iop) {imm : BitVec 12} {rs1 rd : BitVec 5} : AluC f (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)) rd
      (dsrcsOfNums [rs1.toNat]) (itypeV op (uxaXget f rs1) imm)
  | shift (op : sop) {sh : BitVec 6} {rs1 rd : BitVec 5} : AluC f (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op)) rd
      (dsrcsOfNums [rs1.toNat]) (shiftV op (uxaXget f rs1) sh)
  | rtype (op : rop) {rs2 rs1 rd : BitVec 5} : AluC f (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) rd
      (dsrcsOfNums [rs1.toNat, rs2.toNat]) (rtypeV op (uxaXget f rs1) (uxaXget f rs2))
  | lui {imm : BitVec 20} {rd : BitVec 5} : AluC f (.UTYPE (imm, .Regidx rd, .LUI)) rd (dsrcsOfNums [])
      (sign_extend (m := 64) (imm ++ 0x000#12))
  | addiw {imm : BitVec 12} {rs1 rd : BitVec 5} : AluC f (.ADDIW (imm, .Regidx rs1, .Regidx rd)) rd
      (dsrcsOfNums [rs1.toNat])
      (sign_extend (m := 64) (Sail.BitVec.extractLsb (uxaXget f rs1 + sign_extend (m := 64) imm) 31 0))

/-- **EVERY ALU CLASS** at its encoding (SailKAlu/SailKOri/SailKAluR/SailKLui). -/
theorem alu_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {i : instruction} {rd : BitVec 5}
    {srcs : List Dsrc} {v : BitVec 64} {w : BitVec 32} (hA : AluC f i rd srcs v) (he : enc i = some w)
    (hp : KPre F mt f w) : KStep F mt tick la f w (aluTm (f .PC) w rd srcs) (f .PC + 4) (wrX f rd v) := by
  cases hA with
  | itype op => exact match op, he with
    | .ADDI, he => addi_class _ _ _ _ _ he hp | .SLTI, he => slti_class _ _ _ _ _ he hp
    | .SLTIU, he => sltiu_class _ _ _ _ _ he hp | .XORI, he => xori_class _ _ _ _ _ he hp
    | .ORI, he => ori_class _ _ _ _ _ he hp | .ANDI, he => andi_class _ _ _ _ _ he hp
  | shift op => exact match op, he with
    | .SLLI, he => slli_class _ _ _ _ _ he hp | .SRLI, he => srli_class _ _ _ _ _ he hp
    | .SRAI, he => srai_class _ _ _ _ _ he hp
  | rtype op => exact match op, he with
    | .ADD, he => add_class _ _ _ _ _ he hp | .SUB, he => sub_class _ _ _ _ _ he hp
    | .SLL, he => sll_class _ _ _ _ _ he hp | .SLT, he => slt_class _ _ _ _ _ he hp
    | .SLTU, he => sltu_class _ _ _ _ _ he hp | .XOR, he => xor_class _ _ _ _ _ he hp
    | .SRL, he => srl_class _ _ _ _ _ he hp | .SRA, he => sra_class _ _ _ _ _ he hp
    | .OR, he => or_class _ _ _ _ _ he hp | .AND, he => and_class _ _ _ _ _ he hp
  | lui => exact lui_class F mt tick la f he hp
  | addiw => exact addiw_class F mt tick la f he hp

/-- **EVERY BRANCH CLASS** at its encoding (SailKBr): taken iff `btypeC`. -/
theorem br_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) {off : BitVec 12} {rs2 rs1 : BitVec 5}
    {op : bop} {w : BitVec 32} (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, op)) = some w)
    (hp : KPre F mt f w) : KBr F mt tick la f w rs2 rs1 off (btypeC op (uxaXget f rs1) (uxaXget f rs2)) := by
  exact match op, he with
    | .BEQ, he => beq_class _ _ _ _ _ he hp | .BNE, he => bne_class _ _ _ _ _ he hp
    | .BLT, he => blt_class _ _ _ _ _ he hp | .BGE, he => bge_class _ _ _ _ _ he hp
    | .BLTU, he => bltu_class _ _ _ _ _ he hp | .BGEU, he => bgeu_class _ _ _ _ _ he hp

/-! ## 2. The leaf rules -/

section leaf

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}
variable {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace}

/-- The plain store label of `s{w,d} rs2, imm(rs1)` at `f`. -/
abbrev stLab (f : RegFile) (n : Nat) (imm : BitVec 12) (rs2 rs1 : BitVec 5) : PLabel :=
  LStore false false (paZ (memA f imm rs1)) (stBytes n (uxaXget f rs2)) (dsrcOfNum rs1.toNat)
    (dsrcOfNum rs2.toNat)

/-- **`sw rs2, imm(rs1)`** (C2 `sw_class`). -/
theorem wp_sw {imm : BitVec 12} {rs2 rs1 : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 4)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (memA f imm rs1) 4)
    (hob : ∀ tvs vf ts, StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 4 (uxaXget f rs2))
      (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts → R (memEvS τ) → R (memEvS τ ++ [(stLab f 4 imm rs2 rs1, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
          (stBytes 4 (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(stLab f 4 imm rs2 rs1, some ts)]⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 4 (uxaXget f rs2)).length
          (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kst hc (fun tick la => sw_class F mt tick la f he hp ha) hob

/-- **`sd rs2, imm(rs1)`** (C2 `sd_class`). -/
theorem wp_sd {imm : BitVec 12} {rs2 rs1 : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (memA f imm rs1) 8)
    (hob : ∀ tvs vf ts, StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 8 (uxaXget f rs2))
      (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts → R (memEvS τ) → R (memEvS τ ++ [(stLab f 8 imm rs2 rs1, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
          (stBytes 8 (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(stLab f 8 imm rs2 rs1, some ts)]⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 8 (uxaXget f rs2)).length
          (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kst hc (fun tick la => sd_class F mt tick la f he hp ha) hob

/-- A load's register write (`LRegW rd [DLdRes]` unless `rd = x0`). -/
def ldW (rd : BitVec 5) : List PLabel := if rd = 0 then [] else [LRegW rd.toNat [.DLdRes]]

theorem ldW_qdet (rd : BitVec 5) : ∀ l ∈ ldW rd, qdet l = true := by
  unfold ldW; split <;> simp [qdet]

theorem ldTm_eq (pc a : BitVec 64) (wd : BitVec 32) (n : Nat) (rs1 rd : BitVec 5) (la : LAns) :
    ldTm pc a wd n rs1 rd la = [fetchTm (paZ pc) wd, .lab (LCtrl []),
      .rd n (wordOf (la 0) n) (fun tvs => LLoad false false (paZ a) tvs (dsrcOfNum rs1.toNat))] ++
      (ldW rd).map Tm.lab := by
  unfold ldTm ldW; split <;> rfl

/-- The plain load label of `l{w,d} rd, imm(rs1)` at `f` answered by `ltvs`. -/
abbrev ldLab (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) (ltvs : List (Nat × BitVec 8)) : PLabel :=
  LLoad false false (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat)

/-- **`lw rd, imm(rs1)`** (C1 `lw_class`): `rd` gets the sign-extended word of the answer. -/
theorem wp_lw {imm : BitVec 12} {rs1 rd : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 4)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = 4 → LdOk w (fr ws (paZ (f .PC)) tvs vf)
      (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat) vi → R (memEvS τ) →
      R (memEvS τ ++ [(ldLab f imm rs1 ltvs, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws', ⌜answers 4 (wordOf (la 0) 4) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal true 4 (la 0))) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(ldLab f imm rs1 ltvs, none)]⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi) (ldW rd ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kld hc (fun tick la => by rw [← ldTm_eq]; exact lw_class F mt tick la f he hp ha) (ldW_qdet rd) hob

/-- **`ld rd, imm(rs1)`** (C1 `ld_class`). -/
theorem wp_ld {imm : BitVec 12} {rs1 rd : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 8)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = 8 → LdOk w (fr ws (paZ (f .PC)) tvs vf)
      (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat) vi → R (memEvS τ) →
      R (memEvS τ ++ [(ldLab f imm rs1 ltvs, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws', ⌜answers 8 (wordOf (la 0) 8) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal true 8 (la 0))) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(ldLab f imm rs1 ltvs, none)]⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi) (ldW rd ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kld hc (fun tick la => by rw [← ldTm_eq]; exact ld_class F mt tick la f he hp ha) (ldW_qdet rd) hob

/-- **A FENCE** `pred, succ` (C5 `fence_class`): its labels `LCtrl [] :: fenceLs pred succ`. -/
theorem wp_fence {wd : BitVec 32} {pred succ : BitVec 4} (hc : bndClean ix)
    (he : enc (.FENCE (0#4, pred, succ, .Regidx 0#5, .Regidx 0#5)) = some wd) (hnp : pred ≠ 1#4 ∨ succ ≠ 0#4)
    (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ((LCtrl [] :: fenceLs pred succ) ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => fence_class F mt tick la f he hnp hp) (by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · rfl
    · obtain ⟨pr, pw, sr, sw, rfl⟩ := fenceLs_fence l hl; rfl)

/-- **`jal x0, off`** (C7 `jal_class`; `j .` is `off = 0`). -/
theorem wp_jal {off : BitVec 20} {wd : BitVec 32} (hc : bndClean ix) (he : enc (.JAL (off ++ 0#1, .Regidx 0#5)) = some wd)
    (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (jTgt (f .PC) off) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ([LCtrl [], LCtrl []] ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => jal_class F mt tick la f he hp) (by simp [qdet])

/-- A branch's control labels. -/
def brL (rs1 rs2 : BitVec 5) (taken : Bool) : List PLabel :=
  LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat]) :: (if taken then [LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat])] else [])

theorem brTm_eq (pc : BitVec 64) (wd : BitVec 32) (rs1 rs2 : BitVec 5) (taken : Bool) :
    brTm pc wd rs1 rs2 taken = fetchTm (paZ pc) wd :: (brL rs1 rs2 taken).map Tm.lab := by
  unfold brTm brL; cases taken <;> rfl

/-- **A BRANCH** from its class lemma (C6: `beq_class`, …: taken iff the model's condition), taken or not. -/
theorem wp_br {wd : BitVec 32} {off : BitVec 12} {rs2 rs1 : BitVec 5} {taken : Bool} (hc : bndClean ix)
    (hK : ∀ tick la, SailK.KBr F mt tick la f wd rs2 rs1 off taken) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws',
        ⌜KEnd mt tick g (if taken then bTgt (f .PC) off else f .PC + 4) f wd⌝ -∗
        ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) (brL rs1 rs2 taken ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => by rw [← brTm_eq]; exact hK tick la)
    (by intro l hl; unfold brL at hl; split at hl <;> simp at hl <;> rcases hl with rfl | rfl <;> rfl)

/-- An ALU instruction's labels (`LCtrl []`, `LRegW rd srcs` unless `rd = x0`). -/
def aluL (rd : BitVec 5) (srcs : List Dsrc) : List PLabel := LCtrl [] :: (if rd = 0 then [] else [LRegW rd.toNat srcs])

theorem aluTm_eq (pc : BitVec 64) (wd : BitVec 32) (rd : BitVec 5) (srcs : List Dsrc) :
    aluTm pc wd rd srcs = fetchTm (paZ pc) wd :: (aluL rd srcs).map Tm.lab := by
  unfold aluTm aluL; split <;> rfl

theorem aluL_qdet (rd : BitVec 5) (srcs : List Dsrc) : ∀ l ∈ aluL rd srcs, qdet l = true := by
  intro l hl; unfold aluL at hl; split at hl <;> simp at hl <;> rcases hl with rfl | rfl <;> rfl

/-- **`addi rd, rs1, imm`** (C3 `addi_class`; `nop`, `li`). -/
theorem wp_addi {imm : BitVec 12} {rs1 rd : BitVec 5} {wd : BitVec 32} (hc : bndClean ix)
    (he : enc (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) = some wd) (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws',
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (uxaXget f rs1 + LeanRV64D.Functions.sign_extend (m := 64) imm)) wd⌝ -∗
        ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf)
          (aluL rd (dsrcsOfNums [rs1.toNat]) ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => by rw [← aluTm_eq]; exact addi_class F mt tick la f he hp) (aluL_qdet _ _)

/-- **A LOAD of any width** (`load_class`: `lb`, `lh`, `lw`, `ld`, `lbu`, `lhu`, `lwu`): `rd` gets the `n` answered
bytes, sign-extended unless `u`. -/
theorem wp_load {imm : BitVec 12} {rs1 rd : BitVec 5} {u : Bool} {n : Nat} {wd : BitVec 32} (hn : LdW u n)
    (hc : bndClean ix) (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, u, n)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (memA f imm rs1) n)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = n → LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) ltvs
      (dsrcOfNum rs1.toNat) vi → R (memEvS τ) → R (memEvS τ ++ [(ldLab f imm rs1 ltvs, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws', ⌜answers n (wordOf (la 0) n) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) ltvs (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal (!u) n (la 0))) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(ldLab f imm rs1 ltvs, none)]⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) ltvs (dsrcOfNum rs1.toNat) vi)
          (ldW rd ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kld hc (fun tick la => by rw [← ldTm_eq]; exact load_class F mt tick la f hn he hp ha) (ldW_qdet rd) hob

/-- **A STORE of any width** (`store_class`: `sb`, `sh`, `sw`, `sd`). -/
theorem wp_store {imm : BitVec 12} {rs2 rs1 : BitVec 5} {n : Nat} {wd : BitVec 32} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hc : bndClean ix) (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, n)) = some wd) (hp : KPre F mt f wd)
    (ha : KAddr (memA f imm rs1) n)
    (hob : ∀ tvs vf ts, StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes n (uxaXget f rs2))
      (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts → R (memEvS τ) →
        R (memEvS τ ++ [(stLab f n imm rs2 rs1, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
          (stBytes n (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ ++ [(stLab f n imm rs2 rs1, some ts)]⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes n (uxaXget f rs2)).length
          (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kst hc (fun tick la => store_class F mt tick la f hn he hp ha) hob

/-- **AN ALU INSTRUCTION** (`alu_class`: OP-IMM, shift-immediate, OP, `lui`, `addiw`): `rd` gets `v`. -/
theorem wp_alu {i : instruction} {rd : BitVec 5} {srcs : List Dsrc} {v : BitVec 64} {wd : BitVec 32}
    (hA : AluC f i rd srcs v) (hc : bndClean ix) (he : enc i = some wd) (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (f .PC + 4) (wrX f rd v) wd⌝ -∗
        ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) (aluL rd srcs ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => by rw [← aluTm_eq]; exact alu_class F mt tick la f hA he hp) (aluL_qdet rd srcs)

/-- **A BRANCH** at its encoding (`br_class`): taken iff `btypeC op x[rs1] x[rs2]`. -/
theorem wp_btype {wd : BitVec 32} {off : BitVec 12} {rs2 rs1 : BitVec 5} {op : bop} (hc : bndClean ix)
    (he : enc (.BTYPE (off ++ 0#1, .Regidx rs2, .Regidx rs1, op)) = some wd) (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (if btypeC op (uxaXget f rs1) (uxaXget f rs2) then
          bTgt (f .PC) off else f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf)
          (brL rs1 rs2 (btypeC op (uxaXget f rs1) (uxaXget f rs2)) ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_br hc (fun tick la => br_class F mt tick la f he hp)

end leaf

end Weak.Prom.SailL
