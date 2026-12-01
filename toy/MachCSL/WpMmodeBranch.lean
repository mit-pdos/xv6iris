/-
MachCSL: the machine-mode jump `j off` and the conditional branches.

`j off` is `jal x0, off`: it jumps and writes no register.  `wp_m_jal` in `MachCSL.WpMmode`
asks for a link register that is not `x0`, so the plain jump has its own rule here.

The branch is proved once with its comparison abstract.  `execute_BTYPE_bcond`
(`MachCSL.WpSmodeCtl`) turns the model's per-operator `match` into one comparison, `bcond`,
so one symbolic run covers the six operators.  There are two runs: one with two registers
that are not `x0`, and one whose second register is `x0`, which reads as zero without a step
(`beqz rs` is `beq rs, x0`).  The rules for `beq`, `bne`, `beqz` and `bnez` restate the
general ones with the condition as a decidable proposition.
-/
import MachCSL.WpCycle
import MachCSL.WpGpr
import MachCSL.WpSmodeCtl

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ### The execute stages -/

set_option maxHeartbeats 4000000 in
/-- `j off`, which is `jal x0, off`: the jump writes no register. -/
theorem execSpec_j (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (imm : BitVec 21)
    (htgt : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0) (p : Privilege := Privilege.Machine) :
    execSpecPP (GF := GF) cpu dq p c p c (instruction.JAL (imm, regidx.Regidx 0#5)) pc npc₀
      (pc + BitVec.signExtend 64 imm) emp emp := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, Hemp, HΦ⟩
  conf_cases HmConf
  unfold execute
  have hb0 := ofBool_bit0_beq_of_even _ htgt
  swp_run 60
  -- the jump's `Zca` gate branches on the target's bit 1 (both arms jump)
  split
  all_goals
    swp_run 40
    unfold wX_bits wX
    swp_run 10
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC Hemp

set_option maxHeartbeats 4000000 in
/-- The conditional branch `b<op> rs1, rs2, off` over two registers that are not `x0`: the
next pc is `pc + off` if the comparison holds and `npc₀` otherwise.  (`htgt`: the target is
even; the C extension is on, so that is the whole alignment check.) -/
theorem execSpec_btype (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (imm : BitVec 13)
    (rs1 rs2 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (op : bop) (v1 v2 : BitVec 64)
    (htgt : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0) (p : Privilege := Privilege.Machine) :
    execSpecPP (GF := GF) cpu dq p c p c (instruction.BTYPE (imm, regidx.Regidx rs2, regidx.Regidx rs1, op))
      pc npc₀ (if bcond op v1 v2 then pc + BitVec.signExtend 64 imm else npc₀)
      iprop(gpr cpu rs1 (DFrac.own 1) v1 ∗ gpr cpu rs2 (DFrac.own 1) v2)
      iprop(gpr cpu rs1 (DFrac.own 1) v1 ∗ gpr cpu rs2 (DFrac.own 1) v2) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrs1, Hrs2⟩, HΦ⟩
  conf_cases HmConf
  have hb0 := ofBool_bit0_beq_of_even _ htgt
  unfold execute
  simp only [execute_BTYPE_bcond]
  rcases Bool.eq_false_or_eq_true (bcond op v1 v2) with hc | hc
  all_goals
    try simp only [hc, ite_true]
    swp_run 30
    iapply swp_bind
    iapply swp_rX_bits (hrs := hrs1)
    iframe
    inext
    iintro Hrs1
    swp_run 30
    iapply swp_bind
    iapply swp_rX_bits (hrs := hrs2)
    iframe
    inext
    iintro Hrs2
    try simp only [hc]
    swp_run 60
    -- a taken branch: the jump's `Zca` gate branches on the target's bit 1
    (try split)
    all_goals
      swp_run 60
      conf_intro HmConf
      iapply HΦ $$ HmConf HPC HnextPC [Hrs1 Hrs2]
      iframe

set_option maxHeartbeats 4000000 in
/-- The conditional branch with `x0` as its second register (`beqz rs1` is `beq rs1, x0`):
`x0` reads as zero without a step, and the read of `rs1` is the step. -/
theorem execSpec_btypez (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (imm : BitVec 13)
    (rs1 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (op : bop) (v1 : BitVec 64)
    (htgt : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0) (p : Privilege := Privilege.Machine) :
    execSpecPP (GF := GF) cpu dq p c p c (instruction.BTYPE (imm, regidx.Regidx 0#5, regidx.Regidx rs1, op))
      pc npc₀ (if bcond op v1 0#64 then pc + BitVec.signExtend 64 imm else npc₀)
      (gpr cpu rs1 (DFrac.own 1) v1) (gpr cpu rs1 (DFrac.own 1) v1) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, Hrs1, HΦ⟩
  conf_cases HmConf
  have hb0 := ofBool_bit0_beq_of_even _ htgt
  unfold execute
  simp only [execute_BTYPE_bcond]
  rcases Bool.eq_false_or_eq_true (bcond op v1 0#64) with hc | hc
  all_goals
    try simp only [hc, ite_true]
    swp_run 30
    iapply swp_bind
    iapply swp_rX_bits (hrs := hrs1)
    iframe
    inext
    iintro Hrs1
    try simp only [hc]
    swp_run 60
    -- a taken branch: the jump's `Zca` gate branches on the target's bit 1
    (try split)
    all_goals
      swp_run 60
      conf_intro HmConf
      iapply HΦ $$ HmConf HPC HnextPC Hrs1

/-! ### The `wpLoop` rules -/

/-- `j off`, which is `jal x0, off`: jump to `pc + off`. -/
theorem wp_m_j [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 21) :
    instr (GF := GF) pc is_rvc (instruction.JAL (imm, regidx.Regidx 0#5)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + BitVec.signExtend 64 imm) -∗
        ctxTok cpu curCtx -∗ wpLoop cpu)
    ⊢ wpLoop cpu :=
  instr_pure_elim pc is_rvc _ _ _ (fun hpc hwf => by
    iintro ⟨HI, HmConf, Hclock, Hpc, Htok, HΦ⟩
    iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ emp emp
      (execSpec_j cpu dq c pc _ imm (jumpTgt_even_21 pc imm hpc (instrWf_jal hwf))))
    iframe HI HmConf Hclock Hpc Htok
    isplitr
    · iempintro
    inext
    iintro HmConf Hclock Hpc Htok _
    iapply HΦ $$ HmConf Hclock Hpc Htok)

/-- The conditional branch `b<op> rs1, rs2, off`, over two registers that are not `x0`: the
next pc is `pc + off` if the comparison `bcond op` holds and the next instruction's otherwise. -/
theorem wp_m_branch [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 13) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (op : bop) (v1 v2 : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.BTYPE (imm, regidx.Regidx rs2, regidx.Regidx rs1, op)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) v1 ∗ gpr cpu rs2 (DFrac.own 1) v2 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if bcond op v1 v2 then pc + BitVec.signExtend 64 imm else pc + instrLen is_rvc) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ gpr cpu rs2 (DFrac.own 1) v2 -∗ wpLoop cpu)
    ⊢ wpLoop cpu :=
  instr_pure_elim pc is_rvc _ _ _ (fun hpc hwf => by
    iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HΦ⟩
    iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
      (execSpec_btype cpu dq c pc _ imm rs1 rs2 hrs1 hrs2 op v1 v2
        (jumpTgt_even_13 pc imm hpc (instrWf_btype hwf))))
    iframe HI HmConf Hclock Hpc Htok Hrs1 Hrs2
    inext
    iintro HmConf Hclock Hpc Htok ⟨Hrs1, Hrs2⟩
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2)

/-- The conditional branch `b<op> rs1, x0, off`, whose second register is `x0`: the
comparison is with zero. -/
theorem wp_m_branchz [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 13) (rs1 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (op : bop)
    (v1 : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.BTYPE (imm, regidx.Regidx 0#5, regidx.Regidx rs1, op)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗ gpr cpu rs1 (DFrac.own 1) v1 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if bcond op v1 0#64 then pc + BitVec.signExtend 64 imm else pc + instrLen is_rvc) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ wpLoop cpu)
    ⊢ wpLoop cpu :=
  instr_pure_elim pc is_rvc _ _ _ (fun hpc hwf =>
    wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
      (execSpec_btypez cpu dq c pc _ imm rs1 hrs1 op v1
        (jumpTgt_even_13 pc imm hpc (instrWf_btype hwf))))

/-! ### `beq`, `bne`, `beqz` and `bnez`

These restate the general rules with the condition as a decidable proposition.  `beqz` uses
`ite_beq` of `MachCSL.WpSmodeCtl`. -/

/-- `beq` as a conditional on equality. -/
theorem ite_bcond_beq {α : Type _} (x y : BitVec 64) (p q : α) :
    (if bcond bop.BEQ x y then p else q) = if x = y then p else q := by
  by_cases h : x = y <;> simp [bcond, h]

/-- `bne` as a conditional on inequality. -/
theorem ite_bcond_bne {α : Type _} (x y : BitVec 64) (p q : α) :
    (if bcond bop.BNE x y then p else q) = if x ≠ y then p else q := by
  by_cases h : x = y <;> simp [bcond, h]

/-- `beq rs1, rs2, off`: jump if the two registers are equal. -/
theorem wp_m_beq [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 13) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (v1 v2 : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.BTYPE (imm, regidx.Regidx rs2, regidx.Regidx rs1, bop.BEQ)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) v1 ∗ gpr cpu rs2 (DFrac.own 1) v2 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if v1 = v2 then pc + BitVec.signExtend 64 imm else pc + instrLen is_rvc) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ gpr cpu rs2 (DFrac.own 1) v2 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_branch (GF := GF) cpu dq c hok pc is_rvc imm rs1 rs2 hrs1 hrs2 bop.BEQ v1 v2
  rw [ite_bcond_beq] at e
  exact e

/-- `bne rs1, rs2, off`: jump if the two registers differ. -/
theorem wp_m_bne [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 13) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (v1 v2 : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.BTYPE (imm, regidx.Regidx rs2, regidx.Regidx rs1, bop.BNE)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) v1 ∗ gpr cpu rs2 (DFrac.own 1) v2 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if v1 ≠ v2 then pc + BitVec.signExtend 64 imm else pc + instrLen is_rvc) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ gpr cpu rs2 (DFrac.own 1) v2 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_branch (GF := GF) cpu dq c hok pc is_rvc imm rs1 rs2 hrs1 hrs2 bop.BNE v1 v2
  rw [ite_bcond_bne] at e
  exact e

/-- `beqz rs1, off`, which is `beq rs1, x0, off`: jump if the register is zero. -/
theorem wp_m_beqz [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 13) (rs1 : BitVec 5) (hrs1 : rs1 ≠ 0#5)
    (v1 : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.BTYPE (imm, regidx.Regidx 0#5, regidx.Regidx rs1, bop.BEQ)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗ gpr cpu rs1 (DFrac.own 1) v1 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if v1 = 0#64 then pc + BitVec.signExtend 64 imm else pc + instrLen is_rvc) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_branchz (GF := GF) cpu dq c hok pc is_rvc imm rs1 hrs1 bop.BEQ v1
  rw [ite_beq] at e
  exact e

/-- `bnez rs1, off`, which is `bne rs1, x0, off`: jump if the register is not zero. -/
theorem wp_m_bnez [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 13) (rs1 : BitVec 5) (hrs1 : rs1 ≠ 0#5)
    (v1 : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.BTYPE (imm, regidx.Regidx 0#5, regidx.Regidx rs1, bop.BNE)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗ gpr cpu rs1 (DFrac.own 1) v1 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if v1 ≠ 0#64 then pc + BitVec.signExtend 64 imm else pc + instrLen is_rvc) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_branchz (GF := GF) cpu dq c hok pc is_rvc imm rs1 hrs1 bop.BNE v1
  rw [ite_bcond_bne] at e
  exact e

end MachCSL
