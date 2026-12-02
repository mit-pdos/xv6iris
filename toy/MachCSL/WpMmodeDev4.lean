/-
MachCSL: a machine-mode word store to a device register, `sw rs2, imm(rs1)` (lane `mach-toy`,
task R3, done in H2).

The rule is `wp_m_sb_dev` (`MachCSL/WpMmodeDev.lean`) at width 4.  The device side is the
supervisor-mode word store's (`MachCSL/WpSmodeDev4.lean`): the bus routes the four bytes to
the device's register, and the device takes the word into its state through the accessor
`devWriteAU d off 4 w Ψ`.  The register's address must be a word-aligned device address
(`devWordOk`).  The machine-mode side is the byte store's: no translation, and the PMP check in
machine mode at the four bytes (`MConf.pmpOkAt c pa 4`).

The physical stage `swp_checked_mem_write_dev4_M` and the execute stage `execSpec_sw_dev` are
the byte store's with the width changed; they use the leaves and lemmas the supervisor-mode word
store uses.  The execute stage is a statement of its own, so that a cycle schema at a bill can
reach it.
-/
import MachCSL.WpMmodeDev
import MachCSL.WpSmodeDev4

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ### The physical stage -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option swp_run.memStop true in
/-- A four-byte data store to a device register, in machine mode. -/
theorem swp_checked_mem_write_dev4_M (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pa : BitVec 64) (hpmp : MConf.pmpOkAt (GF := GF) c pa 4) (data : BitVec (8 * 4))
    (d : DevId) (off : Nat) (hdec : devDecode pa = some (d, off)) (hio : devWordOk pa) (Ψ : IProp GF)
    (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    mConf cpu dq c ∗ devWriteAU d off 4 data Ψ ∗
    ▷ (mConf cpu dq c -∗ Ψ -∗ Φ (.Ok true))
    ⊢ swp cpu (checked_mem_write (physaddr.Physaddr pa) 4 data
        (MemoryAccessType.Store mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine () false false false) Φ := by
  iintro ⟨HmConf, HAU, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  have hpma := matching_pma_io pa 4 (by have := hio.2.2.1; omega) hio.2.2.2 (by decide) (by decide)
  have hclint := within_clint_io pa 4 hio.2.2.1
  have halign := is_aligned_paddr_of pa 4 (by decide) hio.2.1
  unfold checked_mem_write
  swp_run 60
  iapply swp_bind
  iapply (hpmp cpu dq _ _ (by simp [kernelAccess]))
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 80
  iapply swp_bind
  mem_iapply (swp_sail_mem_write_dev cpu) pa rfl d off hdec (devWordOk_devBytes hio) (by decide) data
    (vecbytes_to_bitvec_to_bytes_le_4 _) Ψ
  iframe HAU
  inext
  iintro HΨ
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf HΨ

/-! ### The execute stage -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The execute stage of `sw rs2, imm(rs1)`** (`rs1 ≠ 0`, `rs2 ≠ 0`) to a device register,
in machine mode: the accessor takes the low word of `rs2`. -/
theorem execSpec_sw_dev (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5)
    (a v : BitVec 64) (d : DevId) (off : Nat) (Ψ : IProp GF)
    (hdec : devDecode (a + BitVec.signExtend 64 imm) = some (d, off))
    (hio : devWordOk (a + BitVec.signExtend 64 imm))
    (hpmp : MConf.pmpOkAt (GF := GF) c (a + BitVec.signExtend 64 imm) 4) :
    execSpec (GF := GF) cpu dq c c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 4)) pc npc₀ npc₀
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
        devWriteAU d off 4 (BitVec.extractLsb' 0 32 v) Ψ)
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ Ψ) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrs1, Hrs2, HAU⟩, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  unfold execute
  have hva := is_aligned_vaddr_of (a + BitVec.signExtend 64 imm) 4 hio.2.1
  have hsplit := split_on_page_boundary_4 (a + BitVec.signExtend 64 imm) hio.2.1
  have hpma := matching_pma_io (a + BitVec.signExtend 64 imm) 4 (by have := hio.2.2.1; omega)
    hio.2.2.2 (by decide) (by decide)
  have hclint := within_clint_io (a + BitVec.signExtend 64 imm) 4 hio.2.2.1
  have halign := is_aligned_paddr_of (a + BitVec.signExtend 64 imm) 4 (by decide) hio.2.1
  swp_run 60
  iapply swp_bind
  iapply swp_rX_bits (hrs := hrs2)
  iframe
  inext
  iintro Hrs2
  swp_run 60
  iapply swp_bind
  iapply swp_rX_bits (hrs := hrs1)
  iframe
  inext
  iintro Hrs1
  swp_run 150
  iapply swp_bind
  mconf_intro HmConf
  iapply (swp_transform_effective_address_M cpu dq c hok _)
  iframe HmConf
  iintro HmConf
  mconf_cases HmConf
  swp_run 100
  iapply swp_bind
  iapply swp_translationMode_M
  swp_run 60
  iapply swp_bind
  mconf_intro HmConf
  iapply (swp_translateAddr_M cpu dq c hok _ _ (Or.inr (Or.inr (Or.inl rfl))))
  iframe HmConf
  iintro HmConf
  mconf_cases HmConf
  swp_run 40
  iapply swp_bind
  iapply (hpmp cpu dq _ _ (by simp [kernelAccess]))
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 100
  iapply swp_bind
  mconf_intro HmConf
  iapply (swp_checked_mem_write_dev4_M cpu dq c hok _ hpmp _ d off hdec hio Ψ)
  iframe HmConf HAU
  inext
  iintro HmConf HΨ
  mconf_cases HmConf
  swp_run 30
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hrs1 Hrs2 HΨ]
  iframe

/-! ### The `wpLoop` rule -/

/-- **`sw rs2, imm(rs1)` to a device register** at `va` (`rs1 + imm`, a word-aligned device
address), in machine mode: the accessor takes the word written, the low word of `rs2`.
`hpmp`: the PMP check passes at the word. -/
theorem wp_m_sw_dev [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 12) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64)
    (d : DevId) (off : Nat) (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va)
    (hdec : devDecode va = some (d, off)) (hio : devWordOk va)
    (hpmp : MConf.pmpOkAt (GF := GF) c va 4) (Ψ : IProp GF) :
    instr (GF := GF) pc is_rvc (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 4)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
    devWriteAU d off 4 (BitVec.extractLsb' 0 32 v) Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen is_rvc) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  subst haddr
  iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
    (execSpec_sw_dev cpu dq c hok pc _ imm rs1 rs2 hrs1 hrs2 a v d off Ψ hdec hio hpmp))
  iframe HI HmConf Hclock Hpc Htok Hrs1 Hrs2 HAU
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hrs1, Hrs2, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ

end MachCSL
