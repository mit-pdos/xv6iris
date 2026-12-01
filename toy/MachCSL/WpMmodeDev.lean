/-
MachCSL: a machine-mode byte store to a device register, `sb rs2, imm(rs1)`.

The device side is the supervisor-mode rule's (`MachCSL.WpSmodeDev`): the bus routes the
store to the device, which takes the byte into its state.  The rule takes the accessor
`devWriteAU`, a view shift that hands out the device's mirror and gets it back at the state
the device model prescribes.  A client keeps the mirror in an invariant and opens it there.

The machine-mode side is `wp_m_sd`'s (`MachCSL.WpStore`): no translation, and the PMP check
in machine mode.  `MConf.ok` says that the check passes inside RAM, and a device register
lies outside RAM.  So the rule takes `MConf.pmpOkAt c pa 1`, which says that the check
passes at the register's byte.  The two machine-mode PMP tables of the tree give it.  A
booted hart's tables have every entry off (`bootConfOf_pmpOkAt`).  xv6's entry 0 covers
every device byte (`MConf.pmpOkAt_dev`).

The physical stage `swp_checked_mem_write_dev1_M` is new.  The tree had it for supervisor
mode only (`swp_checked_mem_write_dev1_S`).
-/
import MachCSL.WpCycle
import MachCSL.WpGpr
import MachCSL.WpPmpXv6
import MachCSL.WpSmodeDev

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ### The PMP check at a device byte -/

/-- The PMP check passes, in machine mode, for every kernel access to the `width` bytes at
`addr`.  `MConf.ok` gives this for an access inside RAM. -/
def MConf.pmpOkAt (c : MConf) (addr : BitVec 64) (width : Nat) : Prop :=
  ∀ (cpu : CPU) (dq : DFrac) (acc : MemoryAccessType mem_payload) (Φ : Option ExceptionType → IProp GF),
    kernelAccess acc →
    Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg ∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr ∗
    ▷ (Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg -∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr -∗ Φ none)
    ⊢ swp cpu (pmpCheck (physaddr.Physaddr addr) width acc Privilege.Machine) Φ

/-- With every PMP entry off, the check passes at every address. -/
theorem MConf.pmpOkAt_allOff {c : MConf} (hcfg : pmpAllOff c.pmpcfg) (addr : BitVec 64) (width : Nat) :
    MConf.pmpOkAt (GF := GF) c addr width :=
  fun cpu dq acc Φ _ => swp_pmpCheck_allOff cpu dq addr width acc Φ c.pmpcfg c.pmpaddr hcfg

/-- With xv6's PMP entry 0, the check passes below `2 ^ 56`. -/
theorem MConf.pmpOkAt_ent0 {c : MConf} (h0 : pmpEnt0Ok c.pmpcfg c.pmpaddr) {addr : BitVec 64}
    {width : Nat} (h : pmpOk addr width) : MConf.pmpOkAt (GF := GF) c addr width :=
  fun cpu dq acc Φ hacc => swp_pmpCheck_ent0 cpu dq addr width acc Φ c.pmpcfg c.pmpaddr h0 hacc h

/-- With xv6's PMP entry 0, the check passes at every device byte. -/
theorem MConf.pmpOkAt_dev {c : MConf} (h0 : pmpEnt0Ok c.pmpcfg c.pmpaddr) {pa : BitVec 64}
    (hio : devByteOk pa) : MConf.pmpOkAt (GF := GF) c pa 1 :=
  MConf.pmpOkAt_ent0 h0 (devByteOk_pmpOk hio)

/-- A booted hart's configuration passes the check at every address. -/
theorem bootConfOf_pmpOkAt (z : BootGarb) (addr : BitVec 64) (width : Nat) :
    MConf.pmpOkAt (GF := GF) (bootConfOf z) addr width :=
  fun cpu dq acc Φ _ => swp_pmpCheck_allOff cpu dq addr width acc Φ z.pmpcfg z.pmpaddr z.pmpOff

/-! ### The physical stage -/

set_option swp_run.memStop true in
/-- A one-byte data store to a device register, in machine mode.  This stage lemma is new:
the tree had it for supervisor mode only. -/
theorem swp_checked_mem_write_dev1_M (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pa : BitVec 64) (hpmp : MConf.pmpOkAt (GF := GF) c pa 1) (data : BitVec (8 * 1))
    (d : DevId) (off : Nat) (hdec : devDecode pa = some (d, off)) (hio : devByteOk pa) (Ψ : IProp GF)
    (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    mConf cpu dq c ∗ devWriteAU d off 1 data Ψ ∗
    ▷ (mConf cpu dq c -∗ Ψ -∗ Φ (.Ok true))
    ⊢ swp cpu (checked_mem_write (physaddr.Physaddr pa) 1 data
        (MemoryAccessType.Store mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine () false false false) Φ := by
  iintro ⟨HmConf, HAU, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  have hpma := matching_pma_io pa 1 (by have := hio.2.1; omega) hio.2.2 (by decide) (by decide)
  have hclint := within_clint_io pa 1 hio.2.1
  have halign := is_aligned_paddr_of pa 1 (by decide) (Nat.mod_one _)
  unfold checked_mem_write
  swp_run 60
  iapply swp_bind
  iapply (hpmp cpu dq _ _ (by simp [kernelAccess]))
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 80
  iapply swp_bind
  mem_iapply (swp_sail_mem_write_dev cpu) pa rfl d off hdec (devByteOk_devBytes hio) (by decide) data
    (vecbytes_to_bitvec_to_bytes_le_1 _) Ψ
  iframe HAU
  inext
  iintro HΨ
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf HΨ

/-! ### The execute stage -/

/-- `sb rs2, imm(rs1)` (`rs1 ≠ 0`, `rs2 ≠ 0`) to a device register, in machine mode: the
accessor takes the low byte of `rs2`. -/
theorem execSpec_sb_dev (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5)
    (a v : BitVec 64) (d : DevId) (off : Nat) (Ψ : IProp GF)
    (hdec : devDecode (a + BitVec.signExtend 64 imm) = some (d, off))
    (hio : devByteOk (a + BitVec.signExtend 64 imm))
    (hpmp : MConf.pmpOkAt (GF := GF) c (a + BitVec.signExtend 64 imm) 1) :
    execSpec (GF := GF) cpu dq c c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) pc npc₀ npc₀
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
        devWriteAU d off 1 (BitVec.extractLsb' 0 8 v) Ψ)
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ Ψ) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrs1, Hrs2, HAU⟩, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  unfold execute
  have hva := is_aligned_vaddr_of (a + BitVec.signExtend 64 imm) 1 (Nat.mod_one _)
  have hsplit := split_on_page_boundary_1 (a + BitVec.signExtend 64 imm)
  have hpma := matching_pma_io (a + BitVec.signExtend 64 imm) 1 (by have := hio.2.1; omega) hio.2.2
    (by decide) (by decide)
  have hclint := within_clint_io (a + BitVec.signExtend 64 imm) 1 hio.2.1
  have halign := is_aligned_paddr_of (a + BitVec.signExtend 64 imm) 1 (by decide) (Nat.mod_one _)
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
  iapply (swp_checked_mem_write_dev1_M cpu dq c hok _ hpmp _ d off hdec hio Ψ)
  iframe HmConf HAU
  inext
  iintro HmConf HΨ
  mconf_cases HmConf
  swp_run 30
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hrs1 Hrs2 HΨ]
  iframe

/-! ### The `wpLoop` rule -/

/-- `sb rs2, imm(rs1)` to a device register at `va` (`rs1 + imm`), in machine mode: the
accessor takes the byte written, the low byte of `rs2`.  `hpmp`: the PMP check passes at
`va`. -/
theorem wp_m_sb_dev [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 12) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64)
    (d : DevId) (off : Nat) (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va)
    (hdec : devDecode va = some (d, off)) (hio : devByteOk va)
    (hpmp : MConf.pmpOkAt (GF := GF) c va 1) (Ψ : IProp GF) :
    instr (GF := GF) pc is_rvc (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
    devWriteAU d off 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen is_rvc) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  subst haddr
  iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
    (execSpec_sb_dev cpu dq c hok pc _ imm rs1 rs2 hrs1 hrs2 a v d off Ψ hdec hio hpmp))
  iframe HI HmConf Hclock Hpc Htok Hrs1 Hrs2 HAU
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hrs1, Hrs2, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ

end MachCSL
