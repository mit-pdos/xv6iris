/-
MachCSL: a machine-mode plain load of a shared halfword, `lhu rd, imm(rs1)` (lane `mach-toy`,
task R3, done in H2).

The rule is `wp_m_ld_auv` (`toy/MachCSL/WpMmodeShared.lean`) at width 2, with the loaded
halfword zero-extended into `rd`.  The load reads each byte's history at one view at or past
the hart's floor of the byte, through the accessor `readAUv cpu pa 2 K ts Ψ`; the continuation
gets the value, the accessor's result at the view, and the receipts of the hart's floors of the
two bytes at that view.  The address is a 2-aligned halfword of RAM.

The physical stage `swp_checked_mem_read_load2_M_auv` and the execute stage `execSpec_lhu_auv`
are the 8-byte load's with the width changed, over the same leaf
(`swp_sail_mem_read_plain_auv`).  The execute stage is a statement of its own, so that a cycle
schema at a bill can reach it.
-/
import MachCSL.WpMmodeShared
import MachCSL.SmodeMemFacts

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The physical stage -/

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- A 2-byte aligned plain load from RAM inside a `readAUv`, in machine mode. -/
theorem swp_checked_mem_read_load2_M_auv (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pa : BitVec 64) (hram : inRam pa 2) (hal : pa.toNat % 2 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 2) → Nat → IProp GF)
    (Φ : Result ((BitVec (8 * 2)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    mConf cpu dq c ∗ viewLb cpu K ∗ readAUv cpu pa 2 K ts Ψ ∗
    ▷ (mConf cpu dq c -∗ ∀ w tvn, Ψ w tvn -∗ floorLbs cpu pa 2 tvn -∗ Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (MemoryAccessType.Load mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine (physaddr.Physaddr pa) 2 false false false false) Φ := by
  iintro ⟨HmConf, #HK, HAU, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  have hpma := matching_pma_ram pa 2 hram (by decide) (by decide)
  have hclint := within_clint_ram pa 2 hram
  have halign := is_aligned_paddr_of pa 2 (by decide) hal
  unfold checked_mem_read
  swp_run 60
  iapply swp_bind
  iapply (hok.2 cpu dq pa 2 _ _ (by simp [kernelAccess]) hram)
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 80
  iapply swp_bind
  mem_iapply (swp_sail_mem_read_plain_auv cpu) rfl K ts
  isplit
  · iexact HK
  iapply readAUv_wand cpu pa 2 K ts Ψ $$ HAU
  inext
  iintro %w %tvn HΨ Hfl
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf %w %tvn HΨ Hfl

/-! ## The execute stage -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The execute stage of `lhu rd, imm(rs1)`** (`rd ≠ 0`, `rs1 ≠ 0`, `rd ≠ rs1`) from a
2-aligned RAM halfword inside a `readAUv`: `rd` gets the value `w` read at the view `tvn`,
zero-extended, beside the accessor's `Ψ w tvn` and the receipts of the hart's floors of the
halfword's bytes at `tvn`. -/
theorem execSpec_lhu_auv (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5)
    (v a : BitVec 64) (hram : inRam (a + BitVec.signExtend 64 imm) 2)
    (hal : (a + BitVec.signExtend 64 imm).toNat % 2 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 2) → Nat → IProp GF) :
    execSpec (GF := GF) cpu dq c c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 2)) pc npc₀ npc₀
      iprop(gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
        readAUv cpu (a + BitVec.signExtend 64 imm) 2 K ts Ψ)
      iprop(∃ (w : BitVec (8 * 2)) (tvn : Nat), gpr cpu rd (DFrac.own 1) (BitVec.setWidth 64 w) ∗
        gpr cpu rs1 (DFrac.own 1) a ∗ Ψ w tvn ∗ floorLbs cpu (a + BitVec.signExtend 64 imm) 2 tvn) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrd, Hrs1, #HK, HAU⟩, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  unfold execute
  have hva := is_aligned_vaddr_of (a + BitVec.signExtend 64 imm) 2 hal
  have hsplit := split_on_page_boundary_2 (a + BitVec.signExtend 64 imm) hal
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
  iapply (swp_translateAddr_M cpu dq c hok _ _ (Or.inr (Or.inl rfl)))
  iframe HmConf
  iintro HmConf
  mconf_cases HmConf
  swp_run 40
  mconf_intro HmConf
  iapply swp_bind
  iapply (swp_checked_mem_read_load2_M_auv cpu dq c hok _ hram hal K ts Ψ)
  iframe HmConf HAU
  isplit
  · iexact HK
  inext
  iintro HmConf %w %tvn HΨ Hfl
  mconf_cases HmConf
  swp_run 60
  iapply swp_bind
  iapply swp_wX_bits (hrd := hrd)
  iframe
  inext
  iintro Hrd
  swp_run 10
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hrd Hrs1 HΨ Hfl]
  iexists w, tvn
  iframe

/-! ## The `wpLoop` rule -/

/-- **`lhu rd, imm(rs1)` from a shared halfword** at `va` (`rs1 + imm`, 2-aligned RAM), in
machine mode, through the accessor `readAUv` at a view at least `K`.  The continuation gets the
value `w` zero-extended in `rd`, the accessor's `Ψ w tvn` for the view `tvn` the load read at,
and the receipts of the hart's floors of the halfword's bytes at `tvn`. -/
theorem wp_m_lhu_auv [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 12) (rd rs1 : BitVec 5)
    (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5) (v a : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 2)
    (hal : va.toNat % 2 = 0) (K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * 2) → Nat → IProp GF) :
    instr (GF := GF) pc is_rvc (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 2)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
    readAUv cpu va 2 K ts Ψ ∗
    ▷ (∀ (w : BitVec (8 * 2)) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (pc + instrLen is_rvc) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) (BitVec.setWidth 64 w) -∗ gpr cpu rs1 (DFrac.own 1) a -∗
        Ψ w tvn -∗ floorLbs cpu va 2 tvn -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  subst haddr
  iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HAU, HΦ⟩
  iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
    (execSpec_lhu_auv cpu dq c hok pc _ imm rd rs1 hrd hrs1 v a hram hal K ts Ψ))
  iframe HI HmConf Hclock Hpc Htok Hrd Hrs1 HAU
  isplitl []
  · iexact HK
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hrd, Hrs1, HΨ, Hfl⟩
  iapply HΦ $$ %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HΨ Hfl

end MachCSL
