/-
MachCSL: the plain load of a shared halfword with a wait on the visibility of a store, in machine
mode (lane `mach-toy`, task M2c).

`lhu rd, imm(rs1)` with a wait is the 8-byte load's with the width changed, as
`MachCSL.WpMmodeShared2` is `MachCSL.WpMmodeShared`'s.  The stage and the execute-stage fact are
the scripts of `swp_checked_mem_read_load2_M_auv` and `execSpec_lhu_auv` run again with the leaf
of the wait, `swp_sail_mem_read_plain_auv_wit` (`MachCSL.WpMmodeWait`), which is generic in the
width.  The rule at a bill, `wpIn_m_lhu_wait`, is the cycle schema at a bill and the execute-stage
fact, as `wpIn_m_ld_wait` (`MachCSL.WpAt`).  The primary's poll of the disk will need it when it
waits there.
-/
import MachCSL.WpMmodeWait
import MachCSL.WpMmodeShared2
import MachCSL.WpAt

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The physical stage -/

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- A 2-byte aligned plain load from RAM inside a `readAUv`, in machine mode, with a wait on
`fresh threadId t aw` for a byte `aw` of the halfword: `swp_checked_mem_read_load2_M_auv` with the
witness, `topLb t` and the outcome. -/
theorem swp_checked_mem_read_load2_M_auv_wit (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pa : BitVec 64) (hram : inRam pa 2) (hal : pa.toNat % 2 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 2) → Nat → IProp GF)
    (t : Nat) (aw : PAddr) (haw : ∃ j, j < 2 ∧ aw = pa + BitVec.ofNat 64 j) (e : Nat)
    (kw : FairWitId)
    (Φ : Result ((BitVec (8 * 2)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗
    mConf cpu dq c ∗ viewLb cpu K ∗ readAUv cpu pa 2 K ts Ψ ∗
    ▷ (mConf cpu dq c -∗ ∀ w tvn, Ψ w tvn -∗ floorLbs cpu pa 2 tvn -∗ waitOut kw t aw e tvn -∗
        Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (MemoryAccessType.Load mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine (physaddr.Physaddr pa) 2 false false false false) Φ := by
  iintro ⟨#Hw, #Ht, HmConf, #HK, HAU, HΦ⟩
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
  mem_iapply (swp_sail_mem_read_plain_auv_wit cpu) rfl (ramBytes_of_inRam hram) K ts t aw haw e kw
  iframe Hw Ht HK
  iapply readAUv_wand cpu pa 2 K ts Ψ $$ HAU
  inext
  iintro %w %tvn HΨ Hfl Hout
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf %w %tvn HΨ Hfl Hout

/-! ## The execute stage -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The execute stage of `lhu rd, imm(rs1)` with a wait** (`rd ≠ 0`, `rs1 ≠ 0`, `rd ≠ rs1`) on
`fresh threadId t aw` for a byte `aw` of a 2-aligned RAM halfword inside a `readAUv`, a store `t`
that exists and a fairness witness `kw` allocated at the count `e`: `execSpec_lhu_auv` with the
witness and `topLb t` in front and the outcome `waitOut kw t aw e tvn` beside the value. -/
theorem execSpec_lhu_auv_wit (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5)
    (v a : BitVec 64) (hram : inRam (a + BitVec.signExtend 64 imm) 2)
    (hal : (a + BitVec.signExtend 64 imm).toNat % 2 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 2) → Nat → IProp GF)
    (t : Nat) (aw : PAddr) (haw : ∃ j, j < 2 ∧ aw = a + BitVec.signExtend 64 imm + BitVec.ofNat 64 j)
    (e : Nat) (kw : FairWitId) :
    execSpec (GF := GF) cpu dq c c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 2)) pc npc₀ npc₀
      iprop(Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗
        gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
        readAUv cpu (a + BitVec.signExtend 64 imm) 2 K ts Ψ)
      iprop(∃ (w : BitVec (8 * 2)) (tvn : Nat), gpr cpu rd (DFrac.own 1) (BitVec.setWidth 64 w) ∗
        gpr cpu rs1 (DFrac.own 1) a ∗ Ψ w tvn ∗ floorLbs cpu (a + BitVec.signExtend 64 imm) 2 tvn ∗
        waitOut kw t aw e tvn) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨#Hw, #Ht, Hrd, Hrs1, #HK, HAU⟩, HΦ⟩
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
  iapply (swp_checked_mem_read_load2_M_auv_wit cpu dq c hok _ hram hal K ts Ψ t aw haw e kw)
  iframe HmConf HAU Hw Ht HK
  inext
  iintro HmConf %w %tvn HΨ Hfl Hout
  mconf_cases HmConf
  swp_run 60
  iapply swp_bind
  iapply swp_wX_bits (hrd := hrd)
  iframe
  inext
  iintro Hrd
  swp_run 10
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hrd Hrs1 HΨ Hfl Hout]
  iexists w, tvn
  iframe

/-! ## The rule at a bill -/

/-- **`lhu rd, imm(rs1)` from a shared halfword at a bill, with a wait** on `fresh i t aw` for a
byte `aw` of the halfword, a store `t` that exists (`topLb t`) and a fairness witness allocated at
the count `e`: `wpIn_m_ld_wait` at width 2, with the halfword zero-extended into `rd`. -/
theorem wpIn_m_lhu_wait [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5)
    (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5) (v a : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 2)
    (hal : va.toNat % 2 = 0) (K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * 2) → Nat → IProp GF) (t : Nat) (aw : PAddr)
    (haw : ∃ j, j < 2 ∧ aw = va + BitVec.ofNat 64 j) (e : Nat) (kw : FairWitId) :
    Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗ Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, true, 2)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
    readAUv cpu va 2 K ts Ψ ∗
    ▷ (∀ (w : BitVec (8 * 2)) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) (BitVec.setWidth 64 w) -∗ gpr cpu rs1 (DFrac.own 1) a -∗
        Ψ w tvn -∗ floorLbs cpu va 2 tvn -∗ waitOut kw t aw e tvn -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  subst haddr
  iintro ⟨#Hw, #Ht, Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HAU, HΦ⟩
  iapply (wpLoopIn_m_instr_tok B cpu dq c c hok pc _ _ _ _
    (execSpec_lhu_auv_wit cpu dq c hok pc _ imm rd rs1 hrd hrs1 v a hram hal K ts Ψ t aw haw e kw))
  iframe Hf HI HmConf Hclock Hpc Htok Hrd Hrs1 HAU
  iframe #
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hrd, Hrs1, HΨ, Hfl, Hout⟩
  iapply HΦ $$ %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HΨ Hfl Hout

end MachCSL
