/-
MachCSL: a hart's store to a device register whose accessor may answer that the era is over
(lane `mach-toy`, task M3h).

A hart that keeps a link holding a share of a device's mirror must open its era's crash registry
inside the store's accessor, and there the registry may answer that the group has crashed,
`genDead genId`.  At a step of a live hart that answer cannot occur, but only the generation's
authority, which the state interpretation holds, refutes it.  So the accessor here may answer it
(`devWriteAUd`), and the rule refutes it.  `devWriteAU` passes to the new form
(`devWriteAU_dead`).

The path, bottom-up, each lemma its neighbour with the dead answer passed down.  Since task M2g
the base lemma itself takes the dead answer: `wpHartAt_lift_gen` (`MachCSL.Wp`) refutes it with
the generation's authority (`genAuth_dead`) where it has found the state at the hart's
generation, and so does `wpHartIn_lift_paid`.

* `wpHartIn_lift_paid_dead`: `wpHartIn_lift_paid`, by name;
* `swp_event_step_dead` and `swp_event_step_at_dead`: `swp_event_step_dep`, `swp_event_step` and
  `swp_event_step_at`;
* `swp_sail_mem_write_dev_dead`: the device leaf `swp_sail_mem_write_dev`
  (`MachCSL.WpSmodeDev`);
* `swp_checked_mem_write_dev1_M_dead`, `execSpec_sb_dev_dead`: the machine-mode stage and the
  execute-stage fact of `MachCSL.WpMmodeDev`;
* `wpIn_m_sb_dev_dead` at a bill, by the cycle schema `wpLoopIn_m_instr_tok`, and
  `wp_m_sb_dev_dead` at the empty bill.

Task M3h wrote this file beside a base in change, with a copy of the base lemma; task M2g folded
the copy into the base, and this file keeps what is new in it.
-/
import MachCSL.WpAt
import MachCSL.WpMmodeDev

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The accessor -/

/-- **The accessor of an `n`-byte MMIO write that may answer that the era is over**:
`devWriteAU` with the alternative `genDead genId` when it is opened. -/
def devWriteAUd (d : DevId) (off n : Nat) (w : BitVec (8 * n)) (Ψ : IProp GF) : IProp GF := iprop%
  |={⊤,∅}=> genDead (genId (GF := GF)) ∨ ∃ s : DevSt d, devFrag d s ∗
    ⌜((devSig d).write s off n w).isSome⌝ ∗
    ▷ (∀ s' : DevSt d, ⌜(devSig d).write s off n w = some s'⌝ -∗ devFrag d s' ={∅,⊤}=∗ Ψ)

/-- An accessor that never answers dead is one that may. -/
theorem devWriteAU_dead (d : DevId) (off n : Nat) (w : BitVec (8 * n)) (Ψ : IProp GF) :
    devWriteAU d off n w Ψ ⊢ devWriteAUd d off n w Ψ := by
  unfold devWriteAU devWriteAUd
  iintro H
  imod H with ⟨%s, Hfrag, %hsome, Hcont⟩
  imodintro
  iright
  iexists s
  iframe Hfrag Hcont
  ipureintro
  exact hsome

/-! ## The event rule -/

/-- **A step the ledger pays, whose callback may answer dead**: `wpHartIn_lift_paid`, whose
callback may answer it since task M2g folded the dead case into the base lemma. -/
theorem wpHartIn_lift_paid_dead (i : ThreadId) (B : OblIds) (cpu : CPU) (m : SailM Unit)
    (hm : m ≠ .pure ()) :
    (∀ σ, machInterp σ ={⊤,∅}=∗ genDead (genId (GF := GF)) ∨
      (⌜hartObsM cpu m σ = [] ∧ ∃ m' σ', hartStep cpu m σ m' σ'⌝ ∗
      ▷ ∀ m' σ', ⌜hartStep cpu m σ m' σ'⌝ -∗ £ 1 ={∅,⊤}=∗ machInterp σ' ∗ wpHartIn i B cpu m'))
    ⊢@{IProp GF} wpHartIn i B cpu m :=
  wpHartIn_lift_paid i B cpu m hm

/-- **The per-event rule whose callback may answer dead**: `swp_event_step_dep` and
`swp_event_step`, for an event that is silent at every machine, with the alternative
`genDead genId` in the callback's first update. -/
theorem swp_event_step_dead (cpu : CPU) {X : Type} (o : InstructionEffect)
    (k : InstructionEffect.ret o → SailM X) (Φ : X → IProp GF)
    (hsil : ∀ σ, hartObs cpu o σ = [] := by intro; rfl) :
    (∀ σ, machInterp σ ={⊤,∅}=∗ genDead (genId (GF := GF)) ∨
      (⌜(∃ v σ', evStep cpu o σ v σ') ∨ (∃ σ', blockedStep cpu o σ σ')⌝ ∗
      ▷ ∀ σ', (∀ (v : InstructionEffect.ret o), ⌜evStep cpu o σ v σ'⌝ -∗
                |={∅,⊤}=> machInterp σ' ∗ swp cpu (k v) Φ) ∧
              (⌜blockedStep cpu o σ σ'⌝ -∗
                |={∅,⊤}=> machInterp σ' ∗ swp cpu (.impure (.inl (.ok o)) k) Φ)))
    ⊢ swp cpu (.impure (.inl (.ok o)) k) Φ := by
  unfold swp
  iintro H %B %C %hC Hcont
  rw [hC.1]
  have hm : (FreeM.impure (.inl (.ok o)) (fun v => C (k v)) : SailM Unit) ≠ .pure () := nofun
  iapply wpHartIn_lift_paid_dead _ _ _ _ hm
  iintro %σ Hσ
  imod H $$ %σ Hσ with (#HD | ⟨%Hred, H⟩)
  · imodintro
    ileft
    iexact HD
  imodintro
  iright
  isplit
  · ipureintro
    refine ⟨hsil σ, ?_⟩
    rcases Hred with ⟨v, σ', hs⟩ | ⟨σ', hb⟩
    · exact ⟨C (k v), σ', Or.inl ⟨v, rfl, hs⟩⟩
    · exact ⟨_, σ', Or.inr ⟨hb, rfl⟩⟩
  inext
  iintro %m' %σ' %Hs _
  unfold hartStep at Hs
  rcases Hs with ⟨v, rfl, hs⟩ | ⟨hb, rfl⟩
  · ispecialize H $$ %σ'
    ihave H := BI.and_elim_l $$ H
    imod H $$ %v %hs with ⟨Hσ, Hswp⟩
    imodintro
    iframe Hσ
    iapply Hswp $$ %B %C %hC Hcont
  · ispecialize H $$ %σ'
    ihave H := BI.and_elim_r $$ H
    imod H $$ %hb with ⟨Hσ, Hswp⟩
    imodintro
    iframe Hσ
    rw [← hC.1]
    iapply Hswp $$ %B %C %hC Hcont

/-- `swp_event_step_dead` at a term that is the event: `swp_event_step_at`'s form. -/
theorem swp_event_step_at_dead (cpu : CPU) {X : Type} (m : SailM X) (o : InstructionEffect)
    (k : InstructionEffect.ret o → SailM X) (hm : m = .impure (.inl (.ok o)) k)
    (Φ : X → IProp GF) (hsil : ∀ σ, hartObs cpu o σ = [] := by intro; rfl) :
    (∀ σ, machInterp σ ={⊤,∅}=∗ genDead (genId (GF := GF)) ∨
      (⌜(∃ v σ', evStep cpu o σ v σ') ∨ (∃ σ', blockedStep cpu o σ σ')⌝ ∗
      ▷ ∀ σ', (∀ (v : InstructionEffect.ret o), ⌜evStep cpu o σ v σ'⌝ -∗
                |={∅,⊤}=> machInterp σ' ∗ swp cpu (k v) Φ) ∧
              (⌜blockedStep cpu o σ σ'⌝ -∗ |={∅,⊤}=> machInterp σ' ∗ swp cpu m Φ)))
    ⊢ swp cpu m Φ := by
  subst hm; exact swp_event_step_dead cpu o k Φ hsil

/-! ## The device leaf -/

/-- **An MMIO write inside a `devWriteAUd`**: `swp_sail_mem_write_dev` with the accessor that may
answer dead, which the event rule refutes. -/
theorem swp_sail_mem_write_dev_dead (cpu : CPU) {n nt : Nat}
    (req : Mem_request n nt Arch.addr_size Arch.addr_space Arch.mem_acc)
    (bytes : Vector (BitVec 8) n) (tags : Vector Bool nt)
    (pa : PAddr) (hpa : req.address = pa) (d : DevId) (off : Nat)
    (hdec : devDecode pa = some (d, off)) (hdev : devBytes pa n)
    (hn : 0 < n) (w' : BitVec (8 * n)) (hv : vecbytes_to_bitvec bytes = w')
    (Ψ : IProp GF) (Φ : Result (Option Bool) Unit → IProp GF) :
    devWriteAUd d off n w' Ψ ∗ ▷ (Ψ -∗ Φ (.Ok none))
    ⊢ swp cpu (LeanRV64D.ArchSem.sail_mem_write req bytes tags) Φ := by
  subst hpa hv
  unfold devWriteAUd
  iintro ⟨HAU, HΦ⟩
  iapply swp_event_step_at_dead cpu (LeanRV64D.ArchSem.sail_mem_write req bytes tags)
    (.memWrite (memReq req) (vecbytes_to_bitvec bytes) (vecbool_to_bitvec tags))
    (fun v => FreeM.pure (memWriteAns v)) (sail_mem_write_def req bytes tags) Φ
  iintro %σ Hσ
  -- the reservations are RAM's: the write is never blocked
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  ihave %hmm : ⌜mmOk σ⌝ $$ [Hmm]
  · iapply memModel_mmOk $$ Hmm
  ihave Hσ := Hclose $$ %σ %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
  have hnb : ¬ othersReserve σ.resv cpu req.address n := not_othersReserve_dev hmm hdev
  imod HAU with (#HD | ⟨%s, Hfrag, %hsome, Hcont⟩)
  · -- the accessor answers that the era is over
    imodintro
    ileft
    iexact HD
  icases machInterp_acc_dev σ d $$ Hσ with ⟨Hauth, Hclose⟩
  ihave %hs := devAgreeAt _ d (σ.devs.st d) s $$ [Hauth Hfrag]
  case' _ => iframe
  subst hs
  obtain ⟨s', hwr⟩ := Option.isSome_iff_exists.1 hsome
  have hdw : devWrite σ.devs req.address n (vecbytes_to_bitvec bytes) = some (σ.devs.set d s') :=
    devWrite_some hdec hwr
  imod (devUpdateAt _ d (σ.devs.st d) (σ.devs.st d) s') $$ [Hauth Hfrag] with ⟨Hauth, Hfrag⟩
  · iframe
  imodintro
  iright
  isplit
  · ipureintro
    exact Or.inl ⟨.ok (), _, Or.inl ⟨hdev, _, hdw, rfl, rfl⟩⟩
  inext
  iintro %σ'
  isplit
  · iintro %v %Hev
    rcases Hev with ⟨_, ds₀, hdw', rfl, rfl⟩ | ⟨hr, _⟩
    · rw [hdw] at hdw'
      obtain rfl := Option.some.inj hdw'
      ihave HΨ := Hcont $$ %s' %hwr Hfrag
      imod HΨ
      imodintro
      isplitl [Hauth Hclose]
      · iapply Hclose $$ %s' Hauth
      · iapply swp_ret
        iapply HΦ $$ HΨ
    · exact absurd hr (not_ramBytes_of_devBytes hdev hn)
  · iintro %Hbk
    exact absurd Hbk.1 hnb

/-! ## The machine-mode stage and the execute stage -/

set_option swp_run.memStop true in
/-- A one-byte data store to a device register, in machine mode, through an accessor that may
answer dead: `swp_checked_mem_write_dev1_M` with the leaf `swp_sail_mem_write_dev_dead`. -/
theorem swp_checked_mem_write_dev1_M_dead (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c)
    (pa : BitVec 64) (hpmp : MConf.pmpOkAt (GF := GF) c pa 1) (data : BitVec (8 * 1))
    (d : DevId) (off : Nat) (hdec : devDecode pa = some (d, off)) (hio : devByteOk pa)
    (Ψ : IProp GF) (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    mConf cpu dq c ∗ devWriteAUd d off 1 data Ψ ∗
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
  mem_iapply (swp_sail_mem_write_dev_dead cpu) pa rfl d off hdec (devByteOk_devBytes hio)
    (by decide) data (vecbytes_to_bitvec_to_bytes_le_1 _) Ψ
  iframe HAU
  inext
  iintro HΨ
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf HΨ

/-- **The execute stage of `sb rs2, imm(rs1)` to a device register through an accessor that may
answer dead** (`rs1 ≠ 0`, `rs2 ≠ 0`), in machine mode: `execSpec_sb_dev` with
`devWriteAUd`. -/
theorem execSpec_sb_dev_dead (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (hrs1 : rs1 ≠ 0#5)
    (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64) (d : DevId) (off : Nat) (Ψ : IProp GF)
    (hdec : devDecode (a + BitVec.signExtend 64 imm) = some (d, off))
    (hio : devByteOk (a + BitVec.signExtend 64 imm))
    (hpmp : MConf.pmpOkAt (GF := GF) c (a + BitVec.signExtend 64 imm) 1) :
    execSpec (GF := GF) cpu dq c c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) pc npc₀ npc₀
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
        devWriteAUd d off 1 (BitVec.extractLsb' 0 8 v) Ψ)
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
  iapply (swp_checked_mem_write_dev1_M_dead cpu dq c hok _ hpmp _ d off hdec hio Ψ)
  iframe HmConf HAU
  inext
  iintro HmConf HΨ
  mconf_cases HmConf
  swp_run 30
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hrs1 Hrs2 HΨ]
  iframe

/-! ## The instruction's rules -/

/-- **`sb rs2, imm(rs1)` to a device register at a bill, through an accessor that may answer
dead**: the cycle schema at a bill `wpLoopIn_m_instr_tok` and `execSpec_sb_dev_dead`.  It costs
`hartLarge` of each obligation of `B`. -/
theorem wpIn_m_sb_dev_dead [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64)
    (d : DevId) (off : Nat) (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va)
    (hdec : devDecode va = some (d, off)) (hio : devByteOk va)
    (hpmp : MConf.pmpOkAt (GF := GF) c va 1) (Ψ : IProp GF) :
    Obl.fuels B hartLarge ∗
    instr (GF := GF) pc false (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
    devWriteAUd d off 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  subst haddr
  iintro ⟨Hf, HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  iapply (wpLoopIn_m_instr_tok B cpu dq c c hok pc _ _ _ _
    (execSpec_sb_dev_dead cpu dq c hok pc _ imm rs1 rs2 hrs1 hrs2 a v d off Ψ hdec hio hpmp))
  iframe Hf HI HmConf Hclock Hpc Htok Hrs1 Hrs2 HAU
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hrs1, Hrs2, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ

/-- **`sb rs2, imm(rs1)` to a device register at the empty bill, through an accessor that may
answer dead**: `wp_m_sb_dev` with `devWriteAUd`. -/
theorem wp_m_sb_dev_dead [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 12)
    (rs1 rs2 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64)
    (d : DevId) (off : Nat) (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va)
    (hdec : devDecode va = some (d, off)) (hio : devByteOk va)
    (hpmp : MConf.pmpOkAt (GF := GF) c va 1) (Ψ : IProp GF) :
    instr (GF := GF) pc is_rvc (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
    devWriteAUd d off 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen is_rvc) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  subst haddr
  iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
    (execSpec_sb_dev_dead cpu dq c hok pc _ imm rs1 rs2 hrs1 hrs2 a v d off Ψ hdec hio hpmp))
  iframe HI HmConf Hclock Hpc Htok Hrs1 Hrs2 HAU
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hrs1, Hrs2, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ

end MachCSL
