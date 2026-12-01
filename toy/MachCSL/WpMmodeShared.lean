/-
MachCSL: a plain load of a shared word, and a store to a shared word, in machine mode.

A shared word is a word in RAM that no hart owns: an invariant holds its byte histories, and
each access opens it through an accessor.  An accessor is a view shift that hands out the
histories around the access's step and takes them back.  The supervisor-mode rules of this
kind are `wp_s_lw_aur` and `wp_s_sw_au` (`MachCSL.WpSmodeFenceFloor`, `MachCSL.WpSmodeAuRules`).
The machine-mode rules here are their counterparts at width 8, `ld` and `sd`, beside the owned
forms `wp_m_ld` and `wp_m_sd` (`MachCSL.WpStore`).

The load reads each byte's history at one view, a position of the store order at or past the
hart's floor of the byte, so it may return an old value.  The load's accessor `readAUv` is
`MachCSL.readAU` whose postcondition may depend on that view.  The rule also hands the
receipts of the hart's floors of the word's bytes at the view, `floorLbs`: the leaf mints them
through the bridge `memModel_load_floor` (`MachCSL.Wp`).  A store may be blocked by another
hart's reservation; the leaf `swp_sail_mem_write_plain_au` retries it and opens the accessor
once, at the step that lands.

A receipt bounds the hart's floor from below.  The liveness proof of stage M2 will need the
other direction as well: after a load the floor of each byte is the load's view, so a load
after which the floor has passed a store's position read at or past that store.  These rules
do not state it.

New here, beside the rules: the accessor `readAUv`, the load's leaf
`swp_sail_mem_read_plain_auv`, and the machine-mode stages of both accesses
(`swp_checked_mem_read_load8_M_auv`, `swp_checked_mem_write_store8_M_au`, `execSpec_ld_auv`,
`execSpec_sd_au`).  The store's accessor is the existing `writeAU`.
-/
import MachCSL.WpStore
import MachCSL.WpAtomic
import MachCSL.WpSmodeAuDefs

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The receipts and the load's accessor -/

/-- The hart's floor of each of the `n` bytes at `pa` has passed `t`. -/
abbrev floorLbs (cpu : CPU) (pa : PAddr) (n t : Nat) : IProp GF :=
  [∗list] j ∈ List.range n, floorLb cpu (pa + BitVec.ofNat 64 j) t

/-- The accessor of a plain load by `cpu` whose view is at least `K`, with the view named: it
is `MachCSL.readAU` whose postcondition `Ψ w tvn` may depend on the view `tvn` the value `w`
was read at. -/
def readAUv (cpu : CPU) (pa : PAddr) (n K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * n) → Nat → IProp GF) : IProp GF := iprop%
  ([∗list] p ∈ ts, authoredBy p.1 p.2) ∗
  (|={⊤,∅}=> ∃ (dqs : Nat → DFrac) (Hs : Nat → Hist),
    histBytes pa n dqs Hs ∗ ⌜∀ j, j < n → Hs j ≠ []⌝ ∗
    ▷ (∀ (w : BitVec (8 * n)) (tvn : Nat), ⌜K ≤ tvn⌝ -∗ ⌜readsAre (hartAgent cpu) tvn Hs n w⌝ -∗
        ⌜authorsAre ts n Hs⌝ -∗ histBytes pa n dqs Hs ={∅,⊤}=∗ Ψ w tvn))

/-- The postcondition may be weakened, as for `MachCSL.readAU`. -/
theorem readAUv_wand (cpu : CPU) (pa : PAddr) (n K : Nat) (ts : List (Nat × Agent))
    (Ψ Ψ' : BitVec (8 * n) → Nat → IProp GF) :
    readAUv cpu pa n K ts Ψ ⊢ ▷ (∀ w tvn, Ψ w tvn -∗ Ψ' w tvn) -∗ readAUv cpu pa n K ts Ψ' := by
  unfold readAUv
  iintro ⟨#Hts, H⟩ HW
  iframe Hts
  imod H with ⟨%dqs, %Hs, Hb, %hne, Hcont⟩
  imodintro
  iexists dqs, Hs
  iframe Hb
  isplit
  · ipureintro; exact hne
  inext
  iintro %w %tvn %h1 %h2 %h3 Hb
  imod Hcont $$ %w %tvn %h1 %h2 %h3 Hb with HΨ
  imodintro
  iapply HW $$ %w %tvn HΨ

/-- `MachCSL.readAU` is the accessor whose postcondition ignores the view. -/
theorem readAU_readAUv (cpu : CPU) (pa : PAddr) (n K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * n) → IProp GF) :
    readAU cpu pa n K ts Ψ ⊢ readAUv cpu pa n K ts (fun w _ => Ψ w) := by
  unfold readAU readAUv
  iintro H
  iexact H

/-! ## The load's leaf -/

/-- A plain load of bytes inside a `readAUv`: the value is each byte's history read at one view
`tvn`, at least `K`, by this hart, and the continuation also gets the receipts of the hart's
floors of the bytes at `tvn`.  The twin of `MachCSL.swp_sail_mem_read_plain_au`, with the
bridge `memModel_load_floor` in place of `memModel_load`. -/
theorem swp_sail_mem_read_plain_auv (cpu : CPU) {n nt : Nat}
    (req : Mem_request n nt Arch.addr_size Arch.addr_space Arch.mem_acc)
    (hk : akPlain req.access_kind = true) (K : Nat) (ts : List (Nat × Agent))
    (Φ : Result ((Vector (BitVec 8) n) × (Vector Bool nt)) Unit → IProp GF) :
    viewLb cpu K ∗
    readAUv cpu req.address n K ts (fun w tvn =>
      iprop(floorLbs cpu req.address n tvn -∗ Φ (.Ok (bitvec_to_vecbytes w, bitvec_to_vecbool 0#nt))))
    ⊢ swp cpu (LeanRV64D.ArchSem.sail_mem_read req) Φ := by
  unfold readAUv
  iintro ⟨#HK, #Hts, H⟩
  have hk' : akIfetch req.access_kind = false ∧ akExcl req.access_kind = false := by
    unfold akPlain at hk
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
    exact hk
  iapply swp_event_at cpu (LeanRV64D.ArchSem.sail_mem_read req) (.memRead (memReq req))
    (fun v => FreeM.pure (memReadAns v)) (sail_mem_read_def req) Φ
    (fun _ _ hb => by
      have h1 : akExcl req.access_kind = true := hb.1
      rw [hk'.2] at h1
      exact absurd h1 (by decide))
  iintro %σ Hσ
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  imod H with ⟨%dqs, %Hs, Hb, %hne, Hcont⟩
  ihave %hget : ⌜histsAt σ.mem req.address n Hs⌝ $$ [Hmem Hb]
  · iapply histBytes_valid σ.mem req.address n dqs Hs $$ [Hmem Hb]
    iframe
  ihave %hmm : ⌜mmOk σ⌝ $$ [Hmm]
  · iapply memModel_mmOk $$ Hmm
  ihave %hK : ⌜K ≤ σ.tv cpu⌝ $$ [Hmm HK]
  · iapply memModel_viewLb _ σ cpu K $$ [Hmm HK]
    iframe Hmm
    iexact HK
  ihave %hau : ⌜∀ p ∈ ts, 1 ≤ p.1 ∧ σ.log[p.1 - 1]? = some p.2⌝ $$ [Hmm Hts]
  · iapply memModel_authors _ σ ts $$ [Hmm Hts]
    iframe Hmm
    iexact Hts
  have hauthors : authorsAre ts n Hs := by
    intro p hp j hj e he het
    exact histOk_author_eq σ.log (Hs j) (hmm.1 _ _ (hget j hj)) e he p.1 p.2
      (hau p hp).1 (hau p hp).2 het
  have hram : ramBytes req.address n := ramBytes_of_cells hmm.2.2.2.1 (fun j hj => ⟨Hs j, hget j hj⟩)
  imodintro
  isplit
  · ipureintro
    obtain ⟨w, hw⟩ := exists_read_top σ (hartAgent cpu) req.address n Hs hmm hget hne
    refine ⟨.ok (w, 0#nt), σ.afterLoad cpu req.address n σ.top, Or.inr (Or.inr (Or.inl
      ⟨hram, hk, σ.top, w, (hmm.2.1 cpu).1, le_refl _, ?_, hw, rfl, rfl⟩))⟩
    intro j _
    exact (hmm.2.1 cpu).2.2.2 _
  inext
  iintro %v' %σ' %Hev
  rcases Hev with ⟨hdev, w₀, ds₀, hdr, _, _⟩ | ⟨_, hif, _⟩ |
    ⟨_, _, tvn, w', htv, htop, hcoh, hrd', rfl, rfl⟩ | ⟨_, hex', _⟩
  · exact absurd hdev (not_devBytes_of_ramBytes hram (devRead_pos hdr))
  · rw [hk'.1] at hif
    exact absurd hif (by decide)
  · imod memModel_load_floor _ σ cpu req.address n tvn htop hcoh hram $$ Hmm with ⟨Hmm, Hfl⟩
    have hreads : readsAre (hartAgent cpu) tvn Hs n w' := by
      intro j hj
      have := hrd' j hj
      unfold FlatMem.read at this
      rw [hget j hj, Option.bind_some] at this
      exact this
    imod Hcont $$ %w' %tvn %(by omega) %hreads %hauthors Hb with HΦ
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %(σ.afterLoad cpu req.address n tvn) %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply swp_ret
      iapply HΦ $$ Hfl
  · rw [hk'.2] at hex'
    exact absurd hex' (by decide)

/-! ## The physical stages in machine mode -/

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- An 8-byte aligned plain load from RAM inside a `readAUv`, in machine mode. -/
theorem swp_checked_mem_read_load8_M_auv (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → Nat → IProp GF)
    (Φ : Result ((BitVec (8 * 8)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    mConf cpu dq c ∗ viewLb cpu K ∗ readAUv cpu pa 8 K ts Ψ ∗
    ▷ (mConf cpu dq c -∗ ∀ w tvn, Ψ w tvn -∗ floorLbs cpu pa 8 tvn -∗ Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (MemoryAccessType.Load mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine (physaddr.Physaddr pa) 8 false false false false) Φ := by
  iintro ⟨HmConf, #HK, HAU, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  have hpma := matching_pma_ram pa 8 hram (by decide) (by decide)
  have hclint := within_clint_ram pa 8 hram
  have halign := is_aligned_paddr_of pa 8 (by decide) hal
  unfold checked_mem_read
  swp_run 60
  iapply swp_bind
  iapply (hok.2 cpu dq pa 8 _ _ (by simp [kernelAccess]) hram)
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 80
  iapply swp_bind
  mem_iapply (swp_sail_mem_read_plain_auv cpu) rfl K ts
  isplit
  · iexact HK
  iapply readAUv_wand cpu pa 8 K ts Ψ $$ HAU
  inext
  iintro %w %tvn HΨ Hfl
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf %w %tvn HΨ Hfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option swp_run.memStop true in
/-- An 8-byte aligned store into the bytes of a `writeAU`, in machine mode.  The leaf retries a
store that another hart's reservation blocks. -/
theorem swp_checked_mem_write_store8_M_au (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pa : BitVec 64) (data : BitVec (8 * 8)) (hram : inRam pa 8)
    (hal : pa.toNat % 8 = 0) (r : Option Resv) (Ψ : IProp GF)
    (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    mConf cpu dq c ∗ resvFragAny cpu r ∗ writeAU cpu pa 8 data Ψ ∗
    ▷ (mConf cpu dq c -∗ resvFrag cpu none false -∗ Ψ -∗ Φ (.Ok true))
    ⊢ swp cpu (checked_mem_write (physaddr.Physaddr pa) 8 data
        (MemoryAccessType.Store mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine () false false false) Φ := by
  iintro ⟨HmConf, Hfrag, HAU, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  have hpma := matching_pma_ram pa 8 hram (by decide) (by decide)
  have hclint := within_clint_ram pa 8 hram
  have halign := is_aligned_paddr_of pa 8 (by decide) hal
  unfold checked_mem_write
  swp_run 60
  iapply swp_bind
  iapply (hok.2 cpu dq pa 8 _ _ (by simp [kernelAccess]) hram)
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 80
  iapply swp_bind
  mem_iapply (swp_sail_mem_write_plain_au cpu) data (vecbytes_to_bitvec_to_bytes_le_8 _) rfl r
  iframe Hfrag
  iapply writeAU_wand cpu pa 8 data Ψ $$ HAU
  inext
  iintro HΨ Hfrag
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf Hfrag HΨ

/-! ## The execute stages in machine mode -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `ld rd, imm(rs1)` (`rd ≠ 0`, `rs1 ≠ 0`, `rd ≠ rs1`) from an 8-aligned RAM word inside a
`readAUv`: `rd` gets the value `w` read at the view `tvn`, beside the accessor's `Ψ w tvn` and
the receipts of the hart's floors of the word's bytes at `tvn`. -/
theorem execSpec_ld_auv (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5)
    (v a : BitVec 64) (hram : inRam (a + BitVec.signExtend 64 imm) 8)
    (hal : (a + BitVec.signExtend 64 imm).toNat % 8 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → Nat → IProp GF) :
    execSpec (GF := GF) cpu dq c c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) pc npc₀ npc₀
      iprop(gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
        readAUv cpu (a + BitVec.signExtend 64 imm) 8 K ts Ψ)
      iprop(∃ (w : BitVec 64) (tvn : Nat), gpr cpu rd (DFrac.own 1) w ∗ gpr cpu rs1 (DFrac.own 1) a ∗
        Ψ w tvn ∗ floorLbs cpu (a + BitVec.signExtend 64 imm) 8 tvn) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrd, Hrs1, #HK, HAU⟩, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  unfold execute
  have hva := is_aligned_vaddr_of (a + BitVec.signExtend 64 imm) 8 hal
  have hsplit := split_on_page_boundary_8 (a + BitVec.signExtend 64 imm) hal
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
  iapply (swp_checked_mem_read_load8_M_auv cpu dq c hok _ hram hal K ts Ψ)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `sd rs2, imm(rs1)` (`rs1 ≠ 0`, `rs2 ≠ 0`, `rs1 ≠ rs2`) into the 8-aligned RAM word of a
`writeAU`: the accessor takes `rs2`'s value.  The store clears the hart's reservation inside
the context token. -/
theorem execSpec_sd_au [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5)
    (a v : BitVec 64) (hram : inRam (a + BitVec.signExtend 64 imm) 8)
    (hal : (a + BitVec.signExtend 64 imm).toNat % 8 = 0) (Ψ : IProp GF) :
    execSpec (GF := GF) cpu dq c c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 8)) pc npc₀ npc₀
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ ctxTok cpu curCtx ∗
        writeAU cpu (a + BitVec.signExtend 64 imm) 8 v Ψ)
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ ctxTok cpu curCtx ∗ Ψ) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrs1, Hrs2, Htok, HAU⟩, HΦ⟩
  mconf_cases HmConf
  obtain ⟨hMIE, hMPRV⟩ := hok.1
  unfold execute
  have hva := is_aligned_vaddr_of (a + BitVec.signExtend 64 imm) 8 hal
  have hsplit := split_on_page_boundary_8 (a + BitVec.signExtend 64 imm) hal
  have hpma := matching_pma_ram (a + BitVec.signExtend 64 imm) 8 hram (by decide) (by decide)
  have hclint := within_clint_ram (a + BitVec.signExtend 64 imm) 8 hram
  have halign := is_aligned_paddr_of (a + BitVec.signExtend 64 imm) 8 (by decide) hal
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
  iapply (hok.2 cpu dq _ 8 _ _ (by simp [kernelAccess]) hram)
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 100
  iapply swp_bind
  mconf_intro HmConf
  icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r, Hfrag⟩
  iapply (swp_checked_mem_write_store8_M_au cpu dq c hok _ v hram hal r Ψ)
  iframe HmConf Hfrag HAU
  inext
  iintro HmConf Hfrag HΨ
  ihave Htok := ctxTok_introB cpu curCtx none false $$ [Hctx Hfrag]
  · iframe
  mconf_cases HmConf
  swp_run 30
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hrs1 Hrs2 Htok HΨ]
  iframe

/-! ## The `wpLoop` rules -/

/-- **`ld rd, imm(rs1)` from a shared word** at `va` (`rs1 + imm`, 8-aligned RAM), in machine
mode, through the accessor `readAUv` at a view at least `K`.  The continuation gets the value
`w` in `rd`, the accessor's `Ψ w tvn` for the view `tvn` the load read at, and the receipts
of the hart's floors of the word's bytes at `tvn`. -/
theorem wp_m_ld_auv [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 12) (rd rs1 : BitVec 5)
    (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5) (v a : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 8)
    (hal : va.toNat % 8 = 0) (K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * 8) → Nat → IProp GF) :
    instr (GF := GF) pc is_rvc (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
    readAUv cpu va 8 K ts Ψ ∗
    ▷ (∀ (w : BitVec 64) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (pc + instrLen is_rvc) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) w -∗ gpr cpu rs1 (DFrac.own 1) a -∗ Ψ w tvn -∗
        floorLbs cpu va 8 tvn -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  subst haddr
  iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HAU, HΦ⟩
  iapply (wpLoop_m_instr_tok cpu dq c c hok pc _ is_rvc _ _ _
    (execSpec_ld_auv cpu dq c hok pc _ imm rd rs1 hrd hrs1 v a hram hal K ts Ψ))
  iframe HI HmConf Hclock Hpc Htok Hrd Hrs1 HAU
  isplitl []
  · iexact HK
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hrd, Hrs1, HΨ, Hfl⟩
  iapply HΦ $$ %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HΨ Hfl

/-- **`sd rs2, imm(rs1)` to a shared word** at `va` (`rs1 + imm`, 8-aligned RAM), in machine
mode, through the accessor `writeAU`: the accessor takes `rs2`'s value `v` and its
postcondition `Ψ` comes back.  A store that another hart's reservation blocks is retried, and
the accessor is opened once, at the step that lands. -/
theorem wp_m_sd_au [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (is_rvc : Bool) (imm : BitVec 12) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 8)
    (hal : va.toNat % 8 = 0) (Ψ : IProp GF) :
    instr (GF := GF) pc is_rvc (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 8)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ writeAU cpu va 8 v Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen is_rvc) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  subst haddr
  iintro ⟨HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  icases ctxTok_resvAny cpu curCtx $$ Htok with ⟨Hown, Hresv⟩
  iapply wpLoop_m_instr cpu dq c c hok pc _ is_rvc _
    iprop(ownCtx cpu curCtx ∗ gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
      writeAU cpu (a + BitVec.signExtend 64 imm) 8 v Ψ) _
    ((execSpec_sd_au cpu dq c hok pc _ imm rs1 rs2 hrs1 hrs2 a v hram hal Ψ).pre (by
      iintro ⟨Hresv, Hown, Hrs1, Hrs2, HAU⟩
      iframe Hrs1 Hrs2 HAU
      iapply ctxTok_of_resvAny cpu curCtx
      iframe))
  iframe
  inext
  iintro HmConf Hclock Hpc ⟨Hrs1, Hrs2, Htok, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ

end MachCSL
