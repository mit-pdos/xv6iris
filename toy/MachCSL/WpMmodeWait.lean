/-
MachCSL: the plain load of a shared word with a wait on the visibility of a store, in machine
mode (lane `mach-toy`, task M2c).

A hart waits on a store at position `t` of the store order by loading a byte `aw` of it again
and again.  The visibility assumption `fresh i t aw` says that such a hart infinitely often reads
at or past `t`.  The hart holds a fairness witness of it, allocated at the count `e`.  The load
with a wait names the witness: if it reads at or past `t`, the attempt is granted; if it reads
before `t`, it is refused, and the witness has a credit, which pays the next lap, or the
assumption was granted before this load.  `waitOut` is that outcome.

The leaf is `swp_sail_mem_read_plain_auv_wit`: the plain read of `n` bytes through the accessor
`readAUv`, as `swp_sail_mem_read_plain_auv` (`MachCSL.WpMmodeShared`), with the witness, the
receipt `topLb t` that store `t` exists, and the outcome in the continuation.  It is
`swp_memRead_wit` (`MachCSL.WpAtThread`) at the Sail primitive.  The stage of the 8-byte load and
its execute-stage fact are the main tree's scripts of `swp_checked_mem_read_load8_M_auv` and
`execSpec_ld_auv` run again with the new leaf.  The rule at a bill is `wpIn_m_ld_wait`
(`MachCSL.WpAt`); the halfword load is in `MachCSL.WpMmodeWait2`.

The stale grant.  The leaf is uniform in the counts, so a refused attempt may find the witness
stale: `Fair.granted (fresh threadId t aw) (e + 1)`.  Such a grant came from an earlier load of
`aw` by the same hart at a view at or past `t`, which left the hart's floor of `aw` at or past
`t`.  A load reads at or past its floor (`memModel_floorLb_load`), so this load would not have
been refused.  The base does not keep that floor's receipt today; `waitOut_rcpt` is the step
the leaf will take once it does.
-/
import MachCSL.WpMmodeShared
import MachCSL.WpAtThread

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Lantana

/-! ## Two facts of the model -/

/-- An access inside RAM has every byte in RAM. -/
theorem ramBytes_of_inRam {pa : PAddr} {n : Nat} (h : inRam pa n) : ramBytes pa n := by
  intro j hj
  unfold inRam ramBase ramEnd at *
  have hpa := pa.isLt
  have hj' : j < 2 ^ 64 := by omega
  have hlt : pa.toNat + j < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hlt]
  omega

/-- The machine after a plain load names the view the load read at: the hart's coherence floor
of each byte of the footprint is that view. -/
theorem MState.afterLoad_view_eq {σ : MState} {cpu : CPU} {pa a : PAddr} {n tv tv' : Nat}
    (ha : ∃ j, j < n ∧ a = pa + BitVec.ofNat 64 j)
    (h : σ.afterLoad cpu pa n tv = σ.afterLoad cpu pa n tv') : tv = tv' := by
  have := congrArg (fun s : MState => (s.hr cpu).coh a) h
  simpa [MState.afterLoad, updCpu, HRead.afterLoad, ha] using this

/-- A plain load of RAM reads at a view at or past the hart's coherence floor of each byte of its
footprint. -/
theorem evStep_load_coh {σ : MState} {cpu : CPU} {req : MemRequest}
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {v : InstructionEffect.ret (.memRead req)} {tv : Nat}
    (hev : evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv)) :
    (σ.hr cpu).cohOk req.pa req.size tv := by
  have hp' : akIfetch req.accessKind = false ∧ akExcl req.accessKind = false := by
    unfold akPlain at hp
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
    exact hp
  rcases hev with ⟨hdev, _, _, hdr, -, -⟩ | ⟨-, hif, -⟩ |
    ⟨-, -, tvn, _, -, -, hcoh, -, -, hσ⟩ | ⟨-, hex, -⟩
  · exact absurd hdev (not_devBytes_of_ramBytes hr (devRead_pos hdr))
  · rw [hp'.1] at hif
    exact absurd hif (by decide)
  · intro j hj
    rw [MState.afterLoad_view_eq ⟨j, hj, rfl⟩ hσ]
    exact hcoh j hj
  · rw [hp'.2] at hex
    exact absurd hex (by decide)

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The floor's receipt -/

/-- A receipt of the floors of a footprint at `t` is one at every `t' ≤ t`. -/
theorem floorLbs_le (cpu : CPU) (pa : PAddr) (n t t' : Nat) (h : t' ≤ t) :
    floorLbs cpu pa n t ⊢@{IProp GF} floorLbs cpu pa n t' := by
  unfold floorLbs
  apply BigSepL.bigSepL_mono
  intro _ j _
  exact floorLbAt_le _ cpu _ t t' h

/-- **A load reads at or past the floor's receipt**: if hart `cpu` holds the receipt that its
floor of the byte `a` has passed `t`, then a plain load of a footprint in RAM that holds `a`
reads at a view at or past `t`.  This is the lemma that removes the stale grant from a refused
load, once the base hands the leaf the receipt with the grant (`waitOut_rcpt`). -/
theorem memModel_floorLb_load (σ : MState) (cpu : CPU) (req : MemRequest)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j) {t tv : Nat}
    {v : InstructionEffect.ret (.memRead req)}
    (hev : evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv)) :
    memModel σ ∗ floorLb cpu a t ⊢@{IProp GF} ⌜t ≤ tv⌝ := by
  obtain ⟨j, hj, rfl⟩ := ha
  have hcoh := evStep_load_coh hp hr hev j hj
  iintro H
  ihave %h := memModel_floorLb _ σ cpu _ t (hr j hj) $$ H
  ipureintro
  omega

/-! ## The outcome of a load with a wait -/

/-- **The outcome of a load that waits on `fresh threadId t aw`**, with the fairness witness `kw`
allocated at the count `e`, for the view `tv` the load read at: granted, `t ≤ tv`; or refused,
`tv < t`, with the witness's credit or a grant of the assumption before this load.  The stage and
execute-stage facts and the rules carry it without unfolding it; the leaf makes it. -/
def waitOut (kw : FairWitId) (t : Nat) (aw : PAddr) (e tv : Nat) : IProp GF :=
  iprop(⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗
    (Fair.cred kw 1 ∨ Fair.granted (.fresh (threadId (GF := GF)) t aw) (e + 1)))

/-- **A receipt removes the stale grant**: at the machine `σ` where a plain load of a footprint
holding `aw` read at the view `tv`, the refused case whose stale grant comes with the hart's
floor receipt for `aw` at `t` is the refused case with the credit.  This is the step the leaf
takes once the base hands it the receipt with every past grant of `fresh threadId t aw`. -/
theorem waitOut_rcpt (σ : MState) (cpu : CPU) (req : MemRequest)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {aw : PAddr} (ha : ∃ j, j < req.size ∧ aw = req.pa + BitVec.ofNat 64 j) {t tv e : Nat}
    {kw : FairWitId} {v : InstructionEffect.ret (.memRead req)}
    (hev : evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv)) :
    memModel σ ∗
      (⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ (Fair.cred kw 1 ∨
        Fair.granted (.fresh (threadId (GF := GF)) t aw) (e + 1) ∗ floorLb cpu aw t)) ⊢@{IProp GF}
      memModel σ ∗ (⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ Fair.cred kw 1) := by
  iintro ⟨Hmm, Hout⟩
  icases Hout with (%htt | ⟨%hlt, (Hcr | ⟨-, #Hfl⟩)⟩)
  · iframe Hmm
    ileft
    ipureintro
    exact htt
  · iframe Hmm
    iright
    iframe Hcr
    ipureintro
    exact hlt
  · ihave %hle := memModel_floorLb_load σ cpu req hp hr ha hev $$ [Hmm Hfl]
    · iframe Hmm Hfl
    exact absurd hle (Nat.not_le_of_lt hlt)

/-! ## The leaf -/

/-- **A plain load of bytes inside a `readAUv`, with a wait** on `fresh threadId t aw` for a byte
`aw` of the footprint, a store `t` that exists (`topLb t`) and a fairness witness `kw` allocated
at the count `e`.  As `swp_sail_mem_read_plain_auv`, the value is each byte's history read at one
view `tvn`, at least `K`, and the continuation gets the receipts of the hart's floors of the
bytes at `tvn`; it also gets the attempt's outcome `waitOut kw t aw e tvn`.  The footprint is in
RAM (`hr`), since `swp_memRead_wit` asks it before the machine is opened. -/
theorem swp_sail_mem_read_plain_auv_wit (cpu : CPU) {n nt : Nat}
    (req : Mem_request n nt Arch.addr_size Arch.addr_space Arch.mem_acc)
    (hk : akPlain req.access_kind = true) (hr : ramBytes req.address n) (K : Nat)
    (ts : List (Nat × Agent)) (t : Nat) (aw : PAddr)
    (haw : ∃ j, j < n ∧ aw = req.address + BitVec.ofNat 64 j) (e : Nat) (kw : FairWitId)
    (Φ : Result ((Vector (BitVec 8) n) × (Vector Bool nt)) Unit → IProp GF) :
    Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗ viewLb cpu K ∗
    readAUv cpu req.address n K ts (fun w tvn =>
      iprop(floorLbs cpu req.address n tvn -∗ waitOut kw t aw e tvn -∗
        Φ (.Ok (bitvec_to_vecbytes w, bitvec_to_vecbool 0#nt))))
    ⊢ swp cpu (LeanRV64D.ArchSem.sail_mem_read req) Φ := by
  unfold readAUv
  iintro ⟨#Hw, #Ht, #HK, #Hts, H⟩
  have hk' : akIfetch req.access_kind = false ∧ akExcl req.access_kind = false := by
    unfold akPlain at hk
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
    exact hk
  rw [sail_mem_read_def req]
  iapply (swp_memRead_wit (memReq req) (fun v => FreeM.pure (memReadAns v)) Φ hk hr haw) $$ Hw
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
  ihave %htop : ⌜t ≤ σ.top⌝ $$ [Hmm Ht]
  · iapply memModel_topLb _ σ t $$ [Hmm Ht]
    iframe Hmm
    iexact Ht
  ihave %hau : ⌜∀ p ∈ ts, 1 ≤ p.1 ∧ σ.log[p.1 - 1]? = some p.2⌝ $$ [Hmm Hts]
  · iapply memModel_authors _ σ ts $$ [Hmm Hts]
    iframe Hmm
    iexact Hts
  have hauthors : authorsAre ts n Hs := by
    intro p hp j hj e he het
    exact histOk_author_eq σ.log (Hs j) (hmm.1 _ _ (hget j hj)) e he p.1 p.2
      (hau p hp).1 (hau p hp).2 het
  imodintro
  isplit
  · ipureintro
    obtain ⟨w, hw⟩ := exists_read_top σ (hartAgent cpu) req.address n Hs hmm hget hne
    refine ⟨htop, .ok (w, 0#nt), σ.afterLoad cpu req.address n σ.top, Or.inr (Or.inr (Or.inl
      ⟨hr, hk, σ.top, w, (hmm.2.1 cpu).1, le_refl _, ?_, hw, rfl, rfl⟩))⟩
    intro j _
    exact (hmm.2.1 cpu).2.2.2 _
  inext
  iintro %v' %tv %⟨Hev, htv⟩ _ Hout
  rcases Hev with ⟨hdev, w₀, ds₀, hdr, _, _⟩ | ⟨_, hif, _⟩ |
    ⟨_, _, tvn, w', htv', htop', hcoh, hrd', rfl, hσ⟩ | ⟨_, hex', _⟩
  · exact absurd hdev (not_devBytes_of_ramBytes hr (devRead_pos hdr))
  · rw [hk'.1] at hif
    exact absurd hif (by decide)
  · obtain rfl := MState.afterLoad_view_eq haw hσ
    imod memModel_load_floor _ σ cpu req.address n tv htop' hcoh hr $$ Hmm with ⟨Hmm, Hfl⟩
    have hreads : readsAre (hartAgent cpu) tv Hs n w' := by
      intro j hj
      have := hrd' j hj
      unfold FlatMem.read at this
      rw [hget j hj, Option.bind_some] at this
      exact this
    imod Hcont $$ %w' %tv %(by omega) %hreads %hauthors Hb with HΦ
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %(σ.afterLoad cpu req.address n tv) %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply swp_ret
      iapply HΦ $$ Hfl
      unfold waitOut
      iexact Hout
  · rw [hk'.2] at hex'
    exact absurd hex' (by decide)

/-! ## The physical stage in machine mode -/

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- An 8-byte aligned plain load from RAM inside a `readAUv`, in machine mode, with a wait on
`fresh threadId t aw` for a byte `aw` of the word: `swp_checked_mem_read_load8_M_auv` with the
witness, `topLb t` and the outcome. -/
theorem swp_checked_mem_read_load8_M_auv_wit (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → Nat → IProp GF)
    (t : Nat) (aw : PAddr) (haw : ∃ j, j < 8 ∧ aw = pa + BitVec.ofNat 64 j) (e : Nat)
    (kw : FairWitId)
    (Φ : Result ((BitVec (8 * 8)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗
    mConf cpu dq c ∗ viewLb cpu K ∗ readAUv cpu pa 8 K ts Ψ ∗
    ▷ (mConf cpu dq c -∗ ∀ w tvn, Ψ w tvn -∗ floorLbs cpu pa 8 tvn -∗ waitOut kw t aw e tvn -∗
        Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (MemoryAccessType.Load mem_payload.Data) page_based_mem_type.PBMT_PMA
        Privilege.Machine (physaddr.Physaddr pa) 8 false false false false) Φ := by
  iintro ⟨#Hw, #Ht, HmConf, #HK, HAU, HΦ⟩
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
  mem_iapply (swp_sail_mem_read_plain_auv_wit cpu) rfl (ramBytes_of_inRam hram) K ts t aw haw e kw
  iframe Hw Ht HK
  iapply readAUv_wand cpu pa 8 K ts Ψ $$ HAU
  inext
  iintro %w %tvn HΨ Hfl Hout
  swp_run 60
  mconf_intro HmConf
  iapply HΦ $$ HmConf %w %tvn HΨ Hfl Hout

/-! ## The execute stage in machine mode -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The execute stage of `ld rd, imm(rs1)` with a wait** (`rd ≠ 0`, `rs1 ≠ 0`, `rd ≠ rs1`) on
`fresh threadId t aw` for a byte `aw` of an 8-aligned RAM word inside a `readAUv`, a store `t`
that exists and a fairness witness `kw` allocated at the count `e`: `execSpec_ld_auv` with the
witness and `topLb t` in front and the outcome `waitOut kw t aw e tvn` beside the value. -/
theorem execSpec_ld_auv_wit (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5)
    (v a : BitVec 64) (hram : inRam (a + BitVec.signExtend 64 imm) 8)
    (hal : (a + BitVec.signExtend 64 imm).toNat % 8 = 0)
    (K : Nat) (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → Nat → IProp GF)
    (t : Nat) (aw : PAddr) (haw : ∃ j, j < 8 ∧ aw = a + BitVec.signExtend 64 imm + BitVec.ofNat 64 j)
    (e : Nat) (kw : FairWitId) :
    execSpec (GF := GF) cpu dq c c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) pc npc₀ npc₀
      iprop(Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗
        gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
        readAUv cpu (a + BitVec.signExtend 64 imm) 8 K ts Ψ)
      iprop(∃ (w : BitVec 64) (tvn : Nat), gpr cpu rd (DFrac.own 1) w ∗ gpr cpu rs1 (DFrac.own 1) a ∗
        Ψ w tvn ∗ floorLbs cpu (a + BitVec.signExtend 64 imm) 8 tvn ∗ waitOut kw t aw e tvn) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨#Hw, #Ht, Hrd, Hrs1, #HK, HAU⟩, HΦ⟩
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
  iapply (swp_checked_mem_read_load8_M_auv_wit cpu dq c hok _ hram hal K ts Ψ t aw haw e kw)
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

end MachCSL
