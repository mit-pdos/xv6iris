/-
MachToy: the primary's driver and poll under the promises of its first two bytes (task M2e).

From `pcDisk`, after the flag's store, the primary owes `sends 0` and `sends 1`.  It runs the
driver's eleven instructions to the poll, each a schema at the bill of the two promises, and then
waits in the poll's loop on the root's promises (`wait_outer` with the poll's lap).  The poll
leaves with the durable fact to the third byte (`third_core`) with both promises pending; or, once
byte 1 is known sent, the primary discharges both (`dis_two`) and polls on at the empty bill
(`poll_empty`), to the third byte with none pending.

Only the overlay has this file.
-/
import MachToy.PrimaryThird

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section ambient
variable {GF : BundledGFunctors.{0}} [MachGS GF]

theorem lapFuels_cons (B : OblIds) (n : Nat) :
    lapFuels (GF := GF) B (n + 1) ⊢ Obl.fuels B hartLarge ∗ lapFuels B n := by
  rw [show lapFuels (GF := GF) B (n + 1) = iprop(Obl.fuels B hartLarge ∗ lapFuels B n) from rfl]

/-- **A word store of the driver at a bill**: `check_sw` at a bill. -/
theorem swB [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (z : BootGarb) (pc npc : BitVec 64)
    (imm : BitVec 12) (rs2 : BitVec 5) (hrs2 : rs2 ≠ 0#5) (v : BitVec 64) (off : Nat)
    (hins : (textAt pc).map KInstr.ins =
      some (.STORE (imm, regidx.Regidx rs2, regidx.Regidx 29#5, 4)))
    (hnpc : pc + instrLen false = npc)
    (hdec : devDecode (diskAddr + BitVec.signExtend 64 imm) = some (.virtio, off))
    (hio : devWordOk (diskAddr + BitVec.signExtend 64 imm)) (Ψ : IProp GF) :
    toyText (GF := GF) ∗ Obl.fuels B hartLarge ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗
    pcIs cpu pc ∗ ctxTok cpu curCtx ∗ gpr cpu 29#5 (DFrac.own 1) diskAddr ∗
    gpr cpu rs2 (DFrac.own 1) v ∗ devWriteAU .virtio off 4 (BitVec.extractLsb' 0 32 v) Ψ ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu npc -∗ ctxTok cpu curCtx -∗
        gpr cpu 29#5 (DFrac.own 1) diskAddr -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨#Ht, Hf, HmConf, Hclock, Hpc, Htok, Hx29, Hrs2, HAU, HΦ⟩
  iapply stepB B cpu dq (bootConfOf z) (bootConfOf z) (bootConfOf_ok z) pc npc _ _ _ hins hnpc
    (execSpec_sw_dev cpu dq (bootConfOf z) (bootConfOf_ok z) pc _ imm 29#5 rs2 (by decide) hrs2
      diskAddr v .virtio off Ψ hdec hio (bootConfOf_pmpOkAt z _ 4))
  iframe Ht Hf HmConf Hclock Hpc Htok
  isplitl [Hx29 Hrs2 HAU]
  · iframe Hx29 Hrs2 HAU
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hx29, Hrs2, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hx29 Hrs2 HΨ

end ambient

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] [ToyHart]

variable (γ γp γs γl γb : GName) (jr : ThreadId)

/-- A lower bound of the current bound, read in front of a step. -/
theorem bound_front {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗
      (∀ x : Nat, boundLb γb x -∗ wpHartIn i B cpu m) ⊢ wpHartIn i B cpu m := by
  iintro ⟨#Hinv, Hwp⟩
  iapply wpHartIn_bill_cert
  iintro #- Hb
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n, %k, %b, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  icases boundAuth_lb γb b $$ Hba with ⟨Hba, #Hbl⟩
  imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
  · iexists u
    iframe Hq
    iexists n, k, b, f, L
    iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
    ipureintro
    exact ⟨hpin, hfact, hseen⟩
  imodintro
  iexists B
  iframe Hb
  iapply Hwp $$ %b Hbl

/-- The bill of `sends 0` and `sends 1`. -/
abbrev bill01 (ka kb : OblId) : OblIds := ({kb} : OblIds).insert ka

theorem mem_bill01 {ka kb y : OblId} (h : y ∈ bill01 ka kb) : y = ka ∨ y = kb := by
  simp only [bill01, Std.ExtTreeSet.mem_insert] at h
  rcases h with h | h
  · exact .inl (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
  · simp at h
    exact .inr h.symm

/-- **The driver and the poll under `sends 0` and `sends 1`**, from `pcDisk`, with the counter
at 2 and, for each promise, eleven large units, two rounds of the poll's wait, and what the
third byte takes (`third_core`). -/
theorem driver_promise [CurCtx] (γd : DiskNames) (ka kb : OblId) (hab : ka ≠ kb) (K : OblIds)
    (hKa : ka ∈ K) (hKb : kb ∈ K) (dq : DFrac) (z : BootGarb) (v29 v30 v31 : BitVec 64) :
    toyText (GF := GF) ∗ diskReqInv γd ∗ stageTok γd 0 ∗
      uartLinkInv γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 2) ∗ sendsRec ka 0 ∗ sendsRec kb 1 ∗
      promKids (.thread (threadId (GF := GF))) K ∗
      ([∗set] f ∈ bill01 ka kb,
        Obl.fuel f 1 (lapMeasure 11 + bundles 2 2 + (lapMeasure 2 + bundles 1 3))) ∗
      mConf flagPrimary dq (bootConfOf z) ∗ clockCells flagPrimary ∗ pcIs flagPrimary pcDisk ∗
      ctxTok flagPrimary curCtx ∗ gpr flagPrimary 6#5 (DFrac.own 1) flagAddr ∗
      gpr flagPrimary 7#5 (DFrac.own 1) flagSet ∗ gpr flagPrimary 28#5 (DFrac.own 1) uartAddr ∗
      gpr flagPrimary 29#5 (DFrac.own 1) v29 ∗ gpr flagPrimary 30#5 (DFrac.own 1) v30 ∗
      gpr flagPrimary 31#5 (DFrac.own 1) v31 ⊢
    wpLoopB (bill01 ka kb) flagPrimary := by
  have hok := bootConfOf_ok (GF := GF) z
  have hPK : ∀ y, y ∈ bill01 ka kb → y ∈ K := fun y h => by
    rcases mem_bill01 h with rfl | rfl
    · exact hKa
    · exact hKb
  iintro ⟨#Ht, #Hd, Hst, #Hinv, Hc, Ha, Hb, HK, HF, HmConf, Hclock, Hpc, Htok, Hx6, Hx7, Hx28,
    Hx29, Hx30, Hx31⟩
  icases (Obl.fuel_add_set (bill01 ka kb) 1 _ _).1 $$ HF with ⟨HF, HPt⟩
  icases (Obl.fuel_add_set (bill01 ka kb) 1 _ _).1 $$ HF with ⟨HL, HPb⟩
  ihave HL := lapFuels_of_set (bill01 ka kb) 1 11 $$ HL
  -- 80000038: lui t4, 0x10001
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB (bill01 ka kb) flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcDisk pcDescA _ _ _
    (by rfl) (by decide) (execSpec_lui flagPrimary dq (bootConfOf z) pcDisk _ 0x10001#20 29#5
      (by decide) v29)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29
  inext
  iintro HmConf Hclock Hpc Htok Hx29
  rw [show BitVec.signExtend 64 (0x10001#20 ++ 0#12) = diskAddr by decide]
  -- 8000003c: addi t5, t1, -0x800
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB (bill01 ka kb) flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcDescA pcDescW _ _ _
    (by rfl) (by decide) (execSpec_addi flagPrimary dq (bootConfOf z) pcDescA _ 0x800#12 30#5 6#5
      (by decide) (by decide) v30 flagAddr)
  iframe Ht Hf HmConf Hclock Hpc Htok
  isplitl [Hx30 Hx6]
  · iframe Hx30 Hx6
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hx30, Hx6⟩
  rw [show flagAddr + BitVec.signExtend 64 0x800#12 = reqDesc by decide]
  -- 80000040: sw t5, 0x80(t4)
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply swB (bill01 ka kb) flagPrimary dq z pcDescW pcAvailA 0x80#12 30#5 (by decide) reqDesc
    Virtio.offQueueDescLow rfl (by decide) (by decide) (by decide) (stageTok γd 1)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29 Hx30
  isplitl [Hst]
  · iapply drv_descW_au γd
    iframe Hd Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx30 Hst
  -- 80000044: addi t5, t1, -0x7c0
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB (bill01 ka kb) flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcAvailA pcAvailW
    _ _ _ (by rfl) (by decide) (execSpec_addi flagPrimary dq (bootConfOf z) pcAvailA _ 0x840#12
      30#5 6#5 (by decide) (by decide) reqDesc flagAddr)
  iframe Ht Hf HmConf Hclock Hpc Htok
  isplitl [Hx30 Hx6]
  · iframe Hx30 Hx6
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hx30, Hx6⟩
  rw [show flagAddr + BitVec.signExtend 64 0x840#12 = reqAvail by decide]
  -- 80000048: sw t5, 0x90(t4)
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply swB (bill01 ka kb) flagPrimary dq z pcAvailW pcUsedA 0x90#12 30#5 (by decide) reqAvail
    Virtio.offDriverDescLow rfl (by decide) (by decide) (by decide) (stageTok γd 2)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29 Hx30
  isplitl [Hst]
  · iapply drv_availW_au γd
    iframe Hd Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx30 Hst
  -- 8000004c: addi t5, t1, 0x100
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB (bill01 ka kb) flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcUsedA pcUsedW
    _ _ _ (by rfl) (by decide) (execSpec_addi flagPrimary dq (bootConfOf z) pcUsedA _ 0x100#12
      30#5 6#5 (by decide) (by decide) reqAvail flagAddr)
  iframe Ht Hf HmConf Hclock Hpc Htok
  isplitl [Hx30 Hx6]
  · iframe Hx30 Hx6
  inext
  iintro HmConf Hclock Hpc Htok ⟨Hx30, Hx6⟩
  rw [show flagAddr + BitVec.signExtend 64 0x100#12 = reqUsed by decide]
  -- 80000050: sw t5, 0xa0(t4)
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply swB (bill01 ka kb) flagPrimary dq z pcUsedW pcLiFour 0xA0#12 30#5 (by decide) reqUsed
    Virtio.offDeviceDescLow rfl (by decide) (by decide) (by decide) (stageTok γd 3)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29 Hx30
  isplitl [Hst]
  · iapply drv_usedW_au γd
    iframe Hd Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx30 Hst
  -- 80000054: li t6, 4
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB (bill01 ka kb) flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcLiFour pcNumW
    _ _ _ (by rfl) (by decide) (execSpec_li flagPrimary dq (bootConfOf z) pcLiFour _ 4#12 31#5
      (by decide) v31)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx31
  inext
  iintro HmConf Hclock Hpc Htok Hx31
  rw [show BitVec.signExtend 64 4#12 = 4#64 by decide]
  -- 80000058: sw t6, 0x38(t4)
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply swB (bill01 ka kb) flagPrimary dq z pcNumW pcReadyW 0x38#12 31#5 (by decide) (4#64)
    Virtio.offQueueNum rfl (by decide) (by decide) (by decide) (stageTok γd 4)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29 Hx31
  isplitl [Hst]
  · iapply drv_numW_au γd
    iframe Hd Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx31 Hst
  -- 8000005c: sw t2, 0x44(t4)
  rw [show flagSet = (1#64 : BitVec 64) from rfl]
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply swB (bill01 ka kb) flagPrimary dq z pcReadyW pcStatusW 0x44#12 7#5 (by decide) (1#64)
    Virtio.offQueueReady rfl (by decide) (by decide) (by decide) (stageTok γd 5)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29 Hx7
  isplitl [Hst]
  · iapply drv_readyW_au γd
    iframe Hd Hst
  inext
  iintro HmConf Hclock Hpc Htok Hx29 Hx7 Hst
  -- 80000060: sw t6, 0x70(t4)
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, -⟩
  iapply swB (bill01 ka kb) flagPrimary dq z pcStatusW pcPoll 0x70#12 31#5 (by decide) (4#64)
    Virtio.offStatus rfl (by decide) (by decide) (by decide) (stageTok γd 6)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx29 Hx31
  isplitl [Hst]
  · iapply drv_statusW_au γd
    iframe Hd Hst
  inext
  iintro HmConf Hclock Hpc Htok - - -
  -- 80000064: the poll's wait on the root, from a lower bound of the current bound
  rw [wpLoopB_eq (bill01 ka kb)]
  iapply bound_front γ γp γs γl γb jr
  iframe Hinv
  iintro %x #Hx
  rw [← wpLoopB_eq (bill01 ka kb)]
  iapply wait_outer (bill01 ka kb) 2 flagPrimary (pollS γd flagPrimary dq (bootConfOf z))
    (pollX flagPrimary dq (bootConfOf z))
    (fun Rw => poll_lapB γd (bill01 ka kb) Rw flagPrimary dq (bootConfOf z) hok)
    γ γp γs γl γb jr 2 1 (by decide) 2 x (by omega) $$ Hinv Hx Hc HPb
    [HmConf Hclock Hpc Htok Hx7 Hx30]
  · unfold pollS
    iframe Ht Hd
    iexists _
    iframe HmConf Hclock Hpc Htok Hx7 Hx30
  isplit
  · -- the poll leaves with both promises pending
    iintro Hc HX
    unfold pollX
    icases HX with ⟨%v7, HmConf, Hclock, Hpc, Htok, Hx7, -, #Hsd⟩
    ihave HDis := dis_two γ γp γs γl γb jr flagPrimary ka kb hab $$ [Ha Hb]
    · iframe Hinv Ha Hb
    iapply third_core γ γp γs γl γb jr (bill01 ka kb) K hPK x dq z v7
    iframe Ht Hinv Hc Hx HDis HK HPt Hsd HmConf Hclock Hpc Htok Hx7 Hx28
  · -- byte 1 known sent: both promises discharged, the poll at the empty bill
    iintro Hc ⟨%w, %hw, #Hsl⟩ HS
    ihave HDis := dis_two γ γp γs γl γb jr flagPrimary ka kb hab $$ [Ha Hb]
    · iframe Hinv Ha Hb
    iunfold DisP at HDis
    iapply HDis $$ %w %K %hw Hsl HK
    iintro %K' HK
    iapply poll_empty γd flagPrimary dq (bootConfOf z) hok
    iframe HS
    iintro HX
    unfold pollX
    icases HX with ⟨%v7, HmConf, Hclock, Hpc, Htok, Hx7, -, #Hsd⟩
    iapply third_core γ γp γs γl γb jr ∅ K' (fun y h => absurd h (Std.ExtTreeSet.not_mem_empty))
      x dq z v7
    iframe Ht Hinv Hc Hx HK Hsd HmConf Hclock Hpc Htok Hx7 Hx28
    isplitl []
    · iapply dis_none
    iapply BigSepS.bigSepS_empty.mpr
    iempintro

end toy

end MachToy
