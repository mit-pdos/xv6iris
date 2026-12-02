/-
MachToy: the primary under its promises (task M2e).

The primary owes three promises from the kernel's entry: `stores` (the flag is stored; layer 0),
`sends 0` and `sends 1` (more than 0 and more than 1 bytes are sent; layer 1).  It runs its ten
instructions to the flag's store under the bill of the three; the two byte stores keep the link
(`primary_sbA_dead`, `wpIn_m_sb_dev_dead` with the UART invariant's side `primary_uartSide`), and
in front of the driver it discharges `stores` (`storeKnown_in_front`, `stores_discharge`).  The
rest is `driver_promise`.

What the primary holds of its promises (`primPromises`): the records of `stores` but its record,
which the flag's invariant keeps, and of `sends 0` and `sends 1`; its thread's record of its
children; and the reserves `stReserve` and `sReserve`.

Only the overlay has this file.
-/
import MachToy.PrimaryDriver

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section ambient
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- The fuel of `n` instructions of one more obligation, at any layer, joins a bill's. -/
theorem lapFuels_insert {k : OblId} {S : OblIds} (ℓ : Layer) : ∀ n : Nat,
    Obl.fuel (GF := GF) k ℓ (lapMeasure n) ∗ lapFuels S n ⊢ lapFuels (S.insert k) n
  | 0 => by
    rw [show lapFuels (GF := GF) (S.insert k) 0 = iprop(emp) from rfl]
    iintro -
    iempintro
  | n + 1 => by
    rw [show lapFuels (GF := GF) S (n + 1) = iprop(Obl.fuels S hartLarge ∗ lapFuels S n) from rfl,
      show lapFuels (GF := GF) (S.insert k) (n + 1) =
        iprop(Obl.fuels (S.insert k) hartLarge ∗ lapFuels (S.insert k) n) from rfl,
      show lapMeasure (n + 1) = lapMeasure n + hartLarge from rfl]
    iintro ⟨Hk, HS1, HS⟩
    icases (Obl.fuel_add k ℓ (lapMeasure n) hartLarge).1 $$ Hk with ⟨Hk, Hk1⟩
    isplitl [Hk1 HS1]
    · iapply Obl.fuels_insert S k ℓ hartLarge $$ Hk1 HS1
    · iapply lapFuels_insert ℓ n
      iframe Hk HS

end ambient

/-- **The reserve of `stores`**, at layer 0: the ten instructions from the kernel's entry to the
flag's store. -/
def stReserve : Measure := lapMeasure 10

/-- **The reserve of `sends 0` and of `sends 1`**, at layer 1: the ten instructions to the flag's
store; the driver's eleven; two rounds of the poll's wait (`bundle 2` each: a first lap of two
instructions and a package of two large units per credit); the third byte's two instructions;
three rounds of the halt's wait (`bundle 1` each). -/
def sReserve : Measure :=
  lapMeasure 10 + (lapMeasure 11 + bundles 2 2 + (lapMeasure 2 + bundles 1 3))

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] [ToyHart]

/-- **What the primary holds of its promises** `k₁` (`stores`), `ka` (`sends 0`) and `kb`
(`sends 1`), under its thread with the children `K`: the three are distinct children; the
children and the persistent part of `stores` (its record is the flag's invariant's); the records
of `sends 0` and `sends 1`; the thread's record of its children; and the reserves. -/
def primPromises (k₁ ka kb : OblId) (K : OblIds) : IProp GF :=
  iprop(⌜k₁ ∉ bill01 ka kb ∧ ka ≠ kb ∧ ka ∈ K ∧ kb ∈ K⌝ ∗ promKids (.obl k₁) ∅ ∗
    promPers k₁ Tag.stores ∗ Obl.fuel k₁ 0 stReserve ∗ sendsRec ka 0 ∗ sendsRec kb 1 ∗
    promKids (.thread (threadId (GF := GF))) K ∗
    [∗set] f ∈ bill01 ka kb, Obl.fuel f 1 sReserve)

variable (γ γp γs γl γb : GName) (jr : ThreadId)

/-- **The primary under its promises.**  At its thread's instance with the toy's group
(`ToyHart`), hart 0, with its boot resources, the kernel's text, the flag's invariant with its
promise `stores` and the store's token, the first UART's invariant for the link with the
primary's half of the counter at 0, the disk's invariant and stage token, and its promises with
their reserves, is safe from the kernel's entry at the bill of its three promises, and keeps
them. -/
theorem primary_promise [CurCtx] (γf : GName) (γd : DiskNames) (k₁ ka kb : OblId) (K : OblIds)
    (dq : DFrac) (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
    toyText (GF := GF) ∗ flagPInv γf k₁ (.thread (threadId (GF := GF))) ∗ flagPrim γf ∗
      uartLinkInv γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 0) ∗
      diskReqInv γd ∗ stageTok γd 0 ∗ primPromises k₁ ka kb K ∗
      mBoot flagPrimary dq ∗ clockCells flagPrimary ∗ ctxTok flagPrimary curCtx ∗
      pcIs flagPrimary pcEntry ∗
      Register.x5 ↦ᵣ[flagPrimary] v5 ∗ Register.x6 ↦ᵣ[flagPrimary] v6 ∗
      Register.x7 ↦ᵣ[flagPrimary] v7 ∗ Register.x28 ↦ᵣ[flagPrimary] v28 ∗
      Register.x29 ↦ᵣ[flagPrimary] v29 ∗ Register.x30 ↦ᵣ[flagPrimary] v30 ∗
      Register.x31 ↦ᵣ[flagPrimary] v31 ⊢
    wpLoopB ((bill01 ka kb).insert k₁) flagPrimary := by
  rw [← gpr_x5, ← gpr_x6, ← gpr_x7, ← gpr_x28, ← gpr_x29, ← gpr_x30, ← gpr_x31]
  have hN := eraGroupN_subset_diff_uartN (genId (GF := GF))
  iintro ⟨#Ht, #HfInv, Hprim, #Hinv, Hc, #Hd, Hst, Hprom, ⟨%z, HmConf⟩, Hclock, Htok, Hpc, Hx5,
    Hx6, Hx7, Hx28, Hx29, Hx30, Hx31⟩
  have hok := bootConfOf_ok (GF := GF) z
  unfold primPromises sendsRec
  icases Hprom with ⟨%⟨hk1, hab, hKa, hKb⟩, Hk1k, #Hk1p, Hk1f, ⟨Hka, Hkak, #Hkap⟩,
    ⟨Hkb, Hkbk, #Hkbp⟩, HK, HS⟩
  unfold sReserve stReserve
  icases (Obl.fuel_add_set (bill01 ka kb) 1 _ _).1 $$ HS with ⟨HS10, HS⟩
  ihave HL := lapFuels_insert (k := k₁) 0 10 $$ [Hk1f HS10]
  · iframe Hk1f
    iapply lapFuels_of_set (bill01 ka kb) 1 10 $$ HS10
  -- 80000000: auipc t1, 0x1
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB _ flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcEntry pcHartid _ _ _ (by rfl)
    (by decide) (execSpec_auipc flagPrimary dq (bootConfOf z) pcEntry _ 0x1#20 6#5 (by decide) v6)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx6
  inext
  iintro HmConf Hclock Hpc Htok Hx6
  rw [entry_flagAddr]
  -- 80000004: csrr t0, mhartid
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB _ flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcHartid pcSplit _ _ _ (by rfl)
    (by decide) (execSpec_csrr_mhartid_hw flagPrimary dq (bootConfOf z) pcHartid _ 5#5 (by decide)
      v5)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx5
  inext
  iintro HmConf Hclock Hpc Htok Hx5
  -- 80000008: beqz t0, primary, taken
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  have e3 := wpIn_m_branchz_obl (GF := GF) ((bill01 ka kb).insert k₁) flagPrimary ∅ dq
    (bootConfOf z) hok pcSplit 0x14#13 5#5 (by decide) bop.BEQ (bootHid flagPrimary)
  rw [ite_beq, ite_eq_left (show bootHid flagPrimary = 0#64 by decide),
    show pcSplit + BitVec.signExtend 64 0x14#13 = pcPrimary by decide] at e3
  iapply e3
  iframe Hf HmConf Hclock Hpc Htok Hx5
  isplitl []
  · iapply Wit.layers_empty
  isplitl []
  · iapply (text_instr (GF := GF) pcSplit _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok - -
  -- 8000001c: lui t3, 0x10000
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB _ flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcPrimary pcLiA _ _ _ (by rfl)
    (by decide) (execSpec_lui flagPrimary dq (bootConfOf z) pcPrimary _ 0x10000#20 28#5
      (by decide) v28)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx28
  inext
  iintro HmConf Hclock Hpc Htok Hx28
  rw [primary_uartAddr]
  -- 80000020: li t2, 0x41
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB _ flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcLiA pcSbA _ _ _ (by rfl)
    (by decide) (execSpec_li flagPrimary dq (bootConfOf z) pcLiA _ 0x41#12 7#5 (by decide) v7)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  -- 80000024: sb t2, 0(t3), the first byte, keeping the link
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  rw [wpLoopB_eq ((bill01 ka kb).insert k₁)]
  iapply wpHartIn_cert
  iintro #Hcert
  rw [← wpLoopB_eq ((bill01 ka kb).insert k₁)]
  iapply primary_sbA_dead _ flagPrimary dq z (BitVec.signExtend 64 0x41#12) (uartN .uart0) hN ka 0
    (.thread (threadId (GF := GF))) (MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 1))
  iframe Ht Hcert Hf HmConf Hclock Hpc Htok Hx28 Hx7 Hka
  isplitl [Hc]
  · iapply primary_uartSide γ γp γs γl γb jr 0 _ 0x41#8 rfl (by decide)
    iframe Hinv Hc
    ileft
    ipureintro
    omega
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7 Hc Hka
  -- 80000028: li t2, 0x42
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB _ flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcLiB pcSbB _ _ _ (by rfl)
    (by decide) (execSpec_li flagPrimary dq (bootConfOf z) pcLiB _ 0x42#12 7#5 (by decide) _)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  -- 8000002c: sb t2, 0(t3), the second byte, keeping the link
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  have e8 := wpIn_m_sb_dev_dead (GF := GF) ((bill01 ka kb).insert k₁) flagPrimary dq
    (bootConfOf z) hok pcSbB 0#12 28#5 7#5 (by decide) (by decide) uartAddr
    (BitVec.signExtend 64 0x42#12) (.uart .uart0) 0 uartAddr (by decide) uartAddr_decode
    uartAddr_byteOk (bootConfOf_pmpOkAt z uartAddr 1)
    iprop(MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 2) ∗
      promRec kb (Tag.sends 1) (.thread (threadId (GF := GF))))
  rw [show pcSbB + instrLen false = pcLiOne by decide] at e8
  iapply e8
  iframe Hf HmConf Hclock Hpc Htok Hx28 Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcSbB _ (by rfl)) $$ Ht
  isplitl [Hkb Hc]
  · iapply uart0_writeAUd (uartN .uart0) hN kb 1 (.thread (threadId (GF := GF)))
    iframe Hcert Hkb
    iapply primary_uartSide γ γp γs γl γb jr 1 _ 0x42#8 rfl (by decide)
    iframe Hinv Hc
    ileft
    ipureintro
    omega
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7 ⟨Hc, Hkb⟩
  -- 80000030: li t2, 1
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, HL⟩
  iapply stepB _ flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcLiOne pcStore _ _ _ (by rfl)
    (by decide) (execSpec_li flagPrimary dq (bootConfOf z) pcLiOne _ 1#12 7#5 (by decide) _)
  iframe Ht Hf HmConf Hclock Hpc Htok Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  rw [show BitVec.signExtend 64 1#12 = flagSet by decide]
  -- 80000034: sd t2, 0(t1), the flag's store
  icases lapFuels_cons _ _ $$ HL with ⟨Hf, -⟩
  have e10 := wpIn_m_sd_au (GF := GF) ((bill01 ka kb).insert k₁) flagPrimary dq (bootConfOf z)
    hok pcStore 0#12 6#5 7#5 (by decide) (by decide) flagAddr flagSet flagAddr (by decide)
    flagAddr_inRam flagAddr_aligned (storedOut γf k₁ (.thread (threadId (GF := GF))))
  rw [show pcStore + instrLen false = pcDisk by decide] at e10
  iapply e10
  iframe Hf HmConf Hclock Hpc Htok Hx6 Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcStore _ (by rfl)) $$ Ht
  isplitl [Hprim]
  · iapply flagP_writeAU γf k₁ (.thread (threadId (GF := GF)))
    iframe HfInv Hprim
  inext
  iintro HmConf Hclock Hpc Htok Hx6 Hx7 HOut
  unfold storedOut
  icases HOut with ⟨%t, -, #Hs, #Ha, Hk1r⟩
  -- in front of the driver: `stores` is discharged
  rw [wpLoopB_eq ((bill01 ka kb).insert k₁)]
  iapply storeKnown_in_front
  iframe Hs Ha
  iintro #Hsk
  iapply stores_discharge k₁ (.thread (threadId (GF := GF))) K t
  iframe Hk1r Hk1k HK Hk1p Hsk
  iintro HK -
  rw [erase_insert_of_not_mem hk1, ← wpLoopB_eq (bill01 ka kb)]
  have hne : ∀ y, y ∈ bill01 ka kb → y ≠ k₁ := fun y hy he => hk1 (he ▸ hy)
  iapply driver_promise γ γp γs γl γb jr γd ka kb hab (K.erase k₁)
    (Std.ExtTreeSet.mem_erase.mpr ⟨fun h => hne ka (by simp [bill01])
      (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm, hKa⟩)
    (Std.ExtTreeSet.mem_erase.mpr ⟨fun h => hne kb (by simp [bill01])
      (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm, hKb⟩)
    dq z _ _ _
  iframe Ht Hd Hst Hinv Hc HK HS HmConf Hclock Hpc Htok Hx6 Hx7 Hx28 Hx29 Hx30 Hx31
  unfold sendsRec
  iframe Hka Hkak Hkap Hkb Hkbk Hkbp

end toy

end MachToy
