/-
MachToy: a secondary hart under its promise `leaves x` (lane `mach-toy`, task M2d).

The secondary `x` owes the promise that it will be past the spin, the obligation `k₂` at layer 1
under its own thread.  Its bill is `{k₂}`: each instruction costs one large unit of `k₂`.  It
keeps the promise in four parts.

1. The prelude, `auipc`, `csrr` and the branch not taken, three instructions at the bill, each
   one cycle schema and the main tree's execute-stage fact.
2. The first phase (`flagP_phase1`): while it does not know the flag stored, each lap's branch
   names the primary's promise `stores`, the obligation `k₁` at layer 0, with an obligation
   witness.  A credit pays out the next lap from the witness's package; the proof is an
   induction on the witness's budget.  A load that reads 1 leaves the spin.
3. The passage: a lap whose branch finds `k₁` discharged learns from the flag's invariant the
   store's position `t` (`flagP_stored_of_discharged`), and the hart allocates a fairness witness
   of the visibility of the store, `fresh threadId t flagAddr`, and fills its package.
4. The second phase (`flagP_wait_phase2`): the load with a wait, lap after lap, until a load
   reads at or past `t`, and so reads 1.

At `pcPastSpin` the hart discharges `k₂` in front of its next step (`secondary_exit`), with the
cell of its program counter, which guarantees the goal, and the knowledge that it has seen the
store, which keeps the link (`toyLink_delete_leaves`).  It then halts at the empty bill.

Two premises cannot be discharged yet; each is used in one place and goes by deleting it.
`retriesPaid {k₂} x` is asked by every rule at a bill that is not empty, until the ledger pays
blocked retries.  `noStaleWait x` rules out the stale grant of the load with a wait, which the
floor's receipts will remove (task M2c's report).
-/
import MachToy.FlagPromise
import MachToy.Harts

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

/-! ## Small facts -/

section ambient
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- The receipt of the floor of a footprint's first byte. -/
theorem floorLbs_head (cpu : CPU) (pa : PAddr) (n t : Nat) (hn : 0 < n) :
    floorLbs (GF := GF) cpu pa n t ⊢ floorLb cpu pa t := by
  unfold floorLbs
  iintro H
  ihave H0 := BigSepL.bigSepL_lookup (Φ := fun _ j => floorLb (GF := GF) cpu (pa + BitVec.ofNat 64 j) t)
    (List.getElem?_range hn) $$ H
  rw [show pa + BitVec.ofNat 64 0 = pa by simp]
  iexact H0

/-- Two large units of each obligation of `B`, from the fuel of a lap of two instructions. -/
theorem lapFuels_two (B : OblIds) :
    lapFuels (GF := GF) B 2 ⊢ Obl.fuels B ℵ ∗ Obl.fuels B ℵ := by
  rw [show lapFuels (GF := GF) B 2 = iprop(Obl.fuels B ℵ ∗ (Obl.fuels B ℵ ∗ emp)) from rfl]
  iintro ⟨H1, H2, -⟩
  iframe H1 H2

/-- The fuel of a lap of `n` instructions in the package `lapPackage B ℓ n`. -/
theorem lapPackage_fuels (B : OblIds) (ℓ : Layer) (n : Nat) :
    ([∗map] f ↦ lm ∈ lapPackage B ℓ n, Obl.fuel (GF := GF) f lm.1 lm.2) ⊢ lapFuels B n := by
  have hmap : ([∗map] f ↦ lm ∈ lapPackage B ℓ n, Obl.fuel (GF := GF) f lm.1 lm.2) ⊣⊢
      [∗set] f ∈ B, Obl.fuel f ℓ (lapMeasure n) := by
    unfold lapPackage
    rw [OblMap.empty_union]
    exact BigSepM.bigSepM_ofSet _ B (ℓ, lapMeasure n)
  exact hmap.1.trans (lapFuels_of_set B ℓ n)

/-- **The stale grant ruled out**, the premise of the secondary's theorem that the floor's
receipts remove: no fairness witness of the visibility of a store of the flag to the ambient
thread is found stale. -/
def noStaleWait : IProp GF := iprop(□ ∀ (kw : FairWitId) (t e : Nat),
  Fair.wit kw (Fairness.Idx.fresh (threadId (GF := GF)) t flagAddr) e -∗
    Fair.granted (Fairness.Idx.fresh (threadId (GF := GF)) t flagAddr) (e + 1) -∗ False)

instance noStaleWait_persistent : Persistent (noStaleWait (GF := GF)) := by
  unfold noStaleWait; infer_instance

/-- What a secondary that has read 1 knows, before the store's position is known positive: the
store's knowledge, hart 0's authorship of its position `t`, and the receipt of its floor of the
flag at `t'`, at or past `t`.  Persistent. -/
def seenRaw (cpu : CPU) : IProp GF :=
  iprop(∃ t t' : Nat, storeSeen t ∗ authoredBy t (hartAgent flagPrimary) ∗
    floorLb cpu flagAddr t' ∗ ⌜t ≤ t'⌝)

instance seenRaw_persistent (cpu : CPU) : Persistent (seenRaw (GF := GF) cpu) := by
  unfold seenRaw; infer_instance

end ambient

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)] [ToyHart]

/-! ## The secondary's promise and its discharge -/

/-- **What a secondary holds of its promise** `k₂`, `leaves x`, under its thread: the record of
the promise, of the thread's children `{k₂}`, of the promise's children, none, the persistent
part of the promise, and a reserve `μ` of its fuel at layer 1. -/
def secPromise (k₂ : OblId) (x : CPU) (μ : Measure) : IProp GF :=
  iprop(promRec k₂ (Tag.leaves x) (.thread (threadId (GF := GF))) ∗
    promKids (.thread (threadId (GF := GF))) {k₂} ∗ promKids (.obl k₂) ∅ ∗
    promPers k₂ (Tag.leaves x) ∗ Obl.fuel k₂ 1 μ)

/-- **A secondary discharges `leaves x`** in front of its step at `pcPastSpin`, with the cell of
its program counter, which guarantees the goal (`guar_pastSpin`), and the knowledge that it has
seen the store, which keeps the link (`toyLink_delete_leaves`).  The cell comes back; the bill
is cleaned of `k₂`. -/
theorem leaves_discharge (k₂ : OblId) (x : CPU) (B : OblIds) :
    promRec (GF := GF) k₂ (Tag.leaves x) (.thread (threadId (GF := GF))) ∗
      promKids (.thread (threadId (GF := GF))) {k₂} ∗ promKids (.obl k₂) ∅ ∗
      promPers k₂ (Tag.leaves x) ∗ seenRaw x ∗ Register.PC ↦ᵣ[x] pcPastSpin ∗
      (Register.PC ↦ᵣ[x] pcPastSpin -∗ wpLoopB (B.erase k₂) x) ⊢
      wpLoopB B x := by
  iintro ⟨Hown, Hk, Hkk, #HP, #Hseen, Hpc, Hwp⟩
  unfold wpLoopB wpLoopIn
  unfold seenRaw
  icases Hseen with ⟨%t, %t', #Hs, #Ha, #Hf, %htt⟩
  iapply storeKnown_in_front
  iframe Hs Ha
  iintro #Hsk
  iapply wpHartIn_cert
  iintro #Hcert
  icases genCert_parts $$ Hcert with ⟨#Hborn, #Hstart, #Hreg⟩
  ihave #H0 : genCertAt0 (genId (GF := GF)) (MachGS.era (GF := GF)) $$ []
  · unfold genCertAt0
    iframe Hborn Hstart Hreg
  ihave #Hsn : seenKnown (MachGS.era (GF := GF)) x $$ []
  · unfold seenKnown
    iexists t, t'
    iframe Hsk Hf
    ipureintro
    exact htt
  iapply (wpHartIn_discharge (k := k₂) (t := Tag.leaves x) (p := .thread (threadId (GF := GF)))
    (K := {k₂})
    (iprop(Register.PC ↦ᵣ[x] pcPastSpin ∗ genCertAt0 (genId (GF := GF)) (MachGS.era (GF := GF)) ∗
      seenKnown (MachGS.era (GF := GF)) x))
    (by rw [eraSpec_goal_toy]; exact guar_pastSpin _ _ x _)
    (fun tags hk => by
      rw [eraSpec_link_toy, eraSpec_link_toy]
      iintro ⟨⟨Hpc, #Hc, #Hsn⟩, HL⟩
      unfold genCertAt0
      icases Hc with ⟨#Hb, #Hs, #Hr⟩
      isplitl [Hpc]
      · iframe Hpc Hsn Hb Hs Hr
      iapply toyLink_delete_leaves hk $$ [Hr Hsn HL]
      iframe Hr Hsn HL))
  iframe Hown Hkk Hk HP Hpc H0 Hsn
  iintro - ⟨Hpc, -⟩ -
  iapply Hwp $$ Hpc

/-- **The secondary at `pcPastSpin`, having seen the store**, at the bill `{k₂}`: it discharges
`leaves x` in front of its next step, and runs `j sechalt` and `j .` at the empty bill. -/
theorem secondary_exit [CurCtx] (k₂ : OblId) (x : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ promRec k₂ (Tag.leaves x) (.thread (threadId (GF := GF))) ∗
      promKids (.thread (threadId (GF := GF))) {k₂} ∗ promKids (.obl k₂) ∅ ∗
      promPers k₂ (Tag.leaves x) ∗ seenRaw x ∗
      mConf x dq c ∗ clockCells x ∗ pcIs x pcPastSpin ∗ ctxTok x curCtx ⊢
      wpLoopB {k₂} x := by
  have ej := wp_m_j (GF := GF) x dq c hok pcPastSpin false 4#21
  rw [show pcPastSpin + BitVec.signExtend 64 4#21 = pcSecHalt by decide] at ej
  iintro ⟨#Ht, Hown, Hk, Hkk, #HP, #Hseen, HmConf, Hclock, Hpc, Htok⟩
  unfold pcIs
  icases Hpc with ⟨Hpc, Hnpc⟩
  iapply leaves_discharge k₂ x {k₂}
  iframe Hown Hk Hkk HP Hseen Hpc
  iintro Hpc
  rw [OblIds.erase_singleton]
  iapply wpLoop_wpLoopB
  -- 80000014: j sechalt
  iapply ej
  iframe HmConf Hclock Htok
  isplitl []
  · iapply (text_instr (GF := GF) pcPastSpin _ (by rfl)) $$ Ht
  isplitl [Hpc Hnpc]
  · unfold pcIs
    iframe Hpc Hnpc
  inext
  iintro HmConf Hclock Hpc Htok
  -- 80000018: j .
  iapply halt_safe x dq c hok pcSecHalt (by rfl) $$ Ht HmConf Hclock Hpc Htok

/-! ## The first phase -/

/-- **The step at `pcSpin` at a bill, with the flag's invariant with its promise**: the load of
the flag through `flagP_readAUv`, `wpIn_m_ld_auv`.  The continuation learns `flagSeenP`. -/
theorem flagP_spin [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (B : OblIds) (cpu : CPU)
    (hcpu : cpu ≠ flagPrimary) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) (K : Nat) (ot : Option Nat) :
    toyText (GF := GF) ∗ flagPInv γ k₁ p₁ ∗ flagKnown γ ot ∗ Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSpin ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ viewLb cpu K ∗
    ▷ (∀ (w : BitVec 64) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpinBr -∗
        ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) w -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
        flagSeenP γ ot w tvn -∗ floorLbs cpu flagAddr 8 tvn -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  have hl := wpIn_m_ld_auv (GF := GF) B cpu dq c hok pcSpin 0#12 7#5 6#5 (by decide) (by decide)
    v flagAddr flagAddr (by decide) flagAddr_inRam flagAddr_aligned K [] (flagSeenP γ ot)
  rw [show pcSpin + instrLen false = pcSpinBr by decide] at hl
  iintro ⟨#Htx, #Hinv, #Hk, Hf, #Hrp, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HΦ⟩
  iapply hl
  iframe Hf Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK HΦ
  isplitl []
  · iapply (text_instr (GF := GF) pcSpin _ (by rfl)) $$ Htx
  iapply flagP_readAUv γ k₁ p₁ cpu hcpu K ot
  iframe Hinv Hk

/-- **The first phase** at the bill `B` of the secondary's promise, whose obligations are at
layer 1: while the secondary does not know the flag stored, each lap is the load
(`flagP_spin`) and the branch, whose boundary names the primary's promise `k₁` at layer 0.  The
lap costs two large units of each obligation of `B`; a credit of `k₁`'s witness pays out the
next lap from its package `lapPackage B 1 2` and lowers its budget `α`, by induction on `α`.
The lap ends past the spin with what the hart has seen (the first handler), or back at `pcSpin`
with `k₁` discharged (the second). -/
theorem flagP_phase1 [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (B : OblIds) (cpu : CPU)
    (hcpu : cpu ≠ flagPrimary) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (K : Nat)
    (α : Fuel) :
    ∀ v : BitVec 64,
      toyText (GF := GF) ∗ flagPInv γ k₁ p₁ ∗ retriesPaid B cpu ∗ viewLb cpu K ⊢
      Wit.fuels k₁ 0 α (lapPackage B 1 2) -∗ Obl.fuels B ℵ -∗ Obl.fuels B ℵ -∗
      mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
      gpr cpu 7#5 (DFrac.own 1) v -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
      ((∀ w : BitVec 64, mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcPastSpin -∗
          ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) w -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          seenRaw cpu -∗ wpLoopB B cpu) ∧
        (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 0 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          Obl.discharged k₁ -∗ wpLoopB B cpu)) -∗
      wpLoopB B cpu := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro v
    iintro ⟨#Htx, #Hinv, #Hrp, #HK⟩ Hfu Hf1 Hf2 HmConf Hclock Hpc Htok Hrd Hrs1 Hk
    -- 8000000c: ld t2, 0(t1)
    iapply flagP_spin γ k₁ p₁ B cpu hcpu dq c hok v K none
    iframe Htx Hinv Hf1 Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
    isplitl []
    · unfold flagKnown; iempintro
    inext
    iintro %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HSeen Hfl
    -- 80000010: beqz t2, spin, its boundary naming `k₁`
    have eb := wpIn_m_branchz_obl (GF := GF) B cpu {k₁} dq c hok pcSpinBr 0x1FFC#13 7#5
      (by decide) bop.BEQ w
    rw [ite_beq, show pcSpinBr + BitVec.signExtend 64 0x1FFC#13 = pcSpin by decide,
      show pcSpinBr + instrLen false = pcPastSpin by decide] at eb
    iapply eb
    iframe Hf2 Hrp HmConf Hclock Hpc Htok Hrd
    isplitl []
    · iapply flagPInv_layers $$ Hinv
    isplitl []
    · iapply (text_instr (GF := GF) pcSpinBr _ (by rfl)) $$ Htx
    inext
    iintro HmConf Hclock Hpc Htok Hrd Hcr
    iunfold flagSeenP at HSeen
    icases HSeen with ⟨-, -, Hrec⟩
    by_cases hw : w = 0#64
    · -- read 0: round again on a credit, or the passage
      subst hw
      ihave Hpc := pcIs_pos cpu _ _ _ rfl $$ Hpc
      icases Wit.creds_singleton k₁ $$ Hcr with (Hcr | #Hd)
      · iapply wpLoopB_bupd
        imod lap_refill k₁ 0 α B 1 2 $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, Hlap⟩
        icases lapFuels_two B $$ Hlap with ⟨Hf1, Hf2⟩
        imodintro
        iapply (IH α₀ hlt 0#64) $$ [] Hfu Hf1 Hf2 HmConf Hclock Hpc Htok Hrd Hrs1 Hk
        iframe Htx Hinv Hrp HK
      · icases Hk with ⟨-, Hk⟩
        iapply Hk $$ HmConf Hclock Hpc Htok Hrd Hrs1 Hd
    · -- read 1: past the spin, having seen the store
      ihave Hpc := pcIs_neg cpu _ _ _ hw $$ Hpc
      icases Hrec with (%hw0 | ⟨%t, -, #Hs, #Ha, %ht⟩)
      · exact absurd hw0 hw
      icases Hk with ⟨Hk, -⟩
      iapply Hk $$ %w HmConf Hclock Hpc Htok Hrd Hrs1
      unfold seenRaw
      iexists t, tvn
      iframe Hs Ha
      isplitl [Hfl]
      · iapply floorLbs_head cpu flagAddr 8 tvn (by decide) $$ Hfl
      · ipureintro
        exact ht

end toy

end MachToy
