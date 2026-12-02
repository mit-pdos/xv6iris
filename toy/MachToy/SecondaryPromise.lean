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

/-- The loop at a bill is the hart's weakest precondition at its cycle boundary. -/
theorem wpLoopB_eq (B : OblIds) (cpu : CPU) :
    wpLoopB (GF := GF) B cpu = wpHartIn (threadId (GF := GF)) B cpu (pure ()) := rfl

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

/-- The package of a lap of two instructions, as `Fair.fuels_add_map` fills it, pays a lap. -/
theorem lapPackage_pays (B : OblIds) (ℓ : Layer) :
    ([∗map] f ↦ lm ∈ (∅ ∪ (FiniteMap.ofSet (ℓ, lapMeasure 2) B : OblMap (Layer × Measure))),
        Obl.fuel (GF := GF) f lm.1 lm.2) ⊢ |==> (Obl.fuels B ℵ ∗ Obl.fuels B ℵ) := by
  rw [OblMap.empty_union]
  refine (BigSepM.bigSepM_ofSet _ B (ℓ, lapMeasure 2)).1.trans ?_
  refine (lapFuels_of_set B ℓ 2).trans ?_
  exact (lapFuels_two B).trans BIUpdate.intro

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

/-! ## The second phase

`flag_spin_wait`, `flag_lap_wait` and `flag_wait_phase2` (`MachToy/FlagWait.lean`), stated over
`flagInv`, again over the flag's invariant with its promise; the scripts are theirs with the
accessor `flagP_readAUv`.  The stale grant is refuted by the premise `noStaleWait`. -/

/-- **The step at `pcSpin` with a wait**, with the flag's invariant with its promise: as
`flag_spin_wait`. -/
theorem flagP_spin_wait [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (B : OblIds) (cpu : CPU)
    (hcpu : cpu ≠ flagPrimary) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) (K : Nat) (t e : Nat) (kw : FairWitId) :
    toyText (GF := GF) ∗ flagPInv γ k₁ p₁ ∗ flagRec γ t ∗
    Fair.wit kw (.fresh (threadId (GF := GF)) t flagAddr) e ∗
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSpin ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ viewLb cpu K ∗
    ▷ (∀ w : BitVec 64, mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpinBr -∗
        ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) w -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
        flagWaitOut cpu t e kw w -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  have hl := wpIn_m_ld_wait (GF := GF) B cpu dq c hok pcSpin 0#12 7#5 6#5 (by decide) (by decide)
    v flagAddr flagAddr (by decide) flagAddr_inRam flagAddr_aligned K [] (flagSeenP γ (some t))
    t flagAddr flagAddr_byte0 e kw
  rw [show pcSpin + instrLen false = pcSpinBr by decide] at hl
  iintro ⟨#Htx, #Hinv, #Hs, #Hw, Hf, #Hrp, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HΦ⟩
  iapply hl
  iframe Hw Hf Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
  isplitl []
  · unfold flagRec
    icases Hs with ⟨-, #Ht⟩
    iexact Ht
  isplitl []
  · iapply (text_instr (GF := GF) pcSpin _ (by rfl)) $$ Htx
  isplitl []
  · iapply flagP_readAUv γ k₁ p₁ cpu hcpu K (some t)
    iframe Hinv
    unfold flagKnown
    iexact Hs
  inext
  iintro %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HSeen Hfl Hout
  iapply HΦ $$ %w HmConf Hclock Hpc Htok Hrd Hrs1
  iunfold flagSeenP at HSeen
  icases HSeen with ⟨-, %hknown, Hrec⟩
  iunfold waitOut at Hout
  unfold flagWaitOut
  icases Hout with (%htt | ⟨%hlt, Hcr⟩)
  · -- granted: the view is at or past the store, so the load read 1
    ileft
    isplitr
    · ipureintro
      exact hknown t rfl htt
    · iapply floorLbs_le cpu flagAddr 8 tvn t htt $$ Hfl
  · -- refused: the view is before the store, so the load read 0
    icases Hrec with (%hw0 | ⟨%t', #Hs', -, -, %ht'⟩)
    · iright
      iframe Hcr
      ipureintro
      exact hw0
    · ihave %heq := flagRec_agree γ t t' $$ [Hs Hs']
      · iframe Hs Hs'
      exact absurd (heq ▸ ht') (Nat.not_le_of_lt hlt)

/-- **A lap of the second phase**, with the flag's invariant with its promise: as
`flag_lap_wait`. -/
theorem flagP_lap_wait [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (B : OblIds) (cpu : CPU)
    (hcpu : cpu ≠ flagPrimary) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (v : BitVec 64) (K : Nat) (t e : Nat) (kw : FairWitId) :
    toyText (GF := GF) ∗ flagPInv γ k₁ p₁ ∗ flagRec γ t ∗
    Fair.wit kw (.fresh (threadId (GF := GF)) t flagAddr) e ∗
    Obl.fuels B ℵ ∗ Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSpin ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ viewLb cpu K ∗
    ▷ ▷ ((mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 0 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          (Fair.cred kw 1 ∨ Fair.granted (.fresh (threadId (GF := GF)) t flagAddr) (e + 1)) -∗
          wpLoopB B cpu) ∧
        (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcPastSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 1 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          floorLbs cpu flagAddr 8 t -∗ wpLoopB B cpu))
    ⊢ wpLoopB B cpu := by
  have eb := wpIn_m_branchz_obl (GF := GF) B cpu ∅ dq c hok pcSpinBr 0x1FFC#13 7#5 (by decide)
    bop.BEQ
  iintro ⟨#Htx, #Hinv, #Hs, #Hw, Hf1, Hf2, #Hrp, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HΦ⟩
  iapply flagP_spin_wait γ k₁ p₁ B cpu hcpu dq c hok v K t e kw
  iframe Htx Hinv Hs Hw Hf1 Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
  inext
  iintro %w HmConf Hclock Hpc Htok Hrd Hrs1 Hout
  -- 80000010: beqz t2, spin
  have eb' := eb w
  rw [ite_beq, show pcSpinBr + BitVec.signExtend 64 0x1FFC#13 = pcSpin by decide,
    show pcSpinBr + instrLen false = pcPastSpin by decide] at eb'
  iapply eb'
  iframe Hf2 Hrp HmConf Hclock Hpc Htok Hrd
  isplitl []
  · iapply Wit.layers_empty
  isplitl []
  · iapply (text_instr (GF := GF) pcSpinBr _ (by rfl)) $$ Htx
  inext
  iintro HmConf Hclock Hpc Htok Hrd -
  iunfold flagWaitOut at Hout
  icases Hout with (⟨%hw, #Hfl⟩ | ⟨%hw, Hcr⟩)
  · -- read 1: past the spin
    subst hw
    ihave Hpc := pcIs_neg cpu _ _ _ (by decide) $$ Hpc
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrd Hrs1 Hfl
  · -- read 0: round again
    subst hw
    ihave Hpc := pcIs_pos cpu _ _ _ rfl $$ Hpc
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrd Hrs1 Hcr

/-- **The second phase**, with the flag's invariant with its promise: as `flag_wait_phase2`, with
the stale grant refuted by `noStaleWait`.  By induction on the budget `α` of the fairness
witness's package `P`, whose fuels pay a lap (`hP`); the hart ends past the spin with its floors
of the flag at or past `t`. -/
theorem flagP_wait_phase2 [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (B : OblIds) (cpu : CPU)
    (hcpu : cpu ≠ flagPrimary) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (K t e : Nat) (kw : FairWitId) (P : OblMap (Layer × Measure))
    (hP : ([∗map] k ↦ lm ∈ P, Obl.fuel (GF := GF) k lm.1 lm.2) ⊢
      |==> (Obl.fuels B ℵ ∗ Obl.fuels B ℵ))
    (α : Fuel) :
    ∀ v : BitVec 64,
      noStaleWait (GF := GF) ∗ toyText ∗ flagPInv γ k₁ p₁ ∗ flagRec γ t ∗
      Fair.wit kw (.fresh (threadId (GF := GF)) t flagAddr) e ∗ retriesPaid B cpu ∗ viewLb cpu K ⊢
      Fair.fuels kw α P -∗ Obl.fuels B ℵ -∗ Obl.fuels B ℵ -∗
      mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
      gpr cpu 7#5 (DFrac.own 1) v -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
      (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcPastSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 1 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          floorLbs cpu flagAddr 8 t -∗ wpLoopB B cpu) -∗
      wpLoopB B cpu := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro v
    iintro ⟨#Hns, #Htx, #Hinv, #Hs, #Hw, #Hrp, #HK⟩ Hfu Hf1 Hf2 HmConf Hclock Hpc Htok Hrd Hrs1
      Hk
    iapply flagP_lap_wait γ k₁ p₁ B cpu hcpu dq c hok v K t e kw
    iframe Htx Hinv Hs Hw Hf1 Hf2 Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
    inext
    inext
    isplit
    · -- read 0: a credit pays the next lap; a stale grant is ruled out
      iintro HmConf Hclock Hpc Htok Hrd Hrs1 Hout
      icases Hout with (Hcr | #Hg)
      · iapply wpLoopB_bupd
        imod Fair.fuels_decr kw α P $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
        imod hP $$ HP with ⟨Hf1, Hf2⟩
        imodintro
        iapply (IH α₀ hlt 0) $$ [] Hfu Hf1 Hf2 HmConf Hclock Hpc Htok Hrd Hrs1 Hk
        iframe Hns Htx Hinv Hs Hw Hrp HK
      · iunfold noStaleWait at Hns
        iexfalso
        iapply Hns $$ %kw %t %e Hw Hg
    · -- read 1: past the spin
      iexact Hk

/-! ## The secondary under its promise -/

/-- **The fuel of a secondary's promise**, at layer 1: three large units for the prelude, two for
the first lap of the first phase, the package of the witness of `stores` (two large units per
credit), two for the first lap of the second phase, and the package of the fairness witness (two
large units per credit). -/
def secReserve : Measure :=
  ℵ + ℵ + ℵ + (ℵ + ℵ) + lapMeasure 2 * ▽ + ((ℵ + ℵ) + lapMeasure 2 * ▽)

/-- **A secondary under its promise `leaves x`.**  At its thread's instance with the toy's group
(`ToyHart`), the secondary `x`, with its boot resources, the kernel's text, the flag's invariant
with the primary's promise `k₁`, and its promise `k₂` with the reserve `secReserve`, keeps its
promise from the kernel's entry: the hart's weakest precondition at the bill `{k₂}`.  It runs the
prelude, the first phase on the credits of `k₁`'s witness, the passage once `k₁` is discharged,
the second phase on the credits of a fairness witness of the store's visibility, and discharges
`k₂` at `pcPastSpin`.

Its two first premises cannot be discharged yet: `retriesPaid {k₂} x`, which the ledger's payment
of blocked retries removes, and `noStaleWait`, which the floor's receipts remove. -/
theorem secondary_promise [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (k₂ : OblId) (x : CPU)
    (hx : x ≠ flagPrimary) (dq : DFrac) (v5 v6 v7 : BitVec 64) :
    retriesPaid {k₂} x ∗ noStaleWait (GF := GF) ∗
      toyText ∗ flagPInv γ k₁ p₁ ∗ secPromise k₂ x secReserve ∗
      mBoot x dq ∗ clockCells x ∗ ctxTok x curCtx ∗ pcIs x pcEntry ∗
      Register.x5 ↦ᵣ[x] v5 ∗ Register.x6 ↦ᵣ[x] v6 ∗ Register.x7 ↦ᵣ[x] v7 ⊢
      wpLoopB {k₂} x := by
  rw [← gpr_x5, ← gpr_x6, ← gpr_x7]
  iintro ⟨#Hrp, #Hns, #Ht, #Hinv, Hprom, ⟨%z, HmConf⟩, Hclock, Htok, Hpc, Hx5, Hx6, Hx7⟩
  have hok := bootConfOf_ok (GF := GF) z
  unfold secPromise secReserve
  icases Hprom with ⟨Hown, Hk, Hkk, #HP, Hf⟩
  icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hf with ⟨Hf, Hph2⟩
  icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hf with ⟨Hf, Hpk1⟩
  icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hf with ⟨Hf, Hlap1⟩
  icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hf with ⟨Hf, Hu3⟩
  icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hf with ⟨Hu1, Hu2⟩
  icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hlap1 with ⟨Hl1, Hl2⟩
  -- 80000000: auipc t1, 0x1
  have e1 := wpLoopIn_m_instr_tok (GF := GF) {k₂} x dq (bootConfOf z) (bootConfOf z) hok pcEntry
    _ _ _ _ (execSpec_auipc x dq (bootConfOf z) pcEntry _ 0x1#20 6#5 (by decide) v6)
  rw [entry_flagAddr, show pcEntry + instrLen false = pcHartid by decide] at e1
  iapply e1
  iframe Hrp HmConf Hclock Hpc Htok Hx6
  isplitl [Hu1]
  · iapply Obl.fuels_singleton $$ Hu1
  isplitl []
  · iapply (text_instr (GF := GF) pcEntry _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx6
  -- 80000004: csrr t0, mhartid
  have e2 := wpLoopIn_m_instr_tok (GF := GF) {k₂} x dq (bootConfOf z) (bootConfOf z) hok pcHartid
    _ _ _ _ (execSpec_csrr_mhartid_hw x dq (bootConfOf z) pcHartid _ 5#5 (by decide) v5)
  rw [show pcHartid + instrLen false = pcSplit by decide] at e2
  iapply e2
  iframe Hrp HmConf Hclock Hpc Htok Hx5
  isplitl [Hu2]
  · iapply Obl.fuels_singleton $$ Hu2
  isplitl []
  · iapply (text_instr (GF := GF) pcHartid _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx5
  -- 80000008: beqz t0, primary, not taken
  have e3 := wpIn_m_branchz_obl (GF := GF) {k₂} x ∅ dq (bootConfOf z) hok pcSplit 0x14#13 5#5
    (by decide) bop.BEQ (bootHid x)
  rw [ite_beq, ite_eq_right (bootHid_secondary x hx),
    show pcSplit + instrLen false = pcSpin by decide] at e3
  iapply e3
  iframe Hrp HmConf Hclock Hpc Htok Hx5
  isplitl [Hu3]
  · iapply Obl.fuels_singleton $$ Hu3
  isplitl []
  · iapply Wit.layers_empty
  isplitl []
  · iapply (text_instr (GF := GF) pcSplit _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok - -
  -- 8000000c: the spin, its first phase on the witness of `stores`
  icases ctxTok_viewLb x curCtx $$ Htok with ⟨Htok, %K, #HK⟩
  ihave #Hlk : Wit.layer k₁ 0 $$ []
  · unfold flagPInv
    icases Hinv with ⟨-, #Hl⟩
    iexact Hl
  icases Wit.fuels_init k₁ 0 $$ Hlk with ⟨%α, Hfu⟩
  iapply wpLoopB_bupd
  imod lapPackage_fill k₁ 0 α {k₂} 1 2 Ordinals.Ordinal.zero_lt_one $$ Hfu [Hpk1] with Hfu
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hpk1
  imodintro
  iapply (flagP_phase1 γ k₁ p₁ {k₂} x hx dq (bootConfOf z) hok K α v7) $$ [] Hfu [Hl1] [Hl2]
    HmConf Hclock Hpc Htok Hx7 Hx6
  · iframe Ht Hinv Hrp HK
  · iapply Obl.fuels_singleton $$ Hl1
  · iapply Obl.fuels_singleton $$ Hl2
  isplit
  · -- past the spin in the first phase
    iintro %w HmConf Hclock Hpc Htok - - #Hseen
    iapply secondary_exit k₂ x dq (bootConfOf z) hok
    iframe Ht Hown Hk Hkk HP Hseen HmConf Hclock Hpc Htok
  · -- the passage: `stores` is discharged, so the flag is stored at some `t`
    iintro HmConf Hclock Hpc Htok Hx7 Hx6 #Hd
    rw [wpLoopB_eq]
    iapply flagP_stored_of_discharged γ k₁ p₁
    iframe Hinv Hd
    iintro %t #Hs #Hsn #Ha
    rw [← wpLoopB_eq]
    iapply (wpLoopB_fresh_wit {k₂} x t flagAddr)
    iintro %kw %e #Hw
    icases Fair.fuels_init kw _ _ $$ Hw with ⟨%β, Hfu⟩
    icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hph2 with ⟨Hph2, Hpkw⟩
    icases (Obl.fuel_add k₂ 1 _ _).1 $$ Hph2 with ⟨Hm1, Hm2⟩
    iapply wpLoopB_bupd
    imod Fair.fuels_add_map kw β ∅ {k₂} 1 (lapMeasure 2) $$ Hfu [Hpkw] with Hfu
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Hpkw
    imodintro
    -- the second phase on the credits of the fairness witness
    have hph2 := flagP_wait_phase2 (GF := GF) γ k₁ p₁ {k₂} x hx dq (bootConfOf z) hok K t e kw
      _ (lapPackage_pays (GF := GF) {k₂} 1) β 0
    iapply hph2 $$ [] Hfu [Hm1] [Hm2] HmConf Hclock Hpc Htok Hx7 Hx6
    · iframe Hns Ht Hinv Hs Hw Hrp HK
    · iapply Obl.fuels_singleton $$ Hm1
    · iapply Obl.fuels_singleton $$ Hm2
    iintro HmConf Hclock Hpc Htok - - Hfl
    ihave #Hf0 := floorLbs_head x flagAddr 8 t (by decide) $$ Hfl
    iapply secondary_exit k₂ x dq (bootConfOf z) hok
    iframe Ht Hown Hk Hkk HP HmConf Hclock Hpc Htok
    unfold seenRaw
    iexists t, t
    iframe Hsn Ha Hf0
    ipureintro
    exact Nat.le_refl t

end toy

end MachToy
