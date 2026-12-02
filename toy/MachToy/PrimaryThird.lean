/-
MachToy: the primary's third byte and its halt, under the bytes' promises (task M2e).

At `pcLiC` the poll has left with the durable fact.  The primary runs `li t2, 0x43`, makes its
promise `sends 2` in a model update in front of the store (`sends_new`), stores the third byte
through the store with the dead case (`wpIn_m_sb_dev_dead`, task M3h) and the UART invariant's
side (`primary_uartSide`), and halts.  In the halt's loop it waits on the root's promises
(`wait_outer` with the halt's lap) until byte 2 is known sent; then it discharges every pending
`sends` and halts at the empty bill.

The promises pending before the third byte are a set `P` with its discharge as a premise
(`DisP`): none, or `sends 0` and `sends 1` (`dis_two`).

Only the overlay has this file.
-/
import MachToy.PrimaryLoops

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] [ToyHart]

/-- The primary's records of its promise `k`, `sends j`, under its thread: the promise's record,
its children, none, and its persistent part. -/
def sendsRec (k : OblId) (j : Nat) : IProp GF :=
  iprop(promRec k (Tag.sends j) (.thread (threadId (GF := GF))) ∗ promKids (.obl k) ∅ ∗
    promPers k (Tag.sends j))

variable (γ γp γs γl γb : GName) (jr : ThreadId)

/-- The discharge of the pending promises `P` once more than one byte is known sent, as the
premise of the third byte: from the thread's record of its children, the weakest precondition
at the empty bill, at the record the discharges leave, gives it at `P`. -/
def DisP (cpu : CPU) (P : OblIds) : IProp GF :=
  iprop(∀ (w : Nat) (K : OblIds), ⌜1 < w⌝ -∗ sentLb γs w -∗
    promKids (.thread (threadId (GF := GF))) K -∗
    (∀ K' : OblIds, promKids (.thread (threadId (GF := GF))) K' -∗ wpLoopB ∅ cpu) -∗
    wpLoopB P cpu)

/-- Nothing to discharge at the empty bill. -/
theorem dis_none (cpu : CPU) : ⊢ DisP (GF := GF) γs cpu ∅ := by
  unfold DisP
  iintro %w %K %_ - HK H
  iapply H $$ %K HK

theorem erase_insert_of_not_mem {k : OblId} {P : OblIds} (h : k ∉ P) : (P.insert k).erase k = P :=
  Std.ExtTreeSet.ext_mem fun x => by
    rw [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
    have hc : compare k x = .eq ↔ k = x := Std.LawfulEqCmp.compare_eq_iff_eq
    constructor
    · rintro ⟨hx, h' | h'⟩
      · exact absurd h' hx
      · exact h'
    · intro hx
      exact ⟨fun he => h (hc.mp he ▸ hx), .inr hx⟩

/-- **The discharge of `sends 0` and `sends 1`.** -/
theorem dis_two (cpu : CPU) (ka kb : OblId) (hab : ka ≠ kb) :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗ sendsRec ka 0 ∗
      sendsRec kb 1 ⊢ DisP γs cpu (({kb} : OblIds).insert ka) := by
  unfold DisP sendsRec
  iintro ⟨#Hinv, ⟨Ha, Hak, Hap⟩, ⟨Hb, Hbk, Hbp⟩⟩ %w %K %hw #Hsl HK Hwp
  rw [wpLoopB_eq (({kb} : OblIds).insert ka)]
  iapply sends_discharge γ γp γs γl γb jr ka 0 K w (by omega)
  iframe Hinv Hsl Ha Hak HK Hap
  iintro HK
  rw [erase_insert_of_not_mem (by simp; exact fun h => hab h.symm)]
  iapply sends_discharge γ γp γs γl γb jr kb 1 (K.erase ka) w hw
  iframe Hinv Hsl Hb Hbk HK Hbp
  iintro HK
  rw [OblIds.erase_singleton, ← wpLoopB_eq]
  iapply Hwp $$ %_ HK

/-- A fuel joins the fuels of a set it is not in. -/
theorem fuel_insert_set {k : OblId} {P : OblIds} (h : k ∉ P) (ℓ : Layer) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ μ ∗ ([∗set] f ∈ P, Obl.fuel f ℓ μ) ⊢
      [∗set] f ∈ P.insert k, Obl.fuel f ℓ μ := by
  rw [insert_eq_singleton_union_extTreeSet]
  exact (BigSepS.bigSepS_insert (Φ := fun f => Obl.fuel (GF := GF) f ℓ μ) h).2

/-- **The third byte and the halt**, at the bill `P` of the pending promises among `sends 0` and
`sends 1`, with their discharge as a premise and, for each, two large units and three rounds of
the halt's wait.  At `pcLiC`, with the durable fact and the counter at 2: `li t2, 0x43`; in front
of the store, `sends 2` with one large unit and three rounds; the store, which keeps the link and
moves the counter to 3; the halt's wait on the root until byte 2 is known sent; the discharge of
`sends 2` and of `P`; the halt at the empty bill. -/
theorem third_core [CurCtx] (P K : OblIds) (hPK : ∀ y, y ∈ P → y ∈ K) (x : Nat) (dq : DFrac)
    (z : BootGarb) (v7 : BitVec 64) :
    toyText (GF := GF) ∗ uartLinkInv γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 2) ∗ boundLb γb x ∗
      DisP γs flagPrimary P ∗ promKids (.thread (threadId (GF := GF))) K ∗
      ([∗set] f ∈ P, Obl.fuel f 1 (lapMeasure 2 + bundles 1 3)) ∗ sectorDone ∗
      mConf flagPrimary dq (bootConfOf z) ∗ clockCells flagPrimary ∗ pcIs flagPrimary pcLiC ∗
      ctxTok flagPrimary curCtx ∗ gpr flagPrimary 7#5 (DFrac.own 1) v7 ∗
      gpr flagPrimary 28#5 (DFrac.own 1) uartAddr ⊢
    wpLoopB P flagPrimary := by
  have hok := bootConfOf_ok (GF := GF) z
  have hN := eraGroupN_subset_diff_uartN (genId (GF := GF))
  iintro ⟨#Ht, #Hinv, Hc, #Hx, HDis, HK, HP, #Hsd, HmConf, Hclock, Hpc, Htok, Hx7, Hx28⟩
  icases (Obl.fuel_add_set P 1 (lapMeasure 2) (bundles 1 3)).1 $$ HP with ⟨HP2, HPb⟩
  ihave HL2 := lapFuels_of_set P 1 2 $$ HP2
  rw [show lapFuels (GF := GF) P 2 =
    iprop(Obl.fuels P hartLarge ∗ (Obl.fuels P hartLarge ∗ emp)) from rfl]
  icases HL2 with ⟨Hf6c, Hf70, -⟩
  -- 8000006c: li t2, 0x43
  iapply stepB P flagPrimary dq (bootConfOf z) (bootConfOf z) hok pcLiC pcSbC _ _ _ (by rfl)
    (by decide) (execSpec_li flagPrimary dq (bootConfOf z) pcLiC _ 0x43#12 7#5 (by decide) v7)
  iframe Ht Hf6c HmConf Hclock Hpc Htok Hx7
  inext
  iintro HmConf Hclock Hpc Htok Hx7
  rw [show BitVec.signExtend 64 0x43#12 = 0x43#64 by decide]
  -- in front of the store: `sends 2`
  rw [wpLoopB_eq P]
  iapply sends_new 2 (lapMeasure 1 + bundles 1 3) K
  iframe HK
  iintro %k %hkK Hown HK Hkk HPers - Hfk
  have hkP : k ∉ P := fun h => hkK (hPK k h)
  iapply wpHartIn_cert
  iintro #Hcert
  rw [← wpLoopB_eq (P.insert k)]
  icases (Obl.fuel_add k 1 (lapMeasure 1) (bundles 1 3)).1 $$ Hfk with ⟨Hk1, Hkb⟩
  ihave Hk1 := lapFuels_of_set {k} 1 1 $$ [Hk1]
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hk1
  ihave Hk1 := (show lapFuels (GF := GF) {k} 1 ⊢ ∃ ℓ : Layer, Obl.fuel k ℓ hartLarge from by
    rw [show lapFuels (GF := GF) {k} 1 = iprop(Obl.fuels {k} hartLarge ∗ emp) from rfl]
    unfold Obl.fuels
    iintro ⟨H, -⟩
    iapply BigSepS.bigSepS_singleton.mp $$ H) $$ Hk1
  icases Hk1 with ⟨%ℓ, Hk1⟩
  ihave Hf := Obl.fuels_insert P k ℓ hartLarge $$ Hk1 Hf70
  -- 80000070: sb t2, 0(t3), keeping the link
  have e := wpIn_m_sb_dev_dead (GF := GF) (P.insert k) flagPrimary dq (bootConfOf z) hok pcSbC
    0#12 28#5 7#5 (by decide) (by decide) uartAddr (0x43#64) (.uart .uart0) 0 uartAddr (by decide)
    uartAddr_decode uartAddr_byteOk (bootConfOf_pmpOkAt z uartAddr 1)
    iprop(MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 3) ∗
      promRec k (Tag.sends 2) (.thread (threadId (GF := GF))))
  rw [show pcSbC + instrLen false = pcDone by decide] at e
  iapply e
  iframe Hf HmConf Hclock Hpc Htok Hx28 Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcSbC _ (by rfl)) $$ Ht
  isplitl [Hown Hc]
  · iapply uart0_writeAUd (uartN .uart0) hN k 2 (.thread (threadId (GF := GF)))
    iframe Hcert Hown
    iapply primary_uartSide γ γp γs γl γb jr 2 _ 0x43#8 rfl (by decide)
    iframe Hinv Hc
    iright
    iexact Hsd
  inext
  iintro HmConf Hclock Hpc Htok Hx28 Hx7 ⟨Hc, Hown⟩
  -- 80000074: the halt's wait
  ihave HPb := fuel_insert_set hkP 1 (bundles 1 3) $$ [Hkb HPb]
  · iframe Hkb HPb
  iapply wait_outer (P.insert k) 1 flagPrimary (haltS flagPrimary dq (bootConfOf z)) iprop(False)
    (fun Rw => halt_lapB (P.insert k) Rw flagPrimary dq (bootConfOf z) hok)
    γ γp γs γl γb jr 3 2 (by decide) 3 x (by omega) $$ Hinv Hx Hc HPb [HmConf Hclock Hpc Htok]
  · unfold haltS
    iframe Ht HmConf Hclock Hpc Htok
  isplit
  · iintro - H
    icases H with %h
    exact h.elim
  · iintro - ⟨%w, %hw, #Hsl⟩ HS
    rw [wpLoopB_eq (P.insert k)]
    iapply sends_discharge γ γp γs γl γb jr k 2 (K.insert k) w hw
    iframe Hinv Hsl Hown Hkk HK HPers
    iintro HK
    rw [erase_insert_of_not_mem hkP, ← wpLoopB_eq P]
    iunfold DisP at HDis
    iapply HDis $$ %w %((K.insert k).erase k) %(by omega) Hsl HK
    iintro %K' -
    iapply halt_empty flagPrimary dq (bootConfOf z) hok $$ HS

end toy

end MachToy
