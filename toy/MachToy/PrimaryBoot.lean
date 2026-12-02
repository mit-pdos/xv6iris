/-
MachToy: the boot's part of the primary's promises (task M2e).

At a power-on of generation `gen` and era `E`, the boot hook is handed the era's registry opened
with no promise and, for the primary's thread `j`, its records: its children, none, and half of
the record of its bill, empty.  It makes the primary's three promises under `j`
(`primary_promises_new`): `stores` with the reserve `stReserve`, and `sends 0` and `sends 1` with
`sReserve` each.  The record of `stores` and its layer go to the flag's invariant
(`flagP_alloc`); the rest is what the primary's theorem takes (`primPromises` at the instance
`⟨E, gen, j⟩`, here unfolded, with `K` the bill).  `primary_hartWPAt` is the hart's weakest precondition the
boot hook owes for the primary.

Only the overlay has this file.
-/
import MachToy.PrimaryPromise
import MachToy.BootPromise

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

/-- **The primary as the power thread forks it**: its theorem at its thread's instance is the
hart's weakest precondition that the boot hook owes for it, at the era's generation and names,
the thread, zero counts and the bill of its three promises. -/
theorem primary_hartWPAt [CurCtx] (γ γp γs γl γb : GName) (jr : ThreadId) (γf : GName)
    (γd : DiskNames) (k₁ ka kb : OblId) (K : OblIds) (dq : DFrac)
    (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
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
      hartWPAt (GF := GF) ToyHart.gen ToyHart.era ToyHart.thread (fun _ => 0)
        ((bill01 ka kb).insert k₁) flagPrimary (pure ()) :=
  (primary_promise γ γp γs γl γb jr γf γd k₁ ka kb K dq v5 v6 v7 v28 v29 v30 v31).trans
    (hartWPAt_of_wpHartIn (toyHartGS (GF := GF)) ToyHart.thread ((bill01 ka kb).insert k₁)
      flagPrimary (pure ()) (fun _ => 0))

end toy

/-! ## At the power-on -/

section boot
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]

attribute [local instance] toyGroup

/-- The bill the three promises make, in the order they are made. -/
theorem bill_three (k₁ ka kb : OblId) :
    ((({k₁} : OblIds).insert ka).insert kb) = (bill01 ka kb).insert k₁ :=
  Std.ExtTreeSet.ext_mem fun x => by
    simp only [bill01, Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
      mem_singleton_extTreeSet]
    constructor
    · rintro (h | h | h)
      · exact .inr (.inr h.symm)
      · exact .inr (.inl h)
      · exact .inl h.symm
    · rintro (h | h | h)
      · exact .inr (.inr h.symm)
      · exact .inr (.inl h)
      · exact .inl h.symm

/-- A promise `sends j` made under the thread `j₀` with the children `K` and the bill `B`. -/
theorem sends_new_under (gen : Nat) (E : EraGS) (j₀ : ThreadId) (j : Nat) (μ : Measure)
    {tags : OblMap Tag} {K B : OblIds} {Em : CoPset} :
    CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames tags ⊢
      CrashRegistry.kids (GF := GF) E.regNames (.thread j₀) K -∗ billIs j₀ B -∗
      |={Em}=>m ∃ k, ⌜k ∉ K⌝ ∗ ⌜get? tags k = none⌝ ∗
        CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames (insert tags k (Tag.sends j)) ∗
        billIs j₀ (B.insert k) ∗ CrashRegistry.kids (GF := GF) E.regNames (.thread j₀) (K.insert k) ∗
        CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames k
          (Tag.sends j) (.thread j₀) ∗
        CrashRegistry.kids (GF := GF) E.regNames (.obl k) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
          (eraSpec (GF := GF) gen) k (Tag.sends j) P Q) ∗
        Obl.fuel k 1 μ := by
  have hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ (eraSpec (GF := GF) gen).left (Tag.sends j) := by
    rw [show (eraSpec (GF := GF) gen).left (Tag.sends j) = TrSpec.true from rfl]
    exact guar_true
  iintro Ho Hk Hb
  have hc := CrashRegistry.promise_create_true (S := eraSpec (GF := GF) gen) (γ := E.regNames)
    (tags := tags) (E := Em) (p := .thread j₀) (K := K) (Tag.sends j) (genDead gen) hleft
  rw [show (eraSpec (GF := GF) gen).layer (Tag.sends j) = (1 : Layer) from rfl] at hc
  icases hc $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := Em) (1 : Layer) μ $$ Hb Kp with ⟨%k, %hkK, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_genDead_eraSpec
  imodintro
  iexists k
  iframe Ho Hb Hk Hown Hkk Hf
  isplitr
  · ipureintro
    exact hkK
  isplitr
  · ipureintro
    exact hk
  iexists iprop(True), genDead gen
  iexact U

/-- **The boot hook makes the primary's promises**: `stores`, `sends 0` and `sends 1` under the
primary's thread `j`, from the records the power-on hands over.  The bill is the three; the
record of `stores` and its layer are for the flag's invariant, and the rest is the primary's
`primPromises` at the instance `⟨E, gen, j⟩`, unfolded, with the bill for its children `K`. -/
theorem primary_promises_new (gen : Nat) (E : EraGS) (j : ThreadId) {tags : OblMap Tag}
    {Em : CoPset} :
    CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames tags ⊢
      CrashRegistry.kids (GF := GF) E.regNames (.thread j) ∅ -∗ billIs j ∅ -∗
      |={Em}=>m ∃ (k₁ ka kb : OblId),
        CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames
          (insert (insert (insert tags k₁ Tag.stores) ka (Tag.sends 0)) kb (Tag.sends 1)) ∗
        billIs j ((bill01 ka kb).insert k₁) ∗
        CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames k₁
          Tag.stores (.thread j) ∗ Wit.layer k₁ 0 ∗
        ⌜k₁ ∉ bill01 ka kb ∧ ka ≠ kb⌝ ∗
        CrashRegistry.kids (GF := GF) E.regNames (.obl k₁) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
          (eraSpec (GF := GF) gen) k₁ Tag.stores P Q) ∗
        Obl.fuel k₁ 0 stReserve ∗
        CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames ka
          (Tag.sends 0) (.thread j) ∗ CrashRegistry.kids (GF := GF) E.regNames (.obl ka) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
          (eraSpec (GF := GF) gen) ka (Tag.sends 0) P Q) ∗
        CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames kb
          (Tag.sends 1) (.thread j) ∗ CrashRegistry.kids (GF := GF) E.regNames (.obl kb) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
          (eraSpec (GF := GF) gen) kb (Tag.sends 1) P Q) ∗
        CrashRegistry.kids (GF := GF) E.regNames (.thread j) ((bill01 ka kb).insert k₁) ∗
        [∗set] f ∈ bill01 ka kb, Obl.fuel f 1 sReserve := by
  have hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ (eraSpec (GF := GF) gen).left Tag.stores := by
    rw [show (eraSpec (GF := GF) gen).left Tag.stores = TrSpec.true from rfl]
    exact guar_true
  iintro Ho Hk Hb
  imod promise_new_under (E := Em) Tag.stores stReserve hleft $$ Ho Hk Hb
    with ⟨%k₁, -, Ho, Hb, Hown1, Hk, Hkk1, #HP1, #W1, Hf1⟩
  imod sends_new_under gen E j 0 sReserve $$ Ho Hk Hb
    with ⟨%ka, %hka, -, Ho, Hb, Hk, Howna, Hkka, #HPa, Hfa⟩
  imod sends_new_under gen E j 1 sReserve $$ Ho Hk Hb
    with ⟨%kb, %hkb, -, Ho, Hb, Hk, Hownb, Hkkb, #HPb, Hfb⟩
  have hka1 : ka ≠ k₁ := fun h => hka (by rw [h, mem_singleton_extTreeSet])
  have hkb1 : kb ≠ k₁ := fun h => hkb (by
    rw [h, Std.ExtTreeSet.mem_insert]; exact .inr (by rw [mem_singleton_extTreeSet]))
  have hkba : kb ≠ ka := fun h => hkb (by
    rw [h, Std.ExtTreeSet.mem_insert]; exact .inl (Std.LawfulEqCmp.compare_eq_iff_eq.mpr rfl))
  rw [bill_three k₁ ka kb,
    show (eraSpec (GF := GF) gen).layer Tag.stores = (0 : Layer) from rfl]
  imodintro
  iexists k₁, ka, kb
  iframe Ho Hb Hown1 W1 Hkk1 HP1 Hf1 Howna Hkka HPa Hownb Hkkb HPb Hk
  isplitr
  · ipureintro
    refine ⟨fun h => ?_, fun h => hkba h.symm⟩
    simp only [bill01, Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
      mem_singleton_extTreeSet] at h
    rcases h with h | h
    · exact hka1 h
    · exact hkb1 h.symm
  have hnot : ka ∉ ({kb} : OblIds) := fun h => hkba (mem_singleton_extTreeSet.mp h).symm
  have hins : (Obl.fuel (GF := GF) ka 1 sReserve ∗
      ([∗set] f ∈ ({kb} : OblIds), Obl.fuel f 1 sReserve)) ⊢
      [∗set] f ∈ bill01 ka kb, Obl.fuel f 1 sReserve := by
    unfold bill01
    rw [insert_eq_singleton_union_extTreeSet]
    exact (BigSepS.bigSepS_insert (Φ := fun f => Obl.fuel (GF := GF) f 1 sReserve) hnot).2
  iapply hins
  iframe Hfa
  iapply BigSepS.bigSepS_singleton.mpr
  iexact Hfb

end boot

end MachToy
