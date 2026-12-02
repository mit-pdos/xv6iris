/-
MachToy: the boot's part of a secondary's promise (lane `mach-toy`, task M2d).

At a power-on of generation `gen` and era `E`, the boot hook (`MachCSL.BootHook`) is handed the
era's registry opened with no promise and, for each forked thread `j`, its records: its children,
none, and half of the record of its bill, empty (`forkedRecs`).  For each secondary `x` at its
thread `j`, it makes `leaves x` under `j` (`leaves_new`): the promise joins `j`'s bill, `{k}`,
and the hart's records of it, with the reserve `secReserve` of its fuel, are what the secondary's
theorem takes (`secPromise` at the instance `⟨E, gen, j⟩`).  It makes `stores` under the
primary's thread in the same way (`promise_new_under` at `Tag.stores`) and gives its record to the
flag's invariant (`flagP_alloc`), with its layer.

Once the base has registered the era's registry, the boot hook owes, for the secondary, half of
the record of its bill `{k}` and the hart's weakest precondition at its thread, zero counts and
`{k}` (`forkedWPs`).  `secondary_hartWPAt` gives the second from the secondary's theorem at the
instance `⟨E, gen, j⟩`.  The resources it takes, beside the two premises that cannot be
discharged yet, are the boot resources of `secondary_safe`, the kernel's text, the flag's
invariant with its promise and the secondary's records of `leaves x`.  None of them speaks of the
thread but the records and `noStaleWait`, so the boot hook may make the invariant at any thread's
instance.
-/
import MachToy.SecondaryPromise

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

/-! ## At the hart's instance -/

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)] [ToyHart]

/-- **The secondary as the power thread forks it**: the secondary's theorem at its thread's
instance is the hart's weakest precondition that the boot hook owes for it, at the era's
generation and names, the thread, zero counts and the bill `{k₂}`. -/
theorem secondary_hartWPAt [CurCtx] (γ : GName) (k₁ : OblId) (p₁ : Parent) (k₂ : OblId)
    (x : CPU) (hx : x ≠ flagPrimary) (dq : DFrac) (v5 v6 v7 : BitVec 64) :
    retriesPaid {k₂} x ∗ noStaleWait (GF := GF) ∗
      toyText ∗ flagPInv γ k₁ p₁ ∗ secPromise k₂ x secReserve ∗
      mBoot x dq ∗ clockCells x ∗ ctxTok x curCtx ∗ pcIs x pcEntry ∗
      Register.x5 ↦ᵣ[x] v5 ∗ Register.x6 ↦ᵣ[x] v6 ∗ Register.x7 ↦ᵣ[x] v7 ⊢
      hartWPAt (GF := GF) ToyHart.gen ToyHart.era ToyHart.thread (fun _ => 0) {k₂} x (pure ()) :=
  (secondary_promise γ k₁ p₁ k₂ x hx dq v5 v6 v7).trans
    (hartWPAt_of_wpHartIn (toyHartGS (GF := GF)) ToyHart.thread {k₂} x (pure ()) (fun _ => 0))

end toy

/-! ## At the power-on -/

section boot
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]

attribute [local instance] toyGroup

/-- The secondary's records of its promise at the instance `⟨E, gen, j⟩`, at the era's names. -/
theorem secPromise_at (gen : Nat) (E : EraGS) (j : ThreadId) (k : OblId) (x : CPU) (μ : Measure) :
    @secPromise GF _ _ _ ⟨E, gen, j⟩ k x μ =
      iprop(CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames k
          (Tag.leaves x) (.thread j) ∗
        CrashRegistry.kids (GF := GF) E.regNames (.thread j) {k} ∗
        CrashRegistry.kids (GF := GF) E.regNames (.obl k) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
          (eraSpec (GF := GF) gen) k (Tag.leaves x) P Q) ∗
        Obl.fuel k ((eraSpec (GF := GF) gen).layer (Tag.leaves x)) μ) := rfl

/-- **The boot hook makes a secondary's promise**: `leaves x` under the thread `j`, from its
records that the power-on hands over, in the era's registry opened at the tags `tags`.  The
promise `k` joins `j`'s bill, and the hart's records of it, with the reserve `secReserve`, are
`secPromise` at the instance `⟨E, gen, j⟩`.  The boot hook gives the registry back at
`insert tags k (leaves x)`, with the link, which holds there since `leaves x` is registered. -/
theorem leaves_new (gen : Nat) (E : EraGS) (j : ThreadId) (x : CPU) {tags : OblMap Tag}
    {Em : CoPset} :
    CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames tags ⊢
      CrashRegistry.kids (GF := GF) E.regNames (.thread j) ∅ -∗ billIs j ∅ -∗
      |={Em}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames (insert tags k (Tag.leaves x)) ∗
        billIs j {k} ∗ @secPromise GF _ _ _ ⟨E, gen, j⟩ k x secReserve := by
  have hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ (eraSpec (GF := GF) gen).left (Tag.leaves x) := by
    rw [show (eraSpec (GF := GF) gen).left (Tag.leaves x) = TrSpec.true from rfl]
    exact guar_true
  iintro Ho Hk Hb
  imod promise_new_under (E := Em) (Tag.leaves x) secReserve hleft $$ Ho Hk Hb
    with ⟨%k, %hk, Ho, Hb, Hown, Hkk, Hko, #HP, -, Hf⟩
  imodintro
  iexists k
  iframe Ho Hb
  isplitr
  · ipureintro
    exact hk
  rw [secPromise_at gen E j k x secReserve]
  iframe Hown Hkk Hko HP Hf

end boot

end MachToy
