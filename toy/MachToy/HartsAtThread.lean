/-
MachToy: the toy's hart proofs at the instance of a hart's thread (task M2b).

Since task M2b a hart's weakest precondition is at the thread of the ambient instance
(`MachCSL.threadId`), and the power thread forks the `k`-th hart at the thread `n + k`, where
`n` is the pool's length at the power-on (`MachCSL.bootHook_noPromise`).  A boot client then
builds each hart's instance at its thread: `toyEraAt E gen j` is the era's instance at the thread
`j`, with the free claim (the toy runs no process).

`primary_hartWP` checks that a boot client can use `primary_safe` so: the primary's resources at
the era's instance at any thread `j₀` (the one a boot client reads the power-on's rows at) are
its resources at the thread `j` too, since no resource the proof takes speaks of the thread, and
the proof at the thread's instance is the weakest precondition the power thread forks at `j`
(`MachCSL.wpLoop_ofEra`).
-/
import MachToy.Harts
import MachCSL.Power

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL Lantana
open LeanRV64D LeanRV64D.Functions

/-! ## The primary's resources -/

section ambient
variable {GF : BundledGFunctors.{0}} [I : MachGS GF]

/-- The resources `primary_safe` takes, at the ambient instance. -/
noncomputable def primaryRes [CurCtx] (γ : GName) (γd : DiskNames) (dq : DFrac)
    (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) : IProp GF := iprop%
  mBoot (GF := GF) flagPrimary dq ∗ clockCells flagPrimary ∗ ctxTok flagPrimary curCtx ∗
    toyText ∗ flagInv γ ∗ flagPrim γ ∗ uartInv .uart0 ∗ diskReqInv γd ∗ stageTok γd 0 ∗
    pcIs flagPrimary pcEntry ∗
    Register.x5 ↦ᵣ[flagPrimary] v5 ∗ Register.x6 ↦ᵣ[flagPrimary] v6 ∗
    Register.x7 ↦ᵣ[flagPrimary] v7 ∗ Register.x28 ↦ᵣ[flagPrimary] v28 ∗
    Register.x29 ↦ᵣ[flagPrimary] v29 ∗ Register.x30 ↦ᵣ[flagPrimary] v30 ∗
    Register.x31 ↦ᵣ[flagPrimary] v31

end ambient

/-! ## At a hart's thread -/

section era
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF] [MachGroupGS GF]

/-- The toy's instance at era `E`, generation `gen` and thread `j`, with the free claim. -/
@[reducible] noncomputable def toyEraAt (E : EraGS) (gen : Nat) (j : ThreadId) : MachGS GF :=
  MachGS.ofEra E gen (fun _ _ => iprop(True)) (fun _ => true_intro) j

/-- **The primary at its thread**: from the era's certificate and the primary's resources at the
era's instance at any thread `j₀`, the weakest precondition the power thread forks at the
primary's thread `j`. -/
theorem primary_hartWP [CurCtx] (E : EraGS) (gen : Nat) (j₀ j : ThreadId) (γ : GName)
    (γd : DiskNames) (dq : DFrac) (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
    genCertAt gen E ∗
        primaryRes (I := toyEraAt (GF := GF) E gen j₀) γ γd dq v5 v6 v7 v28 v29 v30 v31 ⊢@{IProp GF}
      hartWP gen j flagPrimary (pure ()) := by
  have hres : primaryRes (I := toyEraAt (GF := GF) E gen j₀) γ γd dq v5 v6 v7 v28 v29 v30 v31 =
      primaryRes (I := toyEraAt (GF := GF) E gen j) γ γd dq v5 v6 v7 v28 v29 v30 v31 := rfl
  have hsafe := @primary_safe GF (toyEraAt (GF := GF) E gen j) _ γ γd dq v5 v6 v7 v28 v29 v30 v31
  have hloop := wpLoop_ofEra (GF := GF) E gen (fun _ _ => iprop(True)) (fun _ => true_intro) j
    flagPrimary
  rw [hres]
  iintro ⟨#Hc, Hr⟩
  iapply hloop
  iframe Hc
  iapply hsafe
  iunfold primaryRes at Hr
  iexact Hr

end era

end MachToy
