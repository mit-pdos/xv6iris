/-
MachToy: a hart's instance with the toy's group, and the two discharging resources (lane
`mach-toy`, task M2d).

A thread that keeps a promise of the toy's needs its instance's group to be the toy's
(`toyGroup`, `MachToy/Group.lean`): its promise's tag is a `Tag`, and the link it keeps is
`toyLink`.  `ToyHart` names a hart's era, generation and thread; with it in scope, the ambient
instance is `toyHartGS`, the era's instance at the thread (`toyEraAt`) with the toy's group.  A
boot client builds it at a power-on with `letI : ToyHart := ⟨E, gen, n + k⟩` for the `k`-th
hart.  The fields of the era's group then unfold to the toy's (`eraSpec_link_toy` and its
neighbours).

The two discharging resources.  A promise is discharged with a resource that guarantees its
goal wherever it is owned, also after the era is over.  Each resource here holds the first part
of the era's certificate, `genCertAt0 g E`, which shows that era `g` is live or over
(`stateInterp_live_or_over`).

* For a secondary's `leaves x` (`guar_pastSpin`): the hart's cell of its program counter at
  `pcPastSpin`.  While the era is live, the cell agrees with the machine's register.  The
  register is the address of the next instruction at every cycle boundary, so the hart
  discharges at the boundary where it holds `pcIs x pcPastSpin`, after the branch that leaves the
  spin and before the next cycle, and hands the cell back.
* For the primary's `stores` (`guar_storeKnown`): the knowledge of the store (`storeKnown`), which
  agrees with the era's heap.
-/
import MachToy.Group
import MachToy.HartsAtThread
import MachCSL.WpAtPromise

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std MachCSL
open Lantana
open LeanRV64D

/-- A hart's era, generation and thread: with it, the ambient instance is the toy's at that
thread (`toyHartGS`). -/
class ToyHart where
  /-- the era's names -/
  era : EraGS
  /-- the era's generation -/
  gen : Nat
  /-- the hart's thread -/
  thread : ThreadId

section fixed
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-! ## The two discharging resources -/

/-- **A secondary at `pcPastSpin` guarantees its promise's goal**: the cell of its program
counter at `pcPastSpin` in era `E`, with the first part of era `g`'s certificate (and any `F`).
While era `g` is live, the cell agrees with the machine's register, so the hart is past the
spin; otherwise the generation is past `g`. -/
theorem guar_pastSpin (g : Nat) (E : EraGS) (x : CPU) (F : IProp GF) :
    ⊢@{IProp GF} Lantana.guar
      (iprop(regPointsToAt (E.regName x) Register.PC (DFrac.own 1) pcPastSpin ∗ genCertAt0 g E ∗ F))
      ((toyReadings (GF := GF)).goal g (Tag.leaves x)) := by
  rw [toyReadings_goal]
  refine Lantana.guar_state (fun σ _ => goalAt g (Tag.leaves x) σ) _ fun σ es tp => ?_
  by_cases hl : threadLive σ g
  · iintro ⟨Hs, Hpc, #Hc, -⟩
    unfold genCertAt0
    icases Hc with ⟨-, -, #Hreg⟩
    ihave Hera := stateInterp_eraInterp_at hl $$ [Hs Hreg]
    · iframe Hs Hreg
    unfold eraInterp
    icases Hera with ⟨Hregs, -⟩
    ihave Hx := BigSepL.bigSepL_lookup (Φ := fun _ c => regInterpAt (E.regName c) (σ.m.regs c))
      (cpus_get? x) $$ Hregs
    ihave %h := reg_valid_at _ _ _ _ _ $$ [Hx Hpc]
    · iframe Hx Hpc
    ipureintro
    exact Or.inl h
  · iintro ⟨Hs, -, #Hc, -⟩
    ihave %h := stateInterp_live_or_over hl $$ [Hs Hc]
    · iframe Hs Hc
    ipureintro
    exact Or.inr h

/-- **The knowledge of the store guarantees the primary's goal**: while era `g` is live, the
discarded share agrees with the era's heap, so the flag is stored; otherwise the generation is
past `g`. -/
theorem guar_storeKnown (g : Nat) (E : EraGS) (t : Nat) (F : IProp GF) :
    ⊢@{IProp GF} Lantana.guar (iprop(storeKnown E t ∗ genCertAt0 g E ∗ F))
      ((toyReadings (GF := GF)).goal g Tag.stores) := by
  rw [toyReadings_goal]
  refine Lantana.guar_state (fun σ _ => goalAt g Tag.stores σ) _ fun σ es tp => ?_
  by_cases hl : threadLive σ g
  · iintro ⟨Hs, #Hk, #Hc, -⟩
    unfold genCertAt0
    icases Hc with ⟨-, -, #Hreg⟩
    ihave Hera := stateInterp_eraInterp_at hl $$ [Hs Hreg]
    · iframe Hs Hreg
    unfold eraInterp
    icases Hera with ⟨-, Hheap, -, -⟩
    ihave %h := heap_storeKnown $$ [Hheap Hk]
    · iframe Hheap Hk
    ipureintro
    exact Or.inl ⟨t, h⟩
  · iintro ⟨Hs, -, #Hc, -⟩
    ihave %h := stateInterp_live_or_over hl $$ [Hs Hc]
    · iframe Hs Hc
    ipureintro
    exact Or.inr h

end fixed

/-! ## The instance -/

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]

/-- **The toy's instance at a hart**: the era's instance at the hart's thread, with the toy's
group. -/
@[reducible] def toyHartGS [D : ToyHart] : MachGS GF :=
  @toyEraAt GF _ toyGroup D.era D.gen D.thread

attribute [instance] toyHartGS

variable [ToyHart]

theorem eraSpec_link_toy (g : Nat) (tags : OblMap (MachGroupGS.Tag (GF := GF))) :
    (eraSpec (GF := GF) g).link tags = toyLink g tags := rfl

theorem eraSpec_goal_toy (g : Nat) (t : MachGroupGS.Tag (GF := GF)) :
    (eraSpec (GF := GF) g).goal t = (toyReadings (GF := GF)).goal g t := rfl

theorem eraSpec_layer_toy (g : Nat) (t : MachGroupGS.Tag (GF := GF)) :
    (eraSpec (GF := GF) g).layer t = toyLayer g t := rfl

/-- The record of the promise `k` with the toy's tag `t` under the node `p`, in the ambient
era's registry. -/
abbrev promRec (k : OblId) (t : Tag) (p : Parent) : IProp GF :=
  CrashRegistry.own (Tag := MachGroupGS.Tag (GF := GF)) (MachGS.regNames (GF := GF)) k t p

/-- The registry's record of the children of the node `p`, in the ambient era's registry. -/
abbrev promKids (p : Parent) (K : OblIds) : IProp GF :=
  CrashRegistry.kids (GF := GF) (MachGS.regNames (GF := GF)) p K

/-- The persistent part of the promise `k` with the toy's tag `t`, at some formulas. -/
abbrev promPers (k : OblId) (t : Tag) : IProp GF :=
  iprop(∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
    (eraSpec (genId (GF := GF))) k t P Q)

end toy

end MachToy
