/-
MachToy: every finite run of the machine with the toy kernel has no stuck thread.

`toy_safe` is the power adequacy (`riscvPowerAdequacy`, `MachCSL/Adequacy.lean`) at the
toy's client.  The run starts from the pool `[Expr.power]`, with the generation 0 and the
power off, and may take any number of steps of the power thread, the harts and the devices.
Every thread of the configuration it reaches can step.

The client is the toy's boot client (`toyBoot`, `MachToy/Boot.lean`) and the slots of
`MachToy/Slots.lean`.  It has no fixed part of its own (`Unit`), and claims nothing of the
final state (`phi` is `True`).  The record's application slots are the trivial ones of
`MachCSL/Resources.lean`: the tag `rxTagTriv`, the kill credential `killCredTriv`, the
console claim `consResTriv`, the two wild credentials `wildNone`.  The user-boundary slots,
the era's turn and the lent resource are `emp`, and the entry's justification is `True`.

The toy's kernel image is the overlay's boot image, and its static kernel map is
`toyKernelMap`.

This file depends on the form of `riscvPowerAdequacy`.  When the base moves onto Lantana's
weakest precondition, the theorem is proved again from the new adequacy theorem.
-/
import MachToy.Boot
import MachToy.Slots

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open Iris.ProgramLogic Language.Notation PrimStep

/-- **The toy kernel is safe.**  Every run of any length of the machine with the toy kernel,
from the pool `[Expr.power]` with the generation 0 and the power off, reaches a configuration
whose every thread can step. -/
theorem toy_safe (GF : BundledGFunctors.{0}) [MachGpreS GF] (g : GState) (Hgen0 : g.gen = 0)
    (Hpow : g.pow = false) (n : Nat) (κs : List Obs) (t2 : List Expr) (g2 : GState)
    (hsteps : ([Expr.power], g) -<κs>->ₜₚ^[n] (t2, g2)) :
    ∀ e2, e2 ∈ t2 → Reducible (e2, g2) := by
  refine (riscvPowerAdequacy (GF := GF) toyDiskBytes g
    -- the birth: no fixed part
    Unit (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ _ _ _ _ => True)
    (fun _ _ _ _ => by
      imodintro
      iexists ()
      isplitr
      · ipureintro; trivial
      isplitl [] <;> itrivial)
    -- the crash predicate
    (fun γd γsw _ _ _ => toyCrash γd γsw)
    (fun γd γsw _ _ c => toyCrash_alloc iprop(True) (diskOf g.m.devs) γd γsw)
    -- the sync slots
    (fun _ => toyTk) (fun _ => toyHk)
    -- the projection, the mirror, the lent resource, the era's turn, the swap
    (fun _ => True)
    (fun γd γsw _ _ _ dk => toyCrash_proj γd γsw dk)
    toyMirror (fun _ _ _ => iprop(emp))
    (fun _ _ => iprop(emp)) (fun _ _ => iprop(emp)) (fun _ _ => iprop(emp))
    (fun γd γsw γreg γst _ _ E gen dk => toyCrash_swap γd γsw γreg γst E gen dk iprop(emp))
    -- the trace predicate and the record's application slots
    (fun γobs _ => obsPredAt γobs)
    (fun _ => rxTagTriv) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ => killCredTriv) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => consResTriv) (fun _ _ _ _ => inferInstance)
    (fun _ => wildNone) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ => wildNone) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    -- the user-boundary slots
    (fun _ _ => True)
    (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ => iprop(emp))
    (fun _ _ _ => iprop(emp)) (fun _ _ _ => inferInstance)
    (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ => inferInstance)
    -- the trace predicate's birth and hooks
    (fun γobs c => obsPredAt_alloc_cl (fun _ => iprop(True)) γobs c)
    (fun γd γobs _ h on dk hs => toyPowerHook γd γobs h on dk hs)
    (fun _ _ _ => backId _ _ _)
    (fun γobs _ h e _ => toyUserExit γobs h e)
    (fun γobs _ h e _ _ _ _ => toyUserEnter _ _ γobs h e)
    -- nothing claimed of the final state
    (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => by
      iintro _
      imodintro
      ipureintro
      trivial)
    Hgen0 Hpow ?_ n κs t2 g2 hsteps).1
  -- the boot client, at the record literal
  intro F Hinv γgen γstart γreg γd γsw γobs γhist c T hF _ E gen σ hbf hdv _
  have heq : MachFixedGS.obsPred (GF := GF) = obsPredTriv := by
    subst hF
    unfold obsPredAt obsPredTriv obsFrag
    rfl
  have hinv : Hinv = MachFixedGS.invGS (GF := GF) := by
    subst hF
    rfl
  rw [hinv]
  exact toyBoot heq toyMirror (fun _ _ => iprop(emp)) (fun _ => iprop(emp)) E gen σ hbf hdv

end MachToy
