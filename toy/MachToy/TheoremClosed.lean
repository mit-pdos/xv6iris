/-
MachToy: the toy's theorem, closed (task B6).

Task A4 derives the toy's theorem, all six items, from the boot hook of the client with promises
(`toyTheorem_of_bootHook`, `MachToy/Theorem.lean`).  This file proves that hook at every functor
list with the machine's cameras, the group's two and the first UART's two (`toyBootHook_holds`),
from `toyBootHookP` (`MachToy/BootHookPromise.lean`) and the record's facts of
`MachToy/SlotsPromise.lean`.  At the functor list `toyPGF` the theorem then holds with no
hypothesis (`toy_theorem_closed`).

Only the overlay has this file.
-/
import MachToy.BootHookPromise
import MachToy.Theorem

noncomputable section

namespace MachToy

open Iris Lantana MachCSL

/-- **The boot hook of the client with promises holds**, at every functor list with the
machine's cameras, the group's two cameras and the two of the first UART's invariant. -/
theorem toyBootHook_holds (GF : BundledGFunctors.{0}) [MachGpreS GF]
    [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
    [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] :
    ToyBootHook GF := by
  intro F M T L γgen γstart γreg γdisk γswap γobs γhist γpow c hF hb
  exact @toyBootHookP GF F _ _ _ _ (toyRecord_obsPred hF hb) (toyRecord_crashPred hF)

/-- **The toy's theorem**, all six items, with no hypothesis. -/
theorem toy_theorem_closed : ToyTheorem :=
  toyTheorem_of_bootHook (toyBootHook_holds toyPGF)

end MachToy
