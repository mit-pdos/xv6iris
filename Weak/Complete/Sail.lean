/-
Weak/Complete: **THE SAIL INSTANCE of the completeness theorem** (one instance, at a reservation predicate
`P`).

`Complete.rvwmo_complete` (Complete/Main.lean) is generic over a timestamp-blind program half.  THE Sail instance is its instance
at the emission, the program half of the Sail line (Emit/Step.lean), at every reservation predicate `P` (`step P`; the
form every spec-level verdict and every non-vacuity witness uses):

    rvwmo_complete_sail (himg : ∀ a, (img a).isSome) (hps : ∀ s ∈ ps, Spec.atBoundary s)
      (hE : Spec.RvwmoExec P img ps Ls g) (hin : Spec.InScope img Ls g) (d0 : DevStates) :
      ∃ run, PromiseMach.validRun (step P) img d0 ps (memOf (execOf img Ls g)) run ∧
        ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase

EVERY IN-SCOPE RVWMO EXECUTION OF A SAIL PROGRAM IS A RUN OF MACHINE V2 over the program, at any initial fabric, with
the same streams up to answer timestamps.  The premises of the generic theorem come from Spec/SailStreams.lean: `hblind` from
`step_tsBlind` (Emit/Props.lean), `hlen` and `hX` from `RvwmoExec`, `hrun` from `RvwmoExec.runs` (in-scope
steps are fabric-free), `hok` from the bridge `RvwmoExec.streamOk` (the emission shape is derived from the boundary
start states, `Spec.step_shape`, on the emission assumptions of Emit/Step.lean's header, A-EXAL included; the AMO address
condition is `InScope`'s), `hss` from `InScope`.

SCOPE: fetch-image-only (`RvwmoExec`); no FENCE.I, no devices, no Zicbom CMOs (`LCmo`), NA-6 single-size
(`InScope`); no AMO write whose address depends on its own read (`InScope`'s `amoSrcOk`).  NOT excluded: `cbo.zero`
(Zicboz: plain `LStore` chunks) and AMOCAS streams that satisfy `amoSrcOk` (AMOCAS is outside the EVIDENCE,
notes/progress/U-decisions.md Q10: no class walk, no row; for those streams the emission guard A-AMO-wb is trusted,
unconfirmed, and the builder treats a failed CAS with no write-back as a plain load, WEAKER than Zacas: Spec/Streams.lean
header).
Misaligned plain accesses that Sail splits are in scope too (per-event program order: Spec/Streams.lean header).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Complete.Main
import Weak.Spec.SailStreams

namespace Weak.Complete

open Weak.Emit Weak.PromiseMach

open Weak.PromiseMach (Image)
open Weak.Spec

/-- **THE SAIL INSTANCE, at every reservation predicate `P`** (file header): every in-scope RVWMO
execution of a program of the emission at platform `P` (`RvwmoExec P`, `InScope`), from boundary start states, is a
valid run of the promise machine over `step P` at any initial fabric, final memory `memOf X`, every hart's trace its stream
up to answer timestamps.  Scope: fetch-image-only (`RvwmoExec`); `InScope`: no FENCE.I, no devices, no Zicbom CMOs,
NA-6 single-size, no AMO write whose address depends on its own read (file header: what is NOT excluded). -/
theorem rvwmo_complete_sail {P : BitVec 64 → Bool} {img : Image} (himg : ∀ a, (img a).isSome) {ps : List HState}
    (hps : ∀ s ∈ ps, atBoundary s) {Ls : List (List PLabel)} {g : List EvId} (hE : RvwmoExec P img ps Ls g)
    (hin : InScope img Ls g) (d0 : MachCSL.DevStates) :
    ∃ run : PromiseMach.PFRun HState MachCSL.DevStates,
      PromiseMach.validRun (step P) img d0 ps (Complete.memOf (execOf img Ls g)) run ∧
      ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase :=
  Complete.rvwmo_complete (step_tsBlind P) himg hE.1 (hE.runs hin d0) (hE.streamOk hps hin) hE.2.2 hin.2.1

end Weak.Complete
