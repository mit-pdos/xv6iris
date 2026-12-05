/-
Weak/Prom: **THE SAIL INSTANCE of the completeness theorem** (plan of record rev 2, series U, §1.5; §2 "Lane C3";
decisions Rev 3 delta 2; item 2: one instance, at a reservation predicate `P`).

`Ref.rvwmo_complete` (CplMain.lean) is generic over a timestamp-blind program half.  THE Sail instance is its instance
at emission v2, the program half of the Sail line (Emit.lean), at every reservation predicate `P` (`pstepV2P P`; the
form every spec-level verdict and every non-vacuity witness uses; item 2: there is no fixed-hook copy):

    rvwmo_completeP (himg : ∀ a, (img a).isSome) (hps : ∀ s ∈ ps, atBoundary s)
      (hE : Ref.RvwmoExecP P img ps Ls g) (hin : Ref.InScope img Ls g) (d0 : DevStates) :
      ∃ run, PF.validRun (pstepV2P P) img d0 ps (memOf (execOf img Ls g)) run ∧
        ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase

EVERY IN-SCOPE RVWMO EXECUTION OF A SAIL PROGRAM IS A RUN OF MACHINE V2 over the program, at any initial fabric, with
the same streams up to answer timestamps.  The premises of the generic theorem come from RefSail.lean: `hblind` from
`pstepV2P_tsBlind` (EmitProps.lean), `hlen` and `hX` from `RvwmoExecP`, `hrun` from `RvwmoExecP.runs` (in-scope
steps are fabric-free), `hok` from the bridge `RvwmoExecP.streamOk` (the emission shape is derived from the boundary
start states, `pstepV2P_shape`, on the emission assumptions of Emit.lean's header, A-EXAL included; the AMO address
condition is `InScope`'s), `hss` from `InScope`.

SCOPE (decisions Q2): fetch-image-only (`RvwmoExecP`); no FENCE.I, no devices, no Zicbom CMOs (`LCmo`), NA-6
single-size (`InScope`); no AMO write whose address depends on its own read (`InScope`'s `amoSrcOk`).  NOT excluded:
`cbo.zero` (Zicboz: plain `LStore` chunks) and AMOCAS streams that satisfy `amoSrcOk` (decisions Q10 removes AMOCAS
from the EVIDENCE: no class walk, no row; for those streams the emission guard A-AMO-wb is trusted, unconfirmed, and
the builder treats a failed CAS with no write-back as a plain load, WEAKER than Zacas: RefStream.lean header).
Misaligned plain accesses that Sail splits are in scope too (per-event program order: RefStream.lean header).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplMain
import Weak.Prom.RefSail

namespace Weak.Prom

open Weak (Image)
open Weak.Prom.Ref

/-- **THE SAIL INSTANCE, at every reservation predicate `P`** (plan §1.5; file header): every in-scope RVWMO
execution of a program of emission v2 at platform `P` (`RvwmoExecP P`, `InScope`), from boundary start states, is a
valid run of machine v2 over `pstepV2P P` at any initial fabric, final memory `memOf X`, every hart's trace its stream
up to answer timestamps.  Scope: fetch-image-only (`RvwmoExecP`); `InScope`: no FENCE.I, no devices, no Zicbom CMOs,
NA-6 single-size, no AMO write whose address depends on its own read (file header: what is NOT excluded). -/
theorem rvwmo_completeP {P : BitVec 64 → Bool} {img : Image} (himg : ∀ a, (img a).isSome) {ps : List HState}
    (hps : ∀ s ∈ ps, atBoundary s) {Ls : List (List PLabel)} {g : List EvId} (hE : RvwmoExecP P img ps Ls g)
    (hin : InScope img Ls g) (d0 : MachCSL.DevStates) :
    ∃ run : PF.PFRun HState MachCSL.DevStates,
      PF.validRun (pstepV2P P) img d0 ps (Cmp.memOf (execOf img Ls g)) run ∧
      ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase :=
  Ref.rvwmo_complete (pstepV2P_tsBlind P) himg hE.1 (hE.runs hin d0) (hE.streamOk hps hin) hE.2.2 hin.2.1

end Weak.Prom
