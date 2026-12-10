/- Weak/Logic: **the leaf rule of FENCE.TSO**, `wp_fenceTso`.
`wp_fenceTso` is the quiet shape `wp_Kq` (Logic/Rules.lean) at the class lemma `fence_tso_class` (Instr/FenceTso.lean)
at the world's reservation policy `w.Pr`:
fetch, `LCtrl []`, then FENCE.TSO's two barriers (`tsoLs`: the applied-now `r,r` half, then the parked `rw,w` half that
Emit's hart step emits next; both are deterministic, `qdet`), so the post is `qWs` of the fetch post over them
(`fencePost` twice) and no memory entry is added.
Scope: the Sail-level statements here are about M-mode programs (the boot pins); no FENCE.I, no devices/CMOs, NA-6
and `amoSrcOk` are the SPEC-LEVEL scope (`Spec.InScope`), proved for every `<row>_rvwmo` program in Litmus/<Phenomenon>.lean.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Logic.Rules
import Weak.Instr.FenceTso

namespace Weak.Logic

open Weak.Emit Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace)
open Weak.Emit (bndClean)
open Weak.Instr (ixL)
open Weak.Program (enc)
open Weak.Instr (KPre tsoLs fence_tso_class)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

section tso

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}
variable {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace}

/-- **`fence.tso`** (`fence_tso_class`): its labels `LCtrl []`, then `LFence r,r` and the parked `LFence rw,w`. -/
theorem wp_fenceTso {wd : BitVec 32} (hc : bndClean ix) (he : enc (.FENCE_TSO ()) = some wd) (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ((LCtrl [] :: tsoLs) ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => fence_tso_class w.Pr F mt tick la f he hp) (by
    intro l hl
    simp only [tsoLs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl)

end tso

end Weak.Logic
