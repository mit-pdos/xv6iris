/- Weak/Prom: **the leaf rule of FENCE.TSO** (plan of record rev 2 §1.6 "Leaves … A6: `wp_fenceTso`", §2 lane A6).
`wp_fenceTso` is the quiet shape `wp_Kq` (SailLRules.lean) at the class lemma `fence_tso_classP` (SailKFenceTso.lean)
at the world's reservation policy `w.Pr` (item 2):
fetch, `LCtrl []`, then FENCE.TSO's two barriers (`tsoLs`: the applied-now `r,r` half, then the parked `rw,w` half that
Emit's hart step emits next; both are deterministic, `qdet`), so the post is `qWs` of the fetch post over them
(`fencePost` twice) and no memory entry is added.
Scope: the Sail-level statements here are about M-mode programs (the boot pins); no FENCE.I, no devices/CMOs, NA-6
and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLRules
import Weak.Prom.SailKFenceTso

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image paZ)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Weak.Prom.HL (bndClean)
open Weak.Prom.SailS0b (ixL)
open Weak.Prom.Prog (enc)
open Weak.Prom.SailK (KPre tsoLs fence_tso_classP)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

section tso

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}
variable {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace}

/-- **`fence.tso`** (A6 `fence_tso_classP`): its labels `LCtrl []`, then `LFence r,r` and the parked `LFence rw,w`. -/
theorem wp_fenceTso {wd : BitVec 32} (hc : bndClean ix) (he : enc (.FENCE_TSO ()) = some wd) (hp : KPre F mt f wd) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ((LCtrl [] :: tsoLs) ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => fence_tso_classP w.Pr F mt tick la f he hp) (by
    intro l hl
    simp only [tsoLs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl)

end tso

end Weak.Prom.SailL
