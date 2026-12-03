/-
Weak/Prom: **completeness S3b — the release view, the LR reservation, and ppo rules 3, 5–8** (plan rev 7 §6
"Strategy", §8 S3b-AMO / S3b-LRSC; notes/progress/S3a.md "Open items for S3b").

S3a's `SimInv` (Weak/Prom/CmpInv.lean) bounds every view of machine v2's agent state except the two that only
annotated or LR/SC instructions move.  `ExtraInv X h n vrel res` bounds them, Pulte-style (`view_of_eid`):
* `vrel` — the RELEASE VIEW `wVRel` (rule 7, RCsc) is below the view of a past release-RCsc memory operation
  (PAST form, `domF`): a later acquire-RCsc operation reads it in its pre-view (`ldPre`, `stPreA`), and rule 7
  ("a and b both have RCsc annotations", rvwmo.adoc:289) orders that release before it;
* `res` — THE LR RESERVATION `wRes` (M16) is the most recent LR of the hart with no LR or SC instruction after it
  (rvwmo.adoc:114–116 "paired … if the lr precedes the sc in program order and if there are no other lr or sc
  instructions in between"): its base, its per-byte read timestamps (the load value axiom's store, one per load under
  NA-6) and a post-view below the LR's view; `none` when every LR is followed by an LR/SC instruction.
`wRmw` needs no invariant: the litmus front end emits the FUSED AMO `LRmw` (Machine.lean `memStep.rmw`), which does
not touch the slot, and `LInstr` clears it (the split pair is Sail's, M10).
`extra_mono` transports `ExtraInv` over events that are not LR/SC instructions (every S3a instruction, the AMO and
the Zalasr accesses), `StepOk`'s `keepRR` supplying the unchanged `wVRel`, `wRes`.
ppo constructors: rules 3, 5, 6, 7, 8 (rvwmo.adoc:282–290); the atomicity axiom and the §zalrsc success conditions
(Ref.lean `atomicityAx`, `scAx`).
MOVED (plan of record rev 2, series U, lane C1), names unchanged, to the generic completeness kernel Weak/Prom/CplRef.lean:
the ppo constructors, `atomAx`, `scAx_of`, `resOk`, `ExtraInv`, `resOk_mono`, `extra_mono`, `extra_init`.  What
remains here is the litmus glue `StepOkB`/`stepOkB_of`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CmpSimS

namespace Weak.Prom.Cmp

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Mach Weak.Prom.Mach.Cert
open Weak.Prom.Ref
open PLabel

/-- ONE INSTRUCTION SIMULATED, S3b: `StepOk` with `ExtraInv` in place of `keepRR`. -/
def StepOkB (T : Test) (X : Exec) (ν : Val) (h : Nat) (sf s : SSt) (lp : LP) (ws : PState) (prom : GSet Nat)
    (s' : SSt) : Prop :=
  ∃ tr lp' ws' prom', soloSteps litStep (testImg T) (memOf X) h (lp, ws, prom) tr (lp', ws', prom') ∧
    machRow tr = rowSeg X h s.evs.length s'.evs.length ∧ SimInv T X ν h sf s' lp' ws' prom' ∧
    ExtraInv X h s'.evs.length ws'.wVRel ws'.wRes

/-- An S3a step keeps `ExtraInv` when its events are not LR/SC instructions. -/
theorem stepOkB_of {T : Test} {X : Exec} {ν : Val} {h : Nat} {sf s s' : SSt} {lp : LP} {ws : PState}
    {prom : GSet Nat} (hx : ExtraInv X h s.evs.length ws.wVRel ws.wRes) (hst : StepOk T X ν h sf s lp ws prom s')
    (hle : s.evs.length ≤ s'.evs.length)
    (hns : ∀ j, s.evs.length ≤ j → j < s'.evs.length → (X.sk (h, j)).kind.isLrSc = false) :
    StepOkB T X ν h sf s lp ws prom s' := by
  obtain ⟨tr, lp', ws', prom', h1, h2, h3, ⟨k1, k2⟩⟩ := hst
  exact ⟨tr, lp', ws', prom', h1, h2, h3, by rw [k1, k2]; exact extra_mono hx hle hns⟩

end Weak.Prom.Cmp
