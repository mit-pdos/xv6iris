/-
Weak/Litmus: **THE ALLOWED WITNESSES** of MP, LB and SB (allowed outcomes, not verdicts), at every reservation policy
`Pr`.

* `mp_rvwmo_allowed`, `lb_rvwmo_allowed`, `sb_rvwmo_allowed` (spec level): MP without fences CAN read `y = 1` then
  `x = 0`, LB without dependencies can read `1` on both harts, SB without fences can read `0` on both harts, each by
  an in-scope RVWMO execution over the program's own streams (`Complete.exec_of` at an execution found off-line,
  checked by the kernel);
* their MACHINE-LEVEL forms `mp_allowed_mach`, `lb_allowed_mach`, `sb_allowed_mach`: a valid run of the promise
  machine over the Sail emission of the program shows the same loads, through `mach_obsL` (the machine run of an
  in-scope RVWMO execution, `Complete.mach_of_exec`, i.e. `Complete.rvwmo_complete_sail`).
`mach_obsL` is also the machine half of the trap-path tripwires (`trapLb_allowed_mach`, `trapOota_allowed_mach`,
Complete/Closed.lean).  The programs are `Program.Lit.mp`, `Program.Lit.lb`, `Program.Lit.sb` (Program/Litmus.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Complete.Exec
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.Lb
import Weak.Litmus.Proof.MpLoop
import Weak.Litmus.Proof.Fenced
import Weak.Litmus.Proof.Coherence
import Weak.Litmus.Proof.Dependency
import Weak.Litmus.Proof.Amo
import Weak.Litmus.Proof.LrSc
import Weak.Litmus.Proof.ValueCopy

open Weak.Emit Weak.Logic Weak.Program Weak.PromiseMach
open Weak.Spec Weak.Complete Weak.Instr
open MachCSL (DevStates)
open Weak.Program.Lit

namespace Weak.Litmus

/-- **`mp_rvwmo_allowed`** (at every reservation policy `Pr`): MP without fences CAN read `y = 1` then `x = 0` (gmo:
hart 0's `y` store, hart 1's loads, hart 0's `x` store), in scope, over the program's own streams. -/
theorem mp_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr Program.Lit.mp.img Program.Lit.mp.start Ls g ∧ InScope Program.Lit.mp.img Ls g ∧
      obsL (Ls.getD 1 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 1 = some 0 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) mp_wf [[Complete.z, Complete.z, Complete.z], [ans 1, ans 0, Complete.z]]
    [(0, 1), (1, 0), (1, 1), (0, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 1 []) 0, ← obsL_nsL (Ls.getD 1 []) 1, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- **`lb_rvwmo_allowed`** (at every reservation policy `Pr`): LB without dependencies CAN read `1` on both harts (gmo:
both stores, then both loads). -/
theorem lb_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr Program.Lit.lb.img Program.Lit.lb.start Ls g ∧ InScope Program.Lit.lb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 1 ∧ obsL (Ls.getD 1 []) 0 = some 1 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) lb_wf [[ans 1, Complete.z, Complete.z], [ans 1, Complete.z, Complete.z]]
    [(0, 1), (1, 1), (0, 0), (1, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 0 []) 0, ← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- **`sb_rvwmo_allowed`** (at every reservation policy `Pr`): SB without fences CAN read `0` on both harts (gmo: both
loads, then both stores). -/
theorem sb_rvwmo_allowed (Pr : BitVec 64 → Bool) : ∃ (Ls : List (List PLabel)) (g : List EvId),
    RvwmoExec Pr Program.Lit.sb.img Program.Lit.sb.start Ls g ∧ InScope Program.Lit.sb.img Ls g ∧
      obsL (Ls.getD 0 []) 0 = some 0 ∧ obsL (Ls.getD 1 []) 0 = some 0 := by
  obtain ⟨Ls, hE, hin, hm⟩ := exec_of (Pr := Pr) sb_wf [[Complete.z, ans 0, Complete.z], [Complete.z, ans 0, Complete.z]]
    [(0, 1), (1, 1), (0, 0), (1, 0)] (by kernel_rfl)
  refine ⟨Ls, _, hE, hin, ?_⟩
  rw [← obsL_nsL (Ls.getD 0 []) 0, ← obsL_nsL (Ls.getD 1 []) 0, getD_nsL hm, getD_nsL hm]
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- The machine run of an in-scope RVWMO execution at the reservation policy `Pr` (`mach_of_exec`, through
`rvwmo_complete_sail`) shows the execution's load values (`obsL` is erase-invariant, `obsL_congr`). -/
theorem mach_obsL {Pr : BitVec 64 → Bool} {P : Program} {Ls : List (List PLabel)} {g : List EvId}
    (hE : RvwmoExec Pr P.img P.start Ls g) (hin : InScope P.img Ls g) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (step Pr) P.img d0 P.start M run ∧
      ∀ h k, obsL ((run.trace h).map (·.1)) k = obsL (Ls.getD h []) k := by
  obtain ⟨M, run, hv, hT⟩ := mach_of_exec hE hin d0
  refine ⟨M, run, hv, fun h k => obsL_congr ?_ k⟩
  rw [← hT h, List.map_map]
  rfl

/-- **`mp_allowed_mach`**: MACHINE-LEVEL allowed witness of MP without fences (`mp_rvwmo_allowed` through
`mach_obsL`): at every reservation policy `Pr` and every initial fabric, a valid run of the promise machine over the Sail
emission of `Program.Lit.mp` in which hart 1 reads `y = 1` then `x = 0`. -/
theorem mp_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (Emit.step Pr) Program.Lit.mp.img d0 Program.Lit.mp.start M run ∧
      obsL ((run.trace 1).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 1 = some 0 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := mp_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 1 0).trans h1, (hO 1 1).trans h2⟩

/-- **`lb_allowed_mach`**: MACHINE-LEVEL allowed witness of LB without dependencies (`lb_rvwmo_allowed` through
`mach_obsL`): at every reservation policy `Pr`, a valid run of the promise machine over `Program.Lit.lb` in which both harts'
loads read `1`. -/
theorem lb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (Emit.step Pr) Program.Lit.lb.img d0 Program.Lit.lb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 1 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 1 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := lb_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

/-- **`sb_allowed_mach`**: MACHINE-LEVEL allowed witness of SB without fences (`sb_rvwmo_allowed` through
`mach_obsL`): at every reservation policy `Pr`, a valid run of the promise machine over `Program.Lit.sb` in which both harts'
loads read `0`. -/
theorem sb_allowed_mach (Pr : BitVec 64 → Bool) (d0 : DevStates) :
    ∃ (M : List PMsg) (run : PromiseMach.PFRun HState DevStates), PromiseMach.validRun (Emit.step Pr) Program.Lit.sb.img d0 Program.Lit.sb.start M run ∧
      obsL ((run.trace 0).map (·.1)) 0 = some 0 ∧ obsL ((run.trace 1).map (·.1)) 0 = some 0 := by
  obtain ⟨Ls, g, hE, hin, h1, h2⟩ := sb_rvwmo_allowed Pr
  obtain ⟨M, run, hv, hO⟩ := mach_obsL hE hin d0
  exact ⟨M, run, hv, (hO 0 0).trans h1, (hO 1 0).trans h2⟩

end Weak.Litmus
