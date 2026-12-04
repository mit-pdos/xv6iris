/-
Weak/Prom: **THE COROLLARIES OF COMPLETENESS** (plan of record rev 2, series U, §1.5 `CplCor.lean`, §2 "Lane C4";
decisions Rev 3 deltas 2, 3).

`rvwmo_complete_sail` (CplSail.lean) turns every in-scope RVWMO execution of a Sail program into a valid run of
machine v2.  This file draws the verdict-level consequences:
* `Ref.evsOf_wdat_lt`, **`memF_eq`** — THE ONE TIE between the two final memories: the machine's final byte
  (`PF.lastByte` over `memOf X`, the execution's stores in gmo order) IS the spec's (`Ref.finalByte X`).
* **`rvwmo_forbid_of_sail`** (and `rvwmo_forbid_of_sailP` at a reservation predicate `P`) — an outcome `O` over the
  label streams and the final bytes that sees the streams only up to `PLabel.erase` (`Prog.EraseInv`) and that no
  valid machine run satisfies is satisfied by no in-scope RVWMO execution.
* **`Prog.RefForbidden P O`** (`Prog.RefForbiddenP` at a reservation predicate) — THE SPEC-LEVEL VERDICT: no RVWMO
  execution of the program (`Ref.RvwmoExec`, per-hart streams of the Sail program half with image fetches, under
  `rvwmoRef`) satisfies `O`, and no hart havocs (`Prog.NoErrF`).  **`Prog.refForbidden_of`** derives it from the
  Sail-level verdict `Prog.SailForbidden P O`, the erase invariance of `O`, and `InScope` on the executions where `O`
  holds (the soundness review's `inScope_of_O`; plan §1.5).
* `Prog.mach_of_exec` — machine non-vacuity: an in-scope RVWMO execution of a program is a valid machine run with the
  same streams up to answer timestamps (`rvwmo_complete_sail` at the program's image and start states).
SCOPE (decisions Q2; lane C3): no FENCE.I, fetch-image-only, NA-6 single-size, no devices, no CMOs, no AMO write whose
address depends on its own read (all through `Ref.InScope`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplSail
import Weak.Prom.SailKCover

namespace Weak.Prom.Ref

open Weak (Image)
open Weak.Prom

/-! ## 1. Written bytes are bytes -/

private theorem wBytesOf_lt (d : List (BitVec 8)) : ∀ x ∈ wBytesOf d, x < 256 := by
  intro x hx
  simp only [wBytesOf, List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  exact b.isLt

private theorem bStep_wdat {b : BSt} (hb : ∀ e ∈ b.evs, ∀ x ∈ e.wdat, x < 256) (l : PLabel) :
    ∀ e ∈ (bStep b l).evs, ∀ x ∈ e.wdat, x < 256 := by
  have push : ∀ e0 : Ev, (∀ x ∈ e0.wdat, x < 256) → ∀ e ∈ (b.push e0).evs, ∀ x ∈ e.wdat, x < 256 := by
    intro e0 h0 e he
    simp only [BSt.push, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hb e he
    · exact h0
  cases l with
  | LLoad aq rl x tvs asrc => exact push _ (by simp)
  | LStore aq rl x d asrc vsrc => exact push _ (wBytesOf_lt d)
  | LExLoad aq rl x tvs asrc => exact push _ (by simp)
  | LExStore aq rl x d asrc vsrc => exact push _ (wBytesOf_lt d)
  | LExFail =>
    cases hs : b.scSeen
    · simp only [bStep, hs, Bool.false_eq_true, ↓reduceIte]; exact push _ (by simp)
    · simp only [bStep, hs, ↓reduceIte]; exact hb
  | LAmoSt rl x d asrc vsrc =>
    cases ha : b.amo with
    | none => simp only [bStep, ha]; exact hb
    | some i =>
      simp only [bStep, ha]
      intro e he
      rw [List.mem_iff_getElem?] at he
      obtain ⟨j, hj⟩ := he
      cases hb' : b.evs[j]? with
      | none => rw [List.getElem?_modify, hb'] at hj; cases hj
      | some e0 =>
        rw [List.getElem?_modify, hb'] at hj
        obtain rfl := Option.some.inj hj
        dsimp only
        split
        · exact wBytesOf_lt d
        · exact hb e0 (List.mem_of_getElem? hb')
  | LAmoLd aq x tvs asrc => exact push _ (by simp)
  | LFence pr pw sr sw => exact push _ (by simp)
  | _ => exact hb

/-- **Every byte an event of a stream writes is a byte** (`< 256`). -/
theorem evsOf_wdat_lt (L : List PLabel) : ∀ e ∈ evsOf L, ∀ x ∈ e.wdat, x < 256 := by
  have : ∀ (L : List PLabel) (b : BSt), (∀ e ∈ b.evs, ∀ x ∈ e.wdat, x < 256) →
      ∀ e ∈ (L.foldl bStep b).evs, ∀ x ∈ e.wdat, x < 256 := by
    intro L
    induction L with
    | nil => intro b hb; exact hb
    | cons l L ih => intro b hb; exact ih _ (bStep_wdat hb l)
  exact this L {} (by simp)

/-- Every written byte of the execution of streams is a byte. -/
theorem execOf_wdat_lt (img : Image) (Ls : List (List PLabel)) (g : List EvId) :
    ∀ e, ∀ x ∈ ((execOf img Ls g).ev e).wdat, x < 256 := by
  intro e x hx
  unfold Exec.ev at hx
  cases h1 : (execOf img Ls g).evs[e.1]? with
  | none => rw [h1] at hx; exact absurd (show x ∈ ([] : List Nat) from hx) (by simp)
  | some es =>
    rw [h1] at hx
    cases h2 : es[e.2]? with
    | none =>
      simp only [h2, Option.bind_some, Option.getD_none] at hx
      exact absurd (show x ∈ ([] : List Nat) from hx) (by simp)
    | some ev =>
      simp only [h2, Option.bind_some, Option.getD_some] at hx
      simp only [execOf, List.getElem?_map] at h1
      cases h3 : Ls[e.1]? with
      | none => rw [h3] at h1; cases h1
      | some L =>
        rw [h3] at h1
        cases h1
        exact evsOf_wdat_lt L ev (List.mem_of_getElem? h2) x hx

end Weak.Prom.Ref

namespace Weak.Prom

open Weak (Image)
open Weak.Prom.Ref

/-! ## 2. The final memory -/

/-- **THE FINAL-MEMORY TIE** (plan §1.5 `memF_eq`): over the memory of an RVWMO execution of streams (`memOf X`, its
stores in gmo order, as machine v2's final memory), the machine's final byte `PF.lastByte` is the spec's
`Ref.finalByte`. -/
theorem memF_eq {img : Image} {Ls : List (List PLabel)} {g : List EvId} (hX : rvwmoRef (execOf img Ls g))
    (x : Nat) : PF.lastByte img (Cmp.memOf (execOf img Ls g)) (x : Int) = finalByte (execOf img Ls g) x := by
  unfold PF.lastByte finalByte
  rw [Cmp.filter_memOf hX x, List.getLast?_map]
  cases hl : ((execOf img Ls g).gmo.filter (fun w => writesB ((execOf img Ls g).ev w) x)).getLast? with
  | none => rfl
  | some w =>
    simp only [Option.map_some]
    have hm := List.mem_of_getLast? hl
    rw [List.mem_filter] at hm
    obtain ⟨hwg, hwr⟩ := hm
    simp only [writesB, Bool.and_eq_true] at hwr
    have hids := ((Cmp.mem_gmo hX w).1 hwg).1
    rw [Cmp.msgOf_byteAt hX hids hwr.1 x, if_pos hwr.2]
    simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Cmp.wbyte_lt (execOf_wdat_lt img Ls g) w x)

/-! ## 3. Forbidden on the machine, forbidden by the spec -/

/-- An outcome over streams and final bytes that does not see answer timestamps. -/
private theorem forbid_core {img : Image} {Ls : List (List PLabel)} {g : List EvId} {run : PF.PFRun HState MachCSL.DevStates}
    {M : List PMsg} (hM : M = Cmp.memOf (execOf img Ls g)) (hX : rvwmoRef (execOf img Ls g))
    (hT : ∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase)
    (O : (Nat → List PLabel) → (Nat → Nat) → Prop) (hO : Prog.EraseInv O)
    (hm : ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte img M x)) :
    ¬ O (fun h => Ls.getD h []) (finalByte (execOf img Ls g)) := by
  intro hOx
  apply hm
  have hB : (fun x : Nat => PF.lastByte img M x) = finalByte (execOf img Ls g) := by
    funext x; rw [hM]; exact memF_eq hX x
  rw [hB]
  refine hO _ _ _ (fun h => ?_) hOx
  rw [← hT h, List.map_map]
  rfl

/-- **FORBIDDEN ON THE MACHINE, FORBIDDEN BY THE SPEC** (plan §1.5), at the reservation predicate `P`: an
erase-invariant outcome that no valid run of machine v2 over `pstepV2P P` satisfies is satisfied by no in-scope
RVWMO execution (`RvwmoExecP P`) from boundary start states. -/
theorem rvwmo_forbid_of_sailP {P : BitVec 64 → Bool} {img : Image} (himg : ∀ a, (img a).isSome)
    {ps : List HState} (hps : ∀ s ∈ ps, atBoundary s) (O : (Nat → List PLabel) → (Nat → Nat) → Prop)
    (hO : Prog.EraseInv O)
    (hmach : ∀ (d0 : MachCSL.DevStates) (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates),
      PF.validRun (pstepV2P P) img d0 ps M run →
        ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte img M x)) :
    ∀ Ls g, RvwmoExecP P img ps Ls g → InScope img Ls g →
      ¬ O (fun h => Ls.getD h []) (finalByte (execOf img Ls g)) := by
  intro Ls g hE hin
  obtain ⟨run, hv, hT⟩ := rvwmo_completeP himg hps hE hin ⟨fun _ => default⟩
  exact forbid_core rfl hE.2.2 hT O hO (hmach _ _ run hv)

/-- **FORBIDDEN ON THE MACHINE, FORBIDDEN BY THE SPEC** (plan §1.5 `rvwmo_forbid_of_sail`), at the model's own
reservation predicate (`pstepV2`, `RvwmoExec`). -/
theorem rvwmo_forbid_of_sail {img : Image} (himg : ∀ a, (img a).isSome) {ps : List HState}
    (hps : ∀ s ∈ ps, atBoundary s) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) (hO : Prog.EraseInv O)
    (hmach : ∀ (d0 : MachCSL.DevStates) (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates),
      PF.validRun pstepV2 img d0 ps M run → ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte img M x)) :
    ∀ Ls g, RvwmoExec img ps Ls g → InScope img Ls g →
      ¬ O (fun h => Ls.getD h []) (finalByte (execOf img Ls g)) := by
  intro Ls g hE hin
  obtain ⟨run, hv, hT⟩ := rvwmo_complete_sail himg hps hE hin ⟨fun _ => default⟩
  exact forbid_core rfl hE.2.2 hT O hO (hmach _ _ run hv)

end Weak.Prom

namespace Weak.Prom.Prog

open Weak (Image)
open Weak.Prom Weak.Prom.Ref

/-! ## 4. The spec-level verdict -/

/-- Every start state of a program is at an instruction boundary. -/
theorem start_bnd (P : SProg) : ∀ s ∈ P.start, atBoundary s := fun s hs => start_atBoundary P s hs

/-- **`RefForbidden P O`** (plan §1.5): no RVWMO execution of `P` (`Ref.RvwmoExec`: per-hart streams of the Sail
program half from `P`'s start states, fetches answering `P`'s image, a global memory order under `rvwmoRef`)
satisfies the outcome `O` (over the streams and the spec's final bytes `Ref.finalByte`), and no hart havocs
(`NoErrF P`).  Scope (decisions Q2): fetch-image-only (no FENCE.I), NA-6 single size, no devices, no CMOs; no AMO write
whose address depends on its own read (where `O` holds: `refForbidden_of`'s `hin`). -/
def RefForbidden (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  (∀ (Ls : List (List PLabel)) (g : List EvId), RvwmoExec P.img P.start Ls g →
    ¬ O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g))) ∧ NoErrF P

/-- **`RefForbiddenP Pr P O`**: `RefForbidden` at the reservation predicate `Pr` (`RvwmoExecP Pr`, `NoErrFP Pr`). -/
def RefForbiddenP (Pr : BitVec 64 → Bool) (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  (∀ (Ls : List (List PLabel)) (g : List EvId), RvwmoExecP Pr P.img P.start Ls g →
    ¬ O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g))) ∧ SailK.NoErrFP Pr P

/-- The spec-level verdict's first half alone (plan §1.7's fallback for a row whose `NoErrF` failed). -/
def RefForbiddenValid (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  ∀ (Ls : List (List PLabel)) (g : List EvId), RvwmoExec P.img P.start Ls g →
    ¬ O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g))

/-- **`refForbidden_of`** (plan §1.5): the Sail-level verdict, an erase-invariant outcome, and `InScope` on every RVWMO
execution where the outcome holds (`inScope_of_O`) give the spec-level verdict. -/
theorem refForbidden_of {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop} (hS : SailForbidden P O)
    (hO : EraseInv O)
    (hin : ∀ Ls g, RvwmoExec P.img P.start Ls g → O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g)) →
      InScope P.img Ls g) :
    RefForbidden P O :=
  ⟨fun Ls g hE hOx => rvwmo_forbid_of_sail (img_total P) (start_bnd P) O hO hS.1 Ls g hE (hin Ls g hE hOx) hOx,
    hS.2⟩

/-- `refForbidden_of`'s first half from the valid-run half of a verdict (`sail_<row>_valid`). -/
theorem refForbiddenValid_of {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (hS : ∀ (d0 : MachCSL.DevStates) (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates),
      PF.validRun pstepV2 P.img d0 P.start M run → ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x))
    (hO : EraseInv O)
    (hin : ∀ Ls g, RvwmoExec P.img P.start Ls g → O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g)) →
      InScope P.img Ls g) :
    RefForbiddenValid P O :=
  fun Ls g hE hOx => rvwmo_forbid_of_sail (img_total P) (start_bnd P) O hO hS Ls g hE (hin Ls g hE hOx) hOx

/-- **`refForbiddenP_of`**: the same at a reservation predicate `Pr`, from the machine-level verdict over
`pstepV2P Pr` and `NoErrFP Pr`. -/
theorem refForbiddenP_of {Pr : BitVec 64 → Bool} {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (hS : ∀ (d0 : MachCSL.DevStates) (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates),
      PF.validRun (pstepV2P Pr) P.img d0 P.start M run →
        ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x))
    (hN : SailK.NoErrFP Pr P) (hO : EraseInv O)
    (hin : ∀ Ls g, RvwmoExecP Pr P.img P.start Ls g → O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g)) →
      InScope P.img Ls g) :
    RefForbiddenP Pr P O :=
  ⟨fun Ls g hE hOx => rvwmo_forbid_of_sailP (img_total P) (start_bnd P) O hO hS Ls g hE (hin Ls g hE hOx) hOx,
    hN⟩

/-- `RefForbidden` is `RefForbiddenP` at the model's own reservation predicate. -/
theorem refForbidden_of_P {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (h : RefForbiddenP LeanRV64D.Functions.xv6_resv_matches P O) : RefForbidden P O :=
  ⟨fun Ls g hE => h.1 Ls g (by rw [rvwmoExecP_opaque]; exact hE), SailK.noErrF_of_P h.2⟩

/-! ## 5. Machine non-vacuity -/

/-- **MACHINE NON-VACUITY** (plan §1.8 item 3): an in-scope RVWMO execution of a program is a valid run of machine v2
over the program at any initial fabric, every hart's trace its stream up to answer timestamps, and every hart done
in the execution (`doneL n`) is done in the run. -/
theorem mach_of_exec {P : SProg} {Ls : List (List PLabel)} {g : List EvId} (hE : RvwmoExec P.img P.start Ls g)
    (hin : InScope P.img Ls g) (d0 : MachCSL.DevStates) :
    ∃ (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates), PF.validRun pstepV2 P.img d0 P.start M run ∧
      (∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase) ∧
      ∀ h n, doneL n (Ls.getD h []) → doneL n ((run.trace h).map (·.1)) := by
  obtain ⟨run, hv, hT⟩ := rvwmo_complete_sail (img_total P) (start_bnd P) hE hin d0
  refine ⟨_, run, hv, hT, fun h n hd => (doneL_congr ?_ n).1 hd⟩
  rw [← hT h, List.map_map]
  rfl

end Weak.Prom.Prog
