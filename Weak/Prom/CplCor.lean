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
* **`rvwmo_noHavoc_of_sail`** (item 1; at a reservation predicate `P`, item 2) — if no hart of a valid machine run
  over `pstepV2P P` ends at a Sail error node, then in no in-scope RVWMO execution (`RvwmoExecP P`) does any
  program-half run producing a hart's stream end at one.
* **`Prog.RefForbidden Pr P O`** — THE SPEC-LEVEL VERDICT (item 1) at the reservation policy `Pr` (its FIRST
  parameter, item 2): `Prog.RefForbiddenValid Pr P O` (no RVWMO execution of the program, `Ref.RvwmoExecP Pr`:
  per-hart streams of the Sail program half at `Pr` with image fetches, under `rvwmoRef`, satisfies `O`) and
  `Prog.RefNoHavoc Pr P` (in no such execution does a program-half run producing a hart's stream end at a Sail error
  node).  **`Prog.refForbidden_of`** derives it, pointwise in `Pr`, from the Sail-level verdict
  `Prog.SailForbidden Pr P O` (outcome and `Prog.NoHavoc Pr`), the erase invariance of `O`, and `InScope` of EVERY
  RVWMO execution of the program (the havoc half needs it; `Prog.refNoHavoc_of`); `Prog.refForbiddenValid_of` derives
  the outcome half alone with `InScope` only where `O` holds (the soundness review's `inScope_of_O`; plan §1.5).  Every
  `ref_<row>` (CplRows) is stated at every reservation policy `Pr`.
* `Prog.mach_of_exec` — machine non-vacuity: an in-scope RVWMO execution of a program is a valid machine run with the
  same streams up to answer timestamps (`rvwmo_complete_sail` at the program's image and start states).
SCOPE (decisions Q2; lane C3): fetch-image-only (built into `Ref.RvwmoExec`); no FENCE.I, no devices, no Zicbom CMOs,
NA-6 single size, no AMO write whose address depends on its own read (`Ref.InScope`, a hypothesis of the corollaries:
of the executions where the outcome holds for the outcome half, of every execution for the havoc half; discharged per
program in CplRows).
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

/-- **NO HAVOC ON THE MACHINE, NO HAVOC IN THE SPEC** (item 1), at the reservation predicate `P` (item 2): if no
hart of a valid run of machine v2 over `pstepV2P P` ends at a Sail error node, then in no in-scope RVWMO execution
(`RvwmoExecP P`) does ANY program-half run producing a hart's stream end at a Sail error node (every end state, not
some: `pstepV2P P` is not label-deterministic).  The run is the one `Ref.rvwmo_complete_ends` builds with that end
state. -/
theorem rvwmo_noHavoc_of_sail {P : BitVec 64 → Bool} {img : Image} (himg : ∀ a, (img a).isSome)
    {ps : List HState} (hps : ∀ s ∈ ps, atBoundary s)
    (hmach : ∀ (d0 : MachCSL.DevStates) (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates),
      PF.validRun (pstepV2P P) img d0 ps M run → ∀ (h : Nat) (s : HState), ps[h]? = some s →
        ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧ ¬ HL.sailErr ag.paSt) :
    ∀ (Ls : List (List PLabel)) (g : List EvId), RvwmoExecP P img ps Ls g → InScope img Ls g →
      ∀ (h : Nat) (s : HState) (L : List PLabel) (q : HState), ps[h]? = some s → Ls[h]? = some L →
        progRun (PF.anyFab (pstepV2P P)) () s L q → ¬ HL.sailErr q := by
  intro Ls g hE hin h s L q hs hL hq
  classical
  have hlt : h < ps.length := (List.getElem?_eq_some_iff.1 hs).1
  let d0 : MachCSL.DevStates := ⟨fun _ => default⟩
  let qs : Nat → Option HState := fun i => if i = h then some q else
    if hx : ∃ q', ∃ p L', ps[i]? = some p ∧ Ls[i]? = some L' ∧ progRun (PF.anyFab (pstepV2P P)) () p L' q'
    then some hx.choose else none
  have hrun : ∀ i p L', ps[i]? = some p → Ls[i]? = some L' →
      ∃ q', qs i = some q' ∧ progRun (pstepV2P P) d0 p L' q' := by
    intro i p L' hp hL'
    by_cases e : i = h
    · rw [e, hs] at hp; cases hp; rw [e, hL] at hL'; cases hL'
      exact ⟨q, by simp only [qs, if_pos e], hin.fabFix (List.mem_of_getElem? hL) hq d0⟩
    · obtain ⟨⟨q', hr⟩, -⟩ := hE.2.1 i p L' hp hL'
      have hx : ∃ q', ∃ p L', ps[i]? = some p ∧ Ls[i]? = some L' ∧ progRun (PF.anyFab (pstepV2P P)) () p L' q' :=
        ⟨q', p, L', hp, hL', hr⟩
      obtain ⟨p'', L'', hp'', hL'', hr''⟩ := hx.choose_spec
      rw [hp] at hp''; cases hp''; rw [hL'] at hL''; cases hL''
      exact ⟨hx.choose, by simp only [qs, if_neg e, dif_pos hx], hin.fabFix (List.mem_of_getElem? hL') hr'' d0⟩
  obtain ⟨run, hv, -, hend⟩ := Ref.rvwmo_complete_ends (d0 := d0) (pstepV2P_tsBlind P) himg hE.1 qs hrun
    (hE.streamOk hps hin) hE.2.2 hin.2.1
  obtain ⟨ws, hws⟩ := hend h q hlt (by simp only [qs, if_pos rfl])
  obtain ⟨ag, hag, hne⟩ := hmach d0 _ run hv h s hs
  rw [hws] at hag; cases hag
  exact hne

end Weak.Prom

namespace Weak.Prom.Prog

open Weak (Image)
open Weak.Prom Weak.Prom.Ref

/-! ## 4. The spec-level verdict -/

/-- Every start state of a program is at an instruction boundary. -/
theorem start_bnd (P : SProg) : ∀ s ∈ P.start, atBoundary s := fun s hs => start_atBoundary P s hs

/-- **`RefForbiddenValid Pr P O`** (THE OUTCOME HALF of `RefForbidden`): at the reservation policy `Pr` (item 2), no
RVWMO execution of `P` (`Ref.RvwmoExecP Pr`: per-hart streams of the Sail program half at `Pr` from `P`'s start
states, fetches answering `P`'s image, a global memory order under `rvwmoRef`) satisfies the outcome `O` (over the
streams and the spec's final bytes `Ref.finalByte`).  `refForbiddenValid_of` derives it with `InScope` only where `O`
holds (follow-up 16). -/
def RefForbiddenValid (Pr : BitVec 64 → Bool) (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  ∀ (Ls : List (List PLabel)) (g : List EvId), RvwmoExecP Pr P.img P.start Ls g →
    ¬ O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g))

/-- **`RefNoHavoc Pr P`** (item 1; the spec-level havoc half; item 2: at the reservation policy `Pr`): in no RVWMO
execution of `P` does a run of the Sail program half that produces a hart's stream end at a Sail error node — every
such run, not some. -/
def RefNoHavoc (Pr : BitVec 64 → Bool) (P : SProg) : Prop :=
  ∀ (Ls : List (List PLabel)) (g : List EvId), RvwmoExecP Pr P.img P.start Ls g →
    ∀ (h : Nat) (s : HState) (L : List PLabel) (q : HState), P.start[h]? = some s → Ls[h]? = some L →
      progRun (PF.anyFab (pstepV2P Pr)) () s L q → ¬ HL.sailErr q

/-- **`RefForbidden Pr P O`** (plan §1.5; item 1; item 2: at the reservation policy `Pr`): no RVWMO execution of `P`
satisfies `O` (`RefForbiddenValid`), and none havocs (`RefNoHavoc`).  Scope: fetch-image-only is built into
`RvwmoExecP`; `RefForbidden` itself assumes no other scope.  `refForbidden_of` asks `InScope` (no
FENCE.I/devices/CMOs, NA-6, `amoSrcOk`) of every execution, and every `ref_<row>` discharges it
(`inScopeP_of_scope`). -/
def RefForbidden (Pr : BitVec 64 → Bool) (P : SProg) (O : (Nat → List PLabel) → (Nat → Nat) → Prop) : Prop :=
  RefForbiddenValid Pr P O ∧ RefNoHavoc Pr P

/-- `refForbidden_of`'s first half from the valid-run half of a verdict (`sail_<row>_valid`), at the policy `Pr`. -/
theorem refForbiddenValid_of {Pr : BitVec 64 → Bool} {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (hS : ∀ (d0 : MachCSL.DevStates) (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates),
      PF.validRun (pstepV2P Pr) P.img d0 P.start M run →
        ¬ O (fun h => (run.trace h).map (·.1)) (fun x => PF.lastByte P.img M x))
    (hO : EraseInv O)
    (hin : ∀ Ls g, RvwmoExecP Pr P.img P.start Ls g → O (fun h => Ls.getD h []) (finalByte (execOf P.img Ls g)) →
      InScope P.img Ls g) :
    RefForbiddenValid Pr P O :=
  fun Ls g hE hOx => rvwmo_forbid_of_sailP (img_total P) (start_bnd P) O hO hS Ls g hE (hin Ls g hE hOx) hOx

/-- The spec-level havoc half from the Sail-level one (item 1), at the policy `Pr`, given `InScope` of every RVWMO
execution of `P` (`rvwmo_noHavoc_of_sail`). -/
theorem refNoHavoc_of {Pr : BitVec 64 → Bool} {P : SProg} (hN : NoHavoc Pr P)
    (hin : ∀ Ls g, RvwmoExecP Pr P.img P.start Ls g → InScope P.img Ls g) : RefNoHavoc Pr P :=
  fun Ls g hE => rvwmo_noHavoc_of_sail (img_total P) (start_bnd P) hN Ls g hE (hin Ls g hE)

/-- **`refForbidden_of`** (plan §1.5; item 1; item 2: POINTWISE in the reservation policy `Pr`): the Sail-level
verdict at `Pr`, an erase-invariant outcome, and `InScope` of EVERY RVWMO execution of `P` at `Pr` (the havoc half
needs it) give the spec-level verdict at `Pr`. -/
theorem refForbidden_of {Pr : BitVec 64 → Bool} {P : SProg} {O : (Nat → List PLabel) → (Nat → Nat) → Prop}
    (hS : SailForbidden Pr P O) (hO : EraseInv O)
    (hin : ∀ Ls g, RvwmoExecP Pr P.img P.start Ls g → InScope P.img Ls g) : RefForbidden Pr P O :=
  ⟨refForbiddenValid_of hS.1 hO (fun Ls g hE _ => hin Ls g hE), refNoHavoc_of hS.2 hin⟩

/-! ## 5. Machine non-vacuity -/

/-- **MACHINE NON-VACUITY** (plan §1.8 item 3): an in-scope RVWMO execution of a program is a valid run of machine v2
over the program at any initial fabric, every hart's trace its stream up to answer timestamps ("ran to its end" is
read off the traces by `CplExec`'s `ranL`, which is erase-invariant). -/
theorem mach_of_exec {P : SProg} {Ls : List (List PLabel)} {g : List EvId} (hE : RvwmoExec P.img P.start Ls g)
    (hin : InScope P.img Ls g) (d0 : MachCSL.DevStates) :
    ∃ (M : List PMsg) (run : PF.PFRun HState MachCSL.DevStates), PF.validRun pstepV2 P.img d0 P.start M run ∧
      (∀ h, (run.trace h).map (·.1.erase) = (Ls.getD h []).map PLabel.erase) := by
  obtain ⟨run, hv, hT⟩ := rvwmo_complete_sail (img_total P) (start_bnd P) hE hin d0
  exact ⟨_, run, hv, hT⟩

end Weak.Prom.Prog
