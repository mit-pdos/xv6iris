/-
Weak/Litmus: **MIXED SIZE: THE VERDICTS OF mixSca**, by phenomenon (their proofs are in Litmus/Proof/).

The mixed size rows: the mixed-size row: single-copy atomicity of accesses of different sizes.  Per row `<row>`:
* `<row>_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.<row> O_<row>` (Logic/Verdict.lean): at every reservation
  policy `Pr`, over every valid run of the promise machine over the Sail emission of the program, the outcome does not
  hold of the label streams; and no hart of a valid run is at a Sail error node (`NoHavoc`);
* mixSca has the Sail-level verdict only: no `_rvwmo` verdict (mixed sizes are outside `InScope`: NA-6) and no
  witness.
* The proofs: each row's outcome `O_<row>` and the lemmas behind its verdict are in its proof module: `mixSca`
  (Litmus/Proof/Dependency.lean).
Scope: the Sail-level statement is about M-mode programs (the boot pins).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Proof.Dependency

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv isSt isLd tsOf tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU
    tidAt noCmo loadsOf loadLikeTvs obsOf kit_read0 validRun_img byteAt_none_of byteAt_some_of src_of_val)
open Weak.Logic (q1 q1_cases qS qS_writer qS_uniq lw_st last_order)
open Weak.Emit (bndClean bndClean_none)
open Weak.Walk (agree)
open Weak.Instr (ixL)
open Weak.Walk (wrX mPin)
open Weak.Instr (memA stBytes)
open Weak.Program (Program enc enc_storeU enc_loadU codeBase file_pc file_gpr file_agree start_get text_data img_mem)
open Weak.Logic (obsL obsLoad_obsL)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.PromiseMach.PLabel
open Weak.Program.Lit (mixSca mixSca_wf)
open Weak.Litmus.Hart (LowSt lowSt_nil lowSt_qLD lowSt_qWW lowSt_qRR lowW_of lowW_off noCmo_lowW)

namespace Weak.Litmus

/-- **`mixSca_forbidden`** (row 32 = 26j, mixed-size SCA; no `ref_`): A `sb 1,(x)` ‖ B `sh
0x0202,(x)` ‖ C `lh a0,(x)` — C reading `0x0201` with the final byte at `x` being 2 is FORBIDDEN on Sail at every
reservation policy `Pr`, through the logic: C's byte 0 is A's store and byte 1 is B's (the load value), B is the last
writer of `x` (`last_order`), so B's write to `x` lies between C's two sources, against C's single read point (M9,
`mixSca_h2`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the same adequacy call). Scope of the
statement: M-mode programs (the boot pins); the outcome is MIXED-SIZE (outside NA-6, so no `ref_`), stated over the promise
machine's byte-wise memory only. mixSca has no machine witness (no `mixSca_mach`), so both halves rest on valid runs that are
not witnessed (owner question Q6 of notes/progress/I1.md: accepted and disclosed, provisional, open
for owner review). -/
theorem mixSca_forbidden (Pr : BitVec 64 → Bool) : Logic.SailForbidden Pr Program.Lit.mixSca Litmus.O_mixSca := by
  refine .intro fun d0 M run hv => ?_
  have hlow : ∀ h τ, QsSca M h τ → LowSt (memEvS τ) := fun h τ hq => match h, hq with
    | 0, hq => fun e he t ht => by
        rw [qS_writer hq he ht]; exact ⟨_, _, _, _, rfl, by decide⟩
    | 1, hq => fun e he t ht => by
        rw [qS_writer hq he ht]; exact ⟨_, _, _, _, rfl, by decide⟩
    | 2, hq => fun e he t ht => by rw [qL2_nots hq he] at ht; cases ht
    | n + 3, hq => by rw [show memEvS τ = [] from hq]; exact lowSt_nil
  obtain ⟨hQ, hpart, _, hwf, hN⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Program.Lit.mixSca.text
    (QsSca M) (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h τ hq => lowSt_off (hlow h τ hq))
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc => exact mixSca_h0 M c hc
      | 1, _, hc => exact mixSca_h1 M c hc
      | 2, _, hc => exact mixSca_h2 M c hc
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun ho => ?_, hN fun _ _ hs => Program.text_start hs⟩
  have hQf : ∀ h, QsSca M h (run.trace h) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  have hnc : noCmo M := noCmo_low hv (fun h => hlow h _ (hQf h))
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩; exact hQf (k + 3)
  obtain ⟨ho, hf⟩ := ho
  have ho2 : run.obsLoad 2 0 = some 0x0201 := by rw [obsLoad_obsL]; exact ho
  have hfin : PromiseMach.lastByte Program.Lit.mixSca.img M xD = 2 := by
    have h := hf
    rw [Logic.memVal_succ, Logic.memVal_zero, Nat.mul_zero, Nat.add_zero] at h
    exact h
  -- C's answers: byte 0 is 1 (A's store), byte 1 is 2 (B's)
  rw [obsLoad_memEvS] at ho2
  rcases q1_cases (hQf 2) with hev | ⟨e, hev, ⟨tvs, rfl, hl⟩, hsp⟩
  · rw [hev] at ho2; simp [loadsOf] at ho2
  obtain ⟨⟨t0, v0⟩, ⟨t1, v1⟩, rfl⟩ : ∃ p q, tvs = [p, q] := by
    match tvs, hl with
    | [p, q], _ => exact ⟨p, q, rfl⟩
  have hm : (LLoad false false xD [(t0, v0), (t1, v1)] [.DReg 8], (none : Option Nat)) ∈ run.trace 2 :=
    mem_of_memEvS (by rw [hev]; simp)
  have hr0 : PromiseMach.memByte run.cfg.pcImg M t0 xD = some v0 := kit_read0 hwf hm rfl
  have hr1 : PromiseMach.memByte run.cfg.pcImg M t1 (xD + 1) = some v1 := kit_readj hwf hm rfl 1 (by simp)
  rw [validRun_img hv.1] at hr0 hr1
  rw [hev] at ho2
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, obsOf, List.map, leVal_cons, leVal_nil] at ho2
  have hb0 : v0.toNat < 256 := v0.isLt
  have hb1 : v1.toNat < 256 := v1.isLt
  have hv0 : v0 = 1#8 := BitVec.eq_of_toNat_eq (by show v0.toNat = 1; omega)
  have hv1 : v1 = 2#8 := BitVec.eq_of_toNat_eq (by show v1.toNat = 2; omega)
  subst hv0 hv1
  have hx0 : Program.Lit.mixSca.img xD = some 0 := by rw [img_mem _ (text_data _ (by simp only [codeBase, xD]; omega))]; rfl
  have hx1 : Program.Lit.mixSca.img (xD + 1) = some 0 := by
    rw [img_mem _ (text_data _ (by simp only [codeBase, xD]; omega))]; rfl
  obtain ⟨kA, mA, rfl, hmA, hbA⟩ := src_of_val hr0 hx0 (by decide)
  obtain ⟨kB, mB, rfl, hmB, hbB⟩ := src_of_val hr1 hx1 (by decide)
  -- B's message is B's store: it writes 2 at `x`
  obtain ⟨eB, heB, hetB, hBx⟩ : ∃ e ∈ memEvS (run.trace 1), e.2 = some (kB + 1) ∧ mB.byteAt xD = some 2 := by
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hmB
    match h, hh, he with
    | 0, _, he =>
      rw [qS_writer (hQf 0) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hbB; cases hbB
    | 1, _, he =>
      have hlw' := hlw
      rw [qS_writer (hQf 1) he het] at hlw'
      obtain ⟨hpa, hd⟩ := lw_st hlw'
      exact ⟨e, he, het, byteAt_some_of hpa hd (by decide)⟩
    | 2, _, he => rw [qL2_nots (hQf 2) he] at het; cases het
  -- B is the last writer of `x` (the only message holding 2 there), so A's message is below it
  have hlt := last_order hfin (by rw [hx0]; decide) hmA (by rw [hbA]; rfl) (by rw [hbA]; decide) (j := kB)
    (fun k m hm hc hval => by
      obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hm
      match h, hh, he with
      | 0, _, he =>
        rw [qS_writer (hQf 0) he het] at hlw
        obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hval; cases hval
      | 1, _, he => have := qS_uniq (hQf 1) he het heB hetB; omega
      | 2, _, he => rw [qL2_nots (hQf 2) he] at het; cases het)
  exact hsp hnc (kA + 1) 1#8 (kB + 1) 2#8 rfl
    (PromiseMach.writesIn_of hmB (by rw [hBx]; rfl) (by omega) (Nat.le_refl _))

end Weak.Litmus
