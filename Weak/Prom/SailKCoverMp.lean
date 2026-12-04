/-
Weak/Prom: **THE ACCEPTANCE EXAMPLE OF THE PROGRAM COVER: `Prog.Lit.mpFF` HAS NO ERROR** (plan of record rev 2 §1.2
"Program cover", §2 lane A1b; decisions Rev 3 delta 3).

`mpFF_noErrFP P` — at EVERY platform `P` (the reservation predicate), no program-half run of a hart of `Prog.Lit.mpFF`
(any answers, any fabric, faithful fetches) reaches a Sail error node; `mpFF_noErrF` is `Prog.NoErrF mpFF`, the `NoErrF`
half of a row's `SailForbidden` (SRow.lean). One cover per hart (`ProgCover`), built from the class lemmas at platform
`P` through `walkC_of_KStepP`: hart 0 through THE DISPATCH `kstepI_sound` (SailKStepI.lean, one call per instruction),
hart 1 through the class lemmas themselves (`lw_classP`, `fence_classP`, `jSelf_classP`); the covered states are the
instruction boundaries with the PC at instruction `k` and the GPRs the instructions read.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and `NoErrF` assumes text-faithful
fetches; no FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every
`ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI
import Weak.Prom.SailLView

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open LeanRV64D
open Weak (Image paZ)
open Weak.Prom.Prog (SProg enc enc_storeU enc_loadU enc_fenceU codeBase file_pc file_gpr file_agree start_get)
open Weak.Prom.Prog.Lit (mpFF mpFF_wf)
open Weak.Prom.SailL (r5 kpreT uxaXget_frame)
open PLabel

/-! ## 1. The covers -/

/-- Hart 0 (`sw x5,0(x6); fence w,w; sw x5,0(x7); j .`): its boundaries at instruction `k`, `x5 = 1`, `x6 = x`,
`x7 = y`. -/
def covMp0 (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = 0 ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndClean ix ∧ k < 4 ∧ f .PC = BitVec.ofNat 64 (codeBase 0 + 4 * k) ∧ agree (mPin mt) f ∧
    uxaXget f (r5 5) = 1#64 ∧ uxaXget f (r5 6) = 0x80001000#64 ∧ uxaXget f (r5 7) = 0x80002000#64

/-- Hart 1 (`lw x5,0(x6); fence r,rw; lw x7,0(x8); j .`): its boundaries at instruction `k`, `x6 = y`, `x8 = x`. -/
def covMp1 (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = 1 ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndClean ix ∧ k < 4 ∧ f .PC = BitVec.ofNat 64 (codeBase 1 + 4 * k) ∧ agree (mPin mt) f ∧
    uxaXget f (r5 6) = 0x80002000#64 ∧ uxaXget f (r5 8) = 0x80001000#64

theorem k4 {k : Nat} (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-- **Hart 0's cover**, at every platform `P`. -/
theorem cover_mp0 (P : BitVec 64 → Bool) : ProgCover P mpFF 0 covMp0 := by
  have he0 := enc_storeU (rs1 := r5 6) (rs2 := r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  have he1 := enc_fenceU (rs1 := r5 0) (rd := r5 0) 0#4 1#4 1#4
  have he2 := enc_storeU (rs1 := r5 7) (rs2 := r5 5) (BitVec.ofInt 12 0) 4 2#3 rfl
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    exact ⟨c, 0, _, _, false, hc, rfl, bndClean_none, by decide, by rw [file_pc, hc]; rfl, file_agree _ _,
      by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide⟩
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hs
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, h5, h6, h7⟩ := hs
    -- the end state of instruction `k` (stores, fences and `j .` change no GPR)
    have next : ∀ (k' : Nat) (w : BitVec 32) (mt' : Bool) (g : RegFile), k' < 4 → bndClean (ixL w) →
        g .PC = BitVec.ofNat 64 (codeBase 0 + 4 * k') → agree (mPin mt') g → (∀ r, r ∉ cycW → g r = f r) →
        covMp0 ⟨c, .pure (), g, none, ixL w⟩ := fun k' w mt' g hk' hcl' hpc' hag' hfr =>
      ⟨c, k', g, ixL w, mt', hc, rfl, hcl', hk', hpc', hag', by rw [uxaXget_frame hfr, h5],
        by rw [uxaXget_frame hfr, h6], by rw [uxaXget_frame hfr, h7]⟩
    rcases k4 hk with rfl | rfl | rfl | rfl
    -- hart 0 through THE DISPATCH `kstepI_sound` (SailKStepI.lean): each step is `KStepI` of the instruction
    · -- `sw x5,0(x6)`
      have hp := kpreT mpFF_wf (h := 0) (k := 0) (by decide) rfl he0 hag hpc
      exact walkC_of_KStepP (fun tick la => kstepI_sound P mpFF.txt mt tick la f he0 hp
          ⟨by decide, by unfold KAddr; rw [memA, h6]; decide⟩)
        (fun tick la g hcl' hpc' hag' hfr => next 1 _ _ g (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide)
          hag' hfr)
    · -- `fence w,w`
      have hp := kpreT mpFF_wf (h := 0) (k := 1) (by decide) rfl he1 hag hpc
      exact walkC_of_KStepP (fun tick la => kstepI_sound P mpFF.txt mt tick la f he1 hp
          ⟨rfl, rfl, rfl, by decide⟩)
        (fun tick la g hcl' hpc' hag' hfr => next 2 _ _ g (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide)
          hag' hfr)
    · -- `sw x5,0(x7)`
      have hp := kpreT mpFF_wf (h := 0) (k := 2) (by decide) rfl he2 hag hpc
      exact walkC_of_KStepP (fun tick la => kstepI_sound P mpFF.txt mt tick la f he2 hp
          ⟨by decide, by unfold KAddr; rw [memA, h7]; decide⟩)
        (fun tick la g hcl' hpc' hag' hfr => next 3 _ _ g (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide)
          hag' hfr)
    · -- `j .`
      have hp := kpreT mpFF_wf (h := 0) (k := 3) (by decide) rfl Prog.enc_jSelf' hag hpc
      exact walkC_of_KStepP (fun tick la => kstepI_sound P mpFF.txt mt tick la f Prog.enc_jSelf' hp ⟨rfl, rfl⟩)
        (fun tick la g hcl' hpc' hag' hfr => next 3 _ _ g (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide)
          hag' hfr)

/-- **Hart 1's cover**, at every platform `P`. -/
theorem cover_mp1 (P : BitVec 64 → Bool) : ProgCover P mpFF 1 covMp1 := by
  have he0 := enc_loadU (rs1 := r5 6) (rd := r5 5) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  have he1 := enc_fenceU (rs1 := r5 0) (rd := r5 0) 0#4 2#4 3#4
  have he2 := enc_loadU (rs1 := r5 8) (rd := r5 7) (BitVec.ofInt 12 0) false 4 (by decide) 2#3 rfl
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    exact ⟨c, 0, _, _, false, hc, rfl, bndClean_none, by decide, by rw [file_pc, hc]; rfl, file_agree _ _,
      by rw [file_gpr, hc]; decide, by rw [file_gpr, hc]; decide⟩
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hs
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, h6, h8⟩ := hs
    -- the end state of instruction `k`, whose writes leave `x6` and `x8`
    have next : ∀ (k' : Nat) (w : BitVec 32) (mt' : Bool) (g fC : RegFile), k' < 4 → bndClean (ixL w) →
        g .PC = BitVec.ofNat 64 (codeBase 1 + 4 * k') → agree (mPin mt') g → (∀ r, r ∉ cycW → g r = fC r) →
        uxaXget fC (r5 6) = 0x80002000#64 → uxaXget fC (r5 8) = 0x80001000#64 →
        covMp1 ⟨c, .pure (), g, none, ixL w⟩ := fun k' w mt' g fC hk' hcl' hpc' hag' hfr e6 e8 =>
      ⟨c, k', g, ixL w, mt', hc, rfl, hcl', hk', hpc', hag', by rw [uxaXget_frame hfr, e6],
        by rw [uxaXget_frame hfr, e8]⟩
    rcases k4 hk with rfl | rfl | rfl | rfl
    · -- `lw x5,0(x6)`
      have hp := kpreT mpFF_wf (h := 1) (k := 0) (by decide) rfl he0 hag hpc
      exact walkC_of_KStepP (fun tick la => lw_classP P mpFF.txt mt tick la f he0 hp
          (by unfold KAddr; rw [h6]; decide))
        (fun tick la g hcl' hpc' hag' hfr => next 1 _ _ g _ (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide) hag' hfr
          (by rw [show ∀ v : BitVec 64, uxaXget (wrX f (r5 5) v) (r5 6) = uxaXget f (r5 6) from fun v => rfl, h6])
          (by rw [show ∀ v : BitVec 64, uxaXget (wrX f (r5 5) v) (r5 8) = uxaXget f (r5 8) from fun v => rfl, h8]))
    · -- `fence r,rw`
      have hp := kpreT mpFF_wf (h := 1) (k := 1) (by decide) rfl he1 hag hpc
      exact walkC_of_KStepP (fun tick la => fence_classP P mpFF.txt mt tick la f he1 (by decide) hp)
        (fun tick la g hcl' hpc' hag' hfr => next 2 _ _ g _ (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide) hag' hfr h6 h8)
    · -- `lw x7,0(x8)`
      have hp := kpreT mpFF_wf (h := 1) (k := 2) (by decide) rfl he2 hag hpc
      exact walkC_of_KStepP (fun tick la => lw_classP P mpFF.txt mt tick la f he2 hp
          (by unfold KAddr; rw [h8]; decide))
        (fun tick la g hcl' hpc' hag' hfr => next 3 _ _ g _ (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide) hag' hfr
          (by rw [show ∀ v : BitVec 64, uxaXget (wrX f (r5 7) v) (r5 6) = uxaXget f (r5 6) from fun v => rfl, h6])
          (by rw [show ∀ v : BitVec 64, uxaXget (wrX f (r5 7) v) (r5 8) = uxaXget f (r5 8) from fun v => rfl, h8]))
    · -- `j .`
      have hp := kpreT mpFF_wf (h := 1) (k := 3) (by decide) rfl Prog.enc_jSelf' hag hpc
      exact walkC_of_KStepP (fun tick la => jSelf_classP P mpFF.txt mt tick la f hp)
        (fun tick la g hcl' hpc' hag' hfr => next 3 _ _ g _ (by decide) hcl' (by rw [hpc', hpc]; first | rfl | decide) hag' hfr h6 h8)

/-! ## 2. No error -/

/-- **`mpFF` HAS NO ERROR AT EVERY PLATFORM** (the acceptance example of the program cover): no program-half run of a
hart of `Prog.Lit.mpFF` from its start state, with any answers but faithful fetches, at any reservation predicate `P`,
reaches a Sail error node. Scope of the statement: M-mode programs (the boot pins); `NoErrF` assumes text-faithful
fetches. -/
theorem mpFF_noErrFP (P : BitVec 64 → Bool) : NoErrFP P mpFF :=
  noErrFP_of_cover fun h hh => by
    have h2 : h < 2 := hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · exact ⟨_, cover_mp0 P⟩
    · exact ⟨_, cover_mp1 P⟩

/-- **`Prog.NoErrF mpFF`**: the `NoErrF` half of `SailForbidden Prog.Lit.mpFF` (SRow.lean), at the model's own
reservation predicate. Scope of the statement: M-mode programs (the boot pins); `NoErrF` assumes text-faithful fetches.
-/
theorem mpFF_noErrF : Prog.NoErrF mpFF := noErrF_of_P (mpFF_noErrFP _)

end Weak.Prom.SailK
