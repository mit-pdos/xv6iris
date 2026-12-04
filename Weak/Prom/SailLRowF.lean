/-
Weak/Prom: **ROWS (fences and multi-copy atomicity) over Sail, through the one base logic** (plan of record rev 2
§1.7, §2 lane D1a): `sail_<row> : Prog.SailForbidden Prog.Lit.<row> O_<row>` for mpFFrr, sbFF, isa2F, wrcF, iriwF,
w22F.

Each row's program is `Prog.Lit.<row>` (SLitmus.lean: the model's own instructions, encoded by `enc`, physical RAM
addresses `x = locX`, `y = locY`, `z = locZ`, every hart ending in `j .`).  Its two halves:
* the FORBIDDEN half: every hart is one of the generic harts of SailLHart.lean (its Ψ and its order fact from one
  fence / EXT view fact, proved in the logic over the hart's Sail instructions), `adeq_row` (`sail_adequacy_textF`,
  `noCmo`, the exports), then the logic-free contradiction of the deleted CoreLitF.lean (U-base `uvsxwtovlovs`),
  ported to the memory entries `memEvS` and SailLRowKit's read-back;
* the NO-ERROR half `NoErrF`: one straight-line cover per hart (SailKCoverL.lean `noErrF_lines`: the base registers
  pinned, the code checked by the kernel).
The outcomes `O_<row>` are plan §1.7's, over the label streams `T` and the final bytes `B` (SRow.lean's `obsL`,
`doneL`, `memVal`); each is erase-invariant (`<row>_eraseInv`, the `hO` of `CplCor.refForbidden_of`).
* MP+F (r,r reader): `mp_glue` (SailLRowKit).
* SB+F: `st x @t0; fence; ld y` reads 0 ⇒ no write to y in `(0, t0]` ⇒ `t1 > t0` (H1's `st y`); symmetrically.
* ISA2+F, WRC+F: a timestamp chain through the harts' fences; the last load's floor is above `tx`, so it cannot read
  the image at x.  Multi-copy atomicity is the single global timestamp order of machine v2.
* IRIW+F: each reader's fence puts the other store above its first read: `ty > tx` and `tx > ty`.
* 2+2W+F: both harts done (`doneL 2`) puts both stores in memory, the fences give `t0x < t0y`, `t1y < t1x`; the final
  values (`memVal`) make `t0x` the last write to x and `t1y` the last to y (`lastByte`), so `t1x < t0x`, `t0y < t1y`.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and `NoErrF` assumes text-faithful
fetches; no FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every
`ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLHart

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum)
open Weak.Prom
open Weak.Prom.SailL.Hart
open Weak.Prom.PF (Trace PEv q2 q2_cases q2_full isSt isLd tsOf src0 PFRun PFRun.trace PFRun.obsLoad noCmo qWW qRR
  qWR qLW qS q0 qWW_writer qRR_nots qWR_writer qLW_writer qS_writer qWW_first src_of_val byteAt_none_of
  byteAt_some_of validRun_img lw_st lastByte lastByte_lt last_order)
open Weak.Prom.SailK (stBytes)
open Weak.Prom.SailK.LineCov (noErrF_lines)
open Weak.Prom.Prog (SProg codeBase file_gpr start_get obsL doneL memVal memVal_b0 doneL_trace SailForbidden
  EraseInv)
open Weak.Prom.Prog.Lit (mpFFrr mpFFrr_wf sbFF sbFF_wf isa2F isa2F_wf wrcF wrcF_wf iriwF iriwF_wf w22F w22F_wf)
open PLabel

open RowF

/-! ## Row 8′, MP+fence.w.w+fence.r.r -/

/-- **`O_mpFFrr`** (plan §1.7, "as mpFF"): hart 1's flag load returns 1 and its data load 0. -/
def O_mpFFrr (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem mpFFrr_eraseInv : EraseInv O_mpFFrr := EraseInv.of_self fun T B => by simp [O_mpFFrr]

/-- `mpFFrr` has no error (straight-line covers; bases `x6`, `x7` / `x6`, `x8`). -/
theorem mpFFrr_noErrF : Prog.NoErrF mpFFrr :=
  noErrF_lines mpFFrr_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 7, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of MP+F (r,r): the writer `st x; st y`, the reader `ld y; ld x`. -/
def RMPrr (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWW lX lY (stBytes 4 1) (stBytes 4 1) (ds 6) (ds 5) (ds 7) (ds 5)
  | 1 => qRR M lY lX 4 (ds 6) (ds 8)
  | _ => q0

/-- **ROW 8′, `sail_mpFFrr`: MP+fence.w.w+fence.r.r is FORBIDDEN END TO END ON SAIL** (plan §1.7), through the one base
logic; and no hart with text-faithful fetches reaches a Sail error. Scope of the statement: M-mode programs (the boot
pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_mpFFrr : SailForbidden mpFFrr O_mpFFrr := by
  refine .intro mpFFrr_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RMPrr M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qWW (by decide) (by decide) ev hR
      | 1, hR => lowSt_qRR ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWW mpFFrr_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 5) _ _ (pr := false) (sr := false)
          (xa := 0x80001000#64) (va := 1#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartRR mpFFrr_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := false) (sw := false)
          (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_mpFFrr, ← Prog.obsLoad_obsL] at hO
  have himg := validRun_img hv.1
  exact mp_glue hpart hwf hnc (w := 0) (r := 1) (by decide)
    (by rw [himg]; exact img_low _ rfl (by decide)) (by rw [himg]; exact img_low _ rfl (by decide))
    (fun m hpa hd => ⟨1, byteAt_some_of hpa hd (by decide), by decide⟩)
    (fun m hpa hd => byteAt_none_of hpa hd (by decide)) (fun m hpa hd => byteAt_none_of hpa hd (by decide))
    (hQ 0) (hQ 1) (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ## Row 13, SB+fence.rw.rws -/

/-- **`O_sbFF`** (plan §1.7): both loads return 0. -/
def O_sbFF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 0 ∧ obsL (T 1) 0 = some 0

theorem sbFF_eraseInv : EraseInv O_sbFF := EraseInv.of_self fun T B => by simp [O_sbFF]

/-- `sbFF` has no error: every hart's straight-line cover, base registers `x6`, `x8`. -/
theorem sbFF_noErrF : Prog.NoErrF sbFF :=
  noErrF_lines sbFF_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of SB+F: `st x; ld y` (hart 0), `st y; ld x` (hart 1), nothing else. -/
def RSB (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWR M lX lY 4 (stBytes 4 1) (ds 6) (ds 5) (ds 8)
  | 1 => qWR M lY lX 4 (stBytes 4 1) (ds 6) (ds 5) (ds 8)
  | _ => q0

/-- **ROW 13, `sail_sbFF`: SB+fence.rw.rws is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_sbFF`), through the one base
logic: over every valid run of machine v2 over the Sail emission of `Prog.Lit.sbFF`, not both loads return 0; and no
hart with text-faithful fetches reaches a Sail error (`NoErrF`). Scope of the statement: M-mode programs (the boot
pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_sbFF : SailForbidden sbFF O_sbFF := by
  refine .intro sbFF_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RSB M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qWR (by decide) ev hR
      | 1, hR => lowSt_qWR (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWR sbFF_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 8) _ _ (pr := true) (sw := true)
          (xa := 0x80001000#64) (va := 1#64) (xb := 0x80002000#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartWR sbFF_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 8) _ _ (pr := true) (sw := true)
          (xa := 0x80002000#64) (va := 1#64) (xb := 0x80001000#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_sbFF, ← Prog.obsLoad_obsL] at hO
  obtain ⟨ho0, ho1⟩ := hO
  obtain ⟨s0, b0, t0, hr0, hv0, ht0, hin0, hord0⟩ := qWR_out hwf (by decide) (hQ 0) ho0
  obtain ⟨s1, b1, t1, hr1, hv1, ht1, hin1, hord1⟩ := qWR_out hwf (by decide) (hQ 1) ho1
  rw [validRun_img hv.1] at hr0 hr1
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQ (k + 2)
  have hno : ∀ (a : Int), (a = lX ∨ a = lY) → ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.byteAt a ≠ some 0 := by
    intro a ha k m hm hb
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
    match h, hh with
    | 0, _ =>
      rw [qWR_writer (hQ 0) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw
      rcases ha with rfl | rfl
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 1, _ =>
      rw [qWR_writer (hQ 1) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw
      rcases ha with rfl | rfl
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
  have hs0 := src_img0 hr0 (bv_of_toNat hv0 (by decide)) (hno _ (.inr rfl))
  have hs1 := src_img0 hr1 (bv_of_toNat hv1 (by decide)) (hno _ (.inl rfl))
  subst hs0 hs1
  rcases Nat.lt_or_ge t0 t1 with h01 | h01
  · exact hord1 hnc (st_writes hwf hin0 ht0 (by decide) ht0 (by omega))
  · exact hord0 hnc (st_writes hwf hin1 ht1 (by decide) ht1 h01)

/-! ## Row 24, ISA2+fence.rw.rws -/

/-- **`O_isa2F`** (plan §1.7): hart 1 reads `y = 1`, hart 2 reads `z = 1` then `x = 0`. -/
def O_isa2F (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 2) 0 = some 1 ∧ obsL (T 2) 1 = some 0

theorem isa2F_eraseInv : EraseInv O_isa2F := EraseInv.of_self fun T B => by simp [O_isa2F]

/-- `isa2F` has no error (bases `x6`, `x7` / `x6`, `x8` / `x6`, `x8`). -/
theorem isa2F_noErrF : Prog.NoErrF isa2F :=
  noErrF_lines isa2F_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 7, 0x80002000#64)]
    else if h = 1 then [(r5 6, 0x80002000#64), (r5 8, 0x80003000#64)]
    else [(r5 6, 0x80003000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of ISA2+F: `st x; st y` ‖ `ld y; st z` ‖ `ld z; ld x`. -/
def RISA (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWW lX lY (stBytes 4 1) (stBytes 4 1) (ds 6) (ds 5) (ds 7) (ds 5)
  | 1 => qLW M lY lZ 4 (stBytes 4 1) (ds 6) (ds 8) (ds 7)
  | 2 => qRR M lZ lX 4 (ds 6) (ds 8)
  | _ => q0

/-- **ROW 24, `sail_isa2F`: ISA2+fence.rw.rws is FORBIDDEN END TO END ON SAIL** (plan §1.7; multi-copy atomicity),
through the one base logic; and no hart with text-faithful fetches reaches a Sail error. Scope of the statement: M-mode
programs (the boot pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_isa2F : SailForbidden isa2F O_isa2F := by
  refine .intro isa2F_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RISA M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qWW (by decide) (by decide) ev hR
      | 1, hR => lowSt_qLW (by decide) ev hR
      | 2, hR => lowSt_qRR ev hR
      | _ + 3, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWW isa2F_wf M c hc (by decide) (r5 6) (r5 5) (r5 7) (r5 5) _ _ (pr := true) (sr := true)
          (xa := 0x80001000#64) (va := 1#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartLW isa2F_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sr := true)
          (xa := 0x80002000#64) (xb := 0x80003000#64) (vb := 1#64) rfl (by decide) (by decide) (by decide)
          (by decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          kaY kaZ
      | 2, _, hc =>
        exact hartRR isa2F_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sw := true)
          (xa := 0x80003000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaZ kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_isa2F, ← Prog.obsLoad_obsL] at hO
  obtain ⟨ho1, ho2, ho3⟩ := hO
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩; exact hQ (k + 3)
  obtain ⟨sy, by0, hry, hvy, hsy⟩ := qLW_out hwf (by decide) (hQ 1) ho1
  obtain ⟨sz, sx, bz, bx, hrz, hvz, hrx, hvx, hord⟩ := qRR_outS hwf (by decide) (hQ 2) ho2 ho3
  rw [validRun_img hv.1] at hry hrz hrx
  -- `sz`: H1's `st z` (the only write of 1 to z), above `sy`
  obtain ⟨kz, mz, rfl, hmz, hbz⟩ := src_of_val hrz (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvz (by decide)]; decide)
  obtain ⟨hz, hhz, ez, hez, hetz, hlwz⟩ := writer_cases hpart hwf 3 hout hmz
  have hyz : sy < kz + 1 := by
    match hz, hhz with
    | 0, _ =>
      rcases qWW_writer (hQ 0) hez hetz with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlwz <;>
        rw [byteAt_none_of hpa hd (by decide)] at hbz <;> cases hbz
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hez hetz
      exact hsy _ hez hnc
    | 2, _ => rw [qRR_nots (hQ 2) hez] at hetz; cases hetz
  -- `sy`: H0's `st y`, above H0's `st x`
  obtain ⟨ky, my, rfl, hmy, hby⟩ := src_of_val hry (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvy (by decide)]; decide)
  obtain ⟨hy, hhy, ey, hey, hety, hlwy⟩ := writer_cases hpart hwf 3 hout hmy
  obtain ⟨tx, htx, hinx, hxy⟩ : ∃ tx, 0 < tx ∧
      (LStore false false lX (stBytes 4 1) (ds 6) (ds 5), some tx) ∈ memEvS (run.trace 0) ∧ tx < ky + 1 := by
    match hy, hhy with
    | 0, _ =>
      rcases qWW_writer (hQ 0) hey hety with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
      · obtain ⟨hpa, hd⟩ := lw_st hlwy; rw [byteAt_none_of hpa hd (by decide)] at hby; cases hby
      · exact ⟨t0, ht0, hin, hlt⟩
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hey hety
      obtain ⟨hpa, hd⟩ := lw_st hlwy; rw [byteAt_none_of hpa hd (by decide)] at hby; cases hby
    | 2, _ => rw [qRR_nots (hQ 2) hey] at hety; cases hety
  -- `sx = 0`: no message holds 0 at x
  have hsx : sx = 0 := src_img0 hrx (bv_of_toNat hvx (by decide)) (fun k m hm hb => by
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hm
    match h, hh with
    | 0, _ =>
      rcases qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) he het
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 2, _ => rw [qRR_nots (hQ 2) he] at het; cases het)
  subst hsx
  exact hord hnc (st_writes hwf hinx htx (by decide) htx (by omega))

/-! ## Row 24, WRC+fence.rw.rws -/

/-- **`O_wrcF`** (plan §1.7): hart 1 reads `x = 1`, hart 2 reads `y = 1` then `x = 0`. -/
def O_wrcF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 2) 0 = some 1 ∧ obsL (T 2) 1 = some 0

theorem wrcF_eraseInv : EraseInv O_wrcF := EraseInv.of_self fun T B => by simp [O_wrcF]

/-- `wrcF` has no error (bases `x6` / `x6`, `x8` / `x6`, `x8`). -/
theorem wrcF_noErrF : Prog.NoErrF wrcF :=
  noErrF_lines wrcF_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64)]
    else if h = 1 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of WRC+F: `st x` ‖ `ld x; st y` ‖ `ld y; ld x`. -/
def RWRC (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS lX (stBytes 4 1) (ds 6) (ds 5)
  | 1 => qLW M lX lY 4 (stBytes 4 1) (ds 6) (ds 8) (ds 7)
  | 2 => qRR M lY lX 4 (ds 6) (ds 8)
  | _ => q0

/-- **ROW 24, `sail_wrcF`: WRC+fence.rw.rws is FORBIDDEN END TO END ON SAIL** (plan §1.7; multi-copy atomicity), through
the one base logic; and no hart with text-faithful fetches reaches a Sail error. Scope of the statement: M-mode programs
(the boot pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_wrcF : SailForbidden wrcF O_wrcF := by
  refine .intro wrcF_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RWRC M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qS (by decide) ev hR
      | 1, hR => lowSt_qLW (by decide) ev hR
      | 2, hR => lowSt_qRR ev hR
      | _ + 3, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartS wrcF_wf M c hc (by decide) (r5 6) (r5 5) (xa := 0x80001000#64) (va := 1#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX
      | 1, _, hc =>
        exact hartLW wrcF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sr := true)
          (xa := 0x80001000#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide) (by decide)
          (by decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          kaX kaY
      | 2, _, hc =>
        exact hartRR wrcF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := true) (sw := true)
          (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_wrcF, ← Prog.obsLoad_obsL] at hO
  obtain ⟨ho1, ho2, ho3⟩ := hO
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩; exact hQ (k + 3)
  obtain ⟨sx1, bx1, hrx1, hvx1, hsx1⟩ := qLW_out hwf (by decide) (hQ 1) ho1
  obtain ⟨sy, sx, by0, bx, hry, hvy, hrx, hvx, hord⟩ := qRR_outS hwf (by decide) (hQ 2) ho2 ho3
  rw [validRun_img hv.1] at hrx1 hry hrx
  -- `sy`: H1's `st y`, above `sx1`
  obtain ⟨ky, my, rfl, hmy, hby⟩ := src_of_val hry (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvy (by decide)]; decide)
  obtain ⟨hy, hhy, ey, hey, hety, hlwy⟩ := writer_cases hpart hwf 3 hout hmy
  have hxy : sx1 < ky + 1 := by
    match hy, hhy with
    | 0, _ =>
      rw [qS_writer (hQ 0) hey hety] at hlwy
      obtain ⟨hpa, hd⟩ := lw_st hlwy; rw [byteAt_none_of hpa hd (by decide)] at hby; cases hby
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hey hety
      exact hsx1 _ hey hnc
    | 2, _ => rw [qRR_nots (hQ 2) hey] at hety; cases hety
  -- `sx1`: H0's `st x`
  obtain ⟨kx, mx, rfl, hmx, hbx⟩ := src_of_val hrx1 (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvx1 (by decide)]; decide)
  obtain ⟨hx, hhx, ex, hex, hetx, hlwx⟩ := writer_cases hpart hwf 3 hout hmx
  have hinx : (LStore false false lX (stBytes 4 1) (ds 6) (ds 5), some (kx + 1)) ∈ memEvS (run.trace 0) := by
    match hx, hhx with
    | 0, _ => rw [← qS_writer (hQ 0) hex hetx]; exact hex
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) hex hetx
      obtain ⟨hpa, hd⟩ := lw_st hlwx; rw [byteAt_none_of hpa hd (by decide)] at hbx; cases hbx
    | 2, _ => rw [qRR_nots (hQ 2) hex] at hetx; cases hetx
  have hsx : sx = 0 := src_img0 hrx (bv_of_toNat hvx (by decide)) (fun k m hm hb => by
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 3 hout hm
    match h, hh with
    | 0, _ =>
      rw [qS_writer (hQ 0) he het] at hlw
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb
    | 1, _ =>
      obtain ⟨rfl, _⟩ := qLW_writer (hQ 1) he het
      obtain ⟨hpa, hd⟩ := lw_st hlw; rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 2, _ => rw [qRR_nots (hQ 2) he] at het; cases het)
  subst hsx
  exact hord hnc (st_writes hwf hinx (by omega) (by decide) (by omega) (by omega))

/-! ## Row 25, IRIW+fence.r.rws -/

/-- **`O_iriwF`** (plan §1.7): the two readers see the two stores in opposite orders. -/
def O_iriwF (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0 ∧ obsL (T 3) 0 = some 1 ∧ obsL (T 3) 1 = some 0

theorem iriwF_eraseInv : EraseInv O_iriwF := EraseInv.of_self fun T B => by simp [O_iriwF]

/-- `iriwF` has no error (bases `x6` / `x6`, `x8` / `x6` / `x6`, `x8`). -/
theorem iriwF_noErrF : Prog.NoErrF iriwF :=
  noErrF_lines iriwF_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64)]
    else if h = 1 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else if h = 2 then [(r5 6, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of IRIW+F: `st x` ‖ `ld x; ld y` ‖ `st y` ‖ `ld y; ld x`. -/
def RIRIW (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS lX (stBytes 4 1) (ds 6) (ds 5)
  | 1 => qRR M lX lY 4 (ds 6) (ds 8)
  | 2 => qS lY (stBytes 4 1) (ds 6) (ds 5)
  | 3 => qRR M lY lX 4 (ds 6) (ds 8)
  | _ => q0

/-- **ROW 25, `sail_iriwF`: IRIW+fence.r.rws is FORBIDDEN END TO END ON SAIL** (plan §1.7; multi-copy atomicity): the
two readers cannot disagree on the order of the two independent stores; and no hart with text-faithful fetches reaches a
Sail error. Scope of the statement: M-mode programs (the boot pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_iriwF : SailForbidden iriwF O_iriwF := by
  refine .intro iriwF_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv (RIRIW M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | 3 => trivial | _ + 4 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qS (by decide) ev hR
      | 1, hR => lowSt_qRR ev hR
      | 2, hR => lowSt_qS (by decide) ev hR
      | 3, hR => lowSt_qRR ev hR
      | _ + 4, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartS iriwF_wf M c hc (by decide) (r5 6) (r5 5) (xa := 0x80001000#64) (va := 1#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX
      | 1, _, hc =>
        exact hartRR iriwF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := false) (sw := true)
          (xa := 0x80001000#64) (xb := 0x80002000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 2, _, hc =>
        exact hartS iriwF_wf M c hc (by decide) (r5 6) (r5 5) (xa := 0x80002000#64) (va := 1#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY
      | 3, _, hc =>
        exact hartRR iriwF_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) _ _ (pw := false) (sw := true)
          (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 4, hlt, _ => exact absurd hlt (by show ¬ n + 4 < 4; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_iriwF, ← Prog.obsLoad_obsL] at hO
  obtain ⟨ho1, ho2, ho3, ho4⟩ := hO
  have hout : ∀ h, 4 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩; exact hQ (k + 4)
  obtain ⟨sx, sy, bx, by0, hrx, hvx, hry, hvy, hord1⟩ := qRR_outS hwf (by decide) (hQ 1) ho1 ho2
  obtain ⟨sy', sx', by', bx', hry', hvy', hrx', hvx', hord3⟩ := qRR_outS hwf (by decide) (hQ 3) ho3 ho4
  rw [validRun_img hv.1] at hrx hry hry' hrx'
  -- a message holding a byte at `x` (`y`) is the one-store hart's store, holding 1
  have hsrc : ∀ (k : Nat) (m : PMsg), M[k]? = some m → ∀ (b : BitVec 8),
      (m.byteAt lX = some b → b = 1 ∧
        (LStore false false lX (stBytes 4 1) (ds 6) (ds 5), some (k + 1)) ∈ memEvS (run.trace 0)) ∧
      (m.byteAt lY = some b → b = 1 ∧
        (LStore false false lY (stBytes 4 1) (ds 6) (ds 5), some (k + 1)) ∈ memEvS (run.trace 2)) := by
    intro k m hm b
    obtain ⟨h, hh, e, he, het, hlw⟩ := writer_cases hpart hwf 4 hout hm
    match h, hh with
    | 0, _ =>
      have hee := qS_writer (hQ 0) he het
      rw [hee] at hlw he
      obtain ⟨hpa, hd⟩ := lw_st hlw
      refine ⟨fun hb => ⟨?_, he⟩, fun hb => ?_⟩
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb; rfl
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
    | 1, _ => rw [qRR_nots (hQ 1) he] at het; cases het
    | 2, _ =>
      have hee := qS_writer (hQ 2) he het
      rw [hee] at hlw he
      obtain ⟨hpa, hd⟩ := lw_st hlw
      refine ⟨fun hb => ?_, fun hb => ⟨?_, he⟩⟩
      · rw [byteAt_none_of hpa hd (by decide)] at hb; cases hb
      · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hb; cases hb; rfl
    | 3, _ => rw [qRR_nots (hQ 3) he] at het; cases het
  obtain ⟨kx, mx, rfl, hmx, hbx⟩ := src_of_val hrx (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvx (by decide)]; decide)
  obtain ⟨ky, my, rfl, hmy, hby⟩ := src_of_val hry' (img_low _ rfl (by decide))
    (by rw [bv_of_toNat hvy' (by decide)]; decide)
  have hinx := ((hsrc kx mx hmx bx).1 hbx).2
  have hiny := ((hsrc ky my hmy by').2 hby).2
  have hsy : sy = 0 := src_img0 hry (bv_of_toNat hvy (by decide)) (fun k m hm hb => by
    have := ((hsrc k m hm 0).2 hb).1; cases this)
  have hsx : sx' = 0 := src_img0 hrx' (bv_of_toNat hvx' (by decide)) (fun k m hm hb => by
    have := ((hsrc k m hm 0).1 hb).1; cases this)
  subst hsy hsx
  rcases Nat.lt_or_ge kx ky with hlt | hge
  · exact hord3 hnc (st_writes hwf hinx (by omega) (by decide) (by omega) (by omega))
  · exact hord1 hnc (st_writes hwf hiny (by omega) (by decide) (by omega) (by omega))

/-! ## Row 21′, 2+2W+fence.w.ws -/

/-- **`O_w22F`** (plan §1.7): both harts made their two memory entries and the final values are `x = 2`, `y = 2`. -/
def O_w22F (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ doneL 2 (T 1) ∧ memVal B 0x80001000 4 = 2 ∧ memVal B 0x80002000 4 = 2

theorem w22F_eraseInv : EraseInv O_w22F := EraseInv.of_self fun T B => by simp [O_w22F]

/-- `w22F` has no error (bases `x6`, `x8`). -/
theorem w22F_noErrF : Prog.NoErrF w22F :=
  noErrF_lines w22F_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of 2+2W+F: `st x 2; st y 1` ‖ `st y 2; st x 1`. -/
def RW22 : Nat → Trace → Prop
  | 0 => qWW lX lY (stBytes 4 2) (stBytes 4 1) (ds 6) (ds 5) (ds 8) (ds 7)
  | 1 => qWW lY lX (stBytes 4 2) (stBytes 4 1) (ds 6) (ds 5) (ds 8) (ds 7)
  | _ => q0

/-- A done 2+2W+F hart: both stores fulfilled, in order, with their messages. -/
theorem w22_done {run : PFRun HState DevStates} {M : List PMsg} (hwf : run.traceWf M) {h : Nat} {a0 a1 : Int}
    (hQ : qWW a0 a1 (stBytes 4 2) (stBytes 4 1) (ds 6) (ds 5) (ds 8) (ds 7) (memEvS (run.trace h)))
    (hd : 2 ≤ (memEvS (run.trace h)).length) :
    ∃ t0 t1, 0 < t0 ∧ t0 < t1 ∧
      (LStore false false a0 (stBytes 4 2) (ds 6) (ds 5), some t0) ∈ memEvS (run.trace h) ∧
      (∃ m, M[t0 - 1]? = some m ∧ m.pa = a0 ∧ m.data = stBytes 4 2) ∧
      ∃ m, M[t1 - 1]? = some m ∧ m.pa = a1 ∧ m.data = stBytes 4 1 := by
  obtain ⟨e0, e1, hev, ⟨t0, ht0, rfl⟩, ⟨⟨t1, _, rfl⟩, hlt⟩⟩ := q2_full hQ hd
  have h0 : (LStore false false a0 (stBytes 4 2) (ds 6) (ds 5), some t0) ∈ memEvS (run.trace h) := by
    rw [hev]; simp
  have h1 : (LStore false false a1 (stBytes 4 1) (ds 8) (ds 7), some t1) ∈ memEvS (run.trace h) := by
    rw [hev]; simp
  exact ⟨t0, t1, ht0, hlt, h0, st_msg hwf h0, st_msg hwf h1⟩

/-- **ROW 21′, `sail_w22F`: 2+2W+fence.w.ws is FORBIDDEN END TO END ON SAIL** (plan §1.7): in every valid run in which
both harts made their two memory entries, not both final values are 2; and no hart with text-faithful fetches reaches a
Sail error. Scope of the statement: M-mode programs (the boot pins); `NoErrF` assumes text-faithful fetches. -/
theorem sail_w22F : SailForbidden w22F O_w22F := by
  refine .intro w22F_noErrF fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := adeq_row hv RW22
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qWW (by decide) (by decide) ev hR
      | 1, hR => lowSt_qWW (by decide) (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWW w22F_wf M c hc (by decide) (r5 6) (r5 5) (r5 8) (r5 7) _ _ (pr := false) (sr := false)
          (xa := 0x80001000#64) (va := 2#64) (xb := 0x80002000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartWW w22F_wf M c hc (by decide) (r5 6) (r5 5) (r5 8) (r5 7) _ _ (pr := false) (sr := false)
          (xa := 0x80002000#64) (va := 2#64) (xb := 0x80001000#64) (vb := 1#64) rfl (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [O_w22F, doneL_trace] at hO
  obtain ⟨hd0, hd1, hfx, hfy⟩ := hO
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQ (k + 2)
  obtain ⟨t0x, t0y, h0x, h0xy, hin0x, ⟨m0x, hm0x, hpa0x, hd0x⟩, m0y, hm0y, hpa0y, hd0y⟩ :=
    w22_done hwf (hQ 0) hd0
  obtain ⟨t1y, t1x, h1y, h1yx, hin1y, ⟨m1y, hm1y, hpa1y, hd1y⟩, m1x, hm1x, hpa1x, hd1x⟩ :=
    w22_done hwf (hQ 1) hd1
  -- the final bytes at `x` and `y` are 2
  have hlx : lastByte w22F.img M lX = 2 := by
    have h := memVal_b0 (B := fun x : Nat => lastByte w22F.img M x) (a := 0x80001000) (n := 4) (by decide)
      (lastByte_lt _ _ _)
    rw [hfx] at h; exact h.symm
  have hly : lastByte w22F.img M lY = 2 := by
    have h := memVal_b0 (B := fun x : Nat => lastByte w22F.img M x) (a := 0x80002000) (n := 4) (by decide)
      (lastByte_lt _ _ _)
    rw [hfy] at h; exact h.symm
  -- the only message holding 2 at `x` is H0's first store, at `y` H1's first store
  have huniq : ∀ (a : Int) (h : Nat), (h = 0 ∧ a = lX ∨ h = 1 ∧ a = lY) → ∀ (t : Nat),
      (LStore false false a (stBytes 4 2) (ds 6) (ds 5), some t) ∈ memEvS (run.trace h) →
      ∀ (k : Nat) (m : PMsg), M[k]? = some m → (m.byteAt a).isSome = true →
        ((m.byteAt a).map BitVec.toNat).getD 0 = 2 → k = t - 1 := by
    intro a h ha t hin k m hm hc hv2
    obtain ⟨h', hh', e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
    match h', hh' with
    | 0, _ =>
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩
        · have := qWW_first (hQ 0) (by decide) he hin
          omega
        · obtain ⟨hpa, hd⟩ := lw_st hlw
          rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
      · rcases qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
        · rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
        · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hv2; cases hv2
    | 1, _ =>
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases qWW_writer (hQ 1) he het with rfl | ⟨rfl, _⟩ <;> obtain ⟨hpa, hd⟩ := lw_st hlw
        · rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
        · rw [byteAt_some_of hpa hd (v := 1) (by decide)] at hv2; cases hv2
      · rcases qWW_writer (hQ 1) he het with rfl | ⟨rfl, _⟩
        · have := qWW_first (hQ 1) (by decide) he hin
          omega
        · obtain ⟨hpa, hd⟩ := lw_st hlw
          rw [byteAt_none_of hpa hd (by decide)] at hc; cases hc
  have hx := last_order hlx (by rw [img_low _ rfl (by decide)]; decide) hm1x
    (by rw [PF.byteAt_pd hpa1x hd1x]; decide) (by rw [PF.byteAt_pd hpa1x hd1x]; decide)
    (huniq lX 0 (.inl ⟨rfl, rfl⟩) t0x hin0x)
  have hy := last_order hly (by rw [img_low _ rfl (by decide)]; decide) hm0y
    (by rw [PF.byteAt_pd hpa0y hd0y]; decide) (by rw [PF.byteAt_pd hpa0y hd0y]; decide)
    (huniq lY 1 (.inr ⟨rfl, rfl⟩) t1y hin1y)
  omega

end Weak.Prom.SailL
