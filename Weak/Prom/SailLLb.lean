/-
Weak/Prom: **THE LB ROWS over Sail, through the one base logic: `sail_lbdd`, `sail_oota42`, `sail_lbCtrls`**
(plan of record rev 2 §1.7, §2 lane D1a; `sail_lbdd` was S-2 P4's, the template Mini's `mini_lit_lbdd`, on the jj
bookmark `weak-archive`; the machine-level argument is the deleted CoreLitBase `lb_side`/CoreLit `lit_lbdd`,
`lit_oota42`, `lit_lbCtrls`, U-base `uvsxwtovlovs`).

Each row is `sail_<row> : Prog.SailForbidden Prog.Lit.<prog> O_<row>` (SRow.lean): over every valid run of machine
v2 over the Sail emission of the program, the outcome does not hold of the label streams; and no hart havocs.
* The programs (SLitmus.lean; the model's own instructions, encoded by `enc`, `x = locX`, `y = locY` physical RAM):
  `Prog.Lit.lbdd` — `lw x5,0(x6); sw x5,0(x8); j .` on both harts, `x6`/`x8` = `x`/`y` and swapped;
  `Prog.Lit.lbCtrls` — `lw x5,0(x6); bne x5,x0,+4; sw x7,0(x8); j .`, the same addresses, `x7 = 1`.
* Every hart proves `qLD` (SailLRowKit: a load, then a store above EVERY byte's source of the load) through the
  generic harts `hartLD` (the data dependency) and `hartLC` (the control dependency) of SailLHart.lean.
* `lb_verdict`: `adeq_row` (`sail_adequacy_textF`, `noCmo`, the exports), then the generalised `lb_core` (any
  non-zero values): a non-zero byte's source is the other hart's store, `s₀ = ts₁ > s₁ = ts₀ > s₀`.
  `sail_lbdd` (both loads 1) and `sail_oota42` (both loads 42; over `Prog.Lit.lbdd`) are its two instances.
* The `NoErrF` halves: the straight-line covers (SailKCoverL.lean `noErrF_lines`, bases `x6`, `x8` pinned).
* `sail_lbdd_run`: the previous statement of `sail_lbdd` (over `run.obsLoad`), a corollary.
Scope (decisions Q2), for every verdict here: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLHart

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Dsrc)
open Weak.Prom
open Weak.Prom.SailL.Hart (hartLD hartLC adeq_row lowSt_qLD lowSt_nil img_low)
open Weak.Prom.SailL.RowF (lX lY ds kaX kaY)
open Weak.Prom.PF (Trace qLD q0 PFRun PFRun.trace PFRun.obsLoad validRun_img byteAt_off)
open Weak.Prom.SailK.LineCov (noErrF_lines)
open Weak.Prom.Prog (SProg codeBase file_gpr start_get obsL SailForbidden EraseInv)
open Weak.Prom.Prog.Lit (lbdd lbdd_wf lbCtrls lbCtrls_wf)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode

/-! ## 1. The outcomes -/

/-- **`O_lbdd`** (plan §1.7): both harts' first loads return 1. -/
def O_lbdd (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

/-- **`O_oota42`** (plan §1.7, over `Prog.Lit.lbdd`): both harts' first loads return 42 (out of thin air). -/
def O_oota42 (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 42 ∧ obsL (T 1) 0 = some 42

/-- **`O_lbCtrls`** (plan §1.7): both harts' first loads return 1. -/
def O_lbCtrls (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

theorem lbdd_eraseInv : EraseInv O_lbdd := EraseInv.of_self fun T B => by simp [O_lbdd]
theorem oota42_eraseInv : EraseInv O_oota42 := EraseInv.of_self fun T B => by simp [O_oota42]
theorem lbCtrls_eraseInv : EraseInv O_lbCtrls := EraseInv.of_self fun T B => by simp [O_lbCtrls]

/-! ## 2. No error -/

/-- `lbdd` has no error (straight-line covers; bases `x6`, `x8`). -/
theorem lbdd_noErrF : Prog.NoErrF lbdd :=
  noErrF_lines lbdd_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- `lbCtrls` has no error (straight-line covers; bases `x6`, `x8`; the branch to the next instruction). -/
theorem lbCtrls_noErrF : Prog.NoErrF lbCtrls :=
  noErrF_lines lbCtrls_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-! ## 3. The LB verdict -/

/-- Ψ of an LB row: `ld x; st y` (hart 0), `ld y; st x` (hart 1), each store above every byte's source of the load;
the stores' data sources `vs`; nothing else. -/
def RLB (M : List PMsg) (vs : List Dsrc) : Nat → Trace → Prop
  | 0 => qLD M lX lY 4 (ds 6) (ds 8) vs
  | 1 => qLD M lY lX 4 (ds 6) (ds 8) vs
  | _ => q0

/-- **THE LB VERDICT** of a two-hart program with no initial bytes whose harts prove `RLB` (CoreLitBase `lb_side`
twice, through `lb_core`): not both first loads return non-zero values. -/
theorem lb_verdict {Pg : SProg} (hm : Pg.mem = []) {vs : List Dsrc} {d0 : DevStates} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun pstepV2 Pg.img d0 Pg.start M run)
    (hwp : ∀ (h : Nat) (s : HState), Pg.start[h]? = some s → ∀ [InvGS_gen HasLC.hasLC sailGF],
      ⊢@{IProp sailGF} wp Pg.img M h (ΨR Pg.txt (RLB M vs h)) s)
    {va vb : Nat} (hva : va ≠ 0) (hvb : vb ≠ 0) :
    ¬ (run.obsLoad 0 0 = some va ∧ run.obsLoad 1 0 = some vb) := by
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeq_row hv (RLB M vs)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowSt_qLD (by decide) ev hR
      | 1, hR => lowSt_qLD (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact lowSt_nil) hwp
  have himg := validRun_img hv.1
  have h0 : ∀ (a : Int), a = lX ∨ a = lY → ∀ j : Nat, j < 4 → run.cfg.pcImg (a + j) = some 0 := by
    intro a ha j hj
    rw [himg]
    exact img_low _ hm (by rcases ha with rfl | rfl <;> simp only [codeBase, lX, lY] <;> omega)
  have hoff : ∀ (a b : Int), (a = lX ∧ b = lY ∨ a = lY ∧ b = lX) → ∀ m : PMsg, m.pa = b → m.data.length = 4 →
      ∀ j : Nat, j < 4 → m.byteAt (a + j) = none := by
    intro a b hab m hpa hd j hj
    refine byteAt_off hpa ?_
    rw [hd]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [lX, lY] <;> omega
  exact lb_core hpart hwf hnc (a := 0) (b := 1) (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (hoff _ _ (.inl ⟨rfl, rfl⟩))
    (hoff _ _ (.inr ⟨rfl, rfl⟩)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) hva hvb

/-! ## 4. LB+data+data (row 2) and OOTA (42) -/

/-- **LB+data+data for any non-zero values**: over every valid run of `Prog.Lit.lbdd`, not both first loads return
non-zero values (`hartLD` on both harts, `lb_verdict`). -/
theorem lbdd_nz {va vb : Nat} (hva : va ≠ 0) (hvb : vb ≠ 0) {d0 : DevStates} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun pstepV2 lbdd.img d0 lbdd.start M run) :
    ¬ (run.obsLoad 0 0 = some va ∧ run.obsLoad 1 0 = some vb) :=
  lb_verdict (vs := ds 5) rfl hv (fun h s hs _ => by
    obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
    match h, hlt, hc with
    | 0, _, hc =>
      exact hartLD lbdd_wf M c hc (by decide) (r5 5) (r5 6) (r5 8) (xa := 0x80001000#64) (xb := 0x80002000#64)
        rfl (by decide) (by decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
    | 1, _, hc =>
      exact hartLD lbdd_wf M c hc (by decide) (r5 5) (r5 6) (r5 8) (xa := 0x80002000#64) (xb := 0x80001000#64)
        rfl (by decide) (by decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
    | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)) hva hvb

/-- **ROW 2, `sail_lbdd`** (VETTED as S-2 P4's verdict; plan of record rev 2 §1.7 `O_lbdd`, lane D1a): LB+data+data
is FORBIDDEN END TO END ON SAIL, through the one base logic: over every initial device fabric, every final memory
and every valid run of machine v2 over the real Sail emission of `Prog.Lit.lbdd`, not both harts' first loads
return 1; and no hart havocs (`NoErrF`).  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no
devices/CMOs. -/
theorem sail_lbdd : SailForbidden lbdd O_lbdd :=
  ⟨fun _ _ _ hv hO => lbdd_nz (va := 1) (vb := 1) (by decide) (by decide) hv
    (by simpa only [O_lbdd, ← Prog.obsLoad_obsL] using hO),
    lbdd_noErrF⟩

/-- **ROW 2′, `sail_oota42`** (plan §1.7 `O_oota42`, over `Prog.Lit.lbdd`: a corollary of the generalised
`lb_core`): no value comes out of thin air: over every valid run of machine v2 over the Sail emission of
`Prog.Lit.lbdd`, not both first loads return 42; and no hart havocs.  Scope: no FENCE.I, fetch-image-only,
single-size (NA-6), no devices/CMOs. -/
theorem sail_oota42 : SailForbidden lbdd O_oota42 :=
  ⟨fun _ _ _ hv hO => lbdd_nz (va := 42) (vb := 42) (by decide) (by decide) hv
    (by simpa only [O_oota42, ← Prog.obsLoad_obsL] using hO),
    lbdd_noErrF⟩

/-- **`sail_lbdd`'s previous statement** (S-2 P4, over `run.obsLoad`), a corollary of `sail_lbdd`: over every valid
run of `Prog.Lit.lbdd`, not both harts' first loads return 1.  Scope: no FENCE.I, fetch-image-only, single-size
(NA-6), no devices/CMOs. -/
theorem sail_lbdd_run : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 lbdd.img d0 lbdd.start M run →
    ¬ (run.obsLoad 0 0 = some 1 ∧ run.obsLoad 1 0 = some 1) := fun _ _ _ hv hO =>
  sail_lbdd.valid hv (by simpa only [O_lbdd, ← Prog.obsLoad_obsL] using hO)

/-! ## 5. LB+ctrls (row 4) -/

/-- **ROW 4, `sail_lbCtrls`: LB+ctrls is FORBIDDEN END TO END ON SAIL** (plan §1.7 `O_lbCtrls`), through the one
base logic: each hart's store is control dependent on its load (`bne x5,x0,+4` to the next instruction either way:
the branch's `LCtrl` raises the capture view, rule 11), so over every valid run of machine v2 over the Sail emission
of `Prog.Lit.lbCtrls` not both first loads return 1; and no hart havocs.  Scope: no FENCE.I, fetch-image-only,
single-size (NA-6), no devices/CMOs. -/
theorem sail_lbCtrls : SailForbidden lbCtrls O_lbCtrls := by
  refine ⟨fun d0 M run hv hO => ?_, lbCtrls_noErrF⟩
  refine lb_verdict (vs := ds 7) (va := 1) (vb := 1) rfl hv (fun h s hs _ => ?_) (by decide) (by decide)
    (by simpa only [O_lbCtrls, ← Prog.obsLoad_obsL] using hO)
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hartLC lbCtrls_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) (xa := 0x80001000#64)
      (xb := 0x80002000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide) (by rw [file_gpr, hc]; decide)
      (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
  | 1, _, hc =>
    exact hartLC lbCtrls_wf M c hc (by decide) (r5 5) (r5 6) (r5 7) (r5 8) (xa := 0x80002000#64)
      (xb := 0x80001000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide) (by rw [file_gpr, hc]; decide)
      (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_lbdd
