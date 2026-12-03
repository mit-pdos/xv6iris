/-
Weak/Prom: **completeness S3a — machine v2's post-state functions, byte by byte** (Machine.lean §4–§6).

The simulation (Weak/Prom/CmpSim.lean) needs, for the labels a litmus hart of S3a emits, what each post-state
function does to each field: a load's byte fold `loadBytes` over answers with ONE timestamp (NA-6: every byte of a
single-size load comes from the same store), the store's `storeBytes`, and the answer-free labels' effect `afEff`
(register write, instruction boundary, fence, control, FENCE.I), with `afEff_step` (each is a `memStep`).
MOVED (plan of record rev 2, series U, lane C1), names unchanged, to the generic completeness kernel Weak/Prom/CplRun.lean:
the byte runs, the byte folds, `afOk`/`afEff`/`afEff_step`/`afOk_noLoad`.  What remains here is the `litStep`
glue (`solo_af`, `solo_go1`) and `machRow_af`/`machRow_append`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CmpSym
import Weak.Prom.CoreFwd
import Weak.Prom.CplRun

namespace Weak.Prom.Cmp

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Mach Weak.Prom.Mach.Cert
open Weak.Prom.Ref (Instr)
open PLabel

/-- A run of answer-free labels from the queue. -/
theorem solo_af (img : Image) (M : List PMsg) (i : Nat) :
    ∀ (labs : List PLabel) (lp : LP) (ws : PState) (prom : GSet Nat), (∀ l ∈ labs, afOk l = true) →
      lp.q = labs → soloSteps litStep img M i (lp, ws, prom) (labs.map (fun l => (l, none)))
        ({ lp with q := [] }, labs.foldl afEff ws, prom)
  | [], lp, ws, prom, _, hq => by
    have : ({ lp with q := [] } : LP) = lp := by cases lp; simp only at hq; subst hq; rfl
    rw [this]; exact .refl _
  | l :: rest, lp, ws, prom, hok, hq => by
    have hstep : litStep lp () l { lp with q := rest } () := by
      show litNext lp l = some { lp with q := rest }
      simp [litNext, hq]
    have ih := solo_af img M i rest { lp with q := rest } (afEff ws l) prom
      (fun l' hl' => hok l' (List.mem_cons_of_mem _ hl')) rfl
    exact .step _ l none _ _ _ _ _ hstep (afEff_step img M i prom ws l (hok l (List.mem_cons_self ..))) ih

/-- An instruction whose labels are all answer-free (MachCert.lean `go1`). -/
theorem solo_go1 (img : Image) (M : List PMsg) (i : Nat) (lp : LP) (ws : PState) (prom : GSet Nat)
    (ins : Instr) (regs' : List Nat) (pc' : Nat) (l0 : PLabel) (rest : List PLabel)
    (hq : lp.q = []) (hi : lp.prog[lp.pc]? = some ins)
    (hn : instrNext lp.prog.length lp ins l0 = go1 lp regs' pc' (l0 :: rest) l0)
    (hok : ∀ l ∈ l0 :: rest, afOk l = true) :
    soloSteps litStep img M i (lp, ws, prom) ((l0 :: rest).map (fun l => (l, none)))
      ({ lp with regs := regs', pc := pc', q := [] }, (l0 :: rest).foldl afEff ws, prom) := by
  have hstep : litStep lp () l0 { lp with regs := regs', pc := pc', q := rest } () := by
    show litNext lp l0 = some _
    simp only [litNext, hq, hi]
    rw [hn]
    simp [go1]
  have ih := solo_af img M i rest { lp with regs := regs', pc := pc', q := rest } (afEff ws l0) prom
    (fun l' hl' => hok l' (List.mem_cons_of_mem _ hl')) rfl
  exact .step _ l0 none _ _ _ _ _ hstep (afEff_step img M i prom ws l0 (hok l0 (List.mem_cons_self ..))) ih

theorem machRow_af (labs : List PLabel) (h : ∀ l ∈ labs, afOk l = true) :
    machRow (labs.map (fun l => (l, (none : Option Nat)))) = [] := by
  induction labs with
  | nil => rfl
  | cons l rest ih =>
    have hl := afOk_noLoad (h l (List.mem_cons_self ..))
    have ih' := ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    unfold machRow PF.loadsOf at ih' ⊢
    simp only [List.map_cons, List.filterMap_cons, hl]
    exact ih'

theorem machRow_append (τ τ' : PF.Trace) : machRow (τ ++ τ') = machRow τ ++ machRow τ' := by
  simp [machRow, PF.loadsOf, List.filterMap_append]

end Weak.Prom.Cmp
