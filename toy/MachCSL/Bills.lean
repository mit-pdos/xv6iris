/-
MachCSL on Lantana: what a proof under a bill needs from the base.

A thread's *bill* is the set of obligations it pays one unit of fuel for at
each of its steps.  The thread holds half of a record of it (`billIs i B`), and
the ledger in the state interpretation holds the other half with the bill
itself (`MachCSL.Ledger`).  The rules of `MachCSL.Wp` and `MachCSL.WpDev` are
stated at the empty bill (`wpHart`, `wpDev`); a proof that owes obligations
works on `wpHartAt` or `wpDevAt` at its bill, after Lantana's ToyMach
(`Lantana/ToyMach/BaseLemmas.lean`, `docs/toymach.md` §6).

The ledger's operations are model updates for whoever holds a thread's half
of the record, at the caller's mask.  A model update has custody of the state
interpretation, at a state and a pool it does not know
(`Lantana.mupd_of_stateInterp`).  The record shows that the thread runs in the
pool and is not the power thread (`ledger_lookup`), and the entry is put back
by cases on what the thread runs.

* An obligation made under thread `j` joins `j`'s bill (`bill_obl_new`).  The
  entry of a hart or a device thread receives its fuel: `hartLarge` gives the
  rank of any program and, at a hart, the share of its fairness part (task
  M2b).  The caller gets a reserve `μ` of its choice.  So a thread can make an
  obligation under another thread's bill.
* A discharged obligation leaves the bill (`bill_erase_discharged`).

A thread changes its own bill in front of its weakest precondition, and the
uniform form gives the form at one thread and its counts.  Those lemmas are
beside the weakest preconditions: `wpHartAt_bill` and `wpHartAt_of_wpHart` in
`MachCSL.Wp`, `wpDevAt_bill` and `wpDevAt_of_wpDev` in `MachCSL.WpDev`.  This
file is below both, so that they can use its section for Lantana.

A thread never waits on its own fuel: it burns fuel at every step of its own
and waits only on witnesses.  A hart's step that does not land below is paid by
`hartLarge` of each obligation of the bill, which a proof holds as a reserve,
but a blocked retry, which the ledger pays from its witness of the hart's
progress assumption (task M2b).

Only the overlay has this file.
-/
import MachCSL.Resources

noncomputable section

/-! ## For Lantana

General lemmas that Lantana lacks.  Each says which file of Lantana it belongs
in. -/

namespace Lantana

section crashed

open Iris.ProgramLogic (Language)

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val]

/-- **A step that keeps the statuses.**  Thread `i` runs `e₁` in the pool `tp`
and steps to `e₂`, the state goes from `σ₁` to `σ₂`, and the step forks
`efs`.  If `e₂` has the status of `e₁`, every expression has the same status
in both states, and no forked thread is crashed after the step, then the step
keeps the crashed threads.  It belongs in
`Lantana/ProgramLogic/Configuration.lean`, beside `Cfg.crashed_eq_of_iff`. -/
theorem Cfg.crashed_set_append_eq {tp : ThreadPool Expr} {i : ThreadId} {e₁ e₂ : Expr}
    {σ₁ σ₂ : State} {efs : List Expr} (hi : tp[i]? = some e₁)
    (h₂ : Crash.crashed e₂ σ₂ ↔ Crash.crashed e₁ σ₁)
    (h : ∀ e : Expr, Crash.crashed e σ₂ ↔ Crash.crashed e σ₁)
    (hf : ∀ ef ∈ efs, ¬ Crash.crashed ef σ₂) :
    Cfg.Crashed (tp.set i e₂ ++ efs, σ₂) = Cfg.Crashed (tp, σ₁) := by
  have hlt : i < tp.length := (List.getElem?_eq_some_iff.mp hi).1
  refine Cfg.crashed_eq_of_iff fun j => ?_
  by_cases hj : j < tp.length
  · have hget : (tp.set i e₂ ++ efs)[j]? = (tp.set i e₂)[j]? :=
      List.getElem?_append_left (by rw [List.length_set]; exact hj)
    by_cases hij : i = j
    · subst hij
      constructor
      · rintro ⟨e, he, hc⟩
        change (tp.set i e₂ ++ efs)[i]? = some e at he
        rw [hget, List.getElem?_set_self hlt] at he
        cases he
        exact ⟨_, hi, h₂.1 hc⟩
      · rintro ⟨e, he, hc⟩
        change tp[i]? = some e at he
        rw [hi] at he
        cases he
        refine ⟨e₂, ?_, h₂.2 hc⟩
        change (tp.set i e₂ ++ efs)[i]? = some e₂
        rw [hget, List.getElem?_set_self hlt]
    · exact exists_congr fun e => by
        change (tp.set i e₂ ++ efs)[j]? = some e ∧ _ ↔ tp[j]? = some e ∧ _
        rw [hget, List.getElem?_set_ne hij]
        exact and_congr_right fun _ => h e
  · constructor
    · rintro ⟨e, he, hc⟩
      change (tp.set i e₂ ++ efs)[j]? = some e at he
      have hle : (tp.set i e₂).length ≤ j := by
        rw [List.length_set]
        exact Nat.le_of_not_lt hj
      rw [List.getElem?_append_right hle] at he
      exact absurd hc (hf e (List.mem_of_getElem? he))
    · intro hc
      exact absurd hc.lt_length hj

end crashed

end Lantana

namespace MachCSL

open Iris Iris.BI Iris.ProofMode
open Sail Sail.ArchSem LeanRV64D
open Lantana
open scoped Lantana.Measure

/-! ## The ledger's operations -/

section ledger
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-- **An obligation made under thread `j`**, at the layer `ℓ`, from `j`'s half
of the record of its bill and its children `K`, joins `j`'s bill; in the entry
of a hart or a device thread, with fuel at the rank of its program.  `μ` is the
caller's reserve. -/
theorem bill_obl_new {j : ThreadId} {B K : OblIds} {E : CoPset} (ℓ : Layer) (μ : Measure) :
    billIs j B ⊢@{IProp GF} thKids j K -∗ |={E}=>m ∃ k, ⌜k ∉ K⌝ ∗ billIs j (B.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗
      Obl.fuel k ℓ μ := by
  iintro Hb Hk
  iapply mupd_of_stateInterp
  iintro %n %σ %es %tp Hs
  rw [stateInterp_eq]
  icases Hs with ⟨Hp, Ho, Hl, Hg⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_insert hne $$ Hent with ⟨HB, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread j) K B ℓ (hartLarge + μ) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add k ℓ hartLarge μ).1 $$ Hf with ⟨Hf, Hr⟩
  imodintro
  imod Hback
  imod Hent $$ %k %ℓ HB Hf with Hent
  imod Hl $$ %e %(B.insert k) Hent with ⟨Hl, Hb⟩
  imodintro
  rw [List.set_eq_of_getElem? hj]
  isplitl [Hp Ho Hl Hg]
  · iframe Hp Ho Hl Hg
  iexists k
  iframe Hb Hk Hkk Ha Hw Hr
  ipureintro
  exact hk

/-- **A discharged obligation leaves the bill** of thread `j`, from `j`'s half
of the record of its bill. -/
theorem bill_erase_discharged {j : ThreadId} {B : OblIds} {k : OblId} {E : CoPset} :
    billIs j B ⊢@{IProp GF} Obl.discharged k -∗ |={E}=>m billIs j (B.erase k) := by
  iintro Hb Hd
  iapply mupd_of_stateInterp
  iintro %n %σ %es %tp Hs
  rw [stateInterp_eq]
  icases Hs with ⟨Hp, Ho, Hl, Hg⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_erase hne k $$ Hent with ⟨HB, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Th.carriers_erase_discharged_mupdBase n j B k $$ HB Hd with HB
  imodintro
  imod Hback
  imod Hl $$ %e %(B.erase k) [Hent HB] with ⟨Hl, Hb⟩
  · iapply Hent $$ HB
  imodintro
  rw [List.set_eq_of_getElem? hj]
  iframe Hb Hp Ho Hl Hg

end ledger

end MachCSL
