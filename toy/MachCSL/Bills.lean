/-
MachCSL on Lantana: what a proof under a bill needs from the base.

A thread's *bill* is the set of obligations it pays one unit of fuel for at
each of its steps.  The thread holds half of a record of it (`billIs i B`), and
the ledger in the state interpretation holds the other half with the bill
itself (`MachCSL.Ledger`).  The rules of `MachCSL.Wp` are stated at the empty
bill (`wpHart`); a proof that owes obligations works on `wpHartAt` at its
bill, after Lantana's ToyMach (`Lantana/ToyMach/BaseLemmas.lean`,
`docs/toymach.md` §6).

The ledger's operations are model updates for whoever holds a thread's half
of the record, at the caller's mask.  A model update has custody of the state
interpretation, at a state and a pool it does not know
(`Lantana.mupd_of_stateInterp`).  The record shows that the thread runs in the
pool and is not the power thread (`ledger_lookup`), and the entry is put back
by cases on what the thread runs.

* An obligation made under thread `j` joins `j`'s bill (`bill_obl_new`).  The
  entry of a hart or a device thread receives its fuel: a large unit gives the
  rank of any program.  The caller gets a reserve `μ` of its choice.  So a
  thread can make an obligation under another thread's bill.
* A discharged obligation leaves the bill (`bill_erase_discharged`).
* A hart changes its own bill in front of its weakest precondition
  (`wpHartAt_bill`).
* The uniform form gives the form at one thread and its counts
  (`wpHartAt_of_wpHart`).

A thread never waits on its own fuel: it burns fuel at every step of its own
and waits only on witnesses.  A step that does not land below is paid by a
large unit of each obligation of the bill, which a proof holds as a reserve.

Only the overlay has this file.
-/
import MachCSL.Wp

noncomputable section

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
  icases Hs with ⟨Hp, Ho, Hl⟩
  ihave %⟨e, hj, hne⟩ := ledger_lookup $$ Hl Hb
  icases ledger_acc hj $$ Hl Hb with ⟨Hent, Hl⟩
  icases ledgerEntry_insert hne $$ Hent with ⟨HB, Hent⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread j) K B ℓ (ℵ + μ) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add k ℓ ℵ μ).1 $$ Hf with ⟨Hf, Hr⟩
  imodintro
  imod Hback
  imod Hent $$ %k %ℓ HB Hf with Hent
  imod Hl $$ %e %(B.insert k) Hent with ⟨Hl, Hb⟩
  imodintro
  rw [List.set_eq_of_getElem? hj]
  isplitl [Hp Ho Hl]
  · iframe Hp Ho Hl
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
  icases Hs with ⟨Hp, Ho, Hl⟩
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
  iframe Hb Hp Ho Hl

end ledger

/-! ## A hart's bill in front of its weakest precondition -/

section hart
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- A hart's weakest precondition at every thread id and every counts holds
at any of them, at the empty bill. -/
theorem wpHartAt_of_wpHart {cpu : CPU} {m : SailM Unit} (i : ThreadId)
    (c : Fairness.Idx → Nat) : wpHart cpu m ⊢@{IProp GF} wpHartAt i c ∅ cpu m := by
  iintro Hw
  iunfold wpHart at Hw
  iapply Hw

/-- **A hart changes its bill** in front of its weakest precondition, with its
half of the record of the bill, in a model update. -/
theorem wpHartAt_bill {i : ThreadId} {c : Fairness.Idx → Nat} {B : OblIds} {cpu : CPU}
    {m : SailM Unit} :
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpHartAt i c B' cpu m) ⊢@{IProp GF}
      wpHartAt i c B cpu m := by
  iintro H
  iunfold wpHartAt
  iintro #Hcert Hc Hb
  iapply mupd_lwp
  ispecialize H $$ Hb
  iapply mupd_wand $$ [Hc] H
  iintro ⟨%B', Hb, Hwp⟩
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hcert Hc Hb

end hart

end MachCSL
