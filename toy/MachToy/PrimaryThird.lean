/-
MachToy: the primary's third byte and its halt, under the bytes' promises (task M2e).

At `pcLiC` the poll has left with the durable fact.  The primary runs `li t2, 0x43`, makes its
promise `sends 2` in a model update in front of the store (`sends_new`), stores the third byte
through the store with the dead case (`wpIn_m_sb_dev_dead`, task M3h) and the UART invariant's
side (`primary_uartSide`), and halts.  In the halt's loop it waits on the root's promises
(`wait_outer` with the halt's lap) until byte 2 is known sent; then it discharges every pending
`sends` and halts at the empty bill.

The promises pending before the third byte are a set `P` with its discharge as a premise
(`DisP`): none, or `sends 0` and `sends 1` (`dis_two`).

Only the overlay has this file.
-/
import MachToy.PrimaryLoops

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] [ToyHart]

/-- The primary's records of its promise `k`, `sends j`, under its thread: the promise's record,
its children, none, and its persistent part. -/
def sendsRec (k : OblId) (j : Nat) : IProp GF :=
  iprop(promRec k (Tag.sends j) (.thread (threadId (GF := GF))) ∗ promKids (.obl k) ∅ ∗
    promPers k (Tag.sends j))

variable (γ γp γs γl γb : GName) (jr : ThreadId)

/-- The discharge of the pending promises `P` once more than one byte is known sent, as the
premise of the third byte: from the thread's record of its children, the weakest precondition
at the empty bill gives it at `P`. -/
def DisP (cpu : CPU) (P : OblIds) : IProp GF :=
  iprop(∀ (w : Nat) (K : OblIds), ⌜1 < w⌝ -∗ sentLb γs w -∗
    promKids (.thread (threadId (GF := GF))) K -∗ wpLoopB ∅ cpu -∗ wpLoopB P cpu)

/-- Nothing to discharge at the empty bill. -/
theorem dis_none (cpu : CPU) : ⊢ DisP (GF := GF) γs cpu ∅ := by
  unfold DisP
  iintro %w %K %_ - - H
  iexact H

theorem erase_insert_of_not_mem {k : OblId} {P : OblIds} (h : k ∉ P) : (P.insert k).erase k = P :=
  Std.ExtTreeSet.ext_mem fun x => by
    rw [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
    have hc : compare k x = .eq ↔ k = x := Std.LawfulEqCmp.compare_eq_iff_eq
    constructor
    · rintro ⟨hx, h' | h'⟩
      · exact absurd h' hx
      · exact h'
    · intro hx
      exact ⟨fun he => h (hc.mp he ▸ hx), .inr hx⟩

/-- **The discharge of `sends 0` and `sends 1`.** -/
theorem dis_two (cpu : CPU) (ka kb : OblId) (hab : ka ≠ kb) :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗ sendsRec ka 0 ∗
      sendsRec kb 1 ⊢ DisP γs cpu (({kb} : OblIds).insert ka) := by
  unfold DisP sendsRec
  iintro ⟨#Hinv, ⟨Ha, Hak, Hap⟩, ⟨Hb, Hbk, Hbp⟩⟩ %w %K %hw #Hsl HK Hwp
  rw [wpLoopB_eq (({kb} : OblIds).insert ka)]
  iapply sends_discharge γ γp γs γl γb jr ka 0 K w (by omega)
  iframe Hinv Hsl Ha Hak HK Hap
  iintro HK
  rw [erase_insert_of_not_mem (by simp; exact fun h => hab h.symm)]
  iapply sends_discharge γ γp γs γl γb jr kb 1 (K.erase ka) w hw
  iframe Hinv Hsl Hb Hbk HK Hbp
  iintro -
  rw [OblIds.erase_singleton, ← wpLoopB_eq]
  iexact Hwp

end toy

end MachToy
