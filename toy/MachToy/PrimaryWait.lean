/-
MachToy: the primary's wait on the first UART's root (task M2e).

While a byte the primary has stored is not known sent, the primary's promises `sends j`, at
layer 1, are pending, and each lap of its loop costs a large unit of each per instruction.  The
lap is paid by the credit of an obligation witness of the root's current promise `pops b`, at
layer 0, whose package the primary fills from its promises' reserves.  This file proves that
wait once for any loop, given the loop's lap as a premise: the poll's (two instructions, with an
exit) and the halt's (one, with none).

* `wait_inner`: on one promise of the root, by induction on its witness's budget.  A credit pays
  the next lap; a discharged promise hands the lap back.
* `wait_outer`: on the root's promises in turn, by induction on the bundles of fuel left.  In
  front of each round the primary looks at the UART's invariant (`peek_front`): either the last
  pending byte is known sent, and a handler discharges the promises, or the primary sees the
  root's current promise, with its bound between `x` and the byte; it spends one bundle (the
  round's first lap and the witness's package) and waits on it.  When the promise is found
  discharged, the current bound has passed it (`seen_front`), so there are at most `jb + 1 - x`
  rounds.

Only the overlay has this file.
-/
import MachToy.PrimaryFront

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

/-- One round's fuel of a wait on a loop of `n` instructions, for each pending promise: the
round's first lap, and the witness's package of a lap per credit. -/
def bundle (n : Nat) : Measure := lapMeasure n + lapMeasure n * ▽

/-- `r` rounds' fuel. -/
def bundles (n : Nat) : Nat → Measure
  | 0 => 0
  | r + 1 => bundles n r + bundle n

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] [ToyHart]

/-- A layer of a witness is the layers of the witnesses `{k}`. -/
theorem layers_single (k : OblId) (ℓ : Layer) : Wit.layer (GF := GF) k ℓ ⊢ Wit.layers {k} := by
  unfold Wit.layers
  iintro #Hl
  iapply BigSepS.bigSepS_singleton.mpr
  iexists ℓ
  iexact Hl

variable (P : OblIds) (n : Nat) (cpu : CPU) (S X : IProp GF)
  (hlap : ∀ Rw : OblIds, S ∗ lapFuels P n ∗ Wit.layers Rw ∗
    ▷ ((S -∗ Wit.creds Rw -∗ wpLoopB P cpu) ∧ (X -∗ wpLoopB P cpu)) ⊢ wpLoopB P cpu)
include hlap

/-- **The wait on one promise `k` of the root**, at layer 0, with its witness's package of a lap
per credit and the first lap's fuel: by induction on the witness's budget `α`.  Each lap names
`k`; a credit pays the next lap.  The lap's exit goes to the first handler, a discharged `k` to
the second. -/
theorem wait_inner (k : OblId) (α : Fuel) :
    Wit.layer k 0 ∗ Wit.fuels k 0 α (lapPackage P 1 n) ∗ lapFuels P n ∗ S ∗
      ((X -∗ wpLoopB P cpu) ∧ (S -∗ Obl.discharged k -∗ wpLoopB P cpu)) ⊢ wpLoopB P cpu := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    iintro ⟨#Hl, Hfu, Hlap, HS, H⟩
    iapply hlap {k}
    iframe HS Hlap
    isplitl []
    · iapply layers_single k 0 $$ Hl
    inext
    isplit
    · iintro HS Hcr
      icases Wit.creds_singleton k $$ Hcr with (Hcr | #Hd)
      · iapply wpLoopB_bupd
        imod lap_refill k 0 α P 1 n $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, Hlap⟩
        imodintro
        iapply IH α₀ hlt
        iframe Hl Hfu Hlap HS H
      · icases H with ⟨-, H⟩
        iapply H $$ HS Hd
    · iintro HX
      icases H with ⟨H, -⟩
      iapply H $$ HX

variable (γ γp γs γl γb : GName) (jr : ThreadId) (n₀ jb : Nat) (hj : jb < n₀)
include hj

/-- **The wait on the root's promises in turn**, with `r` rounds of fuel for each pending
promise and the current bound at least `x`, where `jb + 1 ≤ r + x`.  In front of each round the
primary looks at the UART's invariant with its half of the counter at `n₀`, past the byte `jb`:
if byte `jb` is known sent, the second handler takes over; otherwise it waits on the root's
current promise (`wait_inner`), and passes to the next round when it is found discharged.  The
lap's exit goes to the first handler. -/
theorem wait_outer (r : Nat) :
    ∀ x : Nat, jb + 1 ≤ r + x →
      uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ⊢
        boundLb γb x -∗ MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n₀) -∗
        ([∗set] f ∈ P, Obl.fuel f 1 (bundles n r)) -∗ S -∗
        ((MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n₀) -∗ X -∗ wpLoopB P cpu) ∧
          (MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n₀) -∗
            (∃ w, ⌜jb < w⌝ ∗ sentLb γs w) -∗ S -∗ wpLoopB P cpu)) -∗
        wpLoopB P cpu := by
  induction r with
  | zero =>
    intro x hx
    iintro #Hinv #Hx Hc - HS H
    rw [wpLoopB_eq]
    iapply peek_front γ γp γs γl γb jr n₀ jb x hj
    iframe Hinv Hc Hx
    iintro Hc (Hsent | ⟨%ii, %k, %b, %⟨hxb, hbj⟩, -⟩)
    · icases H with ⟨-, H⟩
      rw [← wpLoopB_eq]
      iapply H $$ Hc Hsent HS
    · exfalso
      omega
  | succ r IHr =>
    intro x hx
    iintro #Hinv #Hx Hc Hf HS H
    rw [wpLoopB_eq]
    iapply peek_front γ γp γs γl γb jr n₀ jb x hj
    iframe Hinv Hc Hx
    iintro Hc (Hsent | ⟨%ii, %k, %b, %⟨hxb, hbj⟩, #Hl, #Hseen⟩)
    · icases H with ⟨-, H⟩
      rw [← wpLoopB_eq]
      iapply H $$ Hc Hsent HS
    · rw [← wpLoopB_eq]
      -- one bundle: the round's first lap and the witness's package
      unfold bundles bundle
      icases (Obl.fuel_add_set P 1 _ _).1 $$ Hf with ⟨Hf, Hb⟩
      icases (Obl.fuel_add_set P 1 _ _).1 $$ Hb with ⟨Hlap, Hpk⟩
      ihave Hlap := lapFuels_of_set P 1 n $$ Hlap
      icases Wit.fuels_init k 0 $$ Hl with ⟨%α, Hfu⟩
      iapply wpLoopB_bupd
      imod lapPackage_fill k 0 α P 1 n Ordinals.Ordinal.zero_lt_one $$ Hfu Hpk with Hfu
      imodintro
      iapply wait_inner P n cpu S X hlap k α
      iframe Hl Hfu Hlap HS
      isplit
      · iintro HX
        icases H with ⟨H, -⟩
        iapply H $$ Hc HX
      · iintro HS #Hd
        rw [wpLoopB_eq]
        iapply seen_front γ γp γs γl γb jr ii k b
        iframe Hinv Hseen Hd
        iintro ⟨%b', %hb', #Hb'⟩
        rw [← wpLoopB_eq]
        iapply IHr b' (by omega) $$ Hinv Hb' Hc Hf HS H

end toy

end MachToy
