/-
**CUSTODY** -- a client fupd against the state interpretation's started
counter, at any hart expression of the thread's generation, WITHOUT a step.
A port of Rocq `HartCustody.v` (sync K3-1, 9a27871b4).

The ghost commit of the durability work (`Xv6.LogGhostCommit`, a
`wpLoop cpu -∗ wpLoop cpu` rule run at an arbitrary point of a kernel proof)
needs `startAuth (genId + 1)` -- the started counter's AUTH, which only the
state interpretation holds -- together with, for `wpHart_crash_fupd`, the
crash invariant opened at `⊤`.  Neither needs the machine to MOVE.

THE ONE DESIGN POINT (Rocq's).  The client fupd runs at `⊤` on the state
interpretation BEFORE the step, and the SAME state interpretation is handed
on to the continuation, which takes the step it was going to take anyway.  No
instruction leaf changes.

DEVIATION (proof structure only).  Rocq splits live/dead inside one proof
and tails the dead case into the unfolded `wp_dead`.  Here the custody is
factored once (`wp_stateInterp_fupd`: any fupd that re-closes the state
interpretation may run before a step), and the case split is the fupd's
yield `P ∨ genDead genId` -- the dead arm tails into `wp_dead`.  The
certificate is `wpHartAt`'s own premise, so the lemmas take none.

THE SECOND OPENER OF `crashInv` (Rocq's comment): the DMA completion is the
first; `wpHart_crash_fupd` below is the second.

THE OVERLAY'S COPY (lane `mach-toy`, task C2b).  The main tree's file states
`wp_stateInterp_fupd` on Iris-Lean's weakest precondition and proves it by
unfolding it.  Here it is stated on Lantana's `lWP` and proved by Lantana's
custody of the state interpretation in a model update
(`Lantana.mupd_of_stateInterp`), which the weakest precondition absorbs
(`Lantana.mupd_lwp`).  `wpHart_startAuth_fupd` unfolds the overlay's
`wpHart` and `wpHartAt` in place of `wpHart` and `hartWP`, and the state
interpretation has the ledger as a third conjunct, which the hook frames.
The statements of `wpHart_startAuth_fupd` and `wpHart_crash_fupd` are the
main tree's, and the proof of `wpHart_crash_fupd` is unchanged.
-/
import MachCSL.Wp

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open LeanRV64D

/-! ## The generic custody -/

section unfold
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-- A fupd that re-closes the state interpretation runs before the step of
any expression that is not a value, and its yield goes to the
continuation. -/
theorem wp_stateInterp_fupd (i : Lantana.ThreadId) (e : Expr) (Φ : Val → IProp GF)
    (Q : IProp GF) :
    (∀ (g : GState) (es : List Obs) (tp : Lantana.ThreadPool Expr),
        Lantana.stateInterp g es tp ={⊤}=∗ Lantana.stateInterp g es tp ∗ Q) ⊢@{IProp GF}
      (Q -∗ lWP e @ i; ⊤ {{ Φ }}) -∗ lWP e @ i; ⊤ {{ Φ }} := by
  iintro Hhook Hk
  iapply Lantana.mupd_lwp
  iapply Lantana.mupd_wand $$ Hk
  iapply Lantana.mupd_of_stateInterp
  iintro %n %g %es %tp Hσ
  imod Hhook $$ %g %es %tp Hσ with ⟨Hσ, HQ⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  iapply Lantana.mupdBase_intro
  imod Hclose
  imodintro
  iframe Hσ HQ

end unfold

section custody
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **Rocq `wp_start_auth_fupd`**: at any hart expression of the ambient
generation, a client fupd at `⊤` runs against the state interpretation's
started authority, pinned at `genId + 1`, and yields `P` to the
continuation. -/
theorem wpHart_startAuth_fupd (cpu : CPU) (m : SailM Unit) (P : IProp GF) :
    (∀ n : Nat, ⌜n = genId (GF := GF) + 1⌝ -∗ startAuth n ={⊤}=∗
        startAuth n ∗ P) ⊢@{IProp GF}
      (P -∗ wpHart cpu m) -∗ wpHart cpu m := by
  iintro Hhook Hk
  iunfold wpHart
  iintro %c
  iunfold wpHartAt
  iintro #Hcert Hc #Hr Hb
  ihave #Hparts := genCert_parts $$ Hcert
  icases Hparts with ⟨Hborn, Hstarted, -⟩
  iapply wp_stateInterp_fupd (threadId (GF := GF)) (Expr.hart (genId (GF := GF)) cpu m) _
    iprop(P ∨ genDead (GF := GF) (genId (GF := GF))) $$ [Hhook]
  · iintro %g %es %tp Hσ
    rw [stateInterp_eq]
    icases Hσ with ⟨Hσ, Hobs, Hl⟩
    unfold powerInterp
    icases Hσ with ⟨Hgen, Hstart, Hrest⟩
    ihave %Hb' := genAuth_born _ _ $$ Hgen Hborn
    ihave %Hs' := startAuth_started _ _ $$ Hstart Hstarted
    by_cases hge : g.gen = genId (GF := GF)
    · have hsc : startCount g = genId (GF := GF) + 1 := by
        unfold startCount at Hs' ⊢
        cases h : g.pow <;> simp [h] at Hs' ⊢ <;> omega
      imod Hhook $$ %(startCount g) %hsc Hstart with ⟨Hstart, HP⟩
      imodintro
      iframe Hobs Hl Hgen Hstart Hrest
      ileft
      iexact HP
    · have hlt : genId (GF := GF) < g.gen := by omega
      ihave #Hdead := genAuth_get_dead _ _ hlt $$ Hgen
      imodintro
      iframe Hobs Hl Hgen Hstart Hrest
      iright
      iexact Hdead
  · iintro HQ
    icases HQ with (HP | #Hdead)
    · ihave Hw := Hk $$ HP
      iunfold wpHart at Hw
      ispecialize Hw $$ %c
      iunfold wpHartAt at Hw
      iapply Hw $$ Hcert Hc Hr Hb
    · iapply wp_dead $$ Hdead %(threadId (GF := GF)) %c %∅ Hc Hb

/-- **Rocq `wp_crash_fupd`**: custody with the crash invariant opened at `⊤`
inside it (the invariant's second opener). -/
theorem wpHart_crash_fupd (cpu : CPU) (m : SailM Unit) (P : IProp GF) :
    crashInv (GF := GF) ⊢@{IProp GF} £ 1 -∗
      (∀ n : Nat, ⌜n = genId (GF := GF) + 1⌝ -∗ startAuth n -∗
        MachFixedGS.crashPred (GF := GF) ={⊤ \ ↑crashN}=∗
        startAuth n ∗ ▷ MachFixedGS.crashPred (GF := GF) ∗ P) -∗
      (P -∗ wpHart cpu m) -∗ wpHart cpu m := by
  iintro #Hinv Hlcc Hhook Hk
  iapply wpHart_startAuth_fupd cpu m P $$ [Hhook Hlcc] Hk
  iintro %n %hn Hs
  unfold crashInv
  imod inv_acc (E := ⊤) (N := crashN) (P := MachFixedGS.crashPred (GF := GF))
    CoPset.subseteq_top $$ Hinv with ⟨Hc, Hclose⟩
  -- the crash invariant's body is the client's (not timeless): the credit strips its later,
  -- and the hook takes it unlatered (its output stays latered)
  imod lc_fupd_elim_later $$ Hlcc Hc with Hc
  imod Hhook $$ %n %hn Hs Hc with ⟨Hs, Hc, HP⟩
  imod Hclose $$ Hc
  imodintro
  iframe Hs HP

end custody

end MachCSL
