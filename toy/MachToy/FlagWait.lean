/-
MachToy: a secondary's load of the flag with a wait on the store's visibility (lane `mach-toy`,
task M2c).

Once the primary has stored the flag, the store has a position `t` of the store order, which the
persistent record `flagRec γ t` names.  A secondary that knows the record waits for the store to
become visible to it.  It holds a fairness witness `kw` of the visibility assumption
`fresh threadId t flagAddr`, for the flag's first byte, allocated at the count `e`.  Each lap of
its spin is the load at `pcSpin`, `flag_spin_wait`, and the branch at `pcSpinBr`.  The load
either reads 1, and the hart's floors of the flag's bytes are then at or past `t`; or it reads 0,
and the witness has a credit, which pays the next lap, or the assumption was granted before this
load (the stale grant, which the floor receipts of a later base task remove).  The branch takes
the hart back to `pcSpin` on 0, and past the spin on 1.  `flag_lap_wait` is the lap.

`flag_wait_phase2` is the secondary's second phase made of laps, by induction on the budget of
the witness's induction package, as Lantana's `spin_wait_inv`.  It ends past the spin, or at a
refused load that finds the witness stale, which its caller handles.  Floor receipts kept by the
base will remove that case.  The witness can be allocated at a bill, in front of the hart's next
step, at a count the proof does not learn (`wpLoopB_fresh_wit`).

The rule is `wpIn_m_ld_wait` (`MachCSL/WpAt.lean`), at any bill; the accessor is the flag's
`flag_readAUv` with the store's position known.
-/
import MachToy.Flag
import MachCSL.WpAt

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- What a secondary's load of the flag with a wait learns, with the store recorded at `t`: it
read 1 and the hart's floors of the flag's bytes are at or past `t`; or it read 0 and the witness
`kw` of `fresh threadId t flagAddr`, allocated at the count `e`, has a credit, or the assumption
was granted before this load. -/
def flagWaitOut (cpu : CPU) (t : Nat) (e : Nat) (kw : FairWitId) (w : BitVec 64) : IProp GF :=
  iprop((⌜w = 1⌝ ∗ floorLbs cpu flagAddr 8 t) ∨
    (⌜w = 0⌝ ∗
      (Fair.cred kw 1 ∨ Fair.granted (.fresh (threadId (GF := GF)) t flagAddr) (e + 1))))

/-- The flag's first byte is a byte of the flag. -/
theorem flagAddr_byte0 : ∃ j, j < 8 ∧ flagAddr = flagAddr + BitVec.ofNat 64 j :=
  ⟨0, by decide, by simp⟩

/-- **The step at `pcSpin` with a wait**, `ld t2, 0(t1)` by a secondary at the bill `B`, once the
store is recorded at `t`: the load names the fairness witness `kw` of `fresh threadId t flagAddr`,
allocated at the count `e`.  It reads `w` into `t2`, and the continuation, at `pcSpinBr`, learns
`flagWaitOut`: `w = 1` and the floors at or past `t`, or `w = 0` and the credit or the stale
grant.  It costs one large unit of each obligation of `B`. -/
theorem flag_spin_wait [CurCtx] (γ : GName) (B : OblIds) (cpu : CPU) (hcpu : cpu ≠ flagPrimary)
    (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (v : BitVec 64) (K : Nat)
    (t e : Nat) (kw : FairWitId) :
    toyText (GF := GF) ∗ flagInv γ ∗ flagRec γ t ∗
    Fair.wit kw (.fresh (threadId (GF := GF)) t flagAddr) e ∗
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSpin ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ viewLb cpu K ∗
    ▷ (∀ w : BitVec 64, mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpinBr -∗
        ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) w -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
        flagWaitOut cpu t e kw w -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  have hl := wpIn_m_ld_wait (GF := GF) B cpu dq c hok pcSpin 0#12 7#5 6#5 (by decide) (by decide)
    v flagAddr flagAddr (by decide) flagAddr_inRam flagAddr_aligned K [] (flagSeen γ (some t))
    t flagAddr flagAddr_byte0 e kw
  rw [show pcSpin + instrLen false = pcSpinBr by decide] at hl
  iintro ⟨#Htx, #Hinv, #Hs, #Hw, Hf, #Hrp, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HΦ⟩
  iapply hl
  iframe Hw Hf Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
  isplitl []
  · unfold flagRec
    icases Hs with ⟨-, #Ht⟩
    iexact Ht
  isplitl []
  · iapply (text_instr (GF := GF) pcSpin _ (by rfl)) $$ Htx
  isplitl []
  · iapply flag_readAUv γ cpu hcpu K (some t)
    iframe Hinv
    unfold flagKnown
    iexact Hs
  inext
  iintro %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HSeen Hfl Hout
  iapply HΦ $$ %w HmConf Hclock Hpc Htok Hrd Hrs1
  iunfold flagSeen at HSeen
  icases HSeen with ⟨-, %hknown, Hrec⟩
  iunfold waitOut at Hout
  unfold flagWaitOut
  icases Hout with (%htt | ⟨%hlt, Hcr⟩)
  · -- granted: the view is at or past the store, so the load read 1
    ileft
    isplitr
    · ipureintro
      exact hknown t rfl htt
    · iapply floorLbs_le cpu flagAddr 8 tvn t htt $$ Hfl
  · -- refused: the view is before the store, so the load read 0
    icases Hrec with (%hw0 | ⟨%t', #Hs', %ht'⟩)
    · iright
      iframe Hcr
      ipureintro
      exact hw0
    · ihave %heq := flagRec_agree γ t t' $$ [Hs Hs']
      · iframe Hs Hs'
      exact absurd (heq ▸ ht') (Nat.not_le_of_lt hlt)

/-- **A lap of the secondary's wait** at the bill `B`, once the store is recorded at `t`: the load
with a wait at `pcSpin` (`flag_spin_wait`) and `beqz t2, spin` at `pcSpinBr`, at two large units
of each obligation of `B`.  If the load read 0, the hart is back at `pcSpin` with the witness's
credit or the stale grant; if it read 1, it is past the spin, at `pcPastSpin`, with its floors of
the flag at or past `t`.  The secondary's second phase is this lemma, lap after lap. -/
theorem flag_lap_wait [CurCtx] (γ : GName) (B : OblIds) (cpu : CPU) (hcpu : cpu ≠ flagPrimary)
    (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (v : BitVec 64) (K : Nat)
    (t e : Nat) (kw : FairWitId) :
    toyText (GF := GF) ∗ flagInv γ ∗ flagRec γ t ∗
    Fair.wit kw (.fresh (threadId (GF := GF)) t flagAddr) e ∗
    Obl.fuels B ℵ ∗ Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcSpin ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ viewLb cpu K ∗
    ▷ ▷ ((mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 0 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          (Fair.cred kw 1 ∨ Fair.granted (.fresh (threadId (GF := GF)) t flagAddr) (e + 1)) -∗
          wpLoopB B cpu) ∧
        (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcPastSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 1 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          floorLbs cpu flagAddr 8 t -∗ wpLoopB B cpu))
    ⊢ wpLoopB B cpu := by
  have eb := wpIn_m_branchz_obl (GF := GF) B cpu ∅ dq c hok pcSpinBr 0x1FFC#13 7#5 (by decide)
    bop.BEQ
  iintro ⟨#Htx, #Hinv, #Hs, #Hw, Hf1, Hf2, #Hrp, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HΦ⟩
  iapply flag_spin_wait γ B cpu hcpu dq c hok v K t e kw
  iframe Htx Hinv Hs Hw Hf1 Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
  inext
  iintro %w HmConf Hclock Hpc Htok Hrd Hrs1 Hout
  -- 80000010: beqz t2, spin
  have eb' := eb w
  rw [ite_beq, show pcSpinBr + BitVec.signExtend 64 0x1FFC#13 = pcSpin by decide,
    show pcSpinBr + instrLen false = pcPastSpin by decide] at eb'
  iapply eb'
  iframe Hf2 Hrp HmConf Hclock Hpc Htok Hrd
  isplitl []
  · iapply Wit.layers_empty
  isplitl []
  · iapply (text_instr (GF := GF) pcSpinBr _ (by rfl)) $$ Htx
  inext
  iintro HmConf Hclock Hpc Htok Hrd -
  iunfold flagWaitOut at Hout
  icases Hout with (⟨%hw, #Hfl⟩ | ⟨%hw, Hcr⟩)
  · -- read 1: past the spin
    subst hw
    ihave Hpc := pcIs_neg cpu _ _ _ (by decide) $$ Hpc
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrd Hrs1 Hfl
  · -- read 0: round again
    subst hw
    ihave Hpc := pcIs_pos cpu _ _ _ rfl $$ Hpc
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HmConf Hclock Hpc Htok Hrd Hrs1 Hcr

/-- A ghost update before the loop at a bill. -/
theorem wpLoopB_bupd (B : OblIds) (cpu : CPU) :
    (|==> wpLoopB (GF := GF) B cpu) ⊢ wpLoopB B cpu := by
  unfold wpLoopB wpLoopIn wpHartIn wpHartAt
  iintro H %c #Hcert Hc Hb
  iapply fupd_lwp
  imod H
  imodintro
  iapply H $$ %c Hcert Hc Hb

/-- A model update before the loop at a bill. -/
theorem wpLoopB_mupd (B : OblIds) (cpu : CPU) :
    (|={⊤}=>m wpLoopB (GF := GF) B cpu) ⊢ wpLoopB B cpu := by
  unfold wpLoopB wpLoopIn wpHartIn wpHartAt
  iintro H %c #Hcert Hc Hb
  iapply mupd_lwp
  imod H
  imodintro
  iapply H $$ %c Hcert Hc Hb

/-- **A fairness witness of the visibility of a store, allocated at a bill**: in front of the
hart's next step, at a count `e` the proof does not learn.  No exact counts are needed. -/
theorem wpLoopB_fresh_wit (B : OblIds) (cpu : CPU) (t : Nat) (a : PAddr) :
    (∀ (kw : FairWitId) (e : Nat),
        Fair.wit (GF := GF) kw (Fairness.Idx.fresh (threadId (GF := GF)) t a) e -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro H
  iapply wpLoopB_mupd
  imod Fair.granted_zero (GF := GF) (Fairness.Idx.fresh (threadId (GF := GF)) t a) with #Hg
  imod Fair.wit_alloc ⊤ _ 0 $$ Hg with ⟨%kw, %e, -, #Hw⟩
  imodintro
  iapply H $$ %kw %e Hw

/-- **The secondary's second phase, up to the stale grant**, at the bill `B`, once the store is
recorded at `t`.  The secondary at `pcSpin` holds a fairness witness `kw` of
`fresh threadId t flagAddr` allocated at the count `e`, the witness's induction package at the
budget `α` with the fuels `P`, which pay a lap (`hP`), and the two large units of the first lap.
It reaches `pcPastSpin` with its floors of the flag at or past `t`, unless a refused load finds
the witness stale; the caller handles that case, which floor receipts kept by the base will
remove.  The proof is an induction on `α`, as Lantana's `spin_wait_inv`: each lap is
`flag_lap_wait`, and the credit of a refused load lowers the budget and pays the next lap. -/
theorem flag_wait_phase2 [CurCtx] (γ : GName) (B : OblIds) (cpu : CPU) (hcpu : cpu ≠ flagPrimary)
    (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (K t e : Nat) (kw : FairWitId)
    (P : OblMap (Layer × Measure))
    (hP : ([∗map] k ↦ lm ∈ P, Obl.fuel (GF := GF) k lm.1 lm.2) ⊢
      |==> (Obl.fuels B ℵ ∗ Obl.fuels B ℵ))
    (α : Fuel) :
    ∀ v : BitVec 64,
      toyText (GF := GF) ∗ flagInv γ ∗ flagRec γ t ∗
      Fair.wit kw (.fresh (threadId (GF := GF)) t flagAddr) e ∗ retriesPaid B cpu ∗ viewLb cpu K ⊢
      Fair.fuels kw α P -∗ Obl.fuels B ℵ -∗ Obl.fuels B ℵ -∗
      mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
      gpr cpu 7#5 (DFrac.own 1) v -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
      ((mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcPastSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 1 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          floorLbs cpu flagAddr 8 t -∗ wpLoopB B cpu) ∧
        (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpin -∗ ctxTok cpu curCtx -∗
          gpr cpu 7#5 (DFrac.own 1) 0 -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
          Fair.granted (.fresh (threadId (GF := GF)) t flagAddr) (e + 1) -∗ wpLoopB B cpu)) -∗
      wpLoopB B cpu := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro v
    iintro ⟨#Htx, #Hinv, #Hs, #Hw, #Hrp, #HK⟩ Hfu Hf1 Hf2 HmConf Hclock Hpc Htok Hrd Hrs1 Hk
    iapply flag_lap_wait γ B cpu hcpu dq c hok v K t e kw
    iframe Htx Hinv Hs Hw Hf1 Hf2 Hrp HmConf Hclock Hpc Htok Hrd Hrs1 HK
    inext
    inext
    isplit
    · -- read 0: a credit pays the next lap; a stale grant goes to the caller
      iintro HmConf Hclock Hpc Htok Hrd Hrs1 Hout
      icases Hout with (Hcr | #Hg)
      · iapply wpLoopB_bupd
        imod Fair.fuels_decr kw α P $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
        imod hP $$ HP with ⟨Hf1, Hf2⟩
        imodintro
        iapply (IH α₀ hlt 0) $$ [] Hfu Hf1 Hf2 HmConf Hclock Hpc Htok Hrd Hrs1 Hk
        iframe Htx Hinv Hs Hw Hrp HK
      · icases Hk with ⟨-, Hk⟩
        iapply Hk $$ HmConf Hclock Hpc Htok Hrd Hrs1 Hg
    · -- read 1: past the spin
      icases Hk with ⟨Hk, -⟩
      iexact Hk

end MachToy
