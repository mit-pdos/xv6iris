/-
MachToy: the primary's instructions at a bill (task M2e).

The primary runs under the bill of its pending promises, so each instruction is a schema at a
bill (`MachCSL/WpAt.lean`) with the instruction's execute-stage fact.  This file gives:

* `stepB`: one straight-line instruction of the kernel's text, `wpLoopIn_m_instr_tok` with the
  text's instruction;
* the poll's lap (`poll_lapB`): `lhu t2, 2(t5)` through the disk's accessor (`poll_au`) and
  `beqz t2, poll`, whose boundary names obligation witnesses; at the empty bill the loop by
  Löb induction (`poll_empty`);
* the halt's lap (`halt_lapB`): `j .`, naming obligation witnesses at its boundary; at the empty
  bill the halt of item 1 (`halt_empty`).

The two laps have the form `wait_inner` takes (`MachToy/PrimaryWait.lean`).

Only the overlay has this file.
-/
import MachToy.PrimaryWait
import MachToy.Driver

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section ambient
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **One straight-line instruction at a bill**: the instruction `ins` of the kernel's text at
`pc`, by its execute-stage fact, costs a large unit of each obligation of the bill. -/
theorem stepB [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction) (P Q : IProp GF)
    (hins : (textAt pc).map KInstr.ins = some ins) (hnpc : pc + instrLen false = npc)
    (hexec : execSpec cpu dq c c' ins pc (pc + instrLen false) (pc + instrLen false) P Q) :
    toyText (GF := GF) ∗ Obl.fuels B hartLarge ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗
      ctxTok cpu curCtx ∗ P ∗
      ▷ (mConf cpu dq c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ ctxTok cpu curCtx -∗ Q -∗
        wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  subst hnpc
  iintro ⟨#Ht, Hf, HmConf, Hclock, Hpc, Htok, HP, HΦ⟩
  iapply wpLoopIn_m_instr_tok B cpu dq c c' hok pc _ ins P Q hexec
  iframe Hf HmConf Hclock Hpc Htok HP HΦ
  iapply (text_instr (GF := GF) pc _ hins) $$ Ht

/-- The primary's state at the poll, with `t2` at any value. -/
def pollS [CurCtx] (γd : DiskNames) (cpu : CPU) (dq : DFrac) (c : MConf) : IProp GF :=
  iprop(toyText ∗ diskReqInv γd ∗ ∃ v7 : BitVec 64, mConf cpu dq c ∗ clockCells cpu ∗
    pcIs cpu pcPoll ∗ ctxTok cpu curCtx ∗ gpr cpu 7#5 (DFrac.own 1) v7 ∗
    gpr cpu 30#5 (DFrac.own 1) reqUsed)

/-- The primary's state past the poll: at `pcLiC`, with the durable fact. -/
def pollX [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) : IProp GF :=
  iprop(∃ v7 : BitVec 64, mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcLiC ∗ ctxTok cpu curCtx ∗
    gpr cpu 7#5 (DFrac.own 1) v7 ∗ gpr cpu 30#5 (DFrac.own 1) reqUsed ∗ sectorDone)

/-- **The poll's lap at a bill** `P`: the load of the used index through the disk's accessor,
then the branch, whose boundary names the witnesses `Rw`.  A read of 0 goes back to the poll with
the witnesses' credits; any other read leaves with the durable fact. -/
theorem poll_lapB [CurCtx] (γd : DiskNames) (P Rw : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) :
    pollS (GF := GF) γd cpu dq c ∗ lapFuels P 2 ∗ Wit.layers Rw ∗
      ▷ ((pollS γd cpu dq c -∗ Wit.creds Rw -∗ wpLoopB P cpu) ∧ (pollX cpu dq c -∗ wpLoopB P cpu))
    ⊢ wpLoopB P cpu := by
  rw [show lapFuels (GF := GF) P 2 =
    iprop(Obl.fuels P hartLarge ∗ (Obl.fuels P hartLarge ∗ emp)) from rfl]
  unfold pollS
  iintro ⟨⟨#Ht, #Hd, %v7, HmConf, Hclock, Hpc, Htok, Hx7, Hx30⟩, ⟨Hf1, Hf2, -⟩, HRw, H⟩
  icases ctxTok_viewLb cpu curCtx $$ Htok with ⟨Htok, %K, #HK⟩
  -- 80000064: lhu t2, 2(t5)
  iapply stepB P cpu dq c c hok pcPoll pcPollBr _ _ _ (by rfl) (by decide)
    (execSpec_lhu_auv cpu dq c hok pcPoll _ 2#12 7#5 30#5 (by decide) (by decide) v7 reqUsed
      (by unfold inRam ramBase ramEnd; decide) (by decide) K []
      (fun w _ => iprop(⌜w = 0#16⌝ ∨ sectorDone)))
  iframe Ht Hf1 HmConf Hclock Hpc Htok Hx7 Hx30 HK
  isplitl []
  · rw [show reqUsed + BitVec.signExtend 64 2#12 = reqUsed + 2#64 by decide]
    iapply poll_au γd cpu K $$ Hd
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hx7, Hx30, HΨ, -⟩
  -- 80000068: beqz t2, poll, its boundary naming `Rw`
  have eb := wpIn_m_branchz_obl (GF := GF) P cpu Rw dq c hok pcPollBr 0x1FFC#13 7#5
    (by decide) bop.BEQ (BitVec.setWidth 64 w)
  rw [ite_beq, show pcPollBr + BitVec.signExtend 64 0x1FFC#13 = pcPoll by decide,
    show pcPollBr + instrLen false = pcLiC by decide] at eb
  iapply eb
  iframe Hf2 HRw HmConf Hclock Hpc Htok Hx7
  isplitl []
  · iapply (text_instr (GF := GF) pcPollBr _ (by rfl)) $$ Ht
  inext
  iintro HmConf Hclock Hpc Htok Hx7 Hcr
  by_cases hw : BitVec.setWidth 64 w = 0#64
  · ihave Hpc := pcIs_pos cpu _ _ _ hw $$ Hpc
    icases H with ⟨H, -⟩
    iapply H $$ [HmConf Hclock Hpc Htok Hx7 Hx30] Hcr
    iframe Ht Hd
    iexists _
    iframe HmConf Hclock Hpc Htok Hx7 Hx30
  · ihave Hpc := pcIs_neg cpu _ _ _ hw $$ Hpc
    icases HΨ with (%hw0 | #Hsd)
    · exact absurd (by rw [hw0]; rfl) hw
    icases H with ⟨-, H⟩
    iapply H
    unfold pollX
    iexists _
    iframe HmConf Hclock Hpc Htok Hx7 Hx30 Hsd

/-- **The poll's loop at the empty bill**, by Löb induction: it leaves with the durable fact. -/
theorem poll_empty [CurCtx] (γd : DiskNames) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) :
    pollS (GF := GF) γd cpu dq c ∗ (pollX cpu dq c -∗ wpLoopB ∅ cpu) ⊢ wpLoopB ∅ cpu := by
  iintro ⟨HS, HX⟩
  iloeb as IH
  iapply poll_lapB γd ∅ ∅ cpu dq c hok
  iframe HS
  isplitl []
  · rw [show lapFuels (GF := GF) ∅ 2 =
      iprop(Obl.fuels ∅ hartLarge ∗ (Obl.fuels ∅ hartLarge ∗ emp)) from rfl]
    isplitl []
    · iapply Obl.fuels_empty
    isplitl []
    · iapply Obl.fuels_empty
    iempintro
  isplitl []
  · iapply Wit.layers_empty
  inext
  isplit
  · iintro HS -
    iapply IH $$ HS HX
  · iintro HXs
    iapply HX $$ HXs

/-- The primary's state at the halt. -/
def haltS [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) : IProp GF :=
  iprop(toyText ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pcDone ∗ ctxTok cpu curCtx)

/-- **The halt's lap at a bill** `P`: `j .`, whose boundary names the witnesses `Rw`. -/
theorem halt_lapB [CurCtx] (P Rw : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) :
    haltS (GF := GF) cpu dq c ∗ lapFuels P 1 ∗ Wit.layers Rw ∗
      ▷ ((haltS cpu dq c -∗ Wit.creds Rw -∗ wpLoopB P cpu) ∧ (iprop(False) -∗ wpLoopB P cpu))
    ⊢ wpLoopB P cpu := by
  rw [show lapFuels (GF := GF) P 1 = iprop(Obl.fuels P hartLarge ∗ emp) from rfl]
  unfold haltS
  iintro ⟨⟨#Ht, HmConf, Hclock, Hpc, Htok⟩, ⟨Hf, -⟩, HRw, H⟩
  have e := wpLoopIn_m_instr_tok_obl (GF := GF) P cpu Rw dq c c hok pcDone
    (pcDone + BitVec.signExtend 64 0#21) _ emp emp
    (execSpec_j cpu dq c pcDone _ 0#21 (by decide))
  rw [show pcDone + BitVec.signExtend 64 0#21 = pcDone by decide] at e
  iapply e
  iframe Hf HRw HmConf Hclock Hpc Htok
  isplitl []
  · iapply (text_instr (GF := GF) pcDone _ (by rfl)) $$ Ht
  isplitl []
  · iempintro
  inext
  iintro HmConf Hclock Hpc Htok - Hcr
  icases H with ⟨H, -⟩
  iapply H $$ [HmConf Hclock Hpc Htok] Hcr
  iframe Ht HmConf Hclock Hpc Htok

/-- **The halt at the empty bill**: item 1's halt. -/
theorem halt_empty [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    haltS (GF := GF) cpu dq c ⊢ wpLoopB ∅ cpu := by
  unfold haltS
  iintro ⟨#Ht, HmConf, Hclock, Hpc, Htok⟩
  iapply wpLoop_wpLoopB
  iapply done_safe cpu dq c hok $$ Ht HmConf Hclock Hpc Htok

end ambient

end MachToy
