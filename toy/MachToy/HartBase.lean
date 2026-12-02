/-
MachToy: two facts about a hart of the toy kernel, used by both hart programs: the running
token carries a receipt of the hart's view (`ctxTok_viewLb`), and a hart at a `j .` of the text
loops there for ever (`halt_safe`).  They were in `MachToy/Harts.lean`; the primary's driver
(`MachToy/Driver.lean`) needs them too, and `Harts.lean` imports the driver.
-/
import MachToy.RulesCheck

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The running token's view receipt -/

/-- The running token carries a receipt of its hart's view.  The secondaries' load of the
flag takes one. -/
theorem ctxTok_viewLb (cpu : CPU) (ξ : CtxId) :
    ctxTok (GF := GF) cpu ξ ⊢ ctxTok cpu ξ ∗ ∃ K : Nat, viewLb cpu K := by
  iintro Htok
  icases ctxTok_cases cpu ξ $$ Htok with ⟨Hown, %r, Hr⟩
  icases ownCtx_cases cpu ξ $$ Hown with ⟨%B, %K, %W, %D, Hat, #HK, %hBK, #HW, %hok, #Hels⟩
  isplitl [Hat Hr]
  · iapply ctxTok_intro cpu ξ r
    iframe Hr
    iapply ownCtx_intro cpu ξ B K W D
    iframe Hat HK HW Hels
    isplit
    · ipureintro; exact hBK
    · ipureintro; exact hok
  · iexists K
    iexact HK

/-! ## The halts -/

/-- A hart at a `j .` of the text loops there for ever. -/
theorem halt_safe [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (hpc : (textAt pc).map KInstr.ins = some (.JAL (0#21, regidx.Regidx 0#5))) :
    toyText (GF := GF) ⊢
      mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pc -∗ ctxTok cpu curCtx -∗
        wpLoop cpu := by
  have e := wp_m_j (GF := GF) cpu dq c hok pc false 0#21
  rw [show BitVec.signExtend 64 0#21 = 0#64 by decide, BitVec.add_zero] at e
  iintro #Ht
  iloeb as IH
  iintro HmConf Hclock Hpc Htok
  iapply e
  iframe HmConf Hclock Hpc Htok
  isplitl []
  · iapply (text_instr (GF := GF) pc _ hpc) $$ Ht
  · iexact IH

end MachToy
