/-
MachCSL: the machine-mode cycle and three of the toy's instructions at a thread and a bill
(lane `mach-toy`, task D2).

A hart that owes obligations is proved at its bill `B`: `wpLoopIn i B cpu` is its safety from a
cycle boundary at thread `i`, at every counts.  `swp` holds at every bill whose blocked retries
are paid (`MachCSL.Wp`, `retriesPaid`), so every stage specification and every execute-stage
fact holds at such a bill as it is stated.  What differs at a bill is the cycle boundary: the
restart does not land below the hart's Sail term, so the ledger does not pay it, and the caller
gives a large unit of each obligation of the bill (`wpLoopIn_restart_any`).

So an instruction at a bill is one schema at a bill and the instruction's existing
execute-stage fact.  The schema is the main tree's `wpLoop_m_base` proved a second time with
the boundary's payment and the target `wpLoopIn i B cpu` (`wpLoopIn_m_base`), with its
wrappers (`wpLoopIn_m_instrClk`, `wpLoopIn_m_instr`, `wpLoopIn_m_instr_tok`).  They cover a
32-bit instruction; the compressed one is the same copy of `wpLoop_m_rvc`, not made here.

The three rules for the toy:

* `wpIn_m_li`: `li rd, imm`, registers only, from `execSpec_li`;
* `wpIn_m_sd_au`: the store of a shared word through its accessor, from `execSpec_sd_au`;
* `wpIn_m_ld_auv`: the load of a shared word through its accessor, from `execSpec_ld_auv`.

Each takes `Obl.fuels B ℵ` for the boundary that starts it and `retriesPaid B cpu`.  At the
empty bill both are free, and each rule is the main tree's rule (`wpIn_m_li` is `wp_m_li`
through `wpLoop_wpLoopIn`).  None of the three is at exact counts, so none can serve a wait on
a fairness witness; `MachCSL.WpAtWait` has the step of a load with a wait.
-/
import MachCSL.WpCycle
import MachCSL.WpMmodeAlu
import MachCSL.WpMmodeShared
import MachCSL.WpAtWait

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The loop at a bill -/

/-- Safety of hart `cpu` from a cycle boundary at thread `i` and bill `B`, at every counts. -/
def wpLoopIn (i : ThreadId) (B : OblIds) (cpu : CPU) : IProp GF :=
  wpHartIn (GF := GF) i B cpu (pure ())

/-- At the empty bill the loop at a thread is the loop. -/
theorem wpLoop_wpLoopIn (i : ThreadId) (cpu : CPU) :
    wpLoop (GF := GF) cpu ⊢ wpLoopIn i ∅ cpu := by
  unfold wpLoop wpLoopIn
  iintro H
  ihave H := (wpHart_iff_wpHartIn cpu (pure ())).mp $$ H
  iapply H

/-- **Closing a cycle at a bill**: a `swp` of the rest of the cycle whose postcondition is the
loop at `i` and `B` is the hart's weakest precondition at `i` and `B`, where the bill's retries
are paid. -/
theorem swp_wpHartIn (i : ThreadId) (B : OblIds) (cpu : CPU) (m : SailM Unit) :
    retriesPaid B cpu ⊢@{IProp GF} swp cpu m (fun _ => wpLoopIn i B cpu) -∗ wpHartIn i B cpu m := by
  unfold swp wpLoopIn
  iintro #Hrp Hswp
  iapply Hswp $$ %i %B %(fun m => m) %MCtx.id Hrp
  iintro %v HΦ
  cases v
  iexact HΦ

/-- **The cycle boundary at a bill**: the restart does not land below the hart's Sail term, so
it is paid by a large unit of each obligation of `B`.  As `wpLoop_restart_any`, the hart's
reservation is released unless it is an LR's. -/
theorem wpLoopIn_restart_any (i : ThreadId) (B : OblIds) (cpu : CPU) :
    Obl.fuels B ℵ ∗ resvAny cpu ∗
      (∀ tick : Bool, ∀ ew : Bool, ▷ (resvAny cpu -∗ wpHartIn i B cpu (riscvStep tick ew)))
    ⊢@{IProp GF} wpLoopIn i B cpu := by
  iintro ⟨Hf, ⟨%r, Hfrag⟩, H⟩
  unfold wpLoopIn
  iapply wpHartIn_lift
  iintro %σ Hσ
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplitr
  · ipureintro
    exact ⟨rfl, riscvStep false false, σ.dropWindow cpu, false, false, rfl, rfl⟩
  iintro %m' %σ' %Hs
  obtain ⟨tick, ew, rfl, rfl⟩ := Hs
  imodintro
  isplitl [Hf]
  · iright
    iexact Hf
  inext
  iintro _
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  icases resvFragAny_cases cpu r $$ Hfrag with ⟨%b, Hfrag⟩
  imod memModel_dropWindow _ σ cpu r b $$ [$Hmm $Hfrag] with ⟨Hmm, Hfrag⟩
  imod Hmask
  imodintro
  isplitl [Hregs Hmem Hmm Hclose]
  · iapply machInterp_close_dropWindow σ cpu
    iframe Hclose Hregs Hmem Hmm
  · iapply H $$ %tick %ew
    iapply resvAny_of cpu (dropKind r) b $$ Hfrag

/-! ## The schemas at a bill -/

set_option maxHeartbeats 4000000 in
/-- **One machine-mode cycle of a 32-bit instruction at a bill**: `wpLoop_m_base` with the
boundary paid by `Obl.fuels B ℵ` and the cycle's `swp` closed at `i` and `B`
(`swp_wpHartIn`).  The proof after the boundary is `wpLoop_m_base`'s, line for line. -/
theorem wpLoopIn_m_base (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (p' : Privilege) (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (w : BitVec 32)
    (ast : instruction) (R P Q : IProp GF)
    (hfetch : fetchSpec cpu dq c pc R (FetchResult.F_Base w))
    (hdec : decodes32 (GF := GF) cpu dq c w ast)
    (hexec : execSpecClk cpu dq c p' c' ast pc (pc + 4#64) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ R ∗ resvAny cpu ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ R -∗ Q -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu := by
  iintro ⟨Hf, #Hrp, HmConf, Hclock, Hpc, HR, Hresv, HP, HΦ⟩
  ihave ⟨%mi, %minstret, %mcycle, %mtime, %mip, Hminstret_increment, Hminstret, Hmcycle, Hmtime, Hmip, Haux⟩ :=
    clockCells_cases _ $$ Hclock
  ihave ⟨%msip, %wei, Hmsip, Hwritten_event_index, Hwritten_trigger_index⟩ := cycleAux_cases _ $$ Haux
  ihave ⟨HPC, HnextPC⟩ := pcIs_cases _ _ $$ Hpc
  -- the boundary, paid by the large units
  iapply wpLoopIn_restart_any
  iframe Hf Hresv
  iintro %tick %ew
  inext
  iintro Hresv
  unfold riscvStep
  iapply swp_wpHartIn i B cpu _ $$ Hrp
  mconf_cases HmConf
  unfold try_step
  cycle_prologue
  swp_run 40
  iapply swp_bind
  iapply (swp_gate_hwAny cpu Register.minstretcfg rfl _ ?hm)
  case hm => exact ⟨_, _, rfl⟩
  iframe Hhw
  iintro %mig
  swp_run 40
  mconf_intro HmConf
  iapply swp_bind
  iapply swp_dispatchInterrupt_conf (hok := hok.1)
  iframe
  inext
  iintro HmConf Hmip
  mconf_cases HmConf
  swp_run 40
  mconf_intro HmConf
  iapply swp_bind
  iapply (hfetch _)
  iframe
  inext
  iintro HmConf HPC HR
  mconf_cases HmConf
  swp_run 40
  mconf_intro HmConf
  iapply swp_bind
  iapply (hdec _)
  iframe
  inext
  iintro HmConf
  mconf_cases HmConf
  swp_run 40
  mconf_intro HmConf
  iapply swp_bind
  iapply (hexec _ _ _)
  iframe
  inext
  iintro HmConf HPC HnextPC ⟨HQ, %ip', %mt', Hmip, Hmtime⟩
  conf_cases HmConf
  cycle_retire

/-- One machine-mode cycle of the 32-bit instruction at `PC`, at a bill: `wpLoop_m_instrClk`
for `is_rvc = false`. -/
theorem wpLoopIn_m_instrClk (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (p' : Privilege) (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction) (P Q : IProp GF)
    (hexec : execSpecClk cpu dq c p' c' ins pc (pc + instrLen false) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ resvAny cpu ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu := by
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Hresv, HP, HΦ⟩
  unfold instr
  icases HI with ⟨%r, %hr, %hwf, #HB, %hdec⟩
  cases r with
  | F_Base w =>
    simp only [instrLen] at hexec
    iapply (wpLoopIn_m_base i B cpu dq c p' hp' c' hok pc npc w ins
      (instrBytes pc (FetchResult.F_Base w)) P Q
      (fetchSpec_instrBytes_base cpu dq c hok pc w) (hdec.1 cpu dq c) hexec)
    iframe
    iframe #
    inext
    iintro HmConf Hclock Hpc _ HQ
    iapply HΦ $$ HmConf Hclock Hpc HQ
  | F_RVC h => exact (by simp [fetchIsRvc] at hr : False).elim
  | F_Error e => exact (by simp [decodesTo] at hdec : False).elim
  | F_Ext_Error e => exact (by simp [decodesTo] at hdec : False).elim

/-- The cycle staying in machine mode, at a bill: `wpLoop_m_instr` for `is_rvc = false`. -/
theorem wpLoopIn_m_instr (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction) (P Q : IProp GF)
    (hexec : execSpec cpu dq c c' ins pc (pc + instrLen false) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ resvAny cpu ∗ P ∗
    ▷ (mConf cpu dq c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu :=
  wpLoopIn_m_instrClk i B cpu dq c Privilege.Machine (Or.inl rfl) c' hok pc npc ins P Q hexec.clk

/-- `wpLoopIn_m_instr` over the context token: `wpLoop_m_instr_tok` at a bill, the schema of a
register-only instruction. -/
theorem wpLoopIn_m_instr_tok [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac)
    (c c' : MConf) (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction)
    (P Q : IProp GF)
    (hexec : execSpec cpu dq c c' ins pc (pc + instrLen false) npc P Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗ P ∗
    ▷ (mConf cpu dq c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ ctxTok cpu curCtx -∗ Q -∗
        wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu := by
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, HP, HΦ⟩
  icases ctxTok_resvAny cpu curCtx $$ Htok with ⟨Hown, Hresv⟩
  iapply (wpLoopIn_m_instrClk i B cpu dq c Privilege.Machine (Or.inl rfl) c' hok pc npc ins
    iprop(ownCtx cpu curCtx ∗ P) iprop(ctxTok cpu curCtx ∗ Q) hexec.clk.tokFrame)
  iframe
  iframe #
  inext
  iintro HmConf Hclock Hpc ⟨Htok, HQ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok HQ

/-! ## Three of the toy's instructions at a bill -/

/-- **`li rd, imm` at a bill**: `wpLoopIn_m_instr_tok` and the main tree's `execSpec_li`. -/
theorem wpIn_m_li [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rd : BitVec 5)
    (hrd : rd ≠ 0#5) (v : BitVec 64) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.ITYPE (imm, regidx.Regidx 0#5, regidx.Regidx rd, iop.ADDI)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) (BitVec.signExtend 64 imm) -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu :=
  wpLoopIn_m_instr_tok i B cpu dq c c hok pc _ _ _ _ (execSpec_li cpu dq c pc _ imm rd hrd v)

/-- **`sd rs2, imm(rs1)` to a shared word at a bill**, through the accessor `writeAU`:
`wpLoopIn_m_instr` and the overlay's `execSpec_sd_au`.  At a bill that is not empty, the
retries are paid only if no event of the hart is blocked (`retriesPaid`). -/
theorem wpIn_m_sd_au [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (hrs2 : rs2 ≠ 0#5) (a v : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 8)
    (hal : va.toNat % 8 = 0) (Ψ : IProp GF) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 8)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ writeAU cpu va 8 v Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu := by
  subst haddr
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  icases ctxTok_resvAny cpu curCtx $$ Htok with ⟨Hown, Hresv⟩
  iapply wpLoopIn_m_instr i B cpu dq c c hok pc _ _
    iprop(ownCtx cpu curCtx ∗ gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
      writeAU cpu (a + BitVec.signExtend 64 imm) 8 v Ψ) _
    ((execSpec_sd_au cpu dq c hok pc _ imm rs1 rs2 hrs1 hrs2 a v hram hal Ψ).pre (by
      iintro ⟨Hresv, Hown, Hrs1, Hrs2, HAU⟩
      iframe Hrs1 Hrs2 HAU
      iapply ctxTok_of_resvAny cpu curCtx
      iframe))
  iframe
  iframe #
  inext
  iintro HmConf Hclock Hpc ⟨Hrs1, Hrs2, Htok, HΨ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ

/-- **`ld rd, imm(rs1)` from a shared word at a bill**, through the accessor `readAUv` at a
view at least `K`: `wpLoopIn_m_instr_tok` and the overlay's `execSpec_ld_auv`.  The
continuation gets the value `w`, the accessor's `Ψ w tvn` for the view `tvn` read at, and the
receipts of the hart's floors at `tvn`.  The counts are uniform: a wait needs `MachCSL.WpAtWait`. -/
theorem wpIn_m_ld_auv [CurCtx] (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5)
    (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5) (v a : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 8)
    (hal : va.toNat % 8 = 0) (K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * 8) → Nat → IProp GF) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
    readAUv cpu va 8 K ts Ψ ∗
    ▷ (∀ (w : BitVec 64) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) w -∗ gpr cpu rs1 (DFrac.own 1) a -∗ Ψ w tvn -∗
        floorLbs cpu va 8 tvn -∗ wpLoopIn i B cpu)
    ⊢ wpLoopIn i B cpu := by
  subst haddr
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HAU, HΦ⟩
  iapply (wpLoopIn_m_instr_tok i B cpu dq c c hok pc _ _ _ _
    (execSpec_ld_auv cpu dq c hok pc _ imm rd rs1 hrd hrs1 v a hram hal K ts Ψ))
  iframe Hf HI HmConf Hclock Hpc Htok Hrd Hrs1 HAU
  iframe #
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hrd, Hrs1, HΨ, Hfl⟩
  iapply HΦ $$ %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HΨ Hfl

end MachCSL
