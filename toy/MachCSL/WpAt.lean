/-
MachCSL: the machine-mode cycle and three of the toy's instructions at a thread and a bill
(lane `mach-toy`, task D2).

A hart that owes obligations is proved at its bill `B`: `wpLoopIn i B cpu` is its safety from a
cycle boundary at thread `i`, at every counts, and `wpLoopB B cpu` is that at the ambient thread
(`threadId`, task M2b), whose `swp` the schemas close.  `swp` holds at every bill whose blocked retries
are paid (`MachCSL.Wp`, `retriesPaid`), so every stage specification and every execute-stage
fact holds at such a bill as it is stated.  What differs at a bill is the cycle boundary: the
restart does not land below the hart's Sail term, so the ledger does not pay it, and the caller
gives a large unit of each obligation of the bill (`wpLoopIn_restart_any`).

So an instruction at a bill is one schema at a bill and the instruction's existing
execute-stage fact.  The schema is the main tree's `wpLoop_m_base` proved a second time with
the boundary's payment and the target `wpLoopB B cpu` (`wpLoopIn_m_base`), with its
wrappers (`wpLoopIn_m_instrClk`, `wpLoopIn_m_instr`, `wpLoopIn_m_instr_tok`).  They cover a
32-bit instruction; the compressed one is the same copy of `wpLoop_m_rvc`, not made here.

The three rules for the toy:

* `wpIn_m_li`: `li rd, imm`, registers only, from `execSpec_li`;
* `wpIn_m_sd_au`: the store of a shared word through its accessor, from `execSpec_sd_au`;
* `wpIn_m_ld_auv`: the load of a shared word through its accessor, from `execSpec_ld_auv`.

Each takes `Obl.fuels B ℵ` for the boundary that starts it and `retriesPaid B cpu`.  At the
empty bill both are free, and each rule is the main tree's rule (`wpIn_m_li` is `wp_m_li`
through `wpLoop_wpLoopB`).  None of the three is at exact counts, so none can serve a wait on
a fairness witness; `MachCSL.WpAtWait` has the step of a load with a wait.

Task M2a adds the wait on another thread's promise.  The boundary names a set `Rw` of
obligation witnesses and hands their credits on (`wpLoopIn_restart_obl`), with the schema and
its wrappers around it (`wpLoopIn_m_base_obl`, `wpLoopIn_m_instrClk_obl`,
`wpLoopIn_m_instr_tok_obl`) and the spin's branch (`wpIn_m_branchz_obl`).  A credit pays a lap
of `n` instructions from the witness's package (`lapPackage`, `lap_refill`, `lapPackage_fill`,
`lapFuels`).
-/
import MachCSL.WpCycle
import MachCSL.WpMmodeAlu
import MachCSL.WpMmodeShared
import MachCSL.WpAtWait
import MachCSL.WpAtThread
import MachCSL.WpMmodeWait
import MachCSL.WpMmodeBranch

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

/-- Safety of hart `cpu` from a cycle boundary at the ambient thread and the bill `B`, at
every counts (task M2b): the target of the schemas at a bill. -/
abbrev wpLoopB (B : OblIds) (cpu : CPU) : IProp GF := wpLoopIn (threadId (GF := GF)) B cpu

/-- At the empty bill the loop at the ambient thread is the loop. -/
theorem wpLoop_wpLoopB (cpu : CPU) : wpLoop (GF := GF) cpu ⊢ wpLoopB ∅ cpu := by
  unfold wpLoop wpLoopB wpLoopIn
  iintro H
  iapply (wpHart_iff_wpHartIn cpu (pure ())).mp $$ H

/-- **Closing a cycle at a bill**: a `swp` of the rest of the cycle whose postcondition is the
loop at `i` and `B` is the hart's weakest precondition at `i` and `B`, where the bill's retries
are paid. -/
theorem swp_wpHartIn (B : OblIds) (cpu : CPU) (m : SailM Unit) :
    retriesPaid B cpu ⊢@{IProp GF}
      swp cpu m (fun _ => wpLoopB B cpu) -∗ wpHartIn (threadId (GF := GF)) B cpu m := by
  unfold swp wpLoopB wpLoopIn
  iintro #Hrp Hswp
  iapply Hswp $$ %B %(fun m => m) %MCtx.id Hrp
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
theorem wpLoopIn_m_base (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (p' : Privilege) (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (w : BitVec 32)
    (ast : instruction) (R P Q : IProp GF)
    (hfetch : fetchSpec cpu dq c pc R (FetchResult.F_Base w))
    (hdec : decodes32 (GF := GF) cpu dq c w ast)
    (hexec : execSpecClk cpu dq c p' c' ast pc (pc + 4#64) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ R ∗ resvAny cpu ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ R -∗ Q -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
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
  iapply swp_wpHartIn B cpu _ $$ Hrp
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
theorem wpLoopIn_m_instrClk (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (p' : Privilege) (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction) (P Q : IProp GF)
    (hexec : execSpecClk cpu dq c p' c' ins pc (pc + instrLen false) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ resvAny cpu ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Hresv, HP, HΦ⟩
  unfold instr
  icases HI with ⟨%r, %hr, %hwf, #HB, %hdec⟩
  cases r with
  | F_Base w =>
    simp only [instrLen] at hexec
    iapply (wpLoopIn_m_base B cpu dq c p' hp' c' hok pc npc w ins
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
theorem wpLoopIn_m_instr (B : OblIds) (cpu : CPU) (dq : DFrac) (c c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction) (P Q : IProp GF)
    (hexec : execSpec cpu dq c c' ins pc (pc + instrLen false) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ resvAny cpu ∗ P ∗
    ▷ (mConf cpu dq c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu :=
  wpLoopIn_m_instrClk B cpu dq c Privilege.Machine (Or.inl rfl) c' hok pc npc ins P Q hexec.clk

/-- `wpLoopIn_m_instr` over the context token: `wpLoop_m_instr_tok` at a bill, the schema of a
register-only instruction. -/
theorem wpLoopIn_m_instr_tok [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac)
    (c c' : MConf) (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction)
    (P Q : IProp GF)
    (hexec : execSpec cpu dq c c' ins pc (pc + instrLen false) npc P Q) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗ P ∗
    ▷ (mConf cpu dq c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ ctxTok cpu curCtx -∗ Q -∗
        wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, HP, HΦ⟩
  icases ctxTok_resvAny cpu curCtx $$ Htok with ⟨Hown, Hresv⟩
  iapply (wpLoopIn_m_instrClk B cpu dq c Privilege.Machine (Or.inl rfl) c' hok pc npc ins
    iprop(ownCtx cpu curCtx ∗ P) iprop(ctxTok cpu curCtx ∗ Q) hexec.clk.tokFrame)
  iframe
  iframe #
  inext
  iintro HmConf Hclock Hpc ⟨Htok, HQ⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok HQ

/-! ## Three of the toy's instructions at a bill -/

/-- **`li rd, imm` at a bill**: `wpLoopIn_m_instr_tok` and the main tree's `execSpec_li`. -/
theorem wpIn_m_li [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rd : BitVec 5)
    (hrd : rd ≠ 0#5) (v : BitVec 64) :
    Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.ITYPE (imm, regidx.Regidx 0#5, regidx.Regidx rd, iop.ADDI)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) (BitVec.signExtend 64 imm) -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu :=
  wpLoopIn_m_instr_tok B cpu dq c c hok pc _ _ _ _ (execSpec_li cpu dq c pc _ imm rd hrd v)

/-- **`sd rs2, imm(rs1)` to a shared word at a bill**, through the accessor `writeAU`:
`wpLoopIn_m_instr` and the overlay's `execSpec_sd_au`.  At a bill that is not empty, the
retries are paid only if no event of the hart is blocked (`retriesPaid`). -/
theorem wpIn_m_sd_au [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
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
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  subst haddr
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HAU, HΦ⟩
  icases ctxTok_resvAny cpu curCtx $$ Htok with ⟨Hown, Hresv⟩
  iapply wpLoopIn_m_instr B cpu dq c c hok pc _ _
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
theorem wpIn_m_ld_auv [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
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
        floorLbs cpu va 8 tvn -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  subst haddr
  iintro ⟨Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HAU, HΦ⟩
  iapply (wpLoopIn_m_instr_tok B cpu dq c c hok pc _ _ _ _
    (execSpec_ld_auv cpu dq c hok pc _ imm rd rs1 hrd hrs1 v a hram hal K ts Ψ))
  iframe Hf HI HmConf Hclock Hpc Htok Hrd Hrs1 HAU
  iframe #
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hrd, Hrs1, HΨ, Hfl⟩
  iapply HΦ $$ %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HΨ Hfl

/-! ## The load with a wait (tasks M2a and M2c)

The rule the secondary's second phase needs.  Task M2a stated it; task M2c proves it.  Since task
M2b `swp` is at the ambient thread, so a rule stated with it can name a witness of
`fresh threadId t a` (`swp_memRead_wit`, `MachCSL.WpAtThread`).  The rule is the cycle schema at
a bill and `execSpec_ld_auv_wit` (`MachCSL.WpMmodeWait`), the main tree's proof of
`execSpec_ld_auv` run again with the leaf of the wait in place of `swp_sail_mem_read_plain_auv`.
Uniform in the counts, a refused attempt's outcome is
`Fair.cred kw 1 ∨ Fair.granted (fresh i t aw) (e + 1)` (`waitOut`): floor receipts kept by the
base will remove the second case, since a past grant leaves the floor of `aw` at `t`, and a load
reads at or past its floor (`memModel_floorLb_load`). -/

/-- **`ld rd, imm(rs1)` from a shared word at a bill, with a wait** on `fresh i t aw` for a byte
`aw` of the word, a store `t` that exists (`topLb t`) and a fairness witness allocated at the
count `e`: `wpIn_m_ld_auv` with the witness and `topLb t` in front and the attempt's outcome
`waitOut kw t aw e tvn`, for the view `tvn` the load read at, in the continuation.  It is the
statement `LdWaitAt` of task M2a, with the side conditions of `wpIn_m_ld_auv` and the byte `aw`
in the word (`haw`). -/
theorem wpIn_m_ld_wait [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5)
    (hrd : rd ≠ 0#5) (hrs1 : rs1 ≠ 0#5) (v a : BitVec 64)
    (va : BitVec 64) (haddr : a + BitVec.signExtend 64 imm = va) (hram : inRam va 8)
    (hal : va.toNat % 8 = 0) (K : Nat) (ts : List (Nat × Agent))
    (Ψ : BitVec (8 * 8) → Nat → IProp GF) (t : Nat) (aw : PAddr)
    (haw : ∃ j, j < 8 ∧ aw = va + BitVec.ofNat 64 j) (e : Nat) (kw : FairWitId) :
    Fair.wit kw (.fresh (threadId (GF := GF)) t aw) e ∗ topLb t ∗ Obl.fuels B ℵ ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rd (DFrac.own 1) v ∗ gpr cpu rs1 (DFrac.own 1) a ∗ viewLb cpu K ∗
    readAUv cpu va 8 K ts Ψ ∗
    ▷ (∀ (w : BitVec 64) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rd (DFrac.own 1) w -∗ gpr cpu rs1 (DFrac.own 1) a -∗ Ψ w tvn -∗
        floorLbs cpu va 8 tvn -∗ waitOut kw t aw e tvn -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  subst haddr
  iintro ⟨#Hw, #Ht, Hf, #Hrp, HI, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HAU, HΦ⟩
  iapply (wpLoopIn_m_instr_tok B cpu dq c c hok pc _ _ _ _
    (execSpec_ld_auv_wit cpu dq c hok pc _ imm rd rs1 hrd hrs1 v a hram hal K ts Ψ t aw haw e kw))
  iframe Hf HI HmConf Hclock Hpc Htok Hrd Hrs1 HAU
  iframe #
  inext
  iintro HmConf Hclock Hpc Htok ⟨%w, %tvn, Hrd, Hrs1, HΨ, Hfl, Hout⟩
  iapply HΦ $$ %w %tvn HmConf Hclock Hpc Htok Hrd Hrs1 HΨ Hfl Hout

/-! ## The boundary with obligation witnesses (task M2a)

A hart that waits on another thread's promise holds an obligation witness of it, at a layer
below its own promise's.  A step that names the witness gives it a credit, or tells that the
promise is discharged, and a credit pays out the witness's package.  The cycle boundary is a step
of the hart that every instruction has, and it is in the schema's own proof, so the schema can
name the witnesses there and hand their credits to the instruction's precondition.  Nothing else
of the cycle changes. -/

/-- **The cycle boundary at a bill, naming obligation witnesses** `R`: as `wpLoopIn_restart_any`,
and after the step the continuation gets a credit of each witness of `R` or its discharge. -/
theorem wpLoopIn_restart_obl (i : ThreadId) (B : OblIds) (cpu : CPU) (R : OblIds) :
    Obl.fuels B ℵ ∗ Wit.layers R ∗ resvAny cpu ∗
      (∀ tick : Bool, ∀ ew : Bool,
        ▷ (resvAny cpu -∗ Wit.creds R -∗ wpHartIn i B cpu (riscvStep tick ew)))
    ⊢@{IProp GF} wpLoopIn i B cpu := by
  iintro ⟨Hf, HR, ⟨%r, Hfrag⟩, H⟩
  unfold wpLoopIn
  iunfold wpHartIn
  iintro %c
  iapply wpHartAt_lift_gen
  iintro %tp %g %h %_ %_ ⟨Hσ, Ha⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplitr
  · ipureintro
    exact ⟨riscvStep false false, g.m.dropWindow cpu, false, false, rfl, rfl⟩
  iintro %m' %σ' %Hs
  obtain ⟨tick, ew, rfl, rfl⟩ := Hs
  imodintro
  isplitl [Hf]
  · iright
    iexact Hf
  iexists R, ∅
  iframe HR
  isplitr
  · iapply Fair.witnesses_empty
  iintro %mv %_ HW - Hc
  ispecialize H $$ %tick %ew
  inext
  iintro _
  icases machInterp_acc_mem g.m cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  icases resvFragAny_cases cpu r $$ Hfrag with ⟨%b, Hfrag⟩
  imod memModel_dropWindow _ g.m cpu r b $$ [$Hmm $Hfrag] with ⟨Hmm, Hfrag⟩
  imod Hmask
  imodintro
  have e0 : hartObsM cpu (pure ()) g.m = [] := rfl
  rw [e0, List.append_nil]
  iframe Ha Hc
  isplitl [Hregs Hmem Hmm Hclose]
  · iapply machInterp_close_dropWindow g.m cpu
    iframe Hclose Hregs Hmem Hmm
  · ihave Hw := H $$ [Hfrag] HW
    · iapply resvAny_of cpu (dropKind r) b $$ Hfrag
    iunfold wpHartIn at Hw
    iapply Hw

set_option maxHeartbeats 4000000 in
/-- **One machine-mode cycle of a 32-bit instruction at a bill, whose boundary names obligation
witnesses** `Rw`: `wpLoopIn_m_base` with `Wit.layers Rw`, and the instruction's precondition `P`
made from the witnesses' credits.  The proof after the boundary is `wpLoop_m_base`'s. -/
theorem wpLoopIn_m_base_obl (B : OblIds) (cpu : CPU) (dq : DFrac)
    (c : MConf) (p' : Privilege) (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor)
    (c' : MConf) (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (w : BitVec 32)
    (ast : instruction) (R P Q : IProp GF)
    (hfetch : fetchSpec cpu dq c pc R (FetchResult.F_Base w))
    (hdec : decodes32 (GF := GF) cpu dq c w ast)
    (hexec : execSpecClk cpu dq c p' c' ast pc (pc + 4#64) npc iprop(resvAny cpu ∗ P) Q)
    (Rw : OblIds) :
    Obl.fuels B ℵ ∗ Wit.layers Rw ∗ retriesPaid B cpu ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ R ∗ resvAny cpu ∗ (Wit.creds Rw -∗ P) ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ R -∗ Q -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨Hf, HRw, #Hrp, HmConf, Hclock, Hpc, HR, Hresv, HP, HΦ⟩
  ihave ⟨%mi, %minstret, %mcycle, %mtime, %mip, Hminstret_increment, Hminstret, Hmcycle, Hmtime, Hmip, Haux⟩ :=
    clockCells_cases _ $$ Hclock
  ihave ⟨%msip, %wei, Hmsip, Hwritten_event_index, Hwritten_trigger_index⟩ := cycleAux_cases _ $$ Haux
  ihave ⟨HPC, HnextPC⟩ := pcIs_cases _ _ $$ Hpc
  -- the boundary, paid by the large units, names the witnesses
  iapply wpLoopIn_restart_obl (threadId (GF := GF)) B cpu Rw
  iframe Hf HRw Hresv
  iintro %tick %ew
  inext
  iintro Hresv Hcr
  ispecialize HP $$ Hcr
  unfold riscvStep
  iapply swp_wpHartIn B cpu _ $$ Hrp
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

/-- The 32-bit instruction at `PC` at a bill, its boundary naming obligation witnesses `Rw`:
`wpLoopIn_m_instrClk` with `wpLoopIn_m_base_obl`. -/
theorem wpLoopIn_m_instrClk_obl (B : OblIds) (cpu : CPU) (Rw : OblIds)
    (dq : DFrac) (c : MConf) (p' : Privilege)
    (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf)
    (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64) (ins : instruction) (P Q : IProp GF)
    (hexec : execSpecClk cpu dq c p' c' ins pc (pc + instrLen false) npc iprop(resvAny cpu ∗ P) Q) :
    Obl.fuels B ℵ ∗ Wit.layers Rw ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ resvAny cpu ∗
    (Wit.creds Rw -∗ P) ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨Hf, HRw, #Hrp, HI, HmConf, Hclock, Hpc, Hresv, HP, HΦ⟩
  unfold instr
  icases HI with ⟨%r, %hr, %hwf, #HB, %hdec⟩
  cases r with
  | F_Base w =>
    simp only [instrLen] at hexec
    iapply (wpLoopIn_m_base_obl B cpu dq c p' hp' c' hok pc npc w ins
      (instrBytes pc (FetchResult.F_Base w)) P Q
      (fetchSpec_instrBytes_base cpu dq c hok pc w) (hdec.1 cpu dq c) hexec Rw)
    iframe
    iframe #
    inext
    iintro HmConf Hclock Hpc _ HQ
    iapply HΦ $$ HmConf Hclock Hpc HQ
  | F_RVC h => exact (by simp [fetchIsRvc] at hr : False).elim
  | F_Error e => exact (by simp [decodesTo] at hdec : False).elim
  | F_Ext_Error e => exact (by simp [decodesTo] at hdec : False).elim

/-- An execute stage framed by a resource it does not touch.  The main tree has the same lemma as
`execSpecPP.frame` in `MachCSL/WpSmodeRules.lean`, above the supervisor-mode rules, which this
file does not import; the copy goes when the two are in one tree. -/
theorem execSpecPP.frameRes {cpu : CPU} {dq : DFrac} {p : Privilege} {c : MConf} {p' : Privilege}
    {c' : MConf} {ast : instruction} {pc npc₀ npc : BitVec 64} {P Q : IProp GF} (F : IProp GF)
    (h : execSpecPP cpu dq p c p' c' ast pc npc₀ npc P Q) :
    execSpecPP cpu dq p c p' c' ast pc npc₀ npc iprop(P ∗ F) iprop(Q ∗ F) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨HP, HF⟩, HΦ⟩
  iapply (h Φ)
  iframe HmConf HPC HnextPC HP
  inext
  iintro HmConf HPC HnextPC HQ
  iapply HΦ $$ HmConf HPC HnextPC [HQ HF]
  iframe

/-- `wpLoopIn_m_instr_tok` with a boundary that names obligation witnesses `Rw`: the schema of
a register-only instruction whose boundary observes other threads' promises.  The credits come
to the continuation. -/
theorem wpLoopIn_m_instr_tok_obl [CurCtx] (B : OblIds) (cpu : CPU) (Rw : OblIds)
    (dq : DFrac) (c c' : MConf) (hok : MConf.ok (GF := GF) c) (pc npc : BitVec 64)
    (ins : instruction) (P Q : IProp GF)
    (hexec : execSpec cpu dq c c' ins pc (pc + instrLen false) npc P Q) :
    Obl.fuels B ℵ ∗ Wit.layers Rw ∗ retriesPaid B cpu ∗
    instr pc false ins ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗ P ∗
    ▷ (mConf cpu dq c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ ctxTok cpu curCtx -∗ Q -∗
        Wit.creds Rw -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨Hf, HRw, #Hrp, HI, HmConf, Hclock, Hpc, Htok, HP, HΦ⟩
  icases ctxTok_resvAny cpu curCtx $$ Htok with ⟨Hown, Hresv⟩
  iapply (wpLoopIn_m_instrClk_obl B cpu Rw dq c Privilege.Machine (Or.inl rfl) c' hok pc npc
    ins iprop(ownCtx cpu curCtx ∗ (P ∗ Wit.creds Rw)) iprop(ctxTok cpu curCtx ∗ (Q ∗ Wit.creds Rw))
    (execSpecP.clk (execSpecPP.tokFrame (execSpecPP.frameRes (Wit.creds Rw) hexec))))
  iframe Hf HRw HI HmConf Hclock Hpc Hresv
  iframe #
  isplitl [Hown HP]
  · iintro Hcr
    iframe Hown HP Hcr
  inext
  iintro HmConf Hclock Hpc ⟨Htok, HQ, Hcr⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok HQ Hcr

/-- **A conditional branch on zero at a bill, its boundary observing obligation witnesses** `Rw`:
`beqz`, `bnez` and their kin, the spin's second instruction.  The credits come to the
continuation. -/
theorem wpIn_m_branchz_obl [CurCtx] (B : OblIds) (cpu : CPU) (Rw : OblIds)
    (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (pc : BitVec 64) (imm : BitVec 13)
    (rs1 : BitVec 5) (hrs1 : rs1 ≠ 0#5) (op : bop) (v1 : BitVec 64) :
    Obl.fuels B ℵ ∗ Wit.layers Rw ∗ retriesPaid B cpu ∗
    instr (GF := GF) pc false (instruction.BTYPE (imm, regidx.Regidx 0#5, regidx.Regidx rs1, op)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) v1 ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗
        pcIs cpu (if bcond op v1 0#64 then pc + BitVec.signExtend 64 imm else pc + instrLen false) -∗
        ctxTok cpu curCtx -∗ gpr cpu rs1 (DFrac.own 1) v1 -∗ Wit.creds Rw -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  iintro ⟨Hf, HRw, #Hrp, #HI, H⟩
  ihave %hp := instr_pure pc false _ $$ HI
  iapply (wpLoopIn_m_instr_tok_obl B cpu Rw dq c c hok pc _ _ _ _
    (execSpec_btypez cpu dq c pc _ imm rs1 hrs1 op v1
      (jumpTgt_even_13 pc imm hp.1 (instrWf_btype hp.2))))
  iframe Hf HRw HI H
  iframe #

/-! ## The fuel of a lap -/

/-- `n` large units of each obligation of `B`: the boundaries of `n` instructions. -/
def lapFuels (B : OblIds) : Nat → IProp GF
  | 0 => iprop(emp)
  | n + 1 => iprop(Obl.fuels B ℵ ∗ lapFuels B n)

/-- The measure of `n` large units. -/
def lapMeasure : Nat → Measure
  | 0 => 0
  | n + 1 => lapMeasure n + ℵ

/-- The package of a witness that pays a lap of `n` instructions at each credit: `n` large units
of each obligation of `B`, at the layer `ℓ`. -/
def lapPackage (B : OblIds) (ℓ : Layer) (n : Nat) : OblMap (Layer × Measure) :=
  ∅ ∪ (FiniteMap.ofSet (ℓ, lapMeasure n) B : OblMap (Layer × Measure))

/-- The fuel `lapMeasure n` of each obligation of `B` is `n` large units of each. -/
theorem lapFuels_of_set (B : OblIds) (ℓ : Layer) :
    ∀ n : Nat, ([∗set] f ∈ B, Obl.fuel (GF := GF) f ℓ (lapMeasure n)) ⊢ lapFuels B n
  | 0 => by
    iintro -
    unfold lapFuels
    iempintro
  | n + 1 => by
    iintro H
    unfold lapMeasure
    icases (Obl.fuel_add_set B ℓ (lapMeasure n) ℵ).1 $$ H with ⟨Hn, H1⟩
    unfold lapFuels
    isplitl [H1]
    · iapply Obl.fuels_init B ℵ ℓ $$ H1
    · iapply lapFuels_of_set B ℓ n $$ Hn

/-- **A credit pays a lap**: a credit of the obligation witness `k`, with the package of a lap
of `n` instructions, pays out `n` large units of each obligation of `B` and lowers the
witness's budget. -/
theorem lap_refill (k : OblId) (ℓw : Layer) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat) :
    Wit.fuels k ℓw α (lapPackage B ℓ n) ⊢@{IProp GF} Wit.cred k 1 ==∗
      ∃ α₀ : Fuel, ⌜α₀ < α⌝ ∗ Wit.fuels k ℓw α₀ (lapPackage B ℓ n) ∗ lapFuels B n := by
  have hmap : ([∗map] f ↦ lm ∈ lapPackage B ℓ n, Obl.fuel (GF := GF) f lm.1 lm.2) ⊣⊢
      [∗set] f ∈ B, Obl.fuel f ℓ (lapMeasure n) := by
    unfold lapPackage
    rw [OblMap.empty_union]
    exact BigSepM.bigSepM_ofSet _ B (ℓ, lapMeasure n)
  iintro Hfu Hcr
  imod Wit.fuels_decr k ℓw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
  imodintro
  iexists α₀
  iframe Hfu
  isplitr
  · ipureintro
    exact hlt
  iapply lapFuels_of_set B ℓ n
  iapply hmap.1 $$ HP

/-- Filling the package of a lap from the obligations' fuel, at a layer above the witness's. -/
theorem lapPackage_fill (k : OblId) (ℓw : Layer) (α : Fuel) (B : OblIds) (ℓ : Layer) (n : Nat)
    (hl : ℓw < ℓ) :
    Wit.fuels k ℓw α ∅ ⊢@{IProp GF} ([∗set] f ∈ B, Obl.fuel f ℓ (lapMeasure n * ▽)) ==∗
      Wit.fuels k ℓw α (lapPackage B ℓ n) :=
  Wit.fuels_add_map k ℓw α ∅ B ℓ (lapMeasure n) hl

end MachCSL
