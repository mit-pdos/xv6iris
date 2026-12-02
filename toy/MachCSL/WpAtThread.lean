/-
MachCSL: the weakest precondition of a sub-computation at one thread and its bill (lane
`mach-toy`, task M2a).

`swp` holds at every thread and every bill whose retries are paid (`MachCSL.Wp`).  A rule with a
fairness witness of `fresh i t a` cannot be stated with it: the witness names the thread `i`, and
a rule stated with `swp` holds at every thread, so at a thread other than `i` it would give a
step that does not attempt the assumption.  `swpAt i B cpu m Φ` is `swp` at the thread `i` and
the bill `B` alone.

* The laws: `swpAt_ret`, `swpAt_mono`, `swpAt_bind`; the passage `swp_swpAt`; the two mixed
  binds `swpAt_bind_swp` (a uniform head, the rest at the thread) and `swpAt_swp_bind`; closing
  a cycle at the thread, `swpAt_wpHartIn`.
* The stage specifications at a thread: `execSpecPPAt`, `execSpecPAt`, `execSpecClkAt`,
  `execSpecAt`, with the passages `execSpecPP.at`, `execSpecPAt.clk` and the frames
  `execSpecPPAt.pre`, `execSpecPPAt.tokFrame`, `execSpecClkAt.tokFrame`.
* A leaf at a thread: `swpAt_memRead_wit`, a plain RAM load at the thread `i` that names a
  fairness witness of `fresh i t a` and hands its continuation the outcome.  Uniform in the
  counts, the outcome of a refused attempt is a credit or a past grant, `Fair.cred kw 1 ∨
  Fair.granted (fresh i t a) (e + 1)`; at exact counts, the second case is excluded
  (`wpHartAt_load_wit`).

What this file does not have, and why, is in `claude-notes/projects/liveness/mach-toy/briefs/
M2a-report.md`: a stage built from the main tree's uniform proofs and one leaf at a thread needs
the symbolic execution (`swp_run`, `MachCSL/Tactics.lean`) on goals at a thread, and it runs on
`swp` goals only.
-/
import MachCSL.WpCycleDefs
import MachCSL.WpAtWait

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## `swp` at one thread and its bill -/

/-- The weakest precondition of the sub-computation `m` at the thread `i` and the bill `B`:
given a context `C`, that the bill's retries are paid and the hart's weakest precondition at
`i` and `B` after each result, the hart's weakest precondition at `i` and `B` before `m`. -/
def swpAt (i : ThreadId) (B : OblIds) (cpu : CPU) {X : Type} (m : SailM X)
    (Φ : X → IProp GF) : IProp GF := iprop%
  ∀ C : SailM X → SailM Unit, ⌜MCtx C⌝ →
    retriesPaid B cpu -∗ (∀ v : X, Φ v -∗ wpHartIn i B cpu (C (pure v))) -∗
      wpHartIn i B cpu (C m)

variable {i : ThreadId} {B : OblIds} {cpu : CPU}

/-- **The passage**: what holds at every thread and bill holds at one. -/
theorem swp_swpAt {X : Type} (m : SailM X) (Φ : X → IProp GF) :
    swp cpu m Φ ⊢ swpAt i B cpu m Φ := by
  unfold swp swpAt
  iintro H %C %hC #Hrp Hk
  iapply H $$ %i %B %C %hC Hrp Hk

theorem swpAt_ret {X : Type} (x : X) (Φ : X → IProp GF) :
    Φ x ⊢ swpAt i B cpu (pure x) Φ := by
  unfold swpAt
  iintro HΦ %C %_ #- H
  iapply H $$ HΦ

theorem swpAt_mono {X : Type} (m : SailM X) (Φ Ψ : X → IProp GF) :
    (∀ v, Φ v -∗ Ψ v) ∗ swpAt i B cpu m Φ ⊢ swpAt i B cpu m Ψ := by
  unfold swpAt
  iintro ⟨HΦΨ, Hswp⟩ %C %hC #Hrp H
  iapply Hswp $$ %C %hC Hrp
  iintro %v HΦ
  iapply H
  iapply HΦΨ $$ HΦ

/-- The bind law at a thread. -/
theorem swpAt_bind {X Y : Type} (m : SailM X) (f : X → SailM Y) (Φ : Y → IProp GF) :
    swpAt i B cpu m (fun v => swpAt i B cpu (f v) Φ) ⊢ swpAt i B cpu (m >>= f) Φ := by
  unfold swpAt
  iintro Hswp %C %hC #Hrp H
  iapply Hswp $$ %(fun m' : SailM X => C (m' >>= f)) %(MCtx.bind f C hC) Hrp
  iintro %v Hinner
  isimp only [pure_bind]
  iapply Hinner $$ %C %hC Hrp H

/-- **A uniform head and the rest at the thread**: the bind law with the head's rule stated
with `swp`. -/
theorem swpAt_bind_swp {X Y : Type} (m : SailM X) (f : X → SailM Y) (Φ : Y → IProp GF) :
    swp cpu m (fun v => swpAt i B cpu (f v) Φ) ⊢ swpAt i B cpu (m >>= f) Φ := by
  iintro H
  iapply swpAt_bind
  iapply swp_swpAt $$ H

/-- A head at the thread and a uniform rest. -/
theorem swpAt_swp_bind {X Y : Type} (m : SailM X) (f : X → SailM Y) (Φ : Y → IProp GF) :
    swpAt i B cpu m (fun v => swp cpu (f v) Φ) ⊢ swpAt i B cpu (m >>= f) Φ := by
  iintro H
  iapply swpAt_bind
  iapply swpAt_mono m (fun v => swp cpu (f v) Φ) (fun v => swpAt i B cpu (f v) Φ)
  iframe H
  iintro %v Hv
  iapply swp_swpAt $$ Hv

/-- **Closing a cycle at the thread**: a `swpAt` of the rest of the cycle whose postcondition is
the hart at the next boundary, at `i` and `B`, is the hart's weakest precondition at `i` and `B`,
where the bill's retries are paid. -/
theorem swpAt_wpHartIn (m : SailM Unit) :
    retriesPaid B cpu ⊢@{IProp GF}
      swpAt i B cpu m (fun _ => wpHartIn i B cpu (pure ())) -∗ wpHartIn i B cpu m := by
  unfold swpAt
  iintro #Hrp Hswp
  iapply Hswp $$ %(fun m => m) %MCtx.id Hrp
  iintro %v HΦ
  cases v
  iexact HΦ

/-! ## The stage specifications at a thread -/

/-- `execSpecPP` at the thread `i` and the bill `B`. -/
def execSpecPPAt (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (p : Privilege) (c : MConf)
    (p' : Privilege) (c' : MConf) (ast : instruction) (pc npc₀ npc : BitVec 64)
    (P Q : IProp GF) : Prop :=
  ∀ Φ : ExecutionResult → IProp GF,
    confCells cpu dq p c ∗ Register.PC ↦ᵣ[cpu] pc ∗ Register.nextPC ↦ᵣ[cpu] npc₀ ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ Register.PC ↦ᵣ[cpu] pc -∗ Register.nextPC ↦ᵣ[cpu] npc -∗ Q -∗
        Φ (ExecutionResult.Retire_Success ()))
    ⊢ swpAt i B cpu (Functions.execute ast) Φ

/-- `execSpecPPAt` started in machine mode. -/
abbrev execSpecPAt (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (p' : Privilege) (c' : MConf) (ast : instruction) (pc npc₀ npc : BitVec 64) (P Q : IProp GF) :
    Prop :=
  execSpecPPAt i B cpu dq Privilege.Machine c p' c' ast pc npc₀ npc P Q

/-- `execSpecClk` at the thread `i` and the bill `B`. -/
def execSpecClkAt (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c : MConf)
    (p' : Privilege) (c' : MConf) (ast : instruction) (pc npc₀ npc : BitVec 64) (P Q : IProp GF) :
    Prop :=
  ∀ ip mt : BitVec 64, execSpecPAt i B cpu dq c p' c' ast pc npc₀ npc
    iprop(P ∗ Register.mip ↦ᵣ[cpu] ip ∗ Register.mtime ↦ᵣ[cpu] mt)
    iprop(Q ∗ ∃ ip' mt' : BitVec 64, Register.mip ↦ᵣ[cpu] ip' ∗ Register.mtime ↦ᵣ[cpu] mt')

/-- `execSpecPAt` staying in machine mode. -/
abbrev execSpecAt (i : ThreadId) (B : OblIds) (cpu : CPU) (dq : DFrac) (c c' : MConf)
    (ast : instruction) (pc npc₀ npc : BitVec 64) (P Q : IProp GF) : Prop :=
  execSpecPAt i B cpu dq c Privilege.Machine c' ast pc npc₀ npc P Q

/-- **The passage of an execute stage**: the main tree's execute-stage fact holds at a thread. -/
theorem execSpecPP.at {dq : DFrac} {p : Privilege} {c : MConf} {p' : Privilege} {c' : MConf}
    {ast : instruction} {pc npc₀ npc : BitVec 64} {P Q : IProp GF}
    (h : execSpecPP cpu dq p c p' c' ast pc npc₀ npc P Q) :
    execSpecPPAt i B cpu dq p c p' c' ast pc npc₀ npc P Q := fun Φ =>
  (h Φ).trans (swp_swpAt _ _)

/-- An execute stage at a thread that ignores the clock cells passes them through. -/
theorem execSpecPAt.clk {dq : DFrac} {c : MConf} {p' : Privilege} {c' : MConf}
    {ast : instruction} {pc npc₀ npc : BitVec 64} {P Q : IProp GF}
    (h : execSpecPAt i B cpu dq c p' c' ast pc npc₀ npc P Q) :
    execSpecClkAt i B cpu dq c p' c' ast pc npc₀ npc P Q := by
  intro ip mt Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨HP, Hmip, Hmtime⟩, HΦ⟩
  iapply (h Φ)
  iframe
  inext
  iintro HmConf HPC HnextPC HQ
  iapply HΦ $$ HmConf HPC HnextPC [HQ Hmip Hmtime]
  iframe
  try (iexists ip, mt; iframe)

/-- Strengthening the precondition of an execute stage at a thread. -/
theorem execSpecPPAt.pre {dq : DFrac} {p : Privilege} {c : MConf} {p' : Privilege} {c' : MConf}
    {ast : instruction} {pc npc₀ npc : BitVec 64} {P Q : IProp GF}
    (h : execSpecPPAt i B cpu dq p c p' c' ast pc npc₀ npc P Q) {P' : IProp GF} (hP : P' ⊢ P) :
    execSpecPPAt i B cpu dq p c p' c' ast pc npc₀ npc P' Q := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HP, HΦ⟩
  iapply (h Φ)
  iframe HmConf HPC HnextPC HΦ
  iapply hP $$ HP

/-- An execute stage at a thread framed by the two halves of the context token. -/
theorem execSpecPPAt.tokFrame [CurCtx] {dq : DFrac} {p : Privilege} {c : MConf} {p' : Privilege}
    {c' : MConf} {ast : instruction} {pc npc₀ npc : BitVec 64} {P Q : IProp GF}
    (h : execSpecPPAt i B cpu dq p c p' c' ast pc npc₀ npc P Q) :
    execSpecPPAt i B cpu dq p c p' c' ast pc npc₀ npc iprop(resvAny cpu ∗ ownCtx cpu curCtx ∗ P)
      iprop(ctxTok cpu curCtx ∗ Q) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hresv, Hown, HP⟩, HΦ⟩
  iapply (h Φ)
  iframe HmConf HPC HnextPC HP
  inext
  iintro HmConf HPC HnextPC HQ
  iapply HΦ $$ HmConf HPC HnextPC [Hresv Hown HQ]
  isplitl [Hresv Hown]
  · iapply ctxTok_of_resvAny cpu curCtx
    iframe
  · iexact HQ

/-! ## A leaf at a thread: a plain load with a fairness witness -/

/-- **A plain RAM load at the thread `i` with a fairness witness** of `fresh i t a`, allocated
at the count `e`, uniform in the counts, at any bill.  The caller shows, at the machine it is
handed, that store `t` exists and that the load can be answered.  For the view `tv` the load
reads at, the continuation gets the answer `v`, the machine after the load, `£ 1`, and the
outcome: `t ≤ tv`, the load is granted; or `tv < t`, it is refused, and the witness has a
credit, or the assumption was granted before (`Fair.granted (fresh i t a) (e + 1)`).  At exact
counts the second case is excluded (`wpHartAt_load_wit`); floor receipts for the grants of
`fresh` in the hart's weakest precondition would exclude it here. -/
theorem swpAt_memRead_wit {X : Type} (req : MemRequest)
    (k : InstructionEffect.ret (.memRead req) → SailM X) (Φ : X → IProp GF)
    (hp : akPlain req.accessKind = true) (hr : ramBytes req.pa req.size)
    {t : Nat} {a : PAddr} (ha : ∃ j, j < req.size ∧ a = req.pa + BitVec.ofNat 64 j)
    {e : Nat} {kw : FairWitId} :
    Fair.wit kw (.fresh i t a) e ⊢@{IProp GF}
      (∀ σ, machInterp σ ={⊤,∅}=∗
        ⌜t ≤ σ.top ∧ ∃ v σ', evStep cpu (.memRead req) σ v σ'⌝ ∗
        ▷ ∀ (v : InstructionEffect.ret (.memRead req)) (tv : Nat),
          ⌜evStep cpu (.memRead req) σ v (σ.afterLoad cpu req.pa req.size tv) ∧ tv ≤ σ.top⌝ -∗
          £ 1 -∗
          (⌜t ≤ tv⌝ ∨ ⌜tv < t⌝ ∗ (Fair.cred kw 1 ∨ Fair.granted (.fresh i t a) (e + 1)))
            ={∅,⊤}=∗
            machInterp (σ.afterLoad cpu req.pa req.size tv) ∗ swpAt i B cpu (k v) Φ) -∗
      swpAt i B cpu (.impure (.inl (.ok (.memRead req))) k) Φ := by
  iintro #Hw H
  unfold swpAt
  iintro %C %hC #Hrp Hcont
  rw [hC.1]
  iunfold wpHartIn
  iintro %c
  iapply wpHartAt_lift_gen
  iintro %tp %g %h %hi %⟨_, hl⟩ ⟨Hσ, Ha⟩
  imod H $$ %g.m Hσ with ⟨%⟨htop, v₀, σ₀, hev₀⟩, H⟩
  imodintro
  isplitr
  · ipureintro
    exact ⟨C (k v₀), σ₀, Or.inl ⟨v₀, rfl, hev₀⟩⟩
  iintro %m' %σ' %hs
  have hps := primStep_hart_live hl hs
  obtain ⟨tv, htv, hσ', hmoves⟩ := Fairness.loadMoves_move hi hl hp hr hps
  rw [List.append_nil] at hmoves
  change σ' = g.m.afterLoad cpu req.pa req.size tv at hσ'
  subst hσ'
  have hs' := hs
  unfold hartStep at hs'
  rcases hs' with ⟨v, rfl, hev⟩ | ⟨hb, -⟩
  case inr => exact absurd hb (not_blockedStep_plain hp)
  imodintro
  isplitr
  · ileft
    ipureintro
    exact SailBelow.event _ (fun v => C (k v)) v
  iexists ∅, {kw}
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_singleton $$ Hw
  iintro %mv %hmv - HO Hc
  rw [← hmv] at hmoves
  have e0 : hartObsM cpu (.impure (.inl (.ok (.memRead req))) (fun v => C (k v))) g.m = [] := rfl
  rw [e0, List.append_nil]
  by_cases htt : t ≤ tv
  · inext
    iintro Hcr
    imod H $$ %v %tv %⟨hev, htv⟩ Hcr [] with ⟨Hσ', Hswp⟩
    · ileft
      ipureintro
      exact htt
    imodintro
    iframe Hσ' Ha Hc
    ihave Hwp := Hswp $$ %C %hC Hrp Hcont
    iunfold wpHartIn at Hwp
    iapply Hwp
  · have hlt : tv < t := Nat.lt_of_not_le htt
    have hdrop : mv (.fresh i t a) = .drop := hmoves.fresh_eq_drop t a ha htop hlt
    have hO := Fair.outcomes_singleton (GF := GF) mv kw (.fresh i t a) e
    rw [hdrop] at hO
    ihave HO := hO $$ Hw HO
    inext
    iintro Hcr
    imod H $$ %v %tv %⟨hev, htv⟩ Hcr [HO] with ⟨Hσ', Hswp⟩
    · iright
      iframe HO
      ipureintro
      exact hlt
    imodintro
    iframe Hσ' Ha Hc
    ihave Hwp := Hswp $$ %C %hC Hrp Hcont
    iunfold wpHartIn at Hwp
    iapply Hwp

end MachCSL
