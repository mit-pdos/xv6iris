/-
MachToy: the toy's theorem from the boot hook of the client with promises (task A4).

`toyTheorem_of_bootHook` is the toy's theorem, all six items (`ToyTheorem`,
`MachToy/Spec.lean`), under one hypothesis: the boot hook of the client with promises at the
toy's functor list (`ToyBootHook toyPGF`, `MachToy/SlotsPromise.lean`).  Its proof is stage 2 of
adequacy (`riscvPowerAdequacy`, `MachCSL/Adequacy.lean`) at the trace specification `toyG` and
the trace property `ToyItems`, with the premise `toyG_external_subset` and the global formula
`toyHG`; `toyTheorem_of_items` (`MachToy/ItemsOnTraces.lean`) turns its conclusion into the six
items.  Every other premise of stage 2 is a slot of `SlotsPromise.lean` or `Safe.lean`, or a
hook of `TracePred.lean` and `Durable.lean`.

`toy_theorem` is the same theorem at every functor list with the machine's cameras
(`MachGpreS`) and the group's two cameras at the toy's tags.  `toyPGF` is one such list: the
list `toyGF` of `MachToy/Safe.lean` with the group's two slots, 40 and 41, at the toy's tags
`Tag` in place of `Empty`, and two slots more for the cameras the first UART's invariant for
the link allocates (`uart_boot`, `MachToy/UartRoot.lean`): 42, a ghost variable of the root's
current promise (`popsCur`), and 43, a mono list of the promises a waiter has seen.  No other
proof of a thread under its promise allocates a camera that `MachGpreS` does not hold.
-/
import MachToy.Safe
import MachToy.SlotsPromise

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open Lantana (Trace EventCfg OblId Parent OblMap)

/-- **The toy's theorem from the boot hook**, at every functor list with the machine's cameras
and the group's at the toy's tags: if the boot hook of the client with promises holds, then on
every run that satisfies the bundle of hypotheses the toy's six items hold. -/
theorem toy_theorem (GF : BundledGFunctors.{0}) [MachGpreS GF]
    [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
    (Hboot : ToyBootHook GF) : ToyTheorem :=
  toyTheorem_of_items fun τ hh =>
  riscvPowerAdequacy (GF := GF) writeDiskBytes (τ.seq 0).cfg.2
    -- the birth: the disk's name
    GName (fun _ => iprop(True)) (fun _ => iprop(True)) toyBorn toyBirth
    -- the crash predicate of the client that writes one sector
    (fun γd γsw _ _ _ => writeCrash γd γsw)
    (fun γd γsw _ _ _ => writeCrash_alloc iprop(True) (diskOf (τ.seq 0).cfg.2.m.devs) γd γsw)
    -- the sync slots
    (fun _ => toyTk) (fun _ => toyHk)
    -- the projection, the mirror, the lent resource, the era's turn, the swap
    (fun _ => True)
    (fun γd γsw _ _ _ dk => writeCrash_proj γd γsw dk)
    writeMirror (fun _ _ _ => iprop(emp))
    (fun _ _ => iprop(emp)) (fun _ _ => iprop(emp)) (fun _ _ => iprop(emp))
    (fun γd γsw γreg γst _ _ E gen dk => writeCrash_swap γd γsw γreg γst E gen dk iprop(emp))
    -- the toy's trace predicate, at the disk's name the birth returned
    (fun γobs c => toyObsPredAt c γobs)
    -- the record's application slots
    (fun _ => rxTagTriv) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ => killCredTriv) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => consResTriv) (fun _ _ _ _ => inferInstance)
    (fun _ => wildNone) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ => wildNone) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    -- the user-boundary slots
    (fun _ _ => True)
    (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ => iprop(emp))
    (fun _ _ _ => iprop(emp)) (fun _ _ _ => inferInstance)
    (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ => inferInstance)
    -- the trace predicate's birth and hooks
    (fun γobs c => toyObsPredAt_birth iprop(True) c γobs)
    (fun γd γobs c h on dk hs => toyPowerHook writeDiskBytes γd c γobs h on dk hs)
    (fun γobs c h => toyBack iprop(emp) c γobs h)
    (fun γobs c h e he => toyUserExit c γobs h e he)
    (fun γobs c h e _ he _ _ => toyUserEnter _ _ c γobs h e he)
    -- the toy's group, the trace specification, the global formula, the boot hook
    toyGrp toyG ToyItems toyG_external_subset toyHG Hboot
    τ hh rfl

/-! ## At the toy's functor list -/

section closed

open COFE Ordinals Ordinal Lantana Lantana.Model

/-- **The functor list of the client with promises**: `toyGF` with the group's two cameras at
the toy's tags (slots 40 and 41) and the first UART's two cameras for the link (slots 42 and
43). -/
def toyPGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 40 => ⟨ULiftOF (tgfGm OblId (Tag × Parent) OblMap)⟩
  | 41 => ⟨ULiftOF (tgfMl (OblId × Tag))⟩
  | 42 => tgfGv (OblId × Nat × Bool)
  | 43 => ⟨ULiftOF (tgfMl (OblId × Nat))⟩
  | n => toyGF n

/-- A ghost variable's slot of `toyPGF`. -/
abbrev tpgfGvG (A : Type) (n : Nat) (h : toyPGF n = tgfGv A) : GhostVarG toyPGF A :=
  { elemG := @ElemG.ofEqLift _ (GhostVarF A) (tgfGvContractive A) _ n h }

instance : WsatGpreS toyPGF where
  inv := ElemG.ofEq 0 (by unfold toyPGF toyGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold toyPGF toyGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold toyPGF toyGF; rfl)

instance : TlcGpreS toyPGF where
  elem := (ElemG.ofEq 3 (by unfold toyPGF toyGF; rfl)).ofLift

instance : InvGpreS toyPGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

instance : OSatGpreS toyPGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold toyPGF toyGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold toyPGF toyGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold toyPGF toyGF; rfl) :
    ElemG toyPGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold toyPGF toyGF; rfl) :
    ElemG toyPGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

instance : OWitGpreS toyPGF where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold toyPGF toyGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold toyPGF toyGF; rfl) :
    ElemG toyPGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

instance : OForestGpreS toyPGF where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold toyPGF toyGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold toyPGF toyGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 16 (by unfold toyPGF toyGF; rfl)⟩

instance : MHistGpreS toyPGF where
  elem := (ElemG.ofEq 12 (by unfold toyPGF toyGF; rfl) :
    ElemG toyPGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

instance : OFairGpreS Fairness.Idx toyPGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 17 (by unfold toyPGF toyGF; rfl)⟩
  countsG := ElemG.ofEqLift 18 (by unfold toyPGF toyGF; rfl)

instance : ModelGpreS Fairness.Idx toyPGF where

instance : RegGpreS Expr GState Obs toyPGF where
  listG := ⟨ElemG.ofEqLift 13 (by unfold toyPGF toyGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold toyPGF toyGF; rfl) }

instance : MonoListG toyPGF (HistEntry Expr GState Obs) :=
  ⟨ElemG.ofEqLift 15 (by unfold toyPGF toyGF; rfl)⟩

instance : TemporalGpreS Fairness.Idx Expr GState Obs toyPGF where

/-- `MachGpreS` at the functor list of the client with promises, with the name `0` for the
counter's camera (`mono_pre`), as `toy_safe_closed` takes it. -/
instance toyPGF_machGpreS : MachGpreS toyPGF :=
  { toTemporalGpreS := inferInstance
    ledger_pre := { billsG := ⟨ElemG.ofEqLift 37 (by unfold toyPGF toyGF; rfl)⟩ }
    reg_pre := ⟨ElemG.ofEqLift 19 (by unfold toyPGF toyGF; rfl)⟩
    mem_pre := ⟨⟨ElemG.ofEqLift 20 (by unfold toyPGF toyGF; rfl)⟩,
      ⟨ElemG.ofEqLift 21 (by unfold toyPGF toyGF; rfl)⟩,
      ElemG.ofEqLift 22 (by unfold toyPGF toyGF; rfl)⟩
    mono_pre := ⟨ElemG.ofEqLift 23 (by unfold toyPGF toyGF; rfl), 0⟩
    registry_pre := ⟨ElemG.ofEqLift 36 (by unfold toyPGF toyGF; rfl)⟩
    auth_pre := ⟨ElemG.ofEqLift 24 (by unfold toyPGF toyGF; rfl)⟩
    resv_pre := ⟨ElemG.ofEqLift 25 (by unfold toyPGF toyGF; rfl)⟩
    dirty_pre := ⟨ElemG.ofEqLift 26 (by unfold toyPGF toyGF; rfl)⟩
    lockset_pre := ⟨ElemG.ofEqLift 27 (by unfold toyPGF toyGF; rfl)⟩
    lock_pre := tpgfGvG _ 28 (by unfold toyPGF toyGF; rfl)
    kmap_pre := ⟨ElemG.ofEqLift 29 (by unfold toyPGF toyGF; rfl)⟩
    kptroot_pre := tpgfGvG _ 30 (by unfold toyPGF toyGF; rfl)
    dev_pre := tpgfGvG _ 31 (by unfold toyPGF toyGF; rfl)
    obsVar_pre := tpgfGvG _ 32 (by unfold toyPGF toyGF; rfl)
    obsHist_pre := ⟨ElemG.ofEqLift 33 (by unfold toyPGF toyGF; rfl)⟩
    diskImg_pre := ⟨ElemG.ofEqLift 34 (by unfold toyPGF toyGF; rfl)⟩
    mirror_pre := tpgfGvG _ 35 (by unfold toyPGF toyGF; rfl)
    member_pre := tpgfGvG _ 38 (by unfold toyPGF toyGF; rfl)
    power_pre := tpgfGvG _ 39 (by unfold toyPGF toyGF; rfl) }

/-- The group's camera of the records of the promises, at the toy's tags. -/
instance toyPGF_recordG : GhostMapG toyPGF OblId (Tag × Parent) OblMap :=
  ⟨ElemG.ofEqLift 40 (by unfold toyPGF; rfl)⟩

/-- The group's camera of the log of the registered promises, at the toy's tags. -/
instance toyPGF_logG : MonoListG toyPGF (OblId × Tag) :=
  ⟨ElemG.ofEqLift 41 (by unfold toyPGF; rfl)⟩

/-- The first UART's camera of the record of the root's current promise (`popsCur`). -/
instance toyPGF_popsG : GhostVarG toyPGF (OblId × Nat × Bool) :=
  tpgfGvG _ 42 (by unfold toyPGF; rfl)

/-- The first UART's camera of the promises a waiter has seen. -/
instance toyPGF_seenG : MonoListG toyPGF (OblId × Nat) :=
  ⟨ElemG.ofEqLift 43 (by unfold toyPGF; rfl)⟩

/-- **The toy's theorem from the boot hook**: if the boot hook of the client with promises holds
at the toy's functor list, then on every run that satisfies the bundle of hypotheses no thread
is ever stuck, the events are always well formed, the primary stores the flag, every secondary
leaves its spin, the first UART sends what it queues, and once the third byte is sent the
disk's sector holds the kernel's data. -/
theorem toyTheorem_of_bootHook (Hboot : ToyBootHook toyPGF) : ToyTheorem :=
  toy_theorem toyPGF Hboot

end closed

end MachToy
