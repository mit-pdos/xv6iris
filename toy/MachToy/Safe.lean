/-
MachToy: no thread of the machine with the toy kernel is ever stuck.

`toy_safe` is the power adequacy for a client that makes no promise
(`riscvPowerAdequacy_noPromise`, `MachCSL/Adequacy.lean`) at the toy's client.  Its conclusion
is item 1 of the toy's theorem (`noStuck`, `MachToy/Spec.lean`): on every run that satisfies
the bundle of hypotheses of MachCSL's liveness theorems (`Fairness.Hyps`), no thread is ever
stuck.  The run starts at the state of its first position, so stage 2's premise on the initial
state holds by `rfl`.

The client is the toy's boot client (`toyBoot`, `MachToy/Boot.lean`) and the slots of
`MachToy/Slots.lean`.  It has no fixed part of its own (`Unit`), makes no promise (the group
`noPromiseGroup`, with no kind of promise), and writes one sector (the crash predicate `writeCrash`).
The record's application slots are the trivial ones of `MachCSL/Resources.lean`: the tag
`rxTagTriv`, the kill credential `killCredTriv`, the console claim `consResTriv`, the two wild
credentials `wildNone`.  The user-boundary slots, the era's turn and the lent resource are
`emp`, and the entry's justification is `True`.

`toy_safe` holds at every functor list that has the machine's cameras (`MachGpreS`) and the
two cameras of the group at `Empty`.  `toy_safe_closed` is the same theorem at one such list,
`toyGF`: Lantana's cameras before allocation (slots 0 to 18, as in Lantana's
`Lantana/ToyMach/World.lean`), then one slot per camera of the machine and of the group.  Its
only hypothesis is the bundle.
-/
import MachToy.Boot
import MachToy.Slots

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open Lantana (Trace EventCfg)

/-- **No thread of the toy is ever stuck**, at every functor list with the machine's cameras
and the group's.  On every run with events that satisfies the bundle of hypotheses, no thread
is ever stuck. -/
theorem toy_safe (GF : BundledGFunctors.{0}) [MachGpreS GF]
    [GhostMapG GF Lantana.OblId (Empty × Lantana.Parent) Lantana.OblMap]
    [MonoListG GF (Lantana.OblId × Empty)]
    (τ : Trace (EventCfg Expr GState Obs)) (hh : Fairness.Hyps τ) : noStuck τ := by
  refine riscvPowerAdequacy_noPromise (GF := GF) writeDiskBytes (τ.seq 0).cfg.2
    -- the birth: no fixed part
    Unit (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ _ _ _ _ => True)
    (fun _ _ _ _ => by
      imodintro
      iexists ()
      isplitr
      · ipureintro; trivial
      isplitl [] <;> itrivial)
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
    -- the trace predicate and the record's application slots
    (fun γobs _ => obsPredAt γobs)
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
    (fun γobs c => obsPredAt_alloc_cl (fun _ => iprop(True)) γobs c)
    (fun γd γobs _ h on dk hs => trivPowerHook γd γobs h on dk hs)
    (fun _ _ _ => backId _ _ _)
    (fun γobs _ h e _ => trivUserExit γobs h e)
    (fun γobs _ h e _ _ _ _ => trivUserEnter _ _ γobs h e)
    -- the group, with no kind of promise
    (fun F _ => @noPromiseGroup GF F _ _)
    (fun F _ g => @noPromiseGroup_link GF F _ _ g)
    ?_ τ hh rfl
  -- the boot client, at the record literal
  intro F M T L γgen γstart γreg γd γsw γobs γhist γpow c hF _ n E gen σ hbf hdv _
  have heq : MachFixedGS.obsPred (GF := GF) = obsPredTriv := by
    subst hF
    unfold obsPredAt obsPredTriv obsFrag
    rfl
  have hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)) := by
    subst hF
    rfl
  have hM : M = MachFixedGS.modelGS (GF := GF) := by
    subst hF
    rfl
  rw [hM]
  exact @toyBoot GF F noPromiseGroup heq hc writeMirror (fun _ _ => iprop(emp)) (fun _ => iprop(emp))
    n E gen σ hbf hdv

/-! ## At a concrete functor list

`toyGF` is a list of the cameras the machine needs on Lantana, one slot per camera: Lantana's
cameras before allocation in slots 0 to 18, as in Lantana's world of its own toy
(`Lantana/ToyMach/World.lean`), over MachCSL's language and declared assumptions; the
machine's cameras of `MachGpreS` in slots 19 to 39; the group's two cameras at `Empty` in
slots 40 and 41.  It shows that the classes `toy_safe` assumes are instantiable, and it gives
the theorem with no hypothesis beyond the bundle. -/

section closed

open COFE Ordinals Ordinal Lantana Lantana.Model

/-- A ghost map's functor, the one `GhostMapG` asks for. -/
abbrev tgfGm (K V : Type) (H : Type → Type) [LawfulFiniteMap H K] : OFunctorPre :=
  constOF (HeapView K (Agree (DiscreteO V)) H)

/-- A mono list's functor, the one `MonoListG` asks for. -/
abbrev tgfMl (α : Type) : OFunctorPre := constOF (MonoList (DiscreteO α))

/-- The functor of saved trace predicates over MachCSL's runs with events. -/
abbrev tgfTrPred : OFunctorPre :=
  DiscreteFunOF fun _ : Trace (EventCfg Expr GState Obs) => LaterOF IdOF

/-- The contractivity of a ghost variable's functor, as `GhostVarG` expects it (instance search
would find Lantana's `constOFP_rFunctorContractive` instead). -/
abbrev tgfGvContractive (A : Type) : RFunctorContractive (GhostVarF A) :=
  @instRFunctorContractiveProdOF _ _ OFunctor.constOF_RFunctorContractive
    instRFunctorContractiveAgreeRFOfOFunctorContractive

/-- A ghost variable's slot. -/
abbrev tgfGv (A : Type) : GFunctor :=
  { F := ULiftOF (GhostVarF A)
    contractive := @ULiftOF.instRFunctorContractive _ (tgfGvContractive A) }

/-- **The toy's functor list.** -/
def toyGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (tgfGm OblId Bool OblMap)⟩
  | 5 => ⟨ULiftOF (tgfGm OblId OblNames OblMap)⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (tgfGm OblId GName OblMap)⟩
  | 9 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 10 => ⟨ULiftOF (tgfGm Parent OblIds ParentMap)⟩
  | 11 => ⟨ULiftOF (tgfGm ThreadId ThreadStatus ThreadMap)⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (tgfMl (Nat × RegEntry))⟩
  | 14 => ⟨DFracAgree.DFracAgreeRF tgfTrPred⟩
  | 15 => ⟨ULiftOF (tgfMl (HistEntry Expr GState Obs))⟩
  | 16 => ⟨ULiftOF (tgfGm ThreadId OblIds ThreadMap)⟩
  | 17 => ⟨ULiftOF (tgfGm FairWitId (Fairness.Idx × Nat) FairWitMap)⟩
  | 18 => ⟨ULiftOF (constOF (Fairness.Idx → MonoNat))⟩
  | 19 => ⟨ULiftOF (tgfGm Nat RegVal RegMapF)⟩
  | 20 => ⟨ULiftOF (tgfGm PAddr Hist MemF)⟩
  | 21 => ⟨ULiftOF (tgfGm PAddr GName MemF)⟩
  | 22 => ⟨ULiftOF (constOF MetaUR)⟩
  | 23 => ⟨ULiftOF MonoNatRF⟩
  | 24 => ⟨ULiftOF (tgfGm Nat Agent RegMapF)⟩
  | 25 => ⟨ULiftOF (tgfGm Nat ResvVal RegMapF)⟩
  | 26 => ⟨ULiftOF (tgfGm Nat CPU RegMapF)⟩
  | 27 => ⟨ULiftOF (tgfGm String Unit StrMapF)⟩
  | 28 => tgfGv (LockState × Nat)
  | 29 => ⟨ULiftOF (tgfGm Nat (BitVec 64) RegMapF)⟩
  | 30 => tgfGv (BitVec 44)
  | 31 => tgfGv DevVal
  | 32 => tgfGv (List Obs)
  | 33 => ⟨ULiftOF (tgfMl Obs)⟩
  | 34 => ⟨ULiftOF (tgfGm Nat (BitVec 8) DiskMapF)⟩
  | 35 => tgfGv LogMirror
  | 36 => ⟨ULiftOF (tgfGm Nat EraGS RegMapF)⟩
  | 37 => ⟨ULiftOF (tgfGm ThreadId BillRecord ThreadMap)⟩
  | 38 => tgfGv (List CrashRegistry.Member)
  | 39 => tgfGv (Nat × Bool)
  | 40 => ⟨ULiftOF (tgfGm OblId (Empty × Parent) OblMap)⟩
  | 41 => ⟨ULiftOF (tgfMl (OblId × Empty))⟩
  | _ => ⟨constOFU Unit⟩

/-- A ghost variable's slot of `toyGF`. -/
abbrev tgfGvG (A : Type) (n : Nat) (h : toyGF n = tgfGv A) : GhostVarG toyGF A :=
  { elemG := @ElemG.ofEqLift _ (GhostVarF A) (tgfGvContractive A) _ n h }

instance : WsatGpreS toyGF where
  inv := ElemG.ofEq 0 (by unfold toyGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold toyGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold toyGF; rfl)

instance : TlcGpreS toyGF where
  elem := (ElemG.ofEq 3 (by unfold toyGF; rfl)).ofLift

instance : InvGpreS toyGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

instance : OSatGpreS toyGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold toyGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold toyGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold toyGF; rfl) :
    ElemG toyGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold toyGF; rfl) :
    ElemG toyGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

instance : OWitGpreS toyGF where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold toyGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold toyGF; rfl) :
    ElemG toyGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

instance : OForestGpreS toyGF where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold toyGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold toyGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 16 (by unfold toyGF; rfl)⟩

instance : MHistGpreS toyGF where
  elem := (ElemG.ofEq 12 (by unfold toyGF; rfl) :
    ElemG toyGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

instance : OFairGpreS Fairness.Idx toyGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 17 (by unfold toyGF; rfl)⟩
  countsG := ElemG.ofEqLift 18 (by unfold toyGF; rfl)

instance : ModelGpreS Fairness.Idx toyGF where

instance : RegGpreS Expr GState Obs toyGF where
  listG := ⟨ElemG.ofEqLift 13 (by unfold toyGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold toyGF; rfl) }

instance : MonoListG toyGF (HistEntry Expr GState Obs) :=
  ⟨ElemG.ofEqLift 15 (by unfold toyGF; rfl)⟩

instance : TemporalGpreS Fairness.Idx Expr GState Obs toyGF where

/-- `MachGpreS` at the toy's functor list.  `mono_pre` carries a name, `γ`. -/
@[reducible] def toyGF_machGpreS (γ : GName) : MachGpreS toyGF :=
  { toTemporalGpreS := inferInstance
    ledger_pre := { billsG := ⟨ElemG.ofEqLift 37 (by unfold toyGF; rfl)⟩ }
    reg_pre := ⟨ElemG.ofEqLift 19 (by unfold toyGF; rfl)⟩
    mem_pre := ⟨⟨ElemG.ofEqLift 20 (by unfold toyGF; rfl)⟩, ⟨ElemG.ofEqLift 21 (by unfold toyGF; rfl)⟩,
      ElemG.ofEqLift 22 (by unfold toyGF; rfl)⟩
    mono_pre := ⟨ElemG.ofEqLift 23 (by unfold toyGF; rfl), γ⟩
    registry_pre := ⟨ElemG.ofEqLift 36 (by unfold toyGF; rfl)⟩
    auth_pre := ⟨ElemG.ofEqLift 24 (by unfold toyGF; rfl)⟩
    resv_pre := ⟨ElemG.ofEqLift 25 (by unfold toyGF; rfl)⟩
    dirty_pre := ⟨ElemG.ofEqLift 26 (by unfold toyGF; rfl)⟩
    lockset_pre := ⟨ElemG.ofEqLift 27 (by unfold toyGF; rfl)⟩
    lock_pre := tgfGvG _ 28 (by unfold toyGF; rfl)
    kmap_pre := ⟨ElemG.ofEqLift 29 (by unfold toyGF; rfl)⟩
    kptroot_pre := tgfGvG _ 30 (by unfold toyGF; rfl)
    dev_pre := tgfGvG _ 31 (by unfold toyGF; rfl)
    obsVar_pre := tgfGvG _ 32 (by unfold toyGF; rfl)
    obsHist_pre := ⟨ElemG.ofEqLift 33 (by unfold toyGF; rfl)⟩
    diskImg_pre := ⟨ElemG.ofEqLift 34 (by unfold toyGF; rfl)⟩
    mirror_pre := tgfGvG _ 35 (by unfold toyGF; rfl)
    member_pre := tgfGvG _ 38 (by unfold toyGF; rfl)
    power_pre := tgfGvG _ 39 (by unfold toyGF; rfl) }

/-- The group's camera of the records of the promises, at `Empty`. -/
instance toyGF_recordG : GhostMapG toyGF OblId (Empty × Parent) OblMap :=
  ⟨ElemG.ofEqLift 40 (by unfold toyGF; rfl)⟩

/-- The group's camera of the log of the registered promises, at `Empty`. -/
instance toyGF_logG : MonoListG toyGF (OblId × Empty) :=
  ⟨ElemG.ofEqLift 41 (by unfold toyGF; rfl)⟩

/-- **No thread of the toy is ever stuck**, at the toy's functor list: on every run with events
that satisfies the bundle of hypotheses, no thread is ever stuck. -/
theorem toy_safe_closed (τ : Trace (EventCfg Expr GState Obs)) (hh : Fairness.Hyps τ) :
    noStuck τ :=
  @toy_safe toyGF (toyGF_machGpreS 0) _ _ τ hh

end closed

end MachToy
