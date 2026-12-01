import MachCSL.Liveness.Idx
import MachCSL.Liveness.Arms
import MachCSL.Liveness.Cycle
import Lantana.ProgramLogic.OwnedActions

/-! # MachCSL's declared fairness assumptions, as actions owned by threads

This file declares MachCSL's five families of fairness assumptions to Lantana
(`instOwnedActions`, an instance of `Lantana.Fairness.OwnedActions Idx Expr GState`).  Each
assumption is named by an index of `MachCSL/Liveness/Idx.lean`, owned by the thread at the
position the index names (`Idx.owner`), and is the action of its family in
`MachCSL/Liveness/Fairness.lean` (`Idx.action`).  Lantana asks two laws of the declaration.
Every grant is a step of the owner: that is each family's `ownGrant`.  A grant from a
configuration where the action is enabled changes the owner's entry of the pool: that is each
family's `changes`, proved in `MachCSL/Liveness/Cycle.lean` 3.6.  Lantana's weakest
precondition takes the instance, and the declared assumptions are the owners' views of the
actions (`Lantana.Fairness.OwnedActions.toAssumptions`).

An arm is named by its position in the list of declared arms (`Spec.declaredArms`,
`MachCSL/Liveness/Arms.lean`).  A position past the list's end names the action that is never
enabled and never granted.

This file imports Lantana's lifting lemmas, through `Lantana/ProgramLogic/OwnedActions.lean`.
Nothing in the trusted base imports it. -/

namespace Fairness

open MachCSL
open Lantana (Cfg ThreadStep Trace)
open Lantana.Fairness (Action)

/-! ## The declaration -/

namespace Arm

variable {i k : Nat} {c c' : Cfg Expr GState}

/-- The action of the `k`-th declared arm, for the thread at `i`.  Past the list's end it is the
action that is never enabled and never granted. -/
def declared (i k : Nat) : Action (Cfg Expr GState) :=
  match Spec.declaredArms[k]? with
  | some a => action i a.d a.node a.m a.b
  | none => ⟨fun _ => False, fun _ _ => False⟩

/-- The declared arm's action at a position of the list. -/
theorem declared_of_get? {a : Spec.ArmDecl} (h : Spec.declaredArms[k]? = some a) :
    declared i k = action i a.d a.node a.m a.b := by
  unfold declared
  rw [h]

/-- Past the list's end, the declared arm is never enabled. -/
theorem not_enabled_declared_of_get? (h : Spec.declaredArms[k]? = none) :
    ¬ (declared i k).enabled c := by
  unfold declared
  rw [h]
  exact id

/-- Every grant of a declared arm is a step of the root. -/
theorem declared_ownGrant : (declared i k).OwnGrant i := by
  unfold declared
  split
  · exact ownGrant
  · exact fun h => h.elim

/-- A grant of a declared arm changes the root's entry. -/
theorem declared_changes (hg : (declared i k).grant c c') : c.1[i]? ≠ c'.1[i]? := by
  unfold declared at hg
  split at hg
  · exact changes hg
  · exact hg.elim

end Arm

namespace Idx

/-- The action of a declared assumption.  `tick i` is `Tick.action i`; `arm i k` is the `k`-th
declared arm for the thread at `i`; `fresh i t a` is `Fresh.action i t a`; `hart i` is
`Hart.action i`; `dma i tid` is the DMA write of the disk's task `tid`, `Dma.action i .virtio
tid`. -/
def action : Idx → Action (Cfg Expr GState)
  | .tick i => Tick.action i
  | .arm i k => Arm.declared i k
  | .fresh i t a => Fresh.action i t a
  | .hart i => Hart.action i
  | .dma i tid => Dma.action i .virtio tid

/-- The first law: every grant is a step of the owner. -/
theorem ownGrant : ∀ f : Idx, f.action.OwnGrant f.owner
  | .tick _ => Tick.ownGrant
  | .arm _ _ => Arm.declared_ownGrant
  | .fresh _ _ _ => Fresh.ownGrant
  | .hart _ => Hart.ownGrant
  | .dma _ _ => Dma.ownGrant

/-- The second law: a grant from a configuration where the action is enabled changes the owner's
entry.  `Tick` and `Arm` change it at every grant; `Fresh`, `Hart` and `Dma` where they are
enabled. -/
theorem grant_changes : ∀ (f : Idx) (c c' : Cfg Expr GState), f.action.enabled c →
    f.action.grant c c' → c.1[f.owner]? ≠ c'.1[f.owner]?
  | .tick _, _, _, _, hg => Tick.changes hg
  | .arm _ _, _, _, _, hg => Arm.declared_changes hg
  | .fresh _ _ _, _, _, hen, hg => Fresh.changes hen hg
  | .hart _, _, _, hen, hg => Hart.changes hen hg
  | .dma _ _, _, _, hen, hg => Dma.changes hen hg

end Idx

/-- MachCSL's declaration: the five families, each action owned by the thread its index
names. -/
instance instOwnedActions : Lantana.Fairness.OwnedActions Idx Expr GState where
  owner := Idx.owner
  action := Idx.action
  ownGrant := Idx.ownGrant
  grant_changes := Idx.grant_changes

/-- The declaration's owner is `Idx.owner`, by definition. -/
theorem owner_eq :
    Lantana.Fairness.OwnedActions.owner (Expr := Expr) (State := GState) = Idx.owner := rfl

/-- The declaration's action is `Idx.action`, by definition. -/
theorem action_eq :
    Lantana.Fairness.OwnedActions.action (Expr := Expr) (State := GState) = Idx.action := rfl

/-- Where every action of the five families is strongly fair, the declared assumptions hold. -/
theorem hold_of_strongFair {τ : Trace (Cfg Expr GState)}
    (ht : ∀ i, (Tick.action i).strongFair τ) (ha : ∀ i k, (Arm.declared i k).strongFair τ)
    (hf : ∀ i t a, (Fresh.action i t a).strongFair τ) (hh : ∀ i, (Hart.action i).strongFair τ)
    (hd : ∀ i tid, (Dma.action i .virtio tid).strongFair τ) :
    Lantana.Fairness.Assumptions.hold (Idx := Idx) τ :=
  Lantana.Fairness.OwnedActions.hold_of_strongFair fun
    | .tick i => ht i
    | .arm i k => ha i k
    | .fresh i t a => hf i t a
    | .hart i => hh i
    | .dma i tid => hd i tid

end Fairness
