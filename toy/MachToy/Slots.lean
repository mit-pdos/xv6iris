/-
MachToy: the slots of a client that makes no promise, claims nothing of its trace, and writes
one sector of its disk.

A client of the power adequacy on Lantana (`riscvPowerAdequacy_noPromise`,
`MachCSL/Adequacy.lean`) fills the slots of the machine's fixed record, the hooks the power
thread runs at power events, and the group of each era.  The toy makes no promise yet and
claims nothing of its trace, so each slot holds as little as the adequacy allows beside the
sector the kernel writes.

The group has no kind of promise: its type of tags is `Empty` (`noPromiseGroup`).  Its readings and
layers are empty functions, its link is `True` at every registered set of tags, and the link's
law is `guar_true`.  The group's two cameras are at `Empty`, so the toy's world must hold
them.

The crash predicate is the one of a client that writes one sector, `writeCrash`
(`MachToy/Durable.lean`): the sector's full fragments until its first drain, the durable fact
from then on, and the swap counter's authority.  Its birth, projection and swap hook are
`writeCrash_alloc`, `writeCrash_proj` and `writeCrash_swap` there, already in the forms stage
2 takes, over the disk's `writeDiskBytes` bytes and the mirror `writeMirror`.

The trace predicate is the trivial one, `obsPredAt`: the client's half of the history and
nothing about it.  Its hooks are ready in `MachCSL/Adequacy.lean`.  `trivPowerHook` wraps
`obsPredAt_step` with `powerHook_emp`, `trivUserExit` is `obsPredAt_uexit`, and
`trivUserEnter` wraps `obsPredAt_user` with `uenterHook_drop`.  The return path is `backId`,
used as it is.

The sync slots are copies of xv6's trivial ones (`Xv6/AppIface.lean`): a token that says
nothing and a hook that is its own continuation.
-/
import MachCSL.Adequacy
import MachToy.Durable

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std Std MachCSL

/-! ## The group, with no kind of promise -/

section group
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF Lantana.OblId (Empty × Lantana.Parent) Lantana.OblMap]
  [MonoListG GF (Lantana.OblId × Empty)]

/-- The readings of the toy's promises: there is no promise to read, and the link reads
nothing. -/
def noPromiseReadings : EraReadings Empty GF where
  left _ t := nomatch t
  goal _ t := nomatch t
  linkSpec _ _ := Lantana.TrSpec.true

/-- **The toy's group of each era**: no kind of promise, and the link `True`. -/
@[reducible] def noPromiseGroup : MachGroupGS GF where
  Tag := Empty
  recordG := inferInstance
  logG := inferInstance
  readings := noPromiseReadings
  layer _ t := nomatch t
  link _ _ := iprop(True)
  link_timeless _ _ := inferInstance
  guar_link _ _ := Lantana.guar_true
  guar_genDead _ t := nomatch t

/-- The toy's link holds at no promise. -/
theorem noPromiseGroup_link (g : Nat) : ⊢@{IProp GF} @MachGroupGS.link GF _ noPromiseGroup g ∅ :=
  true_intro

end group

section
variable {GF : BundledGFunctors.{0}}

/-! ## The sync slots -/

/-- The sync token: it says nothing. -/
@[reducible] def toyTk (_ : Nat) : IProp GF := iprop(True)

/-- The sync hook: it is its own continuation. -/
@[reducible] def toyHk (_ : Nat) (Q : IProp GF) : IProp GF := Q

variable [MachGpreS GF]

/-! ## The trace predicate's hooks

The trace predicate is `obsPredAt γobs`.  Its birth is `obsPredAt_alloc_cl` and its return
path `backId`, both of `MachCSL/Adequacy.lean`, used as they are. -/

/-- **The power hook** of the trivial trace predicate: the history moves by the power event,
and a power-on yields the trivial console claim and empty turn, origin ticket and
registration ticket. -/
theorem trivPowerHook (γdisk γobs : GName) (h : List Obs) (on : Bool) (dk : Nat → BitVec 8)
    (hs : traceShape h on) :
    diskImgAuthSized γdisk writeDiskBytes dk ∗ ▷ obsPredAt γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (diskImgAuthSized γdisk writeDiskBytes dk ∗ ▷ obsPredAt γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} (h ++ [powerEv on])) ∗
        (if on then iprop(emp)
         else iprop(consResTriv (obsBoots h + 1) [] ⟨[], [], [], none⟩ ∗ iprop(emp) ∗
           iprop(emp) ∗ iprop(emp)))) :=
  powerHook_emp on _ _ _ _ _ _
    (obsPredAt_step writeDiskBytes consResTriv (fun _ => iprop(emp)) (fun _ => .rfl)
      (fun _ => .rfl) γdisk γobs h on dk hs)

/-- **The user-exit hook** of the trivial trace predicate: the history moves, and the exit
mints empty claims. -/
theorem trivUserExit (γobs : GName) (h : List Obs) (e : Obs) :
    ▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [e])) ∗
        iprop(emp) ∗ iprop(emp)) :=
  obsPredAt_uexit γobs h e

/-- **The user-entry hook** of the trivial trace predicate: the history moves, and the
claim and the evidence handed to it are dropped. -/
theorem trivUserEnter (Cl Ev : IProp GF) (γobs : GName) (h : List Obs) (e : Obs) :
    Cl ∗ Ev ∗ ▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [e]))) :=
  uenterHook_drop Cl Ev _ _ _ (obsPredAt_user γobs h e)

end

end MachToy
