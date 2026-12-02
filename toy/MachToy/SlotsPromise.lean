/-
MachToy: the slots of the client with promises, its global formula, and its boot hook as a
statement (task A4).

The client with promises fills stage 2 of adequacy (`riscvPowerAdequacy`,
`MachCSL/Adequacy.lean`) as the client that makes no promise does (`MachToy/Safe.lean`), with
three changes.  Its group is the toy's (`toyGroup`, `MachToy/Group.lean`) at every record.  Its
trace predicate is the toy's (`toyObsPredAt`, `MachToy/TracePred.lean`), with the birth and
hooks of that file.  Its trace specification is `toyG` (`MachToy/ItemsOnTraces.lean`), which
the global formula `toyGlobal` guarantees.  The crash slot (`writeCrash`), the mirror
(`writeMirror`), the sync slots (`toyTk`, `toyHk`), the application's slots and the
user-boundary slots are those of `Safe.lean`.

The toy's trace predicate reads the durable fact at the disk's ghost name, but stage 2 hands the
trace slot only the history's name.  So the birth's value is the disk's name: the birth returns
the name it is handed (`toyBirth`), and `toyBorn` records that it did.  Stage 2 tells every
boot and the global formula `toyBorn`, which makes the record's trace predicate the toy's
(`toyRecord_obsPred`).

`toyRecord` is the record stage 2 builds with these slots.  `ToyBootHook` is the premise `Hboot`
of stage 2 at these slots, in the form stage 2 takes it; `toyHG` is its premise `HG` at `toyG`,
proved from `toyGlobal`.  `toyRecord_obsPred`, `toyRecord_crashPred`, `toyRecord_modelGS` and
`toyRecord_temporalGS` are the facts about the record that a client's boot reads, as
`Safe.lean` reads them for `toyBoot`.  In stage 2's premises Lantana's model and temporal layer
are binders, so a premise's statement is at the binders `M` and `T`; the last two facts rewrite
them to the record's.
-/
import MachToy.Slots
import MachToy.TracePred
import MachToy.Group
import MachToy.Boot

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open Lantana (OblId Parent OblMap ModelGS TemporalGS)
open scoped Lantana Lantana.TrSpec

section
variable {GF : BundledGFunctors.{0}}

/-! ## The birth: the disk's name -/

/-- What the birth says of where it kept the machine's names: its value is the disk's name. -/
def toyBorn (γdisk _γsw _γreg _γst : GName) (c : GName) : Prop := c = γdisk

/-- **The birth**: it returns the disk's name, and yields nothing to the two slots. -/
theorem toyBirth (γdisk γsw γreg γst : GName) :
    ⊢@{IProp GF} |==> ∃ c : GName, ⌜toyBorn γdisk γsw γreg γst c⌝ ∗ iprop(True) ∗ iprop(True) := by
  imodintro
  iexists γdisk
  isplitr
  · ipureintro
    rfl
  isplitl [] <;> itrivial

/-! ## The record -/

section record
variable [MachGpreS GF]

/-- **The record stage 2 builds** with the toy's slots, at Lantana's model `M`, its temporal
layer `T`, the ledger `L`, the machine's ghost names and the birth's value `c`.  It is
`bootFixedGS` at the disk of `writeDiskBytes` bytes, the crash predicate `writeCrash`, the
sync slots `toyTk` and `toyHk`, the trace predicate `toyObsPredAt c`, the trivial application
slots and the empty user-boundary slots. -/
abbrev toyRecord (M : ModelGS Fairness.Idx GF) (T : TemporalGS Expr GState Obs GF)
    (L : LedgerGS GF) (γgen γstart γreg γdisk γswap γobs γhist γpow : GName) (c : GName) :
    MachFixedGS GF :=
  bootFixedGS M T L γgen γstart γreg γdisk writeDiskBytes γswap (writeCrash γdisk γswap)
    toyTk toyHk γobs (toyObsPredAt c γobs) γhist
    rxTagTriv (fun _ => inferInstance) (fun _ => inferInstance)
    killCredTriv inferInstance inferInstance
    consResTriv (fun _ _ _ => inferInstance)
    wildNone (fun _ => inferInstance) (fun _ => inferInstance)
    wildNone (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ _ => True)
    (fun _ => iprop(emp)) (fun _ _ => iprop(emp)) iprop(emp)
    (fun _ _ => iprop(emp)) (fun _ _ => inferInstance)
    (fun _ => iprop(emp)) (fun _ _ => iprop(emp)) (fun _ _ => inferInstance) γpow

variable [F : MachFixedGS GF] {M : ModelGS Fairness.Idx GF} {T : TemporalGS Expr GState Obs GF}
  {L : LedgerGS GF} {γgen γstart γreg γdisk γswap γobs γhist γpow c : GName}

/-- At the record, with the birth's value the disk's name, the record's trace predicate is the
toy's.  This is the premise `heq` of `toyGlobal`, and of the boot's set-up of the first UART. -/
theorem toyRecord_obsPred
    (hF : F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c)
    (hb : toyBorn γdisk γswap γreg γstart c) :
    MachFixedGS.obsPred (GF := GF) = toyObsPred := by
  have hc : c = γdisk := hb
  subst hc hF
  rfl

/-- At the record, the record's crash predicate is `writeCrash` at its disk's and swap
counter's names.  This is the premise `hc` of the disk's boot (`disk_boot`). -/
theorem toyRecord_crashPred
    (hF : F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c) :
    MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)) := by
  subst hF
  rfl

/-- At the record, Lantana's model is the record's. -/
theorem toyRecord_modelGS
    (hF : F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c) :
    M = MachFixedGS.modelGS (GF := GF) := by
  subst hF
  rfl

/-- At the record, Lantana's temporal layer is the record's. -/
theorem toyRecord_temporalGS
    (hF : F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c) :
    T = MachFixedGS.temporalGS (GF := GF) := by
  subst hF
  rfl

end record

/-! ## The group, at every record -/

variable [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]

/-- **The client's group** at the record `F` and the birth's value: the toy's group. -/
@[reducible] def toyGrp (F : MachFixedGS GF) (_ : GName) : @MachGroupGS GF F :=
  @toyGroup GF F _ _

variable [MachGpreS GF]

/-! ## The global formula -/

/-- **The global formula**, stage 2's premise `HG` at the toy's slots and trace specification
`toyG`: at the record, given the eras' always formula of the toy's group and the trace and crash
invariants, a model update to a formula that guarantees `toyG`.  It is `toyGlobal`: the
record's trace predicate is the toy's by `toyRecord_obsPred`, and the group's readings are the
toy's by definition. -/
theorem toyHG [F : MachFixedGS GF] (M : ModelGS Fairness.Idx GF)
    (T : TemporalGS Expr GState Obs GF) (L : LedgerGS GF)
    (γgen γstart γreg γdisk γswap γobs γhist γpow : GName) (c : GName)
    (hF : F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c)
    (hb : toyBorn γdisk γswap γreg γstart c) :
    @erasAlways GF F (toyGrp F c) ∗ obsInv ∗ crashInv ⊢@{IProp GF}
      |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ toyG) ∗ P := by
  have h := @toyGlobal GF F (toyGrp F c) (toyRecord_obsPred hF hb) rfl
  rw [toyRecord_modelGS hF, toyRecord_temporalGS hF]
  exact h

/-! ## The boot hook -/

variable (GF) in
/-- **The boot hook of the client with promises**: stage 2's premise `Hboot` at the toy's slots.
At every record stage 2 builds with them (`toyRecord`) and every value of the birth it records
(`toyBorn`), the boot with the client's first promises (`BootHook`, `MachCSL/Power.lean`) at the
toy's group, the static kernel map `toyKernelMap`, the pure projection `True`, the mirror
`writeMirror`, and the empty lent resource and turn. -/
def ToyBootHook : Prop :=
  ∀ [F : MachFixedGS GF] (M : ModelGS Fairness.Idx GF)
      (T : TemporalGS Expr GState Obs GF) (L : LedgerGS GF)
      (γgen γstart γreg γdisk γswap γobs γhist γpow : GName) (c : GName),
    F = toyRecord M T L γgen γstart γreg γdisk γswap γobs γhist γpow c →
    toyBorn γdisk γswap γreg γstart c →
    @BootHook GF F (toyGrp F c) toyKernelMap (fun _ => True) writeMirror
      (fun _ _ => iprop(emp)) (fun _ => iprop(emp))

end

end MachToy
