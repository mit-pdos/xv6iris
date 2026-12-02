/-
MachCSL on Lantana: the power thread on the crash registry, as statements (task P0).

This file states, without proving them, the last part of the base on Lantana: the rule of the
power thread, with each era a group of Lantana's crash registry, and adequacy.  An *era* is the
time from a power-on to the next cut; its threads share a generation.  A *promise* is an
obligation with an until, made through the registry.  The *members* of an era's group are the
threads whose nodes its registry holds; the power thread is the *killer*, whose cut crashes them
all.  `claude-notes/projects/liveness/mach-toy/briefs/P0-design.md` is the design note.

Every statement is a definition in `Prop`.  Nothing here is proved but the small lemmas the
statements need.

The stand-ins.  Some definitions must change files of the base that this task may not edit:
the era's ghost names (`EraGS`), the fixed record (`MachFixedGS`), the state interpretation and
the certificate.  Each changed definition is stated here under a primed name, beside the name it
replaces.  The state interpretation of this file is `instStateInterp'`, made the local instance,
so that every weakest precondition and every guarantee below is read at it.  The device thread's
weakest precondition, which another task is building, is a placeholder of the planned shape
(`devWPAt'`).

The sections.

1. The changes to the fixed record: the era's names with its registry's names (`EraGS'`), and
   the cameras and names the base gains (`MachFixedGS'`).
2. The state interpretation with the era's group (`eraGroupInterp`, `instStateInterp'`).
3. The client's slots: the era's group (`EraReadings`, `MachGroupGS`, `eraSpec`).
4. The eras' always formula, which the power thread keeps (`erasAlways`).
5. The certificate and the weakest preconditions (`genCertAt'`, `hartWPAt'`, `devWPAt'`).
6. What a power-on hands the client (`powerBootRes'`, `forkedRecs`, `forkedWPs`).
7. The hooks of xv6 that stay (`TraceHook'`, `PowerHooks'`) and the boot (`BootHook'`).
8. The statements: the power-on (`PowerOnRule`), the cut (`PowerCutRule`), the power thread's
   rule (`PowerRule`), the forking device step (`DevForkRule`), and adequacy (`PowerAdequacy`).
-/
import MachCSL.Bills
import MachCSL.Ctx
import MachCSL.KMap
import MachCSL.WireInv
import Lantana.Trace.CrashRegistry
import Lantana.Trace.Adequacy.Safety

noncomputable section

namespace MachCSL

open Iris Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem LeanRV64D
open Lantana
open scoped Lantana.Measure Lantana.TrSpec Lantana.TrProp

variable {GF : BundledGFunctors.{0}}

/-! ## 1. The changes to the fixed record -/

/-- An era's ghost names with the names of the era's crash registry.  It replaces `EraGS`: the
real change adds the field `regNames` to `EraGS`, and the field to `MachGS` beside the era's
other names. -/
structure EraGS' extends EraGS where
  /-- The names of the era's crash registry. -/
  regNames : CrashRegistry.Names

/-- What the fixed record gains.  The era registry maps a generation to the era's names with its
registry's names (`registry'`, `registryName'`; the real change keeps the fields `registry` and
`registryName` of `MachFixedGS`, whose type changes with `EraGS`).  The record of the members of a
group needs a camera of its own (`memberG`): the state interpretation holds half of it, so the
camera is the machine's, and the client's tags do not enter it.  The power mirror is a ghost
variable over the generation and the power bit (`powerG`, `powerName`), in shares: the state
interpretation holds a half, the power thread a quarter, the eras' always formula a quarter. -/
class MachFixedGS' (GF : BundledGFunctors.{0}) [MachFixedGS GF] where
  /-- The camera of the era registry over `EraGS'`. -/
  registry' : GhostMapG GF Nat EraGS' RegMapF
  /-- The era registry: generation to its era's names. -/
  registryName' : GName
  /-- The camera of the records of a group's members. -/
  memberG : GhostVarG GF (List CrashRegistry.Member)
  /-- The camera of the power mirror. -/
  powerG : GhostVarG GF (Nat × Bool)
  /-- The power mirror. -/
  powerName : GName

attribute [reducible, instance] MachFixedGS'.registry' MachFixedGS'.memberG MachFixedGS'.powerG

/-! ## 2. The state interpretation with the era's group -/

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF]

/-- Generation `gen` runs era `E`, with its registry's names (persistent).  It replaces
`eraRegistered`. -/
def eraRegistered' (gen : Nat) (E : EraGS') : IProp GF :=
  ghost_map_elem (MachFixedGS'.registryName' (GF := GF)) DFrac.discard gen E

instance (gen : Nat) (E : EraGS') : Persistent (PROP := IProp GF) (eraRegistered' gen E) := by
  unfold eraRegistered'; infer_instance

/-- The era registry holds exactly the started generations.  It replaces `registryOk`. -/
def registryOk' (R : RegMapF EraGS') (n : Nat) : Prop :=
  ∀ k, (get? R k).isSome ↔ k < n

/-- The current era's interpretation, present exactly while the power is on.  It replaces
`eraCur`, with the same text over `EraGS'`. -/
def eraCur' (R : RegMapF EraGS') (g : GState) : IProp GF :=
  match g.pow with
  | true => iprop(∃ E : EraGS', ⌜get? R g.gen = some E⌝ ∗ eraInterp E.toEraGS g.m)
  | false => iprop(True)

/-- The power interpretation.  It replaces `powerInterp`, with the same text over `EraGS'`. -/
def powerInterp' (g : GState) : IProp GF := iprop%
  genAuth g.gen ∗ startAuth (startCount g) ∗
  (∃ R : RegMapF EraGS',
    ghost_map_auth (MachFixedGS'.registryName' (GF := GF)) (DFrac.own 1) R ∗
      ⌜registryOk' R (startCount g)⌝ ∗ eraCur' R g) ∗
  diskFixedInterp g

/-- A share `q` of the power mirror at generation `n` with the power at `on`.  The state
interpretation holds a half at the state's generation and power bit; the power thread and the
eras' always formula hold a quarter each. -/
def powerVar' (q : Qp) (n : Nat) (on : Bool) : IProp GF :=
  MachFixedGS'.powerName (GF := GF) ↪VAR{.own q} ((n, on) : Nat × Bool)

instance (q : Qp) (n : Nat) (on : Bool) : Timeless (PROP := IProp GF) (powerVar' q n on) := by
  unfold powerVar'; infer_instance

end fixed

/-- The generation of a hart or a device thread; the power thread has none. -/
def Expr.genOf : Expr → Option Nat
  | .hart gen _ _ => some gen
  | .dev gen _ _ _ => some gen
  | .power => none

/-- The threads of generation `n` in the pool `tp`, in the order of their ids. -/
def eraThreads (n : Nat) (tp : ThreadPool Expr) : List ThreadId :=
  (List.range tp.length).filter fun j => (tp[j]?.bind Expr.genOf) == some n

/-- No thread of the pool is of a later generation than the state's, and a thread of the
state's generation exists only while the power is on. -/
def PoolGens (g : GState) (tp : ThreadPool Expr) : Prop :=
  ∀ (j : ThreadId) (e : Expr) (n : Nat), tp[j]? = some e → e.genOf = some n → n ≤ g.gen ∧ (n = g.gen → g.pow = true)

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF]

/-- The state interpretation's part for the eras' groups, at the state `g` and the pool `tp`:
the pool's generations, half of the power mirror at the state's generation and power bit, and,
while the power is on, the outer half of the record of the current era's members, which are the
threads of the current generation.  The registry holds the other half.  A fork adds the forked
thread to both, and the cut takes this half to crash the group. -/
def eraGroupInterp (g : GState) (tp : ThreadPool Expr) : IProp GF :=
  iprop(⌜PoolGens g tp⌝ ∗ powerVar' (1 : Qp).half g.gen g.pow ∗
    match g.pow with
    | true => ∃ E : EraGS', eraRegistered' g.gen E ∗
        CrashRegistry.members E.regNames (eraThreads g.gen tp)
    | false => True)

/-- The state interpretation: the power interpretation, the trace conjunct at the events so far,
the ledger, and the part for the eras' groups.  It replaces `instStateInterp`, which lacks the
last conjunct. -/
@[instance_reducible] def instStateInterp' : Lantana.StateInterp Expr GState Obs GF where
  stateInterp g es tp := iprop(powerInterp' g ∗ obsInterp g es ∗ ledger tp ∗ eraGroupInterp g tp)

/-- MachCSL's program logic on Lantana at the state interpretation of this file.  It replaces
`instLantanaGS`. -/
@[instance_reducible] def instLantanaGS' : Lantana.LantanaGS Expr GState Obs Val GF where
  toTemporalGS := MachFixedGS.temporalGS
  toStateInterp := instStateInterp'
  forkPost _ _ := iprop(True)

end fixed

attribute [local instance 2000] instStateInterp' instLantanaGS'

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF]

theorem stateInterp'_eq (g : GState) (es : List Obs) (tp : ThreadPool Expr) :
    Lantana.stateInterp (GF := GF) g es tp =
      iprop(powerInterp' g ∗ obsInterp g es ∗ ledger tp ∗ eraGroupInterp g tp) := rfl

end fixed

/-! ## 3. The client's slots: the era's group

A client of the base chooses its kinds of promise (`Tag`), how they are read on traces, their
layers and the group's link.  The base fixes the rest of each era's group: its namespace, its
dead state "generation `g` is over" (`genDead g`), and the reading of that dead state.

The group's `CrashRegistry.Spec` cannot be a field of the fixed record.  Its two guarantees are
read through the state interpretation, which is built from the fixed record.  So the client's
slots are a second class, `MachGroupGS`, stated over the fixed record.  The readings are apart
from the class (`EraReadings`), because adequacy needs them before any ghost state exists. -/

/-- The readings of a client's promises, free of ghost state: for each generation, the readings
of the two sides of a promise with each tag and the reading of the link at the registered
tags. -/
structure EraReadings (Tag : Type) (GF : BundledGFunctors) where
  /-- The reading of the left side of a promise of generation `g` with tag `t`. -/
  left : Nat → Tag → TrSpec Expr GState Obs GF
  /-- The reading of the goal of a promise of generation `g` with tag `t`. -/
  goal : Nat → Tag → TrSpec Expr GState Obs GF
  /-- The reading of the link of generation `g`'s group at the registered tags. -/
  linkSpec : Nat → OblMap Tag → TrSpec Expr GState Obs GF

/-- The readings of era `g`'s group: the client's, with the dead state read as "the generation is
past `g`". -/
def EraReadings.era {Tag : Type} (Rd : EraReadings Tag GF) (g : Nat) :
    CrashRegistry.Readings Expr GState Obs (GF := GF) Tag where
  left := Rd.left g
  goal := Rd.goal g
  linkSpec := Rd.linkSpec g
  deadSpec := TrSpec.state fun σ _ => g < σ.gen

/-- The namespace of era `g`'s group.  The base fixes it; a client's invariants keep out of
`ndot nroot "eraGroup"`. -/
def eraGroupN (g : Nat) : Namespace := ndot (ndot nroot "eraGroup") g

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF]

/-- **The client's slots for the eras' groups.**  The type of the client's tags, with the two
cameras of the registry that depend on it; the readings; for each generation, the layer of a
promise with each tag and the link at the registered tags, timeless.  Two laws: the link
guarantees its reading, and "generation `g` is over" guarantees the goal of every promise of
generation `g`.  The second law is what lets the cut discharge every promise of the group.
In the real change the class is stated over `MachFixedGS` alone, and the ambient `MachGS`
carries it. -/
class MachGroupGS (GF : BundledGFunctors.{0}) [MachFixedGS GF] [MachFixedGS' GF] where
  /-- The kinds of promise. -/
  Tag : Type
  /-- The camera of the records of the promises: tag and parent. -/
  recordG : GhostMapG GF OblId (Tag × Parent) OblMap
  /-- The camera of the log of the registered promises. -/
  logG : MonoListG GF (OblId × Tag)
  /-- The readings. -/
  readings : EraReadings Tag GF
  /-- The layer of a promise of generation `g` with tag `t`. -/
  layer : Nat → Tag → Layer
  /-- The link of generation `g`'s group at the registered tags. -/
  link : Nat → OblMap Tag → IProp GF
  link_timeless : ∀ g tags, Timeless (link g tags)
  /-- The link guarantees its reading. -/
  guar_link : ∀ g tags, ⊢ link g tags ⊨ₜ readings.linkSpec g tags
  /-- "Generation `g` is over" guarantees the goal of every promise of generation `g`. -/
  guar_genDead : ∀ g t, ⊢ genDead g ⊨ₜ readings.goal g t

attribute [instance] MachGroupGS.link_timeless

/-- The cameras of the eras' registries: the machine's record of members, the client's records
and log. -/
@[reducible] instance [MachGroupGS GF] : CrashRegistryG GF (MachGroupGS.Tag (GF := GF)) where
  memberG := MachFixedGS'.memberG
  recordG := MachGroupGS.recordG
  logG := MachGroupGS.logG

instance (g : Nat) : Timeless (PROP := IProp GF) (genDead g) := by
  unfold genDead; infer_instance

/-- "Generation `g` is over" guarantees its reading: the generation is past `g`. -/
theorem guar_genDead_dead (g : Nat) :
    ⊢@{IProp GF} genDead g ⊨ₜ TrSpec.state fun (σ : GState) _ => g < σ.gen := by
  refine guar_state _ _ fun σ es tp => ?_
  rw [stateInterp'_eq]
  unfold powerInterp'
  iintro ⟨⟨⟨Hg, -⟩, -⟩, Hd⟩
  iapply genAuth_dead $$ Hg Hd

variable [MachGroupGS GF]

/-- **Era `g`'s group**: the client's readings at `g` with the base's dead state, the base's
namespace `eraGroupN g`, the client's layers and link at `g`, and the dead state "generation `g`
is over". -/
def eraSpec (g : Nat) : CrashRegistry.Spec Expr GState Obs (GF := GF) (MachGroupGS.Tag (GF := GF)) where
  toReadings := (MachGroupGS.readings (GF := GF)).era g
  N := eraGroupN g
  layer := MachGroupGS.layer (GF := GF) g
  link := MachGroupGS.link g
  guar_link := MachGroupGS.guar_link g
  dead := genDead g
  guar_dead := guar_genDead_dead g

/-- The dead state of an era's group is "generation `g` is over". -/
theorem eraSpec_dead (g : Nat) : (eraSpec (GF := GF) g).dead = genDead g := rfl

/-- "Generation `g` is over" guarantees the goal of every promise of era `g`'s group: the fact
the cut discharges the group with. -/
theorem guar_genDead_eraSpec (g : Nat) (t : MachGroupGS.Tag (GF := GF)) :
    ⊢@{IProp GF} genDead g ⊨ₜ (eraSpec g).goal t :=
  MachGroupGS.guar_genDead g t

end fixed

/-! ## 4. The eras' always formula

The registry of an era is an "always" formula.  A liveness item reads, at every position, the
registry of the era that is current there.  That needs one more "always" formula, whose content
switches from one era to the next at the power events: the power is off, or the power is on at
generation `g` and the content holds the record of era `g`'s registry.  Only the power thread's
steps switch eras, so the base keeps this formula, in the power-on and the cut.  Its reading is
free of ghost state, for adequacy. -/

/-- The namespace of the eras' always formula. -/
def erasN : Namespace := ndot nroot "eras"

/-- **The reading of the eras' always formula**: the power is off, or the power is on at some
generation `g` and, from here on, era `g`'s group's reading holds. -/
def erasReading {Tag : Type} (Rd : EraReadings Tag GF) : TrSpec Expr GState Obs GF :=
  TrSpec.state (fun σ _ => σ.pow = false) ∨ₛ
    TrSpec.exists fun g : Nat =>
      TrSpec.state (fun σ _ => σ.gen = g ∧ σ.pow = true) ∧ₛ □ₛ (Rd.era g).spec

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- The case of the eras' always formula at generation `n` and power `on`: nothing while the
power is off; while it is on, the era's names and the record of its registry. -/
def erasCase (n : Nat) (on : Bool) : IProp GF :=
  match on with
  | true => iprop(∃ E : EraGS', eraRegistered' n E ∗ CrashRegistry.registry (eraSpec n) E.regNames)
  | false => iprop(True)

/-- The content of the eras' always formula: a quarter of the power mirror at some generation
and power bit, and the case there. -/
def erasContent : IProp GF :=
  iprop(∃ (n : Nat) (on : Bool), powerVar' (1 : Qp).half.half n on ∗ erasCase n on)

/-- **The eras' always formula**: its content, always, read as `erasReading`.  Adequacy allocates
it with the power off; the power-on and the cut keep it. -/
def erasAlways : IProp GF :=
  alwaysIGuar erasN erasContent (erasReading (MachGroupGS.readings (GF := GF)))

instance : Persistent (PROP := IProp GF) erasAlways := by
  unfold erasAlways; infer_instance

end fixed

/-! ## 5. The certificate and the weakest preconditions

The certificate of an era's thread now includes the era's registry.  So every thread reaches its
era's registry, and a base lemma may open it with no new premise: the forking device step does,
to add the forked thread to the group. -/

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- The part of the certificate of generation `gen`, era `E`, that exists before the era's
registry is registered: born, started and registered.  It is `genCertAt` over `EraGS'`. -/
def genCertAt0' (gen : Nat) (E : EraGS') : IProp GF :=
  iprop(genBorn gen ∗ genStarted gen ∗ eraRegistered' gen E)

/-- **The certificate** of a thread of generation `gen`, era `E`: born, started, registered, and
the record of the era's registry.  Persistent.  It replaces `genCertAt`. -/
def genCertAt' (gen : Nat) (E : EraGS') : IProp GF :=
  iprop(genCertAt0' gen E ∗ CrashRegistry.registry (eraSpec gen) E.regNames)

instance (gen : Nat) (E : EraGS') : Persistent (PROP := IProp GF) (genCertAt0' gen E) := by
  unfold genCertAt0'; infer_instance

instance (gen : Nat) (E : EraGS') : Persistent (PROP := IProp GF) (genCertAt' gen E) := by
  unfold genCertAt'; infer_instance

/-- The weakest precondition of hart `cpu` of generation `gen`, era `E`, at thread `i`, the counts
`c` and the bill `B`, with `m` left of its cycle: given the certificate, the counts of the
assumptions thread `i` owns and half of the record of its bill, Lantana's weakest precondition.
It is `wpHartAt` stated at a generation and an era instead of the ambient ones, as the main
tree's `hartWP` was; the power-on forks threads of an era that is not the ambient one. -/
def hartWPAt' (gen : Nat) (E : EraGS') (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (cpu : CPU) (m : SailM Unit) : IProp GF :=
  iprop(genCertAt' gen E -∗ Fair.countsOn (fun f : Fairness.Idx => f.owner = i) c -∗
    billIs i B -∗ lWP (Expr.hart gen cpu m) @ i; ⊤ {{ fun v : Val => nomatch v }})

/-- **Placeholder** for the device thread's weakest precondition at a generation and an era, of
the planned shape: as `hartWPAt'`, for device `d`'s task `tid` with `m` left to run.  Task C2c
builds `wpDevAt` at the ambient era; the proof task binds this to it. -/
def devWPAt' (gen : Nat) (E : EraGS') (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (d : DevId) (tid : TaskId) (m : DevProg d) : IProp GF :=
  iprop(genCertAt' gen E -∗ Fair.countsOn (fun f : Fairness.Idx => f.owner = i) c -∗
    billIs i B -∗ lWP (Expr.dev gen d tid m) @ i; ⊤ {{ fun v : Val => nomatch v }})

/-- The power thread's weakest precondition at thread `i`. -/
def wpPower' (i : ThreadId) : IProp GF :=
  lWP Expr.power @ i; ⊤ {{ fun v : Val => nomatch v }}

end fixed

section ambient
variable [MachGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- The ambient era with the registry's names `γr`.  In the real change `γr` is a field of the
ambient instance, `MachGS.regNames`, and no definition below takes it as an argument. -/
@[reducible] def eraOf' (γr : CrashRegistry.Names) : EraGS' :=
  { toEraGS := MachGS.era (GF := GF), regNames := γr }

/-- The ambient generation's certificate.  It replaces `genCert`. -/
def genCert' (γr : CrashRegistry.Names) : IProp GF :=
  genCertAt' (genId (GF := GF)) (eraOf' (GF := GF) γr)

/-- The weakest precondition of the ambient generation's hart `cpu` at thread `i`, the counts `c`
and the bill `B`.  It replaces `wpHartAt`, whose text it keeps with `genCert'`. -/
def wpHartAt' (γr : CrashRegistry.Names) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (cpu : CPU) (m : SailM Unit) : IProp GF :=
  hartWPAt' (genId (GF := GF)) (eraOf' (GF := GF) γr) i c B cpu m

/-- **Placeholder**, of the planned shape: the weakest precondition of the ambient generation's
device `d`'s task `tid` at thread `i`, the counts `c` and the bill `B` (task C2c's `wpDevAt`, with
`genCert'`). -/
def wpDevAt' (γr : CrashRegistry.Names) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (d : DevId) (tid : TaskId) (m : DevProg d) : IProp GF :=
  devWPAt' (genId (GF := GF)) (eraOf' (GF := GF) γr) i c B d tid m

/-- **Placeholder**, of the planned shape: the uniform form, at every thread and every counts, at
the empty bill (task C2c's `wpDev`). -/
def wpDev' (γr : CrashRegistry.Names) (d : DevId) (tid : TaskId) (m : DevProg d) : IProp GF :=
  iprop(∀ (i : ThreadId) (c : Fairness.Idx → Nat), wpDevAt' γr i c ∅ d tid m)

end ambient

end MachCSL
