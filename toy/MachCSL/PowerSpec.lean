/-
MachCSL on Lantana: the power thread on the crash registry, as statements (task P0).

This file states, without proving them, the last part of the base on Lantana: the rule of the
power thread, with each era a group of Lantana's crash registry, and adequacy.  An *era* is the
time from a power-on to the next cut; its threads share a generation.  A *promise* is an
obligation with an until, made through the registry.  The *members* of an era's group are the
threads whose nodes its registry holds; the power thread is the *killer*, whose cut crashes them
all.  `claude-notes/projects/liveness/mach-toy/briefs/P0-design.md` is the design note.

Every statement is a definition in `Prop`.  Nothing here is proved but the small lemmas the
statements need, one namespace fact, and one check: the power thread's rule follows from the
power-on and the cut (`powerRule_of_on_cut`).

The design in four sentences.  The client's group is a second class over the fixed record
(`MachGroupGS`), because a group's `Spec` is read through the state interpretation.  The era's
registry sits in the era's names and in every thread's certificate.  The state interpretation
holds the outer half of the record of the era's members, which are the threads of the current
generation, so a fork and the cut, both steps, change it with no invariant of their own.  The
base keeps one more "always" formula, whose content holds the current era's registry, so that a
liveness item can read the current era's group at every position.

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
import MachCSL.Liveness.Hyps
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

/-- An era's group is apart from the eras' always formula: the cut opens the formula and then the
registry, at `⊤ \ ↑erasN`. -/
theorem eraGroupN_subset_diff_erasN (g : Nat) : (↑(eraGroupN g) : CoPset) ⊆ ⊤ \ ↑erasN := by
  intro p hp
  refine Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : "eraGroup" ≠ "eras") p
    ⟨nclose_subseteq (ndot nroot "eraGroup") g p hp, h'⟩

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

/-! ## 6. What a power-on hands the client

The main tree's `powerBootRes` (`MachCSL/Power.lean`), restated over `EraGS'` with the part of
the certificate that exists before the registry is registered.  Its helpers are restated under
primed names, because this file may not import `MachCSL.Power`.  Beside it, the power-on hands
the client, for each forked thread, the registry's record of its children and half of the
record of its bill (`forkedRecs`); and it asks back each forked thread's weakest precondition at
its thread id, at zero counts and at the bill the client chose (`forkedWPs`).

The forked threads' ids are `n + k`, where `n` is the length of the pool at the power-on and `k`
the thread's position in `powerFork`: the harts first, by their index, then the devices' roots.
The pool's shape is not fixed, so `n` is any number. -/

/-- The number of the model's registers.  It restates `regCount`. -/
def regCount' : Nat := 213

/-- Every register.  It restates `allRegs`. -/
def allRegs' : List Register := (List.range regCount').map Register.ofNat

open Iris.Std in
/-- The register map holding the whole file `f`.  It restates `regMapOf`. -/
def regMapOf' (f : RegFile) : RegMapF RegVal :=
  allRegs'.foldl (fun m r => insert m (regIdx r) (⟨r, f r⟩ : RegVal)) ∅

section fixed
variable [MachFixedGS GF]

open Iris.Std in
/-- The fully owned cells of a whole register file but the two interrupt pins.  It restates
`regCellsNoPins`. -/
def regCellsNoPins' (γ : GName) (f : RegFile) : IProp GF := iprop%
  [∗map] k ↦ v ∈ delete (delete (regMapOf' f) (regIdx Register.sig_seip)) (regIdx Register.sig_meip),
    γ ↪◯MAP[k] v

/-- Every byte history of the memory `m`, fully owned, in era `E`'s heap.  It restates
`memCells`. -/
def memCells' (E : EraGS) (m : MemF Hist) : IProp GF := iprop%
  [∗map] a ↦ H ∈ m, pointsTo (G := E.mem) a (DFrac.own 1) H

/-- The event a power step emits.  It restates `powerEv`. -/
def powerEv' (on : Bool) : Obs := if on then .powerOff else .powerOn

/-- What the client's trace hook yields at a power event.  It restates `powerYield`. -/
def powerYield' (Tn : Nat → IProp GF) (on : Bool) (h : List Obs) : IProp GF :=
  if on then iprop(emp)
  else iprop(MachFixedGS.consRes (GF := GF) (obsBoots h + 1) [] ⟨[], [], [], none⟩ ∗
    Tn (obsBoots h + 1) ∗ MachFixedGS.uClaimO (GF := GF) ∗
    MachFixedGS.uEraTok (GF := GF) (obsBoots h + 1))

variable [MachFixedGS' GF] [MachGroupGS GF]

/-- **What a power-on hands the boot client** of era `E`, generation `gen`, at the booted machine
`σ`.  It is the main tree's `powerBootRes` with the certificate's first part over `EraGS'`.  The
registry's record comes later, with the whole certificate. -/
def powerBootRes' [KernelMap] (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn : Nat → IProp GF) (E : EraGS') (gen : Nat)
    (σ : MState) : IProp GF := iprop%
  (∃ r : BitVec 44, E.kptRootName ↪VAR r) ∗
  genCertAt0' gen E ∗
  ([∗list] cpu ∈ cpus, regCellsNoPins' (E.regName cpu) (σ.regs cpu)) ∗
  memCells' E.toEraGS σ.mem ∗
  ([∗list] cpu ∈ cpus, ∃ ξ : CtxId, ctxTokAt E.toEraGS cpu ξ) ∗
  ([∗list] cpu ∈ cpus, lockSetAt E.toEraGS cpu []) ∗
  (E.kmapName ↪●MAP KernelMap.static) ∗ kmapStaticAt E.toEraGS ∗
  wireInvAt E.toEraGS ∗
  ([∗list] d ∈ DevId.all, devFragAt E.toEraGS d (σ.devs.st d)) ∗
  MachFixedGS.consRes (GF := GF) (gen + 1) [] ⟨[], [], [], none⟩ ∗
  Tn (gen + 1) ∗
  MachFixedGS.uClaimO (GF := GF) ∗
  MachFixedGS.uEraTok (GF := GF) (gen + 1) ∗
  (E.mirrorName ↪VAR{.own (1 : Qp).half} (Mof (diskOf σ.devs))) ∗
  swapLb (gen + 1) ∗ Rb gen (diskOf σ.devs) ∗ crashInv

/-- For each thread a power-on of generation `gen` forks, at its id `n + k`: the registry's record
of its children, none yet, and half of the record of its bill, empty.  With them the client
makes promises under the forked threads (`CrashRegistry.promise_create`, `bill_obl_new`). -/
def forkedRecs (γr : CrashRegistry.Names) (gen n : Nat) : IProp GF :=
  iprop([∗list] k ∈ List.range (powerFork gen).length,
    CrashRegistry.kids γr (.thread (n + k)) ∅ ∗ billIs (n + k) ∅)

/-- What the client owes for the threads a power-on of generation `gen`, era `E`, forks at the ids
`n + k`: for each hart and each device root, half of the record of a bill `B` and its weakest
precondition at its id, zero counts and `B`, at its loop boundary. -/
def forkedWPs (gen : Nat) (E : EraGS') (n : Nat) : IProp GF :=
  iprop(([∗list] k ↦ cpu ∈ cpus, ∃ B : OblIds,
      billIs (n + k) B ∗ hartWPAt' gen E (n + k) (fun _ => 0) B cpu (pure ())) ∗
    ([∗list] k ↦ d ∈ DevId.all, ∃ B : OblIds,
      billIs (n + cpus.length + k) B ∗
        devWPAt' gen E (n + cpus.length + k) (fun _ => 0) B d rootTask (pure ())))

end fixed

/-! ## 7. The hooks of xv6 that stay, and the boot

The main tree's `wp_power` takes the client's hooks.  Lantana replaces none of them: the trace
hook, which moves the client's half of the history at a power event; the crash predicate's
projection and the custody swap; the trace slot's return path; and the user-boundary hooks,
sealed into the wire invariant.  They are restated here with `EraGS'`; `Hobs` becomes
`TraceHook'`, the others the fields of `PowerHooks'`.  The run's whole trace is gone already
(task C1).  The boot hook is new in its second half: the client's first promises. -/

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- **The trace hook** (`wp_power`'s `Hobs`): at a power event, from the history `h` with the
power at `on`, the client moves the machine's half of the history by the event, with the durable
disk lent; at a power-on it also yields the era's console claim, its turn and its two tickets. -/
def TraceHook' (Tn : Nat → IProp GF) : Prop :=
  ∀ (h : List Obs) (on : Bool) (dk : Nat → BitVec 8), traceShape h on →
    diskFixedAuth dk ∗ ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (diskFixedAuth dk ∗ ▷ MachFixedGS.obsPred (GF := GF) ∗
        obsHalf (h ++ [powerEv' on]) ∗ powerYield' Tn on h)

/-- **The other hooks of `wp_power`**, with their statements there: the crash predicate's pure
projection at the durable disk (`proj`, `Hproj`); the custody swap of the era's mirror, lent the
era's turn (`swap`, `Hswap`, over `EraGS'`); the trace slot's return path (`back`, `Hback`);
the user-boundary hooks (`userExit`, `userEnter`). -/
structure PowerHooks' (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF) : Prop where
  proj : ∀ dk : Nat → BitVec 8,
    diskFixedAuth dk ∗ ▷ MachFixedGS.crashPred (GF := GF) ⊢@{IProp GF}
      ◇ (diskFixedAuth dk ∗ ▷ MachFixedGS.crashPred (GF := GF) ∗ ⌜Ppure dk⌝)
  swap : ∀ (E : EraGS') (gen : Nat) (dk : Nat → BitVec 8),
    eraRegistered' gen E ∗ genStarted gen ∗ startAuth (gen + 1) ∗ diskFixedAuth dk ∗
      (E.mirrorName ↪VAR (Mof dk)) ∗ MachFixedGS.crashPred (GF := GF) ∗ Tn (gen + 1)
    ⊢@{IProp GF} |==> ◇ (startAuth (gen + 1) ∗ diskFixedAuth dk ∗
      ▷ MachFixedGS.crashPred (GF := GF) ∗
      (E.mirrorName ↪VAR{.own (1 : Qp).half} (Mof dk)) ∗ swapLb (gen + 1) ∗ Rb gen dk ∗
      Tn' (gen + 1))
  back : ∀ h : List Obs,
    ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [Obs.powerOn]) ∗
        Tn' (obsBoots h + 1) ⊢@{IProp GF}
      |==> ◇ (▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [Obs.powerOn]) ∗
        Tn'' (obsBoots h + 1))
  userExit : ∀ (h : List Obs) (e : Obs), isUExit e = true →
    ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [e]) ∗
        MachFixedGS.uClaimR (GF := GF) h.length ∗
        MachFixedGS.uClaimX (GF := GF) h.length e)
  userEnter : ∀ (h : List Obs) (e : Obs) (ox : Option (Nat × Obs)), isUEnter e = true →
    MachFixedGS.uFit (GF := GF) ox e →
    (∀ i x, ox = some (i, x) → i < h.length ∧ h[i]? = some x) →
    uClaimFor (GF := GF) ox ∗ MachFixedGS.uEvid (GF := GF) ox e ∗
    ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [e]))

/-- **The boot, with the client's first promises** (`wp_power`'s `Hboot`, extended).  At a
power-on of generation `gen`, era `E`, at the booted machine `σ`, with the forked threads at the
ids `n + k`, the client is handed the trace invariant, the boot resources, the era's registry
opened with no promise, and the forked threads' records.  In a model update at the mask
`⊤ \ ↑erasN` (the eras' always formula is open) it makes its first promises and gives back the
registry opened at their tags with the link at those tags.  Once the base has registered it, the
client is handed the era's whole certificate and gives back the forked threads' weakest
preconditions.  The promises are made before the threads run, so a link that says "this promise
is pending" holds from the era's first moment. -/
def BootHook' [KernelMap] (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn'' : Nat → IProp GF) : Prop :=
  ∀ (n : Nat) (E : EraGS') (gen : Nat) (σ : MState), bootFacts σ →
    (∃ ds0 : DevStates, σ.devs = ds0.reset) → Ppure (diskOf σ.devs) →
    obsInv ∗ powerBootRes' Mof Rb Tn'' E gen σ ∗ CrashRegistry.opened (eraSpec gen) E.regNames ∅ ∗
      forkedRecs E.regNames gen n ⊢@{IProp GF}
    |={⊤ \ ↑erasN}=>m ∃ tags : OblMap (MachGroupGS.Tag (GF := GF)),
      CrashRegistry.opened (eraSpec gen) E.regNames tags ∗ (eraSpec gen).link tags ∗
      (genCertAt' gen E -∗ |={⊤}=>m forkedWPs gen E n)

end fixed

/-! ## 8. The statements -/

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- **The power-on**, one step on Lantana's late lifting lemma
(`lwp_lift_step_gen_si_late_owned`).  The power thread holds the eras' always formula, the trace
and crash invariants, and its quarter of the power mirror at generation `g` with the power off.
Given the hooks of xv6 and a continuation under the step's later, it has its weakest
precondition.

What the proof does.  Before the step, at `⊤`: the power mirror's agreement shows that the state
is at generation `g`, power off; the eras' always formula and the crash invariant are opened;
the trace hook runs in the trace invariant, which closes again.  The step forks the era's
threads at the ids `n + k`, `n` the pool's length.  After the step's later, in the update that
returns the state interpretation: the era's names are allocated as today; the era's registry is
started with the forked threads' nodes (`CrashRegistry.alloc`), whose outer half of the record of
members goes to the state interpretation; the era is registered with the registry's names; the
ledger gives the forked threads their entries and their counts at zero (`ledger_append`); the
power mirror's three shares move to `(g, on)`; the crash hooks run with the step's credit.  Then,
in the model update: the trace slot's return path; the continuation's first part, at
`⊤ \ ↑erasN`, makes the first promises; the registry is registered with the link
(`CrashRegistry.register`); the eras' always formula is closed with the record of the new
registry; the continuation's second part, given the era's certificate, gives the forked threads'
weakest preconditions at their bills, and the power thread's next weakest precondition. -/
def PowerOnRule [KernelMap] : Prop :=
  ∀ (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF),
    PowerHooks' Ppure Mof Rb Tn Tn' Tn'' → TraceHook' Tn →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar' (1 : Qp).half.half g false ∗
        ▷ (∀ (n : Nat) (E : EraGS') (σ : MState), ⌜bootFacts σ⌝ -∗
          ⌜∃ ds0 : DevStates, σ.devs = ds0.reset⌝ -∗ ⌜Ppure (diskOf σ.devs)⌝ -∗
          powerBootRes' Mof Rb Tn'' E g σ -∗ CrashRegistry.opened (eraSpec g) E.regNames ∅ -∗
          forkedRecs E.regNames g n -∗
          |={⊤ \ ↑erasN}=>m ∃ tags : OblMap (MachGroupGS.Tag (GF := GF)),
            CrashRegistry.opened (eraSpec g) E.regNames tags ∗ (eraSpec g).link tags ∗
            (genCertAt' g E -∗ |={⊤}=>m (forkedWPs g E n ∗
              (powerVar' (1 : Qp).half.half g true -∗ wpPower' i))))
      ⊢@{IProp GF} wpPower' i

/-- **The cut**, one step on Lantana's late lifting lemma: `CrashRegistry.crash_open` before the
step and `CrashRegistry.crash_close_si` after it, with "generation `g` is over" as the fact that
meets every goal.  The power thread holds the eras' always formula, the trace invariant, the
certificate of the current era `g`, `E` (which holds the record of its registry), and its quarter
of the power mirror at `g` with the power on.  Given the trace hook and a continuation under the
step's later, it has its weakest precondition.

What the proof does.  Before the step, at `⊤`: the power mirror's agreement shows that the state
is at generation `g`, power on, and the state interpretation's era is `E`; the outer half of the
record of members comes out of the state interpretation; the eras' always formula is opened; the
trace hook runs in the trace invariant, which closes again; `crash_open` opens the registry at
`⊤ \ ↑erasN` and takes what the crash needs, and the mask goes down to empty.  The registry cannot
be dead: `genDead g` contradicts the generation counter at `g`.  The step: the power goes off and
the generation becomes `g + 1`.  After the step's later: the counter is bumped, which gives
`genDead g`; the power mirror's three shares move to `(g + 1, off)`; `crash_close_si` closes the
registry dead, rebuilds the state interpretation, discharges every promise of the group with
`genDead g` (`guar_genDead_eraSpec`), and hands in the members' emptied nodes as the nodes of the
threads the cut crashes.  Every such thread is a member, because the members are the threads of
generation `g`.  The eras' always formula is closed with the power off. -/
def PowerCutRule : Prop :=
  ∀ (Tn : Nat → IProp GF), TraceHook' Tn →
    ∀ (i : ThreadId) (g : Nat) (E : EraGS'),
      erasAlways ∗ obsInv ∗ genCertAt' g E ∗ powerVar' (1 : Qp).half.half g true ∗
        ▷ (powerVar' (1 : Qp).half.half (g + 1) false -∗ genDead g -∗ wpPower' i)
      ⊢@{IProp GF} wpPower' i

/-- **The rule of the power thread**: given the hooks of xv6, the trace hook and the boot with
the client's first promises, the power thread is safe from its quarter of the power mirror at any
generation `g` with the power off, with the eras' always formula and the trace and crash
invariants.  It is Löb induction over the power-on and the cut: at each power-on the boot hook is
the continuation's two parts, and the continuation for the power thread applies the cut, whose
continuation is the induction hypothesis at `g + 1`.  It replaces `wp_power`. -/
def PowerRule [KernelMap] : Prop :=
  ∀ (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF),
    PowerHooks' Ppure Mof Rb Tn Tn' Tn'' → TraceHook' Tn → BootHook' Ppure Mof Rb Tn'' →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar' (1 : Qp).half.half g false
      ⊢@{IProp GF} wpPower' i

/-- The three statements fit together: the power thread's rule follows from the power-on and the
cut, by Löb induction.  This checks the statements against each other; it proves neither. -/
theorem powerRule_of_on_cut [KernelMap] (hon : PowerOnRule (GF := GF))
    (hcut : PowerCutRule (GF := GF)) : PowerRule (GF := GF) := by
  intro Ppure Mof Rb Tn Tn' Tn'' hk hobs hboot i g
  iintro ⟨#He, #Ho, #Hc, Hp⟩
  iloeb as IH generalizing %g
  iapply hon Ppure Mof Rb Tn Tn' Tn'' hk hobs i g
  iframe He Ho Hc Hp
  inext
  iintro %n %E %σ %hbf %hdv %hpp Hres Hop Hrecs
  imod (hboot n E g σ hbf hdv hpp) $$ [Hres Hop Hrecs] with ⟨%tags, Hop, Hl, Hk⟩
  · iframe Ho Hres Hop Hrecs
  imodintro
  iexists tags
  iframe Hop Hl
  iintro #Hcert
  imod Hk $$ Hcert with Hw
  imodintro
  iframe Hw
  iintro Hp
  iapply hcut Tn hobs i g E
  iframe He Ho Hcert Hp
  inext
  iintro Hp #-
  iapply IH $$ %(g + 1) Hp

end fixed

section ambient
variable [MachGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- **The forking device step**, the base lemma as it must become.  A device thread of the
ambient generation at thread `i`, with the counts `c` and the bill `B`, whose program is at a
`fork t`, has its weakest precondition if, for the new task's id `tid'` (never the root's) and the
new thread's id `j`, from the registry's record of the new thread's children, it has its own
weakest precondition at the continuation and the new thread's at zero counts and the empty bill.

What the proof does.  The thread is live or its generation is over; over, it loops at no cost.
Live: before the step the base opens the era's registry from the certificate and takes the outer
half of the record of members out of the state interpretation.  The step forks one thread, of the
same generation, at the id `j`, the pool's length; it emits nothing and grants nothing
(`Fairness.ungranted_dev`); it lands below the fork, so the ledger's entry pays it.  After the
step: `CrashRegistry.member_add` adds the new thread to both halves of the record of members
with its node; the ledger gives the new thread its entry and its counts at zero; the registry is
closed at the same tags.

So the fork is a base lemma of its own.  The general device lemma (task C2c's `wpDevAt_lift_gen`)
must exclude a program at a fork, and hand its caller no forked node. -/
def DevForkRule : Prop :=
  ∀ (γr : CrashRegistry.Names) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    (tid : TaskId) (t : DevTask d) (k : TaskId → DevProg d),
    (∀ (tid' : TaskId) (j : ThreadId), ⌜tid' ≠ rootTask⌝ -∗
        CrashRegistry.kids γr (.thread j) ∅ -∗
        wpDevAt' γr i c B d tid (k tid') ∗
          wpDevAt' γr j (fun _ => 0) ∅ d tid' ((devSig d).task t))
      ⊢@{IProp GF} wpDevAt' γr i c B d tid (.op (.fork t) k)

end ambient

/-! ### Adequacy -/

/-- The fixed record `F` with Lantana's model and temporal layer replaced by `M` and `T`.  The
adequacy quantifies over the record existentially, so it forces the record to be built over the
allocation's instances, as the main tree's `MachFixedGS.withInv` does. -/
@[reducible] def MachFixedGS.withLantana (F : MachFixedGS GF) (M : ModelGS Fairness.Idx GF)
    (T : TemporalGS Expr GState Obs GF) : MachFixedGS GF :=
  { F with modelGS := M, temporalGS := T }

section fixed
variable [MachFixedGS GF] [MachFixedGS' GF] [MachGroupGS GF]

/-- What adequacy asks of the client at its records, from the initial state `g` (generation 0,
power off) and for the trace specification `G`: the power interpretation at `g`, the trace
conjunct at no events, the authority of the records of the bills with no record, and the whole
power mirror at `(0, off)`; and, given the eras' always formula and the power thread's quarter of
the mirror, a model update to a global formula `P` that guarantees `G` and gives the power
thread's weakest precondition. -/
def adeqBirth' (g : GState) (G : TrSpec Expr GState Obs GF) : IProp GF :=
  iprop(powerInterp' g ∗ obsInterp g [] ∗ billsAuth ∅ ∗ powerVar' 1 0 false ∗
    (erasAlways -∗ powerVar' (1 : Qp).half.half 0 false -∗
      |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗ (P -∗ |={⊤}=>m wpPower' 0)))

end fixed

/-- **Adequacy**, one theorem from Lantana's `lwp_adequacy_temporal_notStuck_si_late`.  Let `G` be
a trace specification whose external reading implies the trace property `R`, and `τ` a run that
satisfies the bundle of hypotheses of MachCSL's liveness theorems (`Fairness.Hyps`: a behaviour
from the power thread alone, at generation 0 with the power off, fairly scheduled, every declared
action strongly fair).  Suppose that, for every allocation of Lantana's model and temporal layer,
the client builds its records and `adeqBirth'` at the run's initial state.  Then `τ` satisfies
`R` and no thread is ever stuck on it.

What the proof does.  Lantana's adequacy hands the power thread's empty bill and the counts of
every declared assumption at zero.  The initial state interpretation is the client's power
interpretation and trace conjunct, the ledger of the pool `[Expr.power]` (the power thread's
record from the authority, the counts of the threads not yet forked, the power thread's own
dropped), and the part for the eras' groups (the pool has no thread of any generation; half of
the power mirror).  Then, in the model update, the eras' always formula is allocated with the
power off and a quarter of the mirror, and the client's update gives the global formula and the
power thread's weakest precondition.  It replaces `powerAdequacyCore`; the main tree's stage 2,
which builds the record from `MachGpreS`, gains the cameras of `MachFixedGS'` and the client's
group. -/
def PowerAdequacy [MachGpreS GF] : Prop :=
  ∀ (G : TrSpec Expr GState Obs GF) (R : TrProp (EventCfg Expr GState Obs)), G.external ⊆ R →
  ∀ τ : Trace (EventCfg Expr GState Obs), Fairness.Hyps τ →
    (∀ [M : ModelGS Fairness.Idx GF] [T : TemporalGS Expr GState Obs GF],
      ⊢@{IProp GF} |={⊤}=> ∃ (F : MachFixedGS GF) (F' : @MachFixedGS' GF (F.withLantana M T))
        (Grp : @MachGroupGS GF (F.withLantana M T) F'),
        @adeqBirth' GF (F.withLantana M T) F' Grp (τ.seq 0).cfg.2 G) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr GState Obs => c.cfg.NotStuck) τ

end MachCSL
