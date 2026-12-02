/-
MachCSL on Lantana: the power thread on the crash registry, as statements (tasks P0, P1a).

This file states, without proving them, the rule of the power thread, with each era a group of
Lantana's crash registry, and adequacy.  An *era* is the time from a power-on to the next cut;
its threads share a generation.  A *promise* is an obligation with an until, made through the
registry.  The *members* of an era's group are the threads whose nodes its registry holds; the
power thread is the *killer*, whose cut crashes them all.
`claude-notes/projects/liveness/mach-toy/briefs/P0-design.md` is the design note.

Task P0 stated these over stand-ins of the base's definitions.  Task P1a made the stand-ins the
base's own (`MachCSL/Resources.lean`: the era's names with its registry's names, the client's
class for the groups `MachGroupGS`, the era's group `eraSpec`, the state interpretation's part
for the groups `eraGroupInterp`, the power mirror `powerVar`, the certificate `genCertAt` with
the registry, the eras' always formula `erasAlways`) and proved the forking device step
(`wpDevAt_fork`, `MachCSL/WpDev.lean`).  The four statements left here are the goals of the next
tasks: the power-on, the cut, the power thread's rule and adequacy.

Every statement is a definition in `Prop`.  Nothing here is proved but the check that the power
thread's rule follows from the power-on and the cut (`powerRule_of_on_cut`).

The names with a prime restate definitions of `MachCSL/Power.lean`, which this file may not
import, because that file stands on Iris-Lean's weakest precondition; the task that replaces it
decides where they live.

The sections.

1. The weakest preconditions at a generation and an era (`hartWPAt`, `devWPAt`), with the
   ambient ones as their cases, and the power thread's (`wpPower`).
2. What a power-on hands the client (`powerBootRes'`, `forkedRecs`) and what the client owes
   (`forkedWPs`).
3. The hooks of xv6 that stay (`TraceHook`, `PowerHooks`) and the boot (`BootHook`).
4. The statements: the power-on (`PowerOnRule`), the cut (`PowerCutRule`), the power thread's
   rule (`PowerRule`), and adequacy (`PowerAdequacy`).
-/
import MachCSL.WpDev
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

/-! ## 1. The weakest preconditions at a generation and an era

The power-on forks threads of an era that is not the ambient one, so its statement needs the
threads' weakest preconditions at a generation and an era, as the main tree's `hartWP` was.  The
ambient forms `wpHartAt` and `wpDevAt` are their cases at the ambient generation and era. -/

section fixed
variable [MachFixedGS GF] [MachGroupGS GF]

/-- The weakest precondition of hart `cpu` of generation `gen`, era `E`, at thread `i`, the counts
`c` and the bill `B`, with `m` left of its cycle: given the era's certificate, the counts of the
assumptions thread `i` owns and half of the record of its bill, Lantana's weakest
precondition. -/
def hartWPAt (gen : Nat) (E : EraGS) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (cpu : CPU) (m : SailM Unit) : IProp GF :=
  iprop(genCertAt gen E -∗ Fair.countsOn (fun f : Fairness.Idx => f.owner = i) c -∗
    billIs i B -∗ lWP (Expr.hart gen cpu m) @ i; ⊤ {{ fun v : Val => nomatch v }})

/-- The weakest precondition of device `d`'s task `tid` of generation `gen`, era `E`, at thread
`i`, the counts `c` and the bill `B`, with `m` left to run: as `hartWPAt`. -/
def devWPAt (gen : Nat) (E : EraGS) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (d : DevId) (tid : TaskId) (m : DevProg d) : IProp GF :=
  iprop(genCertAt gen E -∗ Fair.countsOn (fun f : Fairness.Idx => f.owner = i) c -∗
    billIs i B -∗ lWP (Expr.dev gen d tid m) @ i; ⊤ {{ fun v : Val => nomatch v }})

/-- The power thread's weakest precondition at thread `i`. -/
def wpPower (i : ThreadId) : IProp GF :=
  lWP Expr.power @ i; ⊤ {{ fun v : Val => nomatch v }}

end fixed

section ambient
variable [MachGS GF]

/-- A hart's weakest precondition at the ambient generation and era is `hartWPAt` there. -/
theorem wpHartAt_eq (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) :
    wpHartAt (GF := GF) i c B cpu m = hartWPAt (genId (GF := GF)) (MachGS.era (GF := GF)) i c B cpu m :=
  rfl

/-- A device thread's weakest precondition at the ambient generation and era is `devWPAt`
there. -/
theorem wpDevAt_eq (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    (tid : TaskId) (m : DevProg d) :
    wpDevAt (GF := GF) i c B d tid m =
      devWPAt (genId (GF := GF)) (MachGS.era (GF := GF)) i c B d tid m :=
  rfl

end ambient

/-! ### The passage from a thread's instance (task M2b)

Since task M2b the ambient instance carries a thread (`threadId`), and `wpHart`, `wpLoop` and
`swp` are that thread's.  A client proves each hart at the instance of its thread,
`I.atThread j`, where `I` is the era's instance and `j` the thread's id, which the power-on tells
it (`forkedWPs`: `n + k` for the `k`-th hart).  The instance at a thread has the era, the
generation and the group of `I`, so the passage to the weakest preconditions at a generation, an
era and a thread is a definitional one.  A device thread's proofs are uniform in the thread, at
any instance of the era. -/

section passage

/-- The thread of the instance `I.atThread j` is `j`. -/
theorem threadId_atThread (I : MachGS GF) (j : ThreadId) :
    @threadId GF (I.atThread j) = j := rfl

/-- **A hart at a bill, at the instance of its thread**: its weakest precondition at the thread
and the bill, at every counts, is `hartWPAt` at the era's generation and era. -/
theorem hartWPAt_of_wpHartIn (I : MachGS GF) (j : ThreadId) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) (c : Fairness.Idx → Nat) :
    @wpHartIn GF (I.atThread j) j B cpu m ⊢@{IProp GF}
      @hartWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) j c B cpu m := by
  unfold wpHartIn
  exact forall_elim c

/-- **A hart at the empty bill, at the instance of its thread**: `wpHart` there is `hartWPAt` at
the thread, every counts and the empty bill. -/
theorem hartWPAt_of_wpHart (I : MachGS GF) (j : ThreadId) (cpu : CPU) (m : SailM Unit)
    (c : Fairness.Idx → Nat) :
    @wpHart GF (I.atThread j) cpu m ⊢@{IProp GF}
      @hartWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) j c ∅ cpu m := by
  unfold wpHart
  exact forall_elim c

/-- **A device thread at any instance of its era**: its uniform weakest precondition is
`devWPAt` at any thread, every counts and the empty bill. -/
theorem devWPAt_of_wpDev (I : MachGS GF) (i : ThreadId) (d : DevId) (tid : TaskId)
    (m : DevProg d) (c : Fairness.Idx → Nat) :
    @wpDev GF I d tid m ⊢@{IProp GF}
      @devWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) i c ∅ d tid m :=
  @wpDevAt_of_wpDev GF I d tid m i c

end passage

/-! ## 2. What a power-on hands the client

The main tree's `powerBootRes` (`MachCSL/Power.lean`), restated with the part of the
certificate that exists before the registry is registered (`genCertAt0`).  Its helpers are
restated under primed names.  Beside it, the power-on hands the client, for each forked thread,
the registry's record of its children and half of the record of its bill (`forkedRecs`); and it
asks back each forked thread's weakest precondition at its thread id, at zero counts and at the
bill the client chose (`forkedWPs`).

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

/-- **What a power-on hands the boot client** of era `E`, generation `gen`, at the booted machine
`σ`.  It restates the main tree's `powerBootRes` with the certificate's first part
(`genCertAt0`).  The registry's record comes later, with the whole certificate. -/
def powerBootRes' [KernelMap] (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn : Nat → IProp GF) (E : EraGS) (gen : Nat)
    (σ : MState) : IProp GF := iprop%
  (∃ r : BitVec 44, E.kptRootName ↪VAR r) ∗
  genCertAt0 gen E ∗
  ([∗list] cpu ∈ cpus, regCellsNoPins' (E.regName cpu) (σ.regs cpu)) ∗
  memCells' E σ.mem ∗
  ([∗list] cpu ∈ cpus, ∃ ξ : CtxId, ctxTokAt E cpu ξ) ∗
  ([∗list] cpu ∈ cpus, lockSetAt E cpu []) ∗
  (E.kmapName ↪●MAP KernelMap.static) ∗ kmapStaticAt E ∗
  wireInvAt E ∗
  ([∗list] d ∈ DevId.all, devFragAt E d (σ.devs.st d)) ∗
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

variable [MachGroupGS GF]

/-- What the client owes for the threads a power-on of generation `gen`, era `E`, forks at the ids
`n + k`: for each hart and each device root, half of the record of a bill `B` and its weakest
precondition at its id, zero counts and `B`, at its loop boundary. -/
def forkedWPs (gen : Nat) (E : EraGS) (n : Nat) : IProp GF :=
  iprop(([∗list] k ↦ cpu ∈ cpus, ∃ B : OblIds,
      billIs (n + k) B ∗ hartWPAt gen E (n + k) (fun _ => 0) B cpu (pure ())) ∗
    ([∗list] k ↦ d ∈ DevId.all, ∃ B : OblIds,
      billIs (n + cpus.length + k) B ∗
        devWPAt gen E (n + cpus.length + k) (fun _ => 0) B d rootTask (pure ())))

end fixed

/-! ## 3. The hooks of xv6 that stay, and the boot

The main tree's `wp_power` takes the client's hooks.  Lantana replaces none of them: the trace
hook, which moves the client's half of the history at a power event; the crash predicate's
projection and the custody swap; the trace slot's return path; and the user-boundary hooks,
sealed into the wire invariant.  They are restated here; `Hobs` becomes `TraceHook`, the others
the fields of `PowerHooks`.  The run's whole trace is gone already (task C1).  The boot hook is
new in its second half: the client's first promises. -/

section fixed
variable [MachFixedGS GF] [MachGroupGS GF]

/-- **The trace hook** (`wp_power`'s `Hobs`): at a power event, from the history `h` with the
power at `on`, the client moves the machine's half of the history by the event, with the durable
disk lent; at a power-on it also yields the era's console claim, its turn and its two tickets. -/
def TraceHook (Tn : Nat → IProp GF) : Prop :=
  ∀ (h : List Obs) (on : Bool) (dk : Nat → BitVec 8), traceShape h on →
    diskFixedAuth dk ∗ ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (diskFixedAuth dk ∗ ▷ MachFixedGS.obsPred (GF := GF) ∗
        obsHalf (h ++ [powerEv' on]) ∗ powerYield' Tn on h)

/-- **The other hooks of `wp_power`**, with their statements there: the crash predicate's pure
projection at the durable disk (`proj`, `Hproj`); the custody swap of the era's mirror, lent the
era's turn (`swap`, `Hswap`); the trace slot's return path (`back`, `Hback`); the user-boundary
hooks (`userExit`, `userEnter`). -/
structure PowerHooks (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF) : Prop where
  proj : ∀ dk : Nat → BitVec 8,
    diskFixedAuth dk ∗ ▷ MachFixedGS.crashPred (GF := GF) ⊢@{IProp GF}
      ◇ (diskFixedAuth dk ∗ ▷ MachFixedGS.crashPred (GF := GF) ∗ ⌜Ppure dk⌝)
  swap : ∀ (E : EraGS) (gen : Nat) (dk : Nat → BitVec 8),
    eraRegistered gen E ∗ genStarted gen ∗ startAuth (gen + 1) ∗ diskFixedAuth dk ∗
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
def BootHook [KernelMap] (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn'' : Nat → IProp GF) : Prop :=
  ∀ (n : Nat) (E : EraGS) (gen : Nat) (σ : MState), bootFacts σ →
    (∃ ds0 : DevStates, σ.devs = ds0.reset) → Ppure (diskOf σ.devs) →
    obsInv ∗ powerBootRes' Mof Rb Tn'' E gen σ ∗ CrashRegistry.opened (eraSpec gen) E.regNames ∅ ∗
      forkedRecs E.regNames gen n ⊢@{IProp GF}
    |={⊤ \ ↑erasN}=>m ∃ tags : OblMap (MachGroupGS.Tag (GF := GF)),
      CrashRegistry.opened (eraSpec gen) E.regNames tags ∗ (eraSpec gen).link tags ∗
      (genCertAt gen E -∗ |={⊤}=>m forkedWPs gen E n)

end fixed

/-! ## 4. The statements -/

section fixed
variable [MachFixedGS GF] [MachGroupGS GF]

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
    PowerHooks Ppure Mof Rb Tn Tn' Tn'' → TraceHook Tn →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar (1 : Qp).half.half g false ∗
        ▷ (∀ (n : Nat) (E : EraGS) (σ : MState), ⌜bootFacts σ⌝ -∗
          ⌜∃ ds0 : DevStates, σ.devs = ds0.reset⌝ -∗ ⌜Ppure (diskOf σ.devs)⌝ -∗
          powerBootRes' Mof Rb Tn'' E g σ -∗ CrashRegistry.opened (eraSpec g) E.regNames ∅ -∗
          forkedRecs E.regNames g n -∗
          |={⊤ \ ↑erasN}=>m ∃ tags : OblMap (MachGroupGS.Tag (GF := GF)),
            CrashRegistry.opened (eraSpec g) E.regNames tags ∗ (eraSpec g).link tags ∗
            (genCertAt g E -∗ |={⊤}=>m (forkedWPs g E n ∗
              (powerVar (1 : Qp).half.half g true -∗ wpPower i))))
      ⊢@{IProp GF} wpPower i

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
`⊤ \ ↑erasN` (`eraGroupN_subset_diff_erasN`) and takes what the crash needs, and the mask goes
down to empty.  The registry cannot be dead: `genDead g` contradicts the generation counter at
`g`.  The step: the power goes off and the generation becomes `g + 1`.  After the step's later:
the counter is bumped, which gives `genDead g`; the power mirror's three shares move to
`(g + 1, off)`; `crash_close_si` closes the registry dead, rebuilds the state interpretation,
discharges every promise of the group with `genDead g` (`guar_genDead_eraSpec`), and hands in
the members' emptied nodes as the nodes of the threads the cut crashes.  Every such thread is a
member, because the members are the threads of generation `g`.  The eras' always formula is
closed with the power off. -/
def PowerCutRule : Prop :=
  ∀ (Tn : Nat → IProp GF), TraceHook Tn →
    ∀ (i : ThreadId) (g : Nat) (E : EraGS),
      erasAlways ∗ obsInv ∗ genCertAt g E ∗ powerVar (1 : Qp).half.half g true ∗
        ▷ (powerVar (1 : Qp).half.half (g + 1) false -∗ genDead g -∗ wpPower i)
      ⊢@{IProp GF} wpPower i

/-- **The rule of the power thread**: given the hooks of xv6, the trace hook and the boot with
the client's first promises, the power thread is safe from its quarter of the power mirror at any
generation `g` with the power off, with the eras' always formula and the trace and crash
invariants.  It is Löb induction over the power-on and the cut: at each power-on the boot hook is
the continuation's two parts, and the continuation for the power thread applies the cut, whose
continuation is the induction hypothesis at `g + 1`.  It replaces `wp_power`. -/
def PowerRule [KernelMap] : Prop :=
  ∀ (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF),
    PowerHooks Ppure Mof Rb Tn Tn' Tn'' → TraceHook Tn → BootHook Ppure Mof Rb Tn'' →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar (1 : Qp).half.half g false
      ⊢@{IProp GF} wpPower i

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

/-! ### Adequacy -/

/-- The fixed record `F` with Lantana's model and temporal layer replaced by `M` and `T`.  The
adequacy quantifies over the record existentially, so it forces the record to be built over the
allocation's instances, as the main tree's `MachFixedGS.withInv` does. -/
@[reducible] def MachFixedGS.withLantana (F : MachFixedGS GF) (M : ModelGS Fairness.Idx GF)
    (T : TemporalGS Expr GState Obs GF) : MachFixedGS GF :=
  { F with modelGS := M, temporalGS := T }

section fixed
variable [MachFixedGS GF] [MachGroupGS GF]

/-- What adequacy asks of the client at its records, from the initial state `g` (generation 0,
power off) and for the trace specification `G`: the power interpretation at `g`, the trace
conjunct at no events, the authority of the records of the bills with no record, and the whole
power mirror at `(0, off)`; and, given the eras' always formula and the power thread's quarter of
the mirror, a model update to a global formula `P` that guarantees `G` and gives the power
thread's weakest precondition. -/
def powerAdeqBirth (g : GState) (G : TrSpec Expr GState Obs GF) : IProp GF :=
  iprop(powerInterp g ∗ obsInterp g [] ∗ billsAuth ∅ ∗ powerVar 1 0 false ∗
    (erasAlways -∗ powerVar (1 : Qp).half.half 0 false -∗
      |={⊤}=>m ∃ P : IProp GF, (P ⊨ₜ G) ∗ P ∗ (P -∗ |={⊤}=>m wpPower 0)))

end fixed

/-- **Adequacy**, one theorem from Lantana's `lwp_adequacy_temporal_notStuck_si_late`.  Let `G` be
a trace specification whose external reading implies the trace property `R`, and `τ` a run that
satisfies the bundle of hypotheses of MachCSL's liveness theorems (`Fairness.Hyps`: a behaviour
from the power thread alone, at generation 0 with the power off, fairly scheduled, every declared
action strongly fair).  Suppose that, for every allocation of Lantana's model and temporal layer,
the client builds its records and `powerAdeqBirth` at the run's initial state.  Then `τ`
satisfies `R` and no thread is ever stuck on it.

What the proof does.  Lantana's adequacy hands the power thread's empty bill and the counts of
every declared assumption at zero.  The initial state interpretation is the client's power
interpretation and trace conjunct, the ledger of the pool `[Expr.power]` (the power thread's
record from the authority, the counts of the threads not yet forked, the power thread's own
dropped), and the part for the eras' groups (the pool has no thread of any generation; half of
the power mirror).  Then, in the model update, the eras' always formula is allocated with the
power off and a quarter of the mirror, and the client's update gives the global formula and the
power thread's weakest precondition.  It replaces `powerAdequacyCore`; the main tree's stage 2,
which builds the record from `MachGpreS`, gains the members' camera, the power mirror and the
client's group. -/
def PowerAdequacy [MachGpreS GF] : Prop :=
  ∀ (G : TrSpec Expr GState Obs GF) (R : TrProp (EventCfg Expr GState Obs)), G.external ⊆ R →
  ∀ τ : Trace (EventCfg Expr GState Obs), Fairness.Hyps τ →
    (∀ [M : ModelGS Fairness.Idx GF] [T : TemporalGS Expr GState Obs GF],
      ⊢@{IProp GF} |={⊤}=> ∃ (F : MachFixedGS GF) (Grp : @MachGroupGS GF (F.withLantana M T)),
        @powerAdeqBirth GF (F.withLantana M T) Grp (τ.seq 0).cfg.2 G) →
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr GState Obs => c.cfg.NotStuck) τ

end MachCSL
