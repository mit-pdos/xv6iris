import MachCSL.DiskOf
import MachCSL.Liveness.Hyps
import MachCSL.Liveness.DiskProtocol

/-! # The statement of xv6's liveness theorem, on Lantana's traces

This file states xv6's liveness theorem on Lantana's theory of fairness and trace properties: the
bundle of its hypotheses, the shapes of its conclusions, and its first target.  It proves only
what the statements need to be usable.  A run is a run with events: a `Lantana.Trace` of
positions, each a configuration of MachCSL's machine and the events of the step into it.  A
liveness item has the era form: whenever a trigger holds, later its goal holds or the power is off
(`eraForm`).  The prose it formalises is `local-plan/liveness/fairness-formulas.md` §3, §4 and
§7.1, outside the repository.

xv6's bundle (`Hyps img τ`) is the machine's bundle `Fairness.Hyps` (`MachCSL/Liveness/Hyps.lean`)
with xv6's two own hypotheses.  The disk holds the image `img` at the start, and the kernel keeps
its discipline on the disk's registers while a request is in flight (`KernelStores`).

The first target says that every secondary hart leaves its boot spin.  A boot spin is a flag in
memory that one hart stores while the other harts spin on a load of it (`BootSpin`).  The
target's predicates are stated for any boot spin.  xv6's spin on `started` is one instance
(`Target1.spin`), and the toy kernel's spin is another (`MachToy.spin`, `toy/MachToy/Spec.lean`).
The trigger reads memory: the power is on and the hart has not seen the stored flag
(`claude-notes/projects/liveness/mach-toy/trigger-kinds.md` gives the reason).

**Map of the file.**

1. The era form (`eraForm`), and the antecedent `InputQuiet` of the targets that handle input.
2. The bundle.  The kernel's discipline (`KernelStores`) and xv6's bundle (`Hyps`).  What it
   gives: the disk's programs at every position (`Hyps.progs_all`), and the three hypotheses of
   the disk's gate theorems (`Hyps.noBusyReset`, `noWceOff`, `noConfigWrite`).
3. The declared arms as the conjunction of the prose (`ArmFair`, `armFair_iff`), which the
   machine's bundle gives (`armFair_of_hyps`).
4. Era-locality.  Every thread is eventually active or eventually inactive
   (`eventually_active_or_inactive`), and every declared assumption of an eventually inactive
   thread holds (`strongFair_of_eventually_inactive`).
5. The shapes of the theorem: `Component`, `xv6EraLive`, `xv6Live`, `xv6Live_of_xv6EraLive`.
6. A boot spin: the predicates `flagStoredAt`, `flagStored`, `loadFloor`, `seen` and
   `pastSpin`, the two items `writerStores` and `leavesSpin`, and the facts at a power-on.
7. The first target, xv6's spin on `started`: the constants, the components, the two kernel-side
   facts (`PrimaryStores`, `StartedOnce`) and their facts at boot, the statement (`Statement`),
   and the glue to `xv6EraLive` (`xv6EraLive_of_target1`).

**Where the tree differs from the prose.**  The disk image is a parameter `img` of the bundle,
because the closed adequacy theorem assumes the disk holds `fs.img` (`Xv6.fsImgDisk`), which this
library cannot name; xv6's theorem instantiates `img` with it.  The discipline on the disk's
registers is required only while a request is in flight: the kernel's disk initialisation stores
to other registers at every boot, so the discipline at every position would be false on every run
that initialises the disk.  That the disk's tasks run its programs at the start follows from the
initial configuration (`progs_of_initial`), so the bundle does not list it.

**A conjecture, not proved here.**  The bundle excludes no finite run of xv6 that `KernelStores`
admits, and it constrains only eras that never end.  Formally: every finite prefix of a run from
the initial configuration extends to a run that satisfies the bundle and in which the power is
never cut again (`fairness-formulas.md` §7.1).  The argument is a scheduler that never runs the
power thread again and serves the longest-waiting enabled action of the other threads.
`KernelStores` is a safety property of the kernel, which the kernel's proof establishes for every
run from the initial configuration; the conjecture is about the fairness fields.  As a statement:

```
UncutExtension : ∀ (img : Nat → BitVec 8) (τ : Trace Pos), isBehavior τ → τ.pos = 0 →
  Initial (τ.seq 0).cfg → diskOf (τ.seq 0).cfg.2.m.devs = img →
  (∀ τ' : Trace Pos, isBehavior τ' → τ'.pos = 0 → τ'.seq 0 = τ.seq 0 →
    KernelStores (τ'.map EventCfg.cfg)) →
  ∀ n, ∃ τ', (∀ m ≤ n, τ'.seq m = τ.seq m) ∧ Hyps img τ' ∧
    (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ' ∧
    ∀ m ≥ n, (τ'.seq m).cfg.2.pow = true → (τ'.seq (m + 1)).cfg.2.pow = true
```

Its fifth premise says the kernel keeps the discipline on every run from the same start, which the
kernel's proof supplies for xv6's image.  The extension powers the machine on if it is off at `n`
and never cuts it afterwards.

The antecedents that belong to particular targets are not in the bundle: `InputQuiet` and the
finitely many competitors of a disk request (`Disk.BoundedInflight`,
`MachCSL/Liveness/DiskProtocol.lean`).  A target takes them as hypotheses.

**History.**  Until 2026-12-01 this file was stated on xv6's own copy of a theory of fairness,
`FairnessTheory.lean`, over sequences of configurations in which every position is a real step
(`PoolRun`).  Task L3c of lane `mach-toy` moved it onto Lantana: Lantana's `□ₜ`, `◇ₜ` and `⇝ₜ`
replace its temporal vocabulary, `Arms.lean` holds the declared arms, and the trigger of the first
target reads memory instead of the hart's program counter.  The fate of every old declaration is
in `claude-notes/projects/liveness/mach-toy/briefs/L3c-fates.md`.  Nothing in the trusted base
imports this file. -/

namespace Fairness.Spec

open MachCSL Sail Sail.ArchSem LeanRV64D
open Lantana (Cfg EventCfg Trace TrProp isBehavior)
open scoped Lantana.TrProp

/-! ## 1. The era form -/

/-- A position of a run of MachCSL's machine: a configuration, and the events of the step into
it. -/
abbrev Pos := EventCfg Expr GState Obs

/-- The era form of a liveness item: whenever `T` holds, later `B` holds or the power is off.
"Later" includes the position where `T` holds.  An era that ends before `B` meets the item by its
cut.  Where the power stays on from some position, the plain form `T ⇝ₜ B` follows from there on
(`Lantana.TrProp.eventually_leadsTo_of_leadsTo_or`). -/
abbrev eraForm (T B : TrProp Pos) : TrProp Pos :=
  T ⇝ₜ (B ∨ₜ TrProp.state fun σ _ => σ.pow = false)

/-- From some position on, UART 0 accepts no byte from outside.  The UART keeps the bytes it ever
accepted as a list (`UartState.recvd`, read through `DevStates.recvd`), and the list never grows
from that position on.  An antecedent of the targets that handle input. -/
def InputQuiet : TrProp Pos :=
  ◇ₜ □ₜ TrProp.step fun p p' =>
    (p'.cfg.2.m.devs.recvd .uart0).length ≤ (p.cfg.2.m.devs.recvd .uart0).length

/-! ## 2. The bundle

The adequacy theorems start from the pool `[Expr.power]` and a global state with generation 0 and
the power off (`Fairness.Initial`).  The closed theorem `Xv6.xv6FsAdequacy_closed`
(`Xv6/LinkSystemAdequacyClosed.lean`) adds that the disk holds `fsImgDisk`.

The disk's gate theorems (`MachCSL/Liveness/Gates.lean`) exclude three kinds of hart store while a
request is in flight: a reset (`Disk.NoBusyReset`), a store turning the write-back mode off
(`Disk.NoWceOff`) and a store changing the configuration (`Disk.NoConfigWrite`).  All three follow
from `Disk.kernelStores` at the positions where a request is in flight.  `Disk.kernelStores` says
every live hart storing to the disk's window stores to the queue-notify or the
interrupt-acknowledge register.  That is xv6's discipline after the disk's initialisation, and
the initialisation stores to the status, feature and queue registers at every boot.  A power-on
resets the disk and empties its list of requests in flight, and xv6 submits no request before the
initialisation ends, so the discipline is required only while a request is in flight. -/

/-- The initial configuration runs no disk task, so the disk's tasks run its programs. -/
theorem progs_of_initial {c : Cfg Expr GState} (h : Initial c) : Disk.progs c := by
  intro j e tid m hj
  rw [h.1] at hj
  cases j with
  | zero => simp at hj
  | succ j => simp at hj

/-- The kernel's discipline on the disk's registers while a request is in flight: at every
position where a request is in flight, the harts store to the disk's window only at the
queue-notify and the interrupt-acknowledge registers. -/
def KernelStores : TrProp (Cfg Expr GState) :=
  □ₜ TrProp.atomic fun c => (Disk.disk c).inflight ≠ [] → Disk.kernelStores c

/-- The hypotheses of xv6's liveness theorem on the run with events `τ`, for the disk image
`img`: the machine's bundle and xv6's two own hypotheses.  The machine's bundle says that the run
is a behaviour, starts from the power thread alone with the power off, is fairly scheduled, and
makes every declared action strongly fair (`Fairness.Hyps`). -/
structure Hyps (img : Nat → BitVec 8) (τ : Trace Pos) : Prop extends Fairness.Hyps τ where
  /-- The disk holds the image `img` at the start. -/
  disk : diskOf (τ.seq 0).cfg.2.m.devs = img
  /-- The kernel keeps its discipline on the disk's registers while a request is in flight. -/
  stores : KernelStores (τ.map EventCfg.cfg)

namespace Hyps

variable {img : Nat → BitVec 8} {τ : Trace Pos} (h : Hyps img τ)
include h

/-- At every position of the run the disk's tasks run the disk's programs. -/
theorem progs_all (n : Nat) : Disk.progs (τ.seq n).cfg := by
  have h0 : Disk.progs (τ.map EventCfg.cfg).now := by
    show Disk.progs (τ.seq τ.pos).cfg
    rw [h.init.1]
    exact progs_of_initial h.init.2
  exact Disk.progs_run (Lantana.EventCfg.isBehavior_map h.run) h0 n (h.init.1 ▸ Nat.zero_le n)

/-- No step of the run resets the disk while a request is in flight. -/
theorem noBusyReset : Disk.NoBusyReset (τ.map EventCfg.cfg) :=
  Disk.noBusyReset_of_busyStores h.stores

/-- No step of the run turns the disk's write-back mode off while a request is in flight. -/
theorem noWceOff : Disk.NoWceOff (τ.map EventCfg.cfg) :=
  Disk.noWceOff_of_busyStores h.stores

/-- No step of the run changes the disk's configuration while a request is in flight. -/
theorem noConfigWrite : Disk.NoConfigWrite (τ.map EventCfg.cfg) :=
  Disk.noConfigWrite_of_busyStores h.stores

end Hyps

/-! ## 3. The declared arms

The arm assumption says that a root which stands at an arm's node infinitely often takes the
arm's class infinitely often.  It is declared for the arms of `declaredArms`
(`MachCSL/Liveness/Arms.lean`), each named by its position in the list (`Idx.arm`). -/

section Arms

variable {i : Nat} {τ : Trace (Cfg Expr GState)}

/-- The arm assumption of the thread at `i`: every declared arm is strongly fair on the run of
configurations `τ`.  Where no root of the arm's device stands, the arm is never enabled, and its
conjunct holds vacuously. -/
def ArmFair (i : Nat) (τ : Trace (Cfg Expr GState)) : Prop :=
  ∀ a ∈ declaredArms, (Arm.action i a.d a.node a.m a.b).strongFair τ

/-- The arm assumption, unfolded into the conjunction of `fairness-formulas.md` §3.4. -/
theorem armFair_iff : ArmFair i τ ↔
    (∀ u : UartId, (Arm.action i (.uart u) (Uart.body u) 3 0).strongFair τ) ∧
    (Arm.action i .plic MachCSL.Plic.body 2 0).strongFair τ ∧
    (Arm.action i .plic MachCSL.Plic.body 2 1).strongFair τ ∧
    (∀ s ∈ [1, 10, 12], (Arm.action i .plic Plic.srcNode MachCSL.Plic.nsrc s).strongFair τ) ∧
    (∀ x : CPU, (Arm.action i .plic Plic.cpuNode NCPU x.val).strongFair τ ∧
      (Arm.action i .plic (Plic.mmNode x) 2 0).strongFair τ) ∧
    (Arm.action i .virtio Virtio.body 3 0).strongFair τ ∧
    (Arm.action i .virtio Virtio.body 3 1).strongFair τ := by
  have hu : ∀ u : UartId, u ∈ UartId.all := fun u => by cases u <;> simp [UartId.all]
  simp only [ArmFair, declaredArms, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.forall_mem_flatMap, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, cpus, List.mem_finRange, forall_const, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨fun u => h1 u (hu u), h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨fun u _ => h1 u, h2, h3, h4, h5, h6, h7⟩

/-- The machine's bundle gives the arm assumption of every thread: the `k`-th declared arm is
the action of the index `Idx.arm i k`. -/
theorem armFair_of_hyps {τ : Trace Pos} (h : Fairness.Hyps τ) (i : Nat) :
    ArmFair i (τ.map EventCfg.cfg) := by
  intro a ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
  have hf := h.fair (.arm i k)
  rwa [show (Idx.arm i k).action = Arm.declared i k from rfl, Arm.declared_of_get? hk] at hf

end Arms

/-! ## 4. Era-locality

An assumption about the thread at position `i` constrains only runs in which `i`'s era never
ends.  A declared assumption is enabled only where its owner is active (`Idx.live`).  So on a
run where the owner is inactive from some position on, the assumption is enabled at finitely many
positions, and its strong fairness holds vacuously.  Activity is convex along a
behaviour (`Sched.convex`), so every thread is active from some position on or inactive from some
position on. -/

section Locality

variable {τ : Trace (Cfg Expr GState)}

/-- Along a behaviour, every thread is active from some position on or inactive from some
position on. -/
theorem eventually_active_or_inactive (hrun : isBehavior τ) (i : Nat) :
    (◇ₜ □ₜ Lantana.active i) τ ∨ (◇ₜ □ₜ Lantana.inactive i) τ := by
  by_cases h : (□ₜ ◇ₜ Lantana.active i) τ
  · exact .inl (Lantana.Fairness.Action.eventually_always_of_infOften_of_convex τ
      ⟨Sched.convex τ hrun, h⟩)
  · exact .inr (TrProp.not_always_eventually_subset τ h)

/-- Era-locality: a declared assumption whose owner is inactive from some position on holds. -/
theorem strongFair_of_eventually_inactive (f : Idx) (hd : (◇ₜ □ₜ Lantana.inactive f.owner) τ) :
    f.action.strongFair τ := by
  intro hA
  obtain ⟨N, hN, hN'⟩ := TrProp.eventually_always_iff.mp hd
  obtain ⟨m, hm, hAm⟩ := TrProp.always_eventually_iff.mp hA N hN
  exact (hN' m hm (Idx.live hAm)).elim

end Locality

/-! ## 5. The shapes of the theorem

A component of the specification is a pair of trace properties: whenever the trigger `T` holds,
the goal `B` holds then or later.  xv6's liveness theorem is a list of components.  It is stated
per era (`xv6EraLive`: every component in the era form, on every run that satisfies the bundle)
and in full (`xv6Live`: from some position on, every component in the plain form, on every such
run whose power stays on from some position).  The second follows from the first. -/

/-- A component of the specification: whenever `T` holds, `B` holds then or later. -/
structure Component where
  /-- The trigger. -/
  T : TrProp Pos
  /-- The goal. -/
  B : TrProp Pos

/-- The era form of xv6's liveness theorem for the components `comps`, on the run `τ`. -/
def xv6EraLive (img : Nat → BitVec 8) (comps : List Component) (τ : Trace Pos) : Prop :=
  Hyps img τ → ∀ c ∈ comps, eraForm c.T c.B τ

/-- The full form: on a run whose power stays on from some position, every component holds in
the plain form from some position on. -/
def xv6Live (img : Nat → BitVec 8) (comps : List Component) (τ : Trace Pos) : Prop :=
  Hyps img τ → (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ →
    (◇ₜ fun τ' => ∀ c ∈ comps, (c.T ⇝ₜ c.B) τ') τ

/-- The era form gives the full form, by Lantana's rule for an exception that stops
(`Lantana.TrProp.leadsTo_of_leadsTo_or`). -/
theorem xv6Live_of_xv6EraLive {img : Nat → BitVec 8} {τ : Trace Pos} (comps : List Component)
    (h : xv6EraLive img comps τ) : xv6Live img comps τ := by
  intro hh hon
  obtain ⟨n, hn, hX⟩ := TrProp.eventually_iff.mp hon
  refine TrProp.eventually_iff.mpr ⟨n, hn, fun c hc => ?_⟩
  exact TrProp.leadsTo_of_leadsTo_or _ ⟨TrProp.leadsTo_subset_always τ (h hh c hc) n hn, hX⟩

/-- The shapes typecheck: a component whose trigger never holds is live. -/
example (img : Nat → BitVec 8) (τ : Trace Pos) :
    xv6EraLive img [⟨fun _ => False, fun _ => True⟩] τ := by
  intro _ c hc
  rw [List.mem_singleton] at hc
  subst hc
  exact fun _ _ hT => hT.elim

/-! ## 6. A boot spin

A boot spin is a flag in memory that one hart, the writer, stores, while every other hart spins on
a plain load of it until it reads the stored value.  Two liveness items speak of it.  The writer
stores the flag (`writerStores`).  Every other hart leaves the spin (`leavesSpin`): whenever the
power is on and the hart has not seen the stored flag, later its program counter is past the
loop, or the power is off.

"Seen" reads memory, and not the hart's program counter.  A hart has seen the store when its
floor of the flag's address is at or past the store's position.  The floor only rises within an
era, and the load that sees the store leaves a persistent receipt of it.  So a group of threads
can keep "a promise for the goal is pending, or the hart has seen the flag" in a shared
invariant.  It cannot keep such a fact about a program counter, which the hart's own proof owns
(`claude-notes/projects/liveness/mach-toy/trigger-kinds.md`). -/

/-- A boot spin.  `addr` is the address of the flag's first byte, `writer` the hart that stores
the flag, `byte` the first byte of the value it stores, and `pastPC` the address of the first
instruction after the spin's loop.  The flag is judged on its first byte alone: the writer's store
writes all of the flag's bytes at one position of the store order. -/
structure BootSpin where
  /-- The address of the flag's first byte. -/
  addr : PAddr
  /-- The hart that stores the flag. -/
  writer : CPU
  /-- The first byte of the value the writer stores. -/
  byte : BitVec 8
  /-- The address of the first instruction after the spin's loop. -/
  pastPC : BitVec 64

/-- Hart `x`'s floor of the address `a`: the oldest position of the store order that its next
plain load of `a` may read from.  A plain load reads at a view at or past the hart's view `tv`
and at or past the coherence floor of each byte it reads, the view at which the hart last read
that byte (`evStep`, `HRead.cohOk`).  The visibility assumption (`Fairness.Fresh`) and the logic's
receipt (`floorLbAt`) bound the coherence floor, and so this floor, from below. -/
def loadFloor (σ : MState) (x : CPU) (a : PAddr) : Nat := max (σ.tv x) ((σ.hr x).coh a)

namespace BootSpin

variable (s : BootSpin)

/-- The flag is stored at position `t` of the store order: the history of the flag's first byte
holds an entry by the writer, at position `t`, with the stored byte.  The position is positive, so
the entry is a store and not the boot image's byte, which sits at position 0. -/
def flagStoredAt (t : Nat) (σ : GState) : Prop :=
  0 < t ∧ ∃ H, σ.m.mem[s.addr]? = some H ∧ (⟨t, hartAgent s.writer, s.byte⟩ : HEnt) ∈ H

/-- The flag is stored: the writer's store of the flag is in the memory, at some positive
position of the store order. -/
def flagStored (σ : GState) : Prop := ∃ t, s.flagStoredAt t σ

/-- Hart `x` has seen the stored flag: the flag is stored at some position, and `x`'s floor of
the flag's address is at or past it. -/
def seen (x : CPU) (σ : GState) : Prop :=
  ∃ t, s.flagStoredAt t σ ∧ t ≤ loadFloor σ.m x s.addr

/-- Hart `x` is past the spin: its program counter is `pastPC`.  The program counter is the Sail
register `PC`.  Inside a cycle the model keeps the executing instruction's address there: it
writes the next address to `nextPC` before it executes the instruction, and copies `nextPC` into
`PC` only at the end of the cycle (`tick_pc`, `model/Lean_RV64D/LeanRV64D/PcAccess.lean`). -/
def pastSpin (x : CPU) (σ : GState) : Prop := σ.m.regs x .PC = s.pastPC

/-- The writer stores the flag: whenever the power is on and the flag is not stored, later the
flag is stored or the power is off. -/
def writerStores : TrProp Pos :=
  eraForm (TrProp.state fun σ _ => σ.pow = true ∧ ¬ s.flagStored σ)
    (TrProp.state fun σ _ => s.flagStored σ)

/-- Hart `x`'s component: the trigger is that the power is on and `x` has not seen the stored
flag, and the goal is that `x` is past the spin. -/
def leaves (x : CPU) : Component :=
  ⟨TrProp.state fun σ _ => σ.pow = true ∧ ¬ s.seen x σ, TrProp.state fun σ _ => s.pastSpin x σ⟩

/-- Hart `x` leaves the spin: whenever the power is on and `x` has not seen the stored flag,
later `x` is past the spin or the power is off. -/
def leavesSpin (x : CPU) : TrProp Pos := eraForm (s.leaves x).T (s.leaves x).B

/-! ### The facts at a power-on

A power-on loads the boot image, whose every byte has the one entry of position 0.  So at every
power-on the flag is not stored, no hart has seen it, and the triggers of both items hold. -/

variable {s} {σ : GState} {x : CPU} {t : Nat}

/-- In a booted machine the flag is not stored: every entry of a booted history is the boot
image's, at position 0. -/
theorem not_flagStored_of_bootFacts (hb : bootFacts σ.m) : ¬ s.flagStored σ := by
  rintro ⟨t, ht, H, hH, he⟩
  rw [hb.1, imgFlat_get?] at hH
  split at hH
  · cases hv : bootImage[s.addr]? with
    | none => simp [hv] at hH
    | some v =>
      simp only [hv, Option.map_some, Option.some.injEq] at hH
      subst hH
      simp only [List.mem_singleton, HEnt.mk.injEq] at he
      omega
  · simp at hH

/-- In a booted machine no hart has seen the stored flag. -/
theorem not_seen_of_bootFacts (hb : bootFacts σ.m) : ¬ s.seen x σ :=
  fun ⟨t, hs, _⟩ => not_flagStored_of_bootFacts hb ⟨t, hs⟩

/-- In the state a power-on hands over, the triggers of both items hold. -/
theorem triggers_of_bootShape {g g' : GState} (h : bootShape g g') :
    (g'.pow = true ∧ ¬ s.flagStored g') ∧ ∀ x, g'.pow = true ∧ ¬ s.seen x g' :=
  ⟨⟨h.2.1, not_flagStored_of_bootFacts h.2.2.1⟩,
    fun _ => ⟨h.2.1, not_seen_of_bootFacts h.2.2.1⟩⟩

/-- Right after every power-on, the triggers of both items hold: a step of the power thread that
emits a power-on hands over a booted machine with the power on. -/
theorem triggers_of_powerOn {g g' : GState} {obs : List Obs} {e' : Expr} {efs : List Expr}
    (h : Iris.ProgramLogic.PrimStep.primStep (Expr.power, g) obs (e', g', efs))
    (ho : Obs.powerOn ∈ obs) :
    (g'.pow = true ∧ ¬ s.flagStored g') ∧ ∀ x, g'.pow = true ∧ ¬ s.seen x g' := by
  rcases (primStep_power_inv h).2 with ⟨-, rfl, -⟩ | ⟨-, -, -, hb⟩
  · simp at ho
  · exact triggers_of_bootShape hb

/-- A hart whose coherence floor of the flag's address is at or past a store of the flag has seen
it.  The grant of the visibility assumption at the flag says that floor (`Fresh.grant`). -/
theorem seen_of_le_coh (hs : s.flagStoredAt t σ) (hc : t ≤ (σ.m.hr x).coh s.addr) :
    s.seen x σ :=
  ⟨t, hs, Nat.le_trans hc (Nat.le_max_right _ _)⟩

end BootSpin

/-! ## 7. The first target: every secondary hart leaves its boot spin

A target is a list of components with the trace properties its proof takes as hypotheses.  The
first, T1 (plan decision D1 of lane `xv6-liveness-spec`), is the boot spin of xv6's `main` on the
kernel's `started` flag, one component per hart but the primary.  The two kernel-side facts its
proof needs (`PrimaryStores`, `StartedOnce`) are stated and not proved (plan decision D3);
`xv6EraLive_of_target1` turns the per-hart statement into the list form.
`claude-notes/projects/liveness/xv6-liveness-spec/target-1.md` explains the target and the shape
of its proof. -/

namespace Target1

/-! ### The spin in the kernel image

The secondary harts of xv6's `main` (`kernel/main.c`, the image built from xv6-riscv `b72cbac1`,
branch `verified`) spin on `__atomic_load_n(&started, __ATOMIC_ACQUIRE) == 0`.  In the image the
loop is four instructions, `main+0x16` to `main+0x1e`: `lw a5,0(a4)` at `0x80000ee4`, a plain
four-byte read of the flag; `fence r,rw`; `sext.w a5,a5`; and `beqz a5` back to the load.  The
first instruction after the loop, at `0x80000eee` (`main+0x20`), is reached only by the branch's
fall-through.  The primary, hart 0, is the flag's only writer: `fence rw,w`, then `sw` of the value
`1`.  The rows are those of `Xv6/KernelImage.lean`, which this library cannot import, so the
constants below are literals; each docstring names the `Xv6/` fact it mirrors. -/

/-- The flag's physical address, the first word of `.bss`, four bytes.  It mirrors
`MachCSL.KA.«started»` of `Xv6/KernelImage.lean` (`Xv6.startedAddr`, `Xv6/StartedInv.lean`). -/
def startedAddr : PAddr := 0x8000a400

/-- The address of the first instruction after the spin, `jal cpuid` at `main+0x20`
(`Xv6/KernelImage.lean`, the row of `0x80000eee`; the safety proof's stage `ms_printk`).  No row
branches or jumps there and no call returns there: only the loop branch's fall-through reaches
it.  A hart's program counter is there from the end of the branch's cycle to the end of the next
cycle. -/
def afterSpinPC : BitVec 64 := 0x80000eee

/-- The flag's only writer, hart 0 (`cpuid() == 0`).  It mirrors `Xv6.startedPrimary`. -/
def primary : CPU := ⟨0, by decide⟩

/-- The word the primary stores.  It mirrors `Xv6.startedSet`. -/
def startedSet : BitVec (8 * 4) := 1

/-- The word the flag holds before the store, the boot image's (`.bss` is zero).  It mirrors
`Xv6.startedClear`. -/
def startedClear : BitVec (8 * 4) := 0

/-- xv6's boot spin: the flag `started`, stored by the primary with the first byte of
`startedSet`, and left at `afterSpinPC`. -/
def spin : BootSpin := ⟨startedAddr, primary, nthByte startedSet 0, afterSpinPC⟩

/-- The stored byte is 1. -/
example : spin.byte = 1#8 := by decide

/-! ### The components -/

/-- Hart `x`'s component: whenever the power is on and `x` has not seen the stored flag, `x` is
past the spin then or later. -/
def T1 (x : CPU) : Component := spin.leaves x

/-- The first target: one component per hart but the primary. -/
def components : List Component := (cpus.filter (· ≠ primary)).map T1

/-- xv6's component in the era form and the toy's item 4 for one hart are one definition at two
boot spins. -/
example (x : CPU) : eraForm (T1 x).T (T1 x).B = spin.leavesSpin x := rfl

/-! ### The kernel-side facts

Both are the kernel proof's to discharge (plan decision D3); the target's proof takes them as
hypotheses.  A history's last entry is the boot image's byte at position 0 of the store order
(`imgFlat`), and every store after it is at a positive position (`MState.store` writes at
`top + 1`), so the boot image's entries and the stores are told apart by their positions. -/

/-- The primary stores the flag: whenever the power is on and the flag is not stored, it is stored
then or later, or the power is off.  This is the primary's own liveness from its boot to the
store, a target of its own; the kernel proof discharges it. -/
def PrimaryStores : TrProp Pos := spin.writerStores

/-- The flag's histories in one state: every entry of the history of each of the flag's four
bytes is the boot image's, at position 0 with that byte of `startedClear`, or the primary's, at a
positive position with that byte of `startedSet`.  It is the content of the safety proof's
invariant `Xv6.startedInv` (the cell of the boot image's word with at most the one store of
`startedSet` by `Xv6.startedPrimary` above it). -/
def OnceAt (σ : GState) : Prop :=
  ∀ j, j < 4 → ∀ H, σ.m.mem[startedAddr + BitVec.ofNat 64 j]? = some H → ∀ e ∈ H,
    (e.t = 0 ∧ e.v = nthByte startedClear j) ∨
    (0 < e.t ∧ e.tid = hartAgent primary ∧ e.v = nthByte startedSet j)

/-- Only the primary writes the flag, and only `startedSet`: at every position where the power is
on, the flag's histories are as `OnceAt` says.  With the histories' positions descending (the
memory's well-formedness, `histOk`), a read of the word at a view at or past a store's position
reads `startedSet`.  The kernel proof discharges it.  Positions where the power is off are left
out: before the first power-on the memory is arbitrary (`Fairness.Initial` assumes nothing of
it). -/
def StartedOnce : TrProp Pos := □ₜ TrProp.state fun σ _ => σ.pow = true → OnceAt σ

/-! ### The facts at boot

At every power-on the flag is not stored (`BootSpin.not_flagStored_of_bootFacts` at `spin`) and
its histories are as `OnceAt` says (`onceAt_of_bootFacts`), so neither kernel-side fact excludes a
run at its boot. -/

variable {σ : GState}

/-- The flag's four bytes are DRAM bytes. -/
theorem startedAddr_ram : ramBytes startedAddr 4 := by
  intro j hj
  rcases j with _ | _ | _ | _ | j
  all_goals first | decide | omega

/-- The history of each of the flag's bytes in a booted memory: the boot image's zero, at
position 0. -/
theorem hist_of_bootFacts (hb : bootFacts σ.m) {j : Nat} (hj : j < 4) :
    σ.m.mem[startedAddr + BitVec.ofNat 64 j]? = some [⟨0, 0, nthByte startedClear j⟩] := by
  have hram : inRam (startedAddr + BitVec.ofNat 64 j) 1 := startedAddr_ram j hj
  have hnat : (startedAddr + BitVec.ofNat 64 j).toNat = 0x8000a400 + j := by
    rcases j with _ | _ | _ | _ | j
    all_goals first | decide | omega
  have hz : nthByte startedClear j = 0#8 := by
    rcases j with _ | _ | _ | _ | j
    all_goals first | decide | omega
  rw [hb.1, imgFlat_get?, ite_eq_left hram, bootImage_get?, ite_eq_left hram, hnat, hz,
    bootByte_zero _ (by unfold KernelElf.elfEnd; omega)]
  rfl

/-- At every power-on the flag's histories are as `StartedOnce` says. -/
theorem onceAt_of_bootFacts (hb : bootFacts σ.m) : OnceAt σ := by
  intro j hj H hH e he
  rw [hist_of_bootFacts hb hj, Option.some.injEq] at hH
  subst hH
  rw [List.mem_singleton] at he
  subst he
  exact Or.inl ⟨rfl, rfl⟩

/-! ### The statement -/

/-- The first target: on every run that satisfies xv6's bundle for the image `img` and the two
kernel-side facts, every hart but the primary leaves the spin.  xv6's instance is
`Statement Xv6.fsImgDisk`, stated on the `Xv6/` side when the proof begins. -/
def Statement (img : Nat → BitVec 8) : Prop :=
  ∀ τ : Trace Pos, Hyps img τ → PrimaryStores τ → StartedOnce τ →
    ∀ x, x ≠ primary → spin.leavesSpin x τ

/-- The statement glue: the first target, on a run that meets the two kernel-side facts, gives
the era form of xv6's liveness theorem for its components. -/
theorem xv6EraLive_of_target1 {img : Nat → BitVec 8} {τ : Trace Pos} (h : Statement img)
    (hp : PrimaryStores τ) (ho : StartedOnce τ) : xv6EraLive img components τ := by
  intro hh c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  have hne : x ≠ primary := of_decide_eq_true (List.mem_filter.1 hx).2
  exact h τ hh hp ho x hne

/-- The components typecheck against the bundle: the era form of the first target is the
bundle giving every component in the era form. -/
example (img : Nat → BitVec 8) (τ : Trace Pos) :
    xv6EraLive img components τ = (Hyps img τ → ∀ c ∈ components, eraForm c.T c.B τ) := rfl

end Target1

end Fairness.Spec
