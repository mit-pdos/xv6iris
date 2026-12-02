/-
MachToy: the toy kernel's theorem, stated as trace properties.

This file states the six items of the toy kernel's theorem as trace properties of Lantana
over MachCSL's language and the toy's addresses, with no ghost state and no weakest
precondition, and proves none of them.  The plan's section "The theorem" is the source of each
statement (`claude-notes/projects/liveness/mach-toy/plan.md`).  The theorem is stated as a
definition on the bundle of hypotheses of MachCSL's liveness theorems (`Fairness.Hyps`,
`MachCSL/Liveness/Hyps.lean`), and is not proved here.

A run is a Lantana trace of positions: a configuration of MachCSL's machine and the events of
the step into it.  A state predicate reads the state of a position; an event predicate reads
the events so far.  An era is the time from a power-on to the next cut.  A liveness item has
the era form: whenever a trigger holds, later its goal holds or the power is off
(`Fairness.Spec.eraForm`, `MachCSL/Liveness/Spec.lean`).

The six items: no thread is ever stuck (`noStuck`); always, the events so far are well formed
(`eventsWellFormed`); the primary stores the flag (`primaryStores`); every secondary leaves the
spin (`leavesSpin`); the first UART sends what it queues (`bytesLive`); always, once the first
UART has sent the third byte, the disk's sector holds the kernel's data (`writeDurable`, stage
M5).  `ToySpec` is their conjunction, and `ToyTheorem` says that they hold on every run that
satisfies the bundle.  `ToyCorollary` states the plain forms of items 3 to 5 from some position
on, for a run whose power stays on.  The last section checks the statements against vacuity.

Item 6 is the durability item.  The disk's image is the one part of the machine that a power
cut keeps (`diskOf`, `MachCSL/DiskOf.lean`).  The primary sends the third byte only after the
disk has reported its write complete, and with the write cache off the disk reports a write
complete only once the sector has reached the image.  So item 6 says that an acknowledged write
survives every later cut.  It is a property of the events so far and the state.

Items 3 and 4 are stated for a boot spin of MachCSL's statement (`Fairness.Spec.BootSpin`,
`MachCSL/Liveness/Spec.lean`): a flag in memory that one hart stores while the others spin on a
load of it.  The toy's spin is one instance (`spin`), and xv6's spin on `started` is another
(`Fairness.Spec.Target1.spin`).  The state predicates `flagStoredAt`, `flagStored`, `loadFloor`,
`seen` and `pastSpin` are the toy's names for the spin's predicates.

The well-formed events are read with MachCSL's own reading of a list of observations
(`MachCSL/ObsTrace.lean`): the alternation of the power events (`traceShape`), the console
events of each era (`cyclesOf`), and the bytes a port sends in them (`obsWire`).

This module is not imported by the library's root `MachToy`.  The root imports the kernel's
code facts, which stand on Iris-Lean's weakest precondition, and Lantana's language file and
that weakest precondition both declare `Iris.Stuckness.MaybeReducible`, so no module can
import both.  For the same reason the kernel's addresses are in a module of their own,
`MachToy/Addrs.lean`, which both sides import.  Build this module with
`lake build MachToy +MachToy.Spec`.
-/
import MachCSL.Lang
import MachCSL.ObsTrace
import MachCSL.DiskOf
import MachToy.Addrs
import Lantana.Trace.StateAtom
import Lantana.Temporal.LeadsTo
import Lantana.Trace.Adequacy.RunStep
import MachCSL.Liveness.Hyps
import MachCSL.Liveness.Spec

noncomputable section

namespace MachToy

open MachCSL LeanRV64D
open Lantana (Trace EventCfg TrProp)
open scoped Lantana.TrProp

/-! ## Runs -/

/-- A position of a run of MachCSL's machine: a configuration, and the events of the step
into it. -/
abbrev Pos := EventCfg Expr GState Obs

/-- A run of MachCSL's machine, read at a position. -/
abbrev Run := Trace Pos

/-- Hart 0, the primary.  It sends the two bytes to the first UART and stores the flag. -/
def primary : CPU := ⟨0, by decide⟩

/-! ## The state predicates -/

/-- The power is on. -/
def poweredOn (σ : GState) : Prop := σ.pow = true

/-- The power is off. -/
def poweredOff (σ : GState) : Prop := σ.pow = false

/-- The toy's boot spin: the flag at `flagAddr`, stored by hart 0 with the byte 1, and left at
`pcPastSpin`. -/
def spin : Fairness.Spec.BootSpin := ⟨flagAddr, primary, 1#8, pcPastSpin⟩

/-- The flag is stored at position `t` of the store order: the history of the flag's first
byte holds an entry by hart 0, at position `t`, with the byte 1.  The position is positive, so
the entry is a store and not the boot image's byte, which sits at position 0.

One byte suffices.  The kernel's one store to the flag, hart 0's `sd` of the 8-byte value 1,
writes its eight bytes at one position of the store order.  Its first byte is the only one
whose value, 1, differs from the boot image's 0. -/
abbrev flagStoredAt (t : Nat) (σ : GState) : Prop := spin.flagStoredAt t σ

/-- The flag is stored: hart 0's store of 1 to the flag is in the memory, at some positive
position of the store order. -/
abbrev flagStored (σ : GState) : Prop := spin.flagStored σ

/-- Hart `x`'s floor of the address `a`: the oldest position of the store order that its next
plain load of `a` may read from.  A plain load reads at a view at or past the hart's view
`tv` and at or past the coherence floor of each byte it reads, the view at which the hart last
read that byte (`evStep`, `HRead.cohOk`).  The visibility assumption (`Fairness.Fresh`) and
the logic's receipt (`floorLbAt`) bound the coherence floor, and so this floor, from below. -/
abbrev loadFloor (σ : MState) (x : CPU) (a : PAddr) : Nat := Fairness.Spec.loadFloor σ x a

/-- Hart `x` has seen the stored flag: the flag is stored at some position, and `x`'s floor
of the flag's address is at or past it. -/
abbrev seen (x : CPU) (σ : GState) : Prop := spin.seen x σ

/-- Hart `x` is past the spin: its program counter is `pcPastSpin`. -/
abbrev pastSpin (x : CPU) (σ : GState) : Prop := spin.pastSpin x σ

/-- The first UART's queue is not empty: its transmit FIFO holds a byte. -/
def uartQueued (σ : GState) : Prop := UartState.tx (σ.m.devs.st (.uart .uart0)) ≠ []

/-- The number of bytes the first UART has sent: the bytes on its wire.  A power-on resets
the wire, so they are the bytes sent in this era. -/
def uartSent (σ : GState) : Nat := (σ.m.devs.wire .uart0).length

/-! ## The events so far -/

/-- The bytes the primary sends to the first UART in each era, in order: `A`, `B`, and, once
the disk write has completed, `C`. -/
def toyBytes : List (BitVec 8) := [0x41#8, 0x42#8, 0x43#8]

/-- The third byte, `C`. -/
def thirdByte : BitVec 8 := 0x43#8

/-- The events so far are well formed: power-on and power-off alternate, starting with a
power-on, and in each era the bytes the first UART has sent are a prefix of `0x41, 0x42, 0x43`.
`traceShape es on` says that the events parse from the powered-off machine and leave the power
at `on`; it also rejects every other event while the power is off.  `cyclesOf es` is the
console events of each era, and `obsWire .uart0` the bytes the first UART sends in them. -/
def EventsWellFormed (es : List Obs) : Prop :=
  (∃ on, traceShape es on) ∧ ∀ c ∈ cyclesOf es, obsWire .uart0 c <+: toyBytes

/-- The first UART has sent the third byte in some era so far: the byte is among those it has
sent, over all eras (`obsWire .uart0 es`).  Every byte it has sent lies in an era, since the
powered-off machine emits nothing but a power-on (`traceShape`). -/
def thirdSent (es : List Obs) : Prop := thirdByte ∈ obsWire .uart0 es

/-! ## The disk -/

/-- The disk's sector holds the kernel's data: the 512 bytes of sector `toySector` of the
durable image are `toyData`.  The durable image is the disk's state that a power cut keeps
(`diskOf`). -/
def sectorWritten (σ : GState) : Prop :=
  Virtio.diskRead (diskOf σ.m.devs) (Virtio.sectorSize * toySector) Virtio.sectorSize = toyData

/-! ## The six items -/

/-- Item 1.  No thread is ever stuck: always, every thread of the pool can step. -/
def noStuck : TrProp Pos := □ₜ TrProp.atomic fun c => c.cfg.NotStuck

/-- Item 2.  Always, the events so far are well formed. -/
def eventsWellFormed : TrProp Pos := □ₜ TrProp.stateEvents fun _ es _ => EventsWellFormed es

/-- Item 3.  Whenever the power is on and the flag is not stored, later the flag is stored or
the power is off. -/
def primaryStores : TrProp Pos := spin.writerStores

/-- Item 4.  For every hart `x` but hart 0: whenever the power is on and `x` has not seen the
stored flag, later `x` is past the spin or the power is off. -/
def leavesSpin : TrProp Pos := fun τ => ∀ x, x ≠ primary → spin.leavesSpin x τ

/-- Item 5.  For every `n`: whenever the first UART's queue is not empty and it has sent `n`
bytes, later it has sent more than `n` bytes or the power is off. -/
def bytesLive : TrProp Pos := fun τ =>
  ∀ n, Fairness.Spec.eraForm (TrProp.state fun σ _ => uartQueued σ ∧ uartSent σ = n)
    (TrProp.state fun σ _ => n < uartSent σ) τ

/-- Item 6.  Always, if the first UART has sent the third byte in some era so far, the disk's
sector holds the kernel's data. -/
def writeDurable : TrProp Pos :=
  □ₜ TrProp.stateEvents fun σ es _ => thirdSent es → sectorWritten σ

/-- The toy's six items on the run `τ`. -/
def ToySpec (τ : Run) : Prop :=
  noStuck τ ∧ eventsWellFormed τ ∧ primaryStores τ ∧ leavesSpin τ ∧ bytesLive τ ∧
    writeDurable τ

/-! ## The theorem -/

/-- The toy's theorem: the six items hold on every run of MachCSL's machine that satisfies the
bundle of hypotheses of MachCSL's liveness theorems.  The bundle says that the run is a
behaviour, starts from the power thread alone with the power off, is fairly scheduled, and makes
every declared action strongly fair (`Fairness.Hyps`, `MachCSL/Liveness/Hyps.lean`).  The bundle
names no kernel: in this package the boot image is the toy kernel's (the overlay replaces
`MachCSL/KernelElf.lean`), and every power-on loads it. -/
def ToyTheorem : Prop := ∀ τ : Run, Fairness.Hyps τ → ToySpec τ

/-! ## The corollary -/

/-- The corollary on the run `τ`: if the power stays on from some position, then from some
position items 3 to 5 hold in the plain form, without "or the power is off". -/
def ToyCorollary (τ : Run) : Prop :=
  (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => poweredOff σ) τ →
    (◇ₜ fun τ' =>
      ((TrProp.state fun σ _ => poweredOn σ ∧ ¬ flagStored σ) ⇝ₜ
        TrProp.state fun σ _ => flagStored σ) τ' ∧
      (∀ x, x ≠ primary →
        ((TrProp.state fun σ _ => poweredOn σ ∧ ¬ seen x σ) ⇝ₜ
          TrProp.state fun σ _ => pastSpin x σ) τ') ∧
      (∀ n, ((TrProp.state fun σ _ => uartQueued σ ∧ uartSent σ = n) ⇝ₜ
          TrProp.state fun σ _ => n < uartSent σ) τ')) τ

/-- The corollary follows from items 3 to 5 by Lantana's rule for an exception that stops
(`leadsTo_of_leadsTo_or`).  This checks that the two statements fit together. -/
theorem toyCorollary_of_toySpec {τ : Run} (h : ToySpec τ) : ToyCorollary τ := by
  obtain ⟨-, -, h₃, h₄, h₅, -⟩ := h
  intro hoff
  obtain ⟨n, hn, hX⟩ := TrProp.eventually_iff.mp hoff
  refine TrProp.eventually_iff.mpr ⟨n, hn, ?_, fun x hx => ?_, fun k => ?_⟩
  all_goals refine TrProp.leadsTo_of_leadsTo_or _ ⟨TrProp.leadsTo_subset_always τ ?_ n hn, hX⟩
  · exact h₃
  · exact h₄ x hx
  · exact h₅ k

/-! ## Checks against vacuity

The triggers of items 3 and 4 hold right after every power-on: a booted machine has no store
of the flag (`triggers_of_powerOn`).  The goals can hold: hart 0's store of the flag and a
load of it by hart `x` give a state where the flag is stored and `x` has seen it
(`flagStored_seen_storeLoad`); a hart's program counter can be past the spin while the flag
is not stored, or at the spin while the hart has not seen the flag
(`pastSpin_not_flagStored`, `trigger_not_pastSpin`).  Item 5's trigger arises from a byte
written to a reset UART, and from it one step of the transmitter reaches the goal
(`write_reset_queued`, `txPop_sends`).  Each item in the era form is false on the run that
stays at a position where its trigger holds, its goal does not and the power is on
(`not_primaryStores_constRun` and its two siblings).  The events' predicate accepts two eras
and an era with the three bytes, and rejects a power-off first and a wrong byte
(`eventsWellFormed_twoEras` and the three after it).

Item 6's trigger can hold: an era in which the first UART has sent the three bytes
(`thirdSent_threeBytes`), and it is false at the start (`not_thirdSent_nil`).  Its conclusion is
false on a blank disk (`not_sectorWritten_blank`).  The bundle assumes nothing of the disk's
first image, and the image adequacy allocates the ghost state at may be blank
(`Virtio.initial`), so the conclusion is false at such a first image
(`not_sectorWritten_initial`).  The conclusion can hold: the drain of the kernel's sector onto
any image establishes it (`sectorWritten_of_drain`).  Item 6 is false on the run that stays at a
position whose events hold the third byte and whose sector does not hold the data
(`not_writeDurable_constRun`): a kernel that sends the third byte without the write does not
satisfy it.

Not proved: that no hart is past the spin right after a power-on.  The boot program sets every
program counter to `pcEntry`, but the lemma that says so (`bootFacts_resetRegsRun`,
`MachCSL/BootReset.lean`) imports `MachCSL.Wp`, which this module may not import. -/

section Checks

variable {σ : GState} {x : CPU}

/-- In a booted machine the flag is not stored: every entry of a booted history is the boot
image's, at position 0.  This holds for every boot spin
(`Fairness.Spec.BootSpin.not_flagStored_of_bootFacts`). -/
theorem not_flagStored_of_bootFacts (hb : bootFacts σ.m) : ¬ flagStored σ :=
  Fairness.Spec.BootSpin.not_flagStored_of_bootFacts hb

/-- In a booted machine no hart has seen the stored flag. -/
theorem not_seen_of_bootFacts (hb : bootFacts σ.m) : ¬ seen x σ :=
  Fairness.Spec.BootSpin.not_seen_of_bootFacts hb

/-- In the state a power-on hands over, the triggers of items 3 and 4 hold. -/
theorem triggers_of_bootShape {g g' : GState} (h : bootShape g g') :
    (poweredOn g' ∧ ¬ flagStored g') ∧ ∀ x, poweredOn g' ∧ ¬ seen x g' :=
  Fairness.Spec.BootSpin.triggers_of_bootShape h

/-- Right after every power-on, the triggers of items 3 and 4 hold: a step of the power
thread that emits a power-on hands over a booted machine with the power on. -/
theorem triggers_of_powerOn {g g' : GState} {obs : List Obs} {e' : Expr} {efs : List Expr}
    (h : Iris.ProgramLogic.PrimStep.primStep (Expr.power, g) obs (e', g', efs))
    (ho : Obs.powerOn ∈ obs) :
    (poweredOn g' ∧ ¬ flagStored g') ∧ ∀ x, poweredOn g' ∧ ¬ seen x g' :=
  Fairness.Spec.BootSpin.triggers_of_powerOn h ho

/-- A store of 8 bytes at the flag puts an entry at the head of the history of the flag's first
byte, with the first byte of the value. -/
theorem writeBytes_flag (m : FlatMem) (w : BitVec (8 * 8)) (t : Nat) (a : Agent) :
    (m.writeBytes flagAddr 8 w t a)[flagAddr]? =
      some (⟨t, a, nthByte w 0⟩ :: m.getD flagAddr []) := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have h0 : flagAddr + BitVec.ofNat 64 0 = flagAddr := by decide
  simp only [FlatMem.writeBytes, hr, List.foldl_cons, List.foldl_nil]
  rw [FlatMem.push_get?_ne _ _ _ _ (by decide), FlatMem.push_get?_ne _ _ _ _ (by decide),
    FlatMem.push_get?_ne _ _ _ _ (by decide), FlatMem.push_get?_ne _ _ _ _ (by decide),
    FlatMem.push_get?_ne _ _ _ _ (by decide), FlatMem.push_get?_ne _ _ _ _ (by decide),
    FlatMem.push_get?_ne _ _ _ _ (by decide), h0, FlatMem.push_get?_eq]

/-- The state after hart 0's store of the 8-byte value 1 to the flag, and then a plain load of
the flag by hart `x` at the top of the store order. -/
def storeLoad (x : CPU) (σ : GState) : GState :=
  let m := σ.m.store primary flagAddr 8 1 false
  { σ with m := m.afterLoad x flagAddr 8 m.top }

/-- `flagStored` and `seen x` are not contradictory: after hart 0's store of the flag and a
load of it by `x` at the top, the flag is stored and `x` has seen it. -/
theorem flagStored_seen_storeLoad (x : CPU) (σ : GState) :
    flagStored (storeLoad x σ) ∧ seen x (storeLoad x σ) := by
  have hs : flagStoredAt (σ.m.top + 1) (storeLoad x σ) := by
    refine ⟨Nat.succ_pos _, _, writeBytes_flag _ _ _ _, ?_⟩
    exact List.mem_cons_self ..
  refine ⟨⟨_, hs⟩, _, hs, ?_⟩
  have hc : ∃ j, j < 8 ∧ flagAddr = flagAddr + BitVec.ofNat 64 j :=
    ⟨0, by decide, by decide⟩
  simp only [Fairness.Spec.loadFloor, spin, storeLoad, MState.afterLoad, MState.top, updCpu, HRead.afterLoad, hc,
    ite_true, List.length_append, List.length_singleton]
  omega

/-- The state `σ` with hart `x`'s program counter set to `pc`. -/
def withPC (x : CPU) (pc : BitVec 64) (σ : GState) : GState :=
  { σ with m := σ.m.setReg x .PC pc }

/-- `pastSpin x` and "the flag is not stored" can hold together: in a booted machine with the
power on, with `x`'s program counter set past the spin. -/
theorem pastSpin_not_flagStored (hb : bootFacts σ.m) (hon : poweredOn σ) (x : CPU) :
    poweredOn (withPC x pcPastSpin σ) ∧ ¬ flagStored (withPC x pcPastSpin σ) ∧
      pastSpin x (withPC x pcPastSpin σ) := by
  refine ⟨hon, fun h => not_flagStored_of_bootFacts hb h, ?_⟩
  simp [pastSpin, Fairness.Spec.BootSpin.pastSpin, spin, withPC, MState.setReg]

/-- Item 4's trigger can hold without its goal: in a booted machine with the power on, with
`x`'s program counter at the spin's load. -/
theorem trigger_not_pastSpin (hb : bootFacts σ.m) (hon : poweredOn σ) (x : CPU) :
    poweredOn (withPC x pcSpin σ) ∧ ¬ seen x (withPC x pcSpin σ) ∧
      ¬ pastSpin x (withPC x pcSpin σ) := by
  refine ⟨hon, ?_, ?_⟩
  · rintro ⟨t, hs, -⟩
    exact not_flagStored_of_bootFacts hb ⟨t, hs⟩
  · simp [pastSpin, Fairness.Spec.BootSpin.pastSpin, spin, withPC, MState.setReg, pcSpin,
      pcPastSpin]

/-- A byte written to the transmit register of a reset UART is queued. -/
theorem write_reset_queued (b : BitVec 8) :
    (Uart.write Uart.reset 0 b).map UartState.tx = some [b] := rfl

/-- From item 5's trigger, one step of the transmitter reaches its goal: a UART with a queued
byte and no loopback can pop it onto its wire. -/
theorem txPop_sends {u : UartState} (hq : u.tx ≠ []) (hl : Uart.loopback u = false) :
    ∃ b u', Uart.txPop u = some (b, u') ∧ u'.wire.length = u.wire.length + 1 := by
  obtain ⟨b, tx', htx⟩ := List.exists_cons_of_ne_nil hq
  unfold Uart.txPop
  rw [htx]
  simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq]
  exact ⟨b, _, ⟨rfl, rfl⟩, by simp⟩

/-- The run that stays at the position `c` for ever. -/
def constRun (c : Pos) : Run := ⟨0, fun _ => c⟩

/-- An item in the era form is false on the run that stays at a position where the power is
on, its trigger holds and its goal does not. -/
theorem not_eraForm_constRun {φ ψ : GState → Lantana.ThreadPool Expr → Prop} {c : Pos}
    (hon : poweredOn c.cfg.2) (hφ : φ c.cfg.2 c.cfg.1) (hψ : ¬ ψ c.cfg.2 c.cfg.1) :
    ¬ Fairness.Spec.eraForm (TrProp.state φ) (TrProp.state ψ) (constRun c) := by
  intro h
  obtain ⟨m, -, hm | hm⟩ := TrProp.leadsTo_iff.mp h 0 (Nat.le_refl _) hφ
  · exact hψ hm
  · exact absurd (hon.symm.trans hm) Bool.noConfusion

/-- Item 3 is false on the run that stays where the power is on and the flag is not stored. -/
theorem not_primaryStores_constRun {c : Pos} (hon : poweredOn c.cfg.2)
    (hf : ¬ flagStored c.cfg.2) : ¬ primaryStores (constRun c) :=
  not_eraForm_constRun (φ := fun σ _ => poweredOn σ ∧ ¬ flagStored σ) hon ⟨hon, hf⟩ hf

/-- Item 4 is false on the run that stays where the power is on and a hart other than hart 0
has not seen the flag and is not past the spin. -/
theorem not_leavesSpin_constRun {c : Pos} (hx : x ≠ primary) (hon : poweredOn c.cfg.2)
    (hs : ¬ seen x c.cfg.2) (hp : ¬ pastSpin x c.cfg.2) : ¬ leavesSpin (constRun c) :=
  fun h =>
    not_eraForm_constRun (φ := fun σ _ => poweredOn σ ∧ ¬ seen x σ)
      (ψ := fun σ _ => pastSpin x σ) hon ⟨hon, hs⟩ hp (h x hx)

/-- Item 5 is false on the run that stays where the power is on and the first UART's queue is
not empty. -/
theorem not_bytesLive_constRun {c : Pos} (hon : poweredOn c.cfg.2)
    (hq : uartQueued c.cfg.2) : ¬ bytesLive (constRun c) :=
  fun h => not_eraForm_constRun (φ := fun σ _ => uartQueued σ ∧ uartSent σ = uartSent c.cfg.2)
    hon ⟨hq, rfl⟩ (Nat.lt_irrefl _) (h (uartSent c.cfg.2))

/-- Two eras, the first closed after one byte, the second open after both, are well formed. -/
theorem eventsWellFormed_twoEras :
    EventsWellFormed [.powerOn, .dev (.uartOut .uart0 0x41#8), .powerOff, .powerOn,
      .dev (.uartOut .uart0 0x41#8), .dev (.uartOut .uart0 0x42#8)] :=
  ⟨⟨true, rfl⟩, by decide⟩

/-- Events that start with a power-off are not well formed. -/
theorem not_eventsWellFormed_offFirst : ¬ EventsWellFormed [.powerOff] := by
  rintro ⟨⟨on, h⟩, -⟩
  cases h

/-- An era whose first byte is `0x42` is not well formed. -/
theorem not_eventsWellFormed_wrongByte :
    ¬ EventsWellFormed [.powerOn, .dev (.uartOut .uart0 0x42#8)] := by
  rintro ⟨-, h⟩
  revert h
  decide

/-- An era in which the first UART has sent the three bytes. -/
def threeBytes : List Obs :=
  [.powerOn, .dev (.uartOut .uart0 0x41#8), .dev (.uartOut .uart0 0x42#8),
    .dev (.uartOut .uart0 0x43#8)]

/-- An era with the three bytes is well formed. -/
theorem eventsWellFormed_threeBytes : EventsWellFormed threeBytes :=
  ⟨⟨true, rfl⟩, by decide⟩

/-- Item 6's trigger can hold: in an era with the three bytes, the third byte is sent. -/
theorem thirdSent_threeBytes : thirdSent threeBytes := by unfold thirdSent; decide

/-- Item 6's trigger is false at the start, where no event has been emitted. -/
theorem not_thirdSent_nil : ¬ thirdSent [] := by unfold thirdSent; decide

/-- On a blank disk the kernel's sector does not hold the data: byte 1 of the data is 1. -/
theorem not_sectorWritten_blank (h : ∀ a, diskOf σ.m.devs a = 0#8) : ¬ sectorWritten σ := by
  intro hw
  have h1 := congrArg (fun l => l[1]?) hw
  simp only [Virtio.diskRead, toyData, List.getElem?_map, h] at h1
  revert h1
  decide

/-- On the disk adequacy may start from, a blank image, the conclusion is false. -/
theorem not_sectorWritten_initial (h : σ.m.devs.st .virtio = Virtio.initial fun _ => 0#8) :
    ¬ sectorWritten σ :=
  not_sectorWritten_blank fun a => by
    show (show VirtioState from σ.m.devs.st .virtio).disk a = 0#8
    rw [h]
    rfl

/-- The conclusion can hold: once the disk has drained the kernel's sector onto an image `dk`,
the sector holds the data. -/
theorem sectorWritten_of_drain (dk : Nat → BitVec 8)
    (h : diskOf σ.m.devs = Virtio.diskWrite dk (Virtio.sectorSize * toySector) toyData) :
    sectorWritten σ := by
  unfold sectorWritten
  rw [h]
  apply List.ext_getElem (by simp [Virtio.diskRead, toyData, Virtio.sectorSize])
  intro j h1 _
  have hj : j < 512 := by simpa [Virtio.diskRead, Virtio.sectorSize] using h1
  simp only [Virtio.diskRead, List.getElem_map, List.getElem_range, Virtio.diskWrite]
  rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hd : j < toyData.length := by simp [toyData]; exact hj
  rw [List.getElem?_eq_getElem hd]

/-- Item 6 is false on the run that stays at a position whose events hold the third byte and
whose sector does not hold the data. -/
theorem not_writeDurable_constRun {c : Pos} (he : thirdSent c.events)
    (hw : ¬ sectorWritten c.cfg.2) : ¬ writeDurable (constRun c) := by
  intro h
  have h1 := h 1 (Nat.zero_le _)
  simp only [TrProp.stateEvents, Trace.now, Lantana.Trace.events, constRun, List.range_one,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
  exact hw (h1 he)

end Checks

end MachToy
