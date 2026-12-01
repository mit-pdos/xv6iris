import MachCSL.Liveness.Fairness

/-! # The declared arms of the devices' `choose` nodes

The arm assumption is declared for a list of arms (`declaredArms`): each is a `choose` node of a
device's program, with a modulus and a class.  This file gives the list and checks each node
against its program: every declared node is a choice whose continuation depends only on the class
of the answer, and its class can be chosen (`declaredArms_classes`).  Nothing here speaks of
runs.  MachCSL's declaration of its assumptions (`MachCSL/Liveness/Owned.lean`) names an arm by
its position in the list.

Each device's root program begins with a `choose` node, and so do the PLIC's two inner choices
and its pin choice.  `chooseLt n` answers `k % n` and `chooseBool` answers `k % 2 = 1`, so the
class of an answer `k` modulo `n` decides the continuation.  An arm is a node with a modulus and
a class; the arm assumption says a root that stands at the node infinitely often takes the class
infinitely often (`Arm.action`, `MachCSL/Liveness/Fairness.lean` 5.2).  The list is
`fairness-formulas.md` §3.4.  The classes left free are the UART's receive and idle arms, the
PLIC's unwired sources and its machine-mode pin, the disk's idle arm, and which cached sector the
disk's drain arm writes.

**History.**  Section 4 of `MachCSL/Liveness/Spec.lean` until 2026-12-01 (lane `mach-toy`, task
L2), which moved it here unchanged so that the declaration can name the arms; the statements
about runs stay in `Spec.lean`. -/

namespace Fairness.Spec

open MachCSL Sail Sail.ArchSem LeanRV64D

/-- An arm: a `choose` node of device `d`'s program, a modulus `m` and a class `b < m`. -/
structure ArmDecl where
  d : DevId
  node : DevProg d
  m : Nat
  b : Nat

/-! ## The PLIC's inner nodes

They are the continuations of the PLIC's root program at its first choice, read off the program
with `Arm.at?`.  The `Option` is `some` by evaluation. -/

namespace Plic

/-- The gateway arm (class 0 of the root's first choice): choose which source to sample. -/
def srcNode : DevProg .plic := (Arm.at? MachCSL.Plic.body 0).get rfl

/-- The wire arm (class 1 of the root's first choice): choose which hart's pin to drive. -/
def cpuNode : DevProg .plic := (Arm.at? MachCSL.Plic.body 1).get rfl

/-- Hart `x` chosen at the wire arm: choose the machine-mode pin (odd) or the supervisor pin
(even). -/
def mmNode (x : CPU) : DevProg .plic := (Arm.at? cpuNode x.val).get rfl

end Plic

/-- The declared arms: the UARTs' transmit arm; the PLIC's gateway and wire arms, its sampling of
each wired source (the disk on 1, the UARTs on 10 and 12), its choice of each hart and that hart's
supervisor pin; the disk's poll and drain arms. -/
def declaredArms : List ArmDecl :=
  UartId.all.map (fun u => ⟨.uart u, Uart.body u, 3, 0⟩) ++
  [⟨.plic, MachCSL.Plic.body, 2, 0⟩, ⟨.plic, MachCSL.Plic.body, 2, 1⟩] ++
  [1, 10, 12].map (fun s => ⟨.plic, Plic.srcNode, MachCSL.Plic.nsrc, s⟩) ++
  cpus.flatMap (fun x => [⟨.plic, Plic.cpuNode, NCPU, x.val⟩, ⟨.plic, Plic.mmNode x, 2, 0⟩]) ++
  [⟨.virtio, Virtio.body, 3, 0⟩, ⟨.virtio, Virtio.body, 3, 1⟩]

/-! ## The nodes against the programs

The answer at a `chooseLt n` node, and at a `chooseBool` node, is a function of its class.  Each
declared node is one of the two forms, by evaluation of the program. -/

section Nodes

variable {S T β : Type}

theorem at?_chooseLt (n : Nat) (f : Nat → DevM S T β) (v : Nat) :
    Arm.at? (DevM.chooseLt n >>= f) v = some (f (v % n)) := rfl

theorem at?_chooseBool (f : Bool → DevM S T β) (v : Nat) :
    Arm.at? (DevM.chooseBool >>= f) v = some (f (decide (v % 2 = 1))) := rfl

/-- The node is a `choose` node whose continuation depends only on the class of the answer
modulo `m`, and `b` is a class. -/
def ArmDecl.Classes (a : ArmDecl) : Prop :=
  (∃ k, a.node = .op .choose k) ∧ (∀ v w, v % a.m = w % a.m → Arm.at? a.node v = Arm.at? a.node w) ∧
    a.b < a.m

theorem classes_chooseLt {d : DevId} {n b : Nat} {f : Nat → DevProg d} (hb : b < n) :
    ArmDecl.Classes ⟨d, DevM.chooseLt n >>= f, n, b⟩ :=
  ⟨⟨_, rfl⟩, fun v w h => by simp only [at?_chooseLt, h], hb⟩

theorem classes_chooseBool {d : DevId} {b : Nat} {f : Bool → DevProg d} (hb : b < 2) :
    ArmDecl.Classes ⟨d, DevM.chooseBool >>= f, 2, b⟩ :=
  ⟨⟨_, rfl⟩, fun v w h => by simp only [at?_chooseBool, h], hb⟩

/-- Every declared arm is a choice whose continuation depends only on the class of the answer,
and its class can be chosen.  The first is what makes an arm's class meaningful; the second is
the arm's machine closure (`Arm.exists_grant`). -/
theorem declaredArms_classes : ∀ a ∈ declaredArms, a.Classes := by
  simp only [declaredArms, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_flatMap, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' first
    | exact classes_chooseLt (by decide)
    | exact classes_chooseLt (Fin.isLt _)
    | exact classes_chooseBool (by decide)
    | intro _ _
    | apply And.intro

end Nodes

/-! What each declared class does, checked against the programs by evaluation at the class's
least answer; `declaredArms_classes` extends each check to every answer of the class. -/

/-- UART `u`, class 0 of 3: the transmit arm. -/
example (u : UartId) : Arm.at? (Uart.body u) 0 = some (DevM.step (Uart.txArm u)) := rfl

/-- The PLIC, class 0 of 2: the gateway arm, the node `Plic.srcNode`; class 1: the wire arm. -/
example : Arm.at? MachCSL.Plic.body 0 = some Plic.srcNode := rfl
example : Arm.at? MachCSL.Plic.body 1 = some Plic.cpuNode := rfl

/-- The gateway arm, class `s` of `nsrc` for each wired source: sample source `s`. -/
example : ∃ k, Arm.at? Plic.srcNode 1 = some (.op (.sample 1) k) := ⟨_, rfl⟩
example : ∃ k, Arm.at? Plic.srcNode 10 = some (.op (.sample 10) k) := ⟨_, rfl⟩
example : ∃ k, Arm.at? Plic.srcNode 12 = some (.op (.sample 12) k) := ⟨_, rfl⟩
example : MachCSL.uartIrq .uart0 = 10 ∧ MachCSL.uartIrq .uart1 = 12 ∧ MachCSL.virtioIrq = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The wire arm, class `x` of `NCPU`: hart `x`'s pin node. -/
example (x : CPU) : Arm.at? Plic.cpuNode x.val = some (Plic.mmNode x) := rfl

/-- Hart `x`'s pin node, class 0 of 2: read the PLIC's state, then drive hart `x`'s supervisor
pin. -/
example (x : CPU) (p : PlicState) : ∃ k c b, Arm.at? (Plic.mmNode x) 0 = some (.op .get k) ∧
    k p = .op (.setPin c false b) .pure ∧ c = x :=
  ⟨_, _, _, rfl, rfl, Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])⟩

/-- The disk, class 0 of 3: the poll arm, which reads the available ring's index when the queue
is live. -/
example (v : VirtioState) (hv : Virtio.live v.cfg = true) : ∃ k k',
    Arm.at? Virtio.body 0 = some (.op .get k) ∧
    k v = .op (.dmaRead (Virtio.availIdxAddr v.cfg) 2) k' := by
  refine ⟨_, ?k', rfl, ?_⟩
  show (if Virtio.live v.cfg = true then _ else _) = _
  rw [hv]
  rfl

/-- The disk, class 1 of 3: the drain arm, which chooses a cached sector when the cache is not
empty. -/
example (v : VirtioState) (hv : v.cache.isEmpty = false) : ∃ k k',
    Arm.at? Virtio.body 1 = some (.op .get k) ∧ k v = .op .choose k' := by
  refine ⟨_, ?k', rfl, ?_⟩
  show (if v.cache.isEmpty = true then _ else _) = _
  rw [hv]
  rfl

end Fairness.Spec
