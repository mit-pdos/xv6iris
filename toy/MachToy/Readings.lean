/-
MachToy: the toy's promises, and how they are read on traces (task S2).

An era's threads are a group of Lantana's crash registry.  A *promise* is an obligation with an
until "`P` until `Q`" made through the era's registry.  Its *tag* names its kind and fixes how
its two sides are read on traces.  The *link* is the group's resource that ties the registered
tags to the state; its reading says where a promise of each tag must be registered.  This file
defines the toy's tags, their layers and their readings (`toyReadings`), free of ghost state.
The client's slots for the eras' groups (`MachGroupGS`, `MachCSL/Resources.lean`) take them as
the field `readings` and the field `layer`.  `MachToy.ItemsOnTraces` proves that the readings
give the toy's items 3 to 5.

The toy has four kinds of promise.

1. The primary's promise that the flag is stored (`Tag.stores`), at layer 0.  The client's boot
   hook makes it at the power-on, under the primary's thread.  The primary discharges it at its
   store of the flag.
2. Each secondary's promise that it is past the spin (`Tag.leaves x`), at layer 1.  The boot hook
   makes it under the secondary's thread.  The secondary waits on the primary's promise while it
   spins, so its layer is above the primary's.  It discharges the promise at `0x80000014`,
   having read the flag at a view at or past the store.
3. The primary's promise that the first UART has sent more than `j` bytes (`Tag.sends j`), one
   for each byte `j` the primary stores to the UART, at layer 1.  The boot hook makes the first
   two at the power-on.  The primary makes the third itself, before its store of the third byte.
   It discharges each once it learns that the byte has left.
4. The first UART's root thread's standing promise (`Tag.pops b`), at layer 0: the UART has sent
   more than `b` bytes, `b` the bytes it had sent when the promise was made, or its queue is
   empty.  The root holds one at all times, and discharges and makes it anew at every send.  The
   primary waits on it, in its loop that polls the disk and in its last loop, until each of its
   bytes has left.  So `sends` is at the layer above `pops`.

Each goal reads "the goal, or generation `g` is over".  A promise is discharged with a resource
that a later era still owns, and the guarantee of such a resource must hold wherever it is
owned, so a goal that speaks of the live era alone cannot be met.  The fact "generation `g` is
over" meets every goal, and with it the cut discharges every promise of the era.  The left side
of every promise reads `True`.

The link's reading has three clauses on the state, one per item, each for the live era `g`.
Where the flag is not stored, a promise `stores` is registered (`linkStores`).  Where a
secondary `x` has not seen the stored flag, a promise `leaves x` is registered (`linkLeaves`).
Where the first UART's queue is not empty, a promise `sends b` is registered for some `b` at or
past the bytes sent (`linkSends`).  The last clause names a bound, not the exact count: a
promise `sends b` with `b` past the count still meets it, so the tags need not change in the
step that sends a byte.  A promise `sends b` gives more than `n` bytes sent wherever `n ≤ b`,
which is why the bound points that way.  The root's promise `pops` has no clause: only the
primary reads it, by waiting on it.

Why the UART's promise `sends` is the primary's and not the root's.  Its goal has no escape "or
the queue is empty".  With that escape the readings would not give item 5: MachCSL's UART can
drop its queued bytes without sending them, since a write of the FIFO control register clears
the queue and a pop under loopback leaves the wire unchanged.  Only the toy's code rules that
out, and only the program logic knows the code.  So a promise `sends b` must be registered from
the step that fills an empty queue on, and its holder must be sure of a later send.  A root that
held it in advance would owe a byte that nobody may store: the third byte waits on the disk, and
no byte follows it.  Its arm is then never enabled, so it earns no credit and its fuel runs out.
Nor can the primary make the promise for the root at its store, because the root's record of its
bill sits in the root's weakest precondition between its steps.  The primary knows each byte it
will store, and so it makes the promise and owns it.  The root's promise `pops`, with the escape
"or the queue is empty", is one the root can always discharge.  When the primary sees it
discharged, the first UART's invariant tells it which of its bytes have left.
-/
import MachCSL.Resources
import MachToy.Spec

noncomputable section

namespace MachToy

open MachCSL
open Iris.Std (get?)
open Lantana (OblMap Layer TrSpec)

/-! ## The tags and their layers -/

/-- The toy's tags: the kinds of promise of an era's group. -/
inductive Tag where
  /-- The primary's: the flag is stored. -/
  | stores
  /-- Secondary `x`'s: it is past the spin. -/
  | leaves (x : CPU)
  /-- The primary's, for its byte `b`: the first UART has sent more than `b` bytes. -/
  | sends (b : Nat)
  /-- The first UART's root thread's: it has sent more than `b` bytes, or its queue is empty. -/
  | pops (b : Nat)
  deriving DecidableEq

/-- The layer of a promise of generation `g` with each tag.  The primary's promise that the flag
is stored and the root's standing promise are at layer 0.  A secondary's promise is at layer 1,
above the primary's, on which it waits.  The primary's promises for its bytes are at layer 1,
above the root's, on which it waits.  The layers do not depend on the generation. -/
def toyLayer (_g : Nat) : Tag → Layer
  | .stores => 0
  | .leaves _ => 1
  | .sends _ => 1
  | .pops _ => 0

/-! ## The goals -/

/-- The goal of a promise of generation `g` with tag `t`, on the state: the flag is stored;
secondary `x` is past the spin; the first UART has sent more than `b` bytes; or it has sent more
than `b` bytes or its queue is empty.  In each case, or generation `g` is over. -/
def goalAt (g : Nat) : Tag → GState → Prop
  | .stores, σ => flagStored σ ∨ g < σ.gen
  | .leaves x, σ => pastSpin x σ ∨ g < σ.gen
  | .sends b, σ => b < uartSent σ ∨ g < σ.gen
  | .pops b, σ => b < uartSent σ ∨ ¬ uartQueued σ ∨ g < σ.gen

/-! ## The link -/

/-- The primary's clause of the link of era `g` at the tags `tags`: while the era is live and the
flag is not stored, a promise `stores` is registered. -/
def linkStores (g : Nat) (tags : OblMap Tag) (σ : GState) : Prop :=
  threadLive σ g → ¬ flagStored σ → ∃ k, get? tags k = some Tag.stores

/-- The secondaries' clause: while the era is live, for every hart `x` but the primary that has
not seen the stored flag, a promise `leaves x` is registered. -/
def linkLeaves (g : Nat) (tags : OblMap Tag) (σ : GState) : Prop :=
  threadLive σ g → ∀ x, x ≠ primary → ¬ seen x σ → ∃ k, get? tags k = some (Tag.leaves x)

/-- The first UART's clause: while the era is live and the first UART's queue is not empty, a
promise `sends b` is registered for some `b` at or past the bytes it has sent. -/
def linkSends (g : Nat) (tags : OblMap Tag) (σ : GState) : Prop :=
  threadLive σ g → uartQueued σ → ∃ k b, get? tags k = some (Tag.sends b) ∧ uartSent σ ≤ b

/-- The link of era `g` at the tags `tags`, on the state: its three clauses. -/
def LinkAt (g : Nat) (tags : OblMap Tag) (σ : GState) : Prop :=
  linkStores g tags σ ∧ linkLeaves g tags σ ∧ linkSends g tags σ

/-! ## The readings -/

variable {GF : Iris.BundledGFunctors.{0}}

/-- **The toy's readings.**  For a promise of generation `g`: the left side `True`, and the goal
`goalAt g t` on the state.  The link of era `g` at the tags `tags`: its three clauses on the state
(`LinkAt`). -/
def toyReadings : EraReadings Tag GF where
  left _ _ := TrSpec.true
  goal g t := TrSpec.state fun σ _ => goalAt g t σ
  linkSpec g tags := TrSpec.state fun σ _ => LinkAt g tags σ

/-- The left side of every promise reads `True`. -/
theorem toyReadings_left (g : Nat) (t : Tag) :
    (toyReadings (GF := GF)).left g t = TrSpec.true := rfl

/-- The goal of a promise reads `goalAt` on the state. -/
theorem toyReadings_goal (g : Nat) (t : Tag) :
    (toyReadings (GF := GF)).goal g t = TrSpec.state fun σ _ => goalAt g t σ := rfl

/-- The link reads its three clauses on the state. -/
theorem toyReadings_linkSpec (g : Nat) (tags : OblMap Tag) :
    (toyReadings (GF := GF)).linkSpec g tags = TrSpec.state fun σ _ => LinkAt g tags σ := rfl

/-! ## Checks

The link's reading holds at no tags where no trigger holds, in particular while the era is not
live (`linkAt_of_not_live`), and it fails at no tags where the primary's trigger holds
(`not_linkAt_empty`): an era cannot meet it without promises.  "Generation `g` is over" meets the
goal of every tag, which the cut needs (`goalAt_of_gen_lt`). -/

/-- Where era `g` is not live, the link's reading holds at any tags. -/
theorem linkAt_of_not_live {g : Nat} {tags : OblMap Tag} {σ : GState} (h : ¬ threadLive σ g) :
    LinkAt g tags σ :=
  ⟨fun hl => absurd hl h, fun hl => absurd hl h, fun hl => absurd hl h⟩

/-- Where the era is live and the flag is not stored, the link's reading fails at no tags. -/
theorem not_linkAt_empty {g : Nat} {σ : GState} (hl : threadLive σ g) (hf : ¬ flagStored σ) :
    ¬ LinkAt g (∅ : OblMap Tag) σ := by
  rintro ⟨h, -, -⟩
  obtain ⟨k, hk⟩ := h hl hf
  simp [Iris.Std.get?_empty] at hk

/-- "Generation `g` is over" meets the goal of every promise of generation `g`. -/
theorem goalAt_of_gen_lt {g : Nat} {σ : GState} (h : g < σ.gen) (t : Tag) : goalAt g t σ := by
  cases t
  · exact .inr h
  · exact .inr h
  · exact .inr h
  · exact .inr (.inr h)

end MachToy
