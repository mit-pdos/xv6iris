import MachCSL.Lang
import Lantana.Prelude

/-! # The index of MachCSL's declared fairness assumptions

MachCSL declares five families of fairness assumptions (`MachCSL/Liveness/Fairness.lean`, §5):
the tick, the device arms, the visibility of a store, harts progress and the disk's DMA writes.
Each assumption is an action that one thread grants by its own step, and `Idx` names it: the
family, the position of the owning thread in the pool, and the family's own parameters.

The type is declared apart from the actions because Lantana's ghost state is indexed by it
(`Lantana.ModelGS Idx GF`: the model records which assumption a fairness witness is for), and the
ghost state sits below the files that state the actions.  The actions themselves, with their
owners' laws, are the instance of `Lantana.Fairness.OwnedActions Idx Expr GState`.

The file is data only.  It proves nothing and assumes nothing. -/

namespace Fairness

open MachCSL

/-- A declared fairness assumption of MachCSL.  `i` is always the position in the pool of the
thread that owns the assumption and grants it by its own step. -/
inductive Idx where
  /-- The tick: the hart at `i`, at its cycle boundary, restarts its cycle with a clock tick. -/
  | tick (i : Lantana.ThreadId)
  /-- A device arm: the device root at `i`, at the node of the `k`-th declared arm, chooses the
  arm's class.  `k` is a position in the list of declared arms; a position past its end names
  an assumption that is never enabled. -/
  | arm (i : Lantana.ThreadId) (k : Nat)
  /-- The visibility of a store: the hart at `i`, at a plain load that covers the address `a`
  once the store at position `t` of the store order exists, reads at a view at or past `t`. -/
  | fresh (i : Lantana.ThreadId) (t : Nat) (a : PAddr)
  /-- Harts progress: the hart at `i`, at a pending store or exclusive read, wherever its
  footprint lies, is not blocked by another hart's reservation. -/
  | hart (i : Lantana.ThreadId)
  /-- The disk's DMA writes: the task `tid` of the disk, run by the thread at `i`, at a pending
  DMA write, is not blocked by a hart's reservation. -/
  | dma (i : Lantana.ThreadId) (tid : TaskId)
  deriving DecidableEq

/-- The position in the pool of the thread that owns an assumption. -/
def Idx.owner : Idx → Lantana.ThreadId
  | .tick i => i
  | .arm i _ => i
  | .fresh i _ _ => i
  | .hart i => i
  | .dma i _ => i

end Fairness
