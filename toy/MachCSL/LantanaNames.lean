/-
MachCSL on Lantana: Iris-Lean's names of the invariant library, standing for Lantana's.

MachCSL's files say `open Iris` inside `namespace MachCSL` and use Iris-Lean's invariants by
their plain names.  The overlay does not import Iris-Lean's invariants.  Lantana has the same
library, with the same names and statements, in namespace `Lantana`, over its own fancy update.

Each `export` below makes `MachCSL.<name>` an alias of `Lantana.<name>`.  Lean resolves a plain
name inside `namespace MachCSL` by first looking for a declaration or an alias called
`MachCSL.<name>`, and only then in the opened namespaces.  So the alias wins without ambiguity,
even in a file where Iris-Lean's declaration of the same name is also in scope.  An alias is the
lightest form: it adds no declaration and needs no proof.

A name is here only because a linked file uses it.  The users, as of task C2b:

| name | used by |
|---|---|
| `inv` | `Resources.lean` (`obsInv`, `crashInv`), `CrashPermInv.lean`, `WireInv.lean` |
| `inv_acc` | `Resources.lean` (the hart's trace permit), `CrashPermInv.lean` |
| `inv_alloc` | `CrashPermInv.lean`, `WireInv.lean` |
| `inv_iff` | `LockPayIff.lean` (added by task C2b) |
-/
import Lantana.BaseLogic.Invariants

namespace MachCSL

export Lantana (inv inv_acc inv_alloc inv_iff)

end MachCSL
