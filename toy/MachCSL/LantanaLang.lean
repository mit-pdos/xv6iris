/-
MachCSL on Lantana: the evaluation contexts of MachCSL's language.

Lantana's weakest precondition needs the evaluation contexts that a language declares, by an
instance of Iris-Lean's `EvContext` (Lantana's `docs/program-logic.md`, §2.1).  MachCSL's threads
sequence inside their programs: a hart runs a Sail term and a device thread runs a device
program, and each binds inside its own monad.  So the language has no evaluation contexts of its
own, and it declares the trivial ones: the type of contexts is `Unit` and `fill` is the
identity, as in Lantana's ToyMach (`Lantana/ToyMach/Lang.lean`).  A step then sees the
expression of the thread itself.

Only the overlay has this file.  The main tree's MachCSL is on Iris-Lean's weakest precondition,
which needs no evaluation contexts.
-/
import MachCSL.Lang
import Iris.ProgramLogic.EctxLanguage

namespace MachCSL

open Iris.ProgramLogic (EvContext)

/-- The trivial evaluation contexts: a thread's expression is its whole program. -/
instance instEvContext : EvContext Expr Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

end MachCSL
