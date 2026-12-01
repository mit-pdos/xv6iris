/-
MachToy: the toy kernel's image, read through the machine's boot image.

PLACEHOLDER of stage M0: the file only shows that a module of the overlay sees MachCSL's
language and Lantana together.  The kernel's addresses and the decode fact of each of its
instructions replace this text.
-/
import MachCSL.Lang
import Lantana.Temporal
import Lantana.ProgramLogic.Configuration

namespace MachToy

open MachCSL

/-- The configurations of the machine are Lantana's: a thread pool of MachCSL's expressions and
MachCSL's global state. -/
example : Lantana.Cfg Expr GState = (List Expr × GState) := rfl

end MachToy
