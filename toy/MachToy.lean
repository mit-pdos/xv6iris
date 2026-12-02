/-
MachToy: the toy kernel verified on MachCSL's machine with Lantana (lane `mach-toy`;
`claude-notes/projects/liveness/mach-toy/plan.md`).  The library's root: it imports what only
the toy has.  The framework it stands on is `MachCSL`, re-checked in this package with a few
files replaced (`toy/REPLACED`).

The theorem's statement, `MachToy.Spec`, is not imported here.  It stands on Lantana, and the
kernel's code facts stand on Iris-Lean's weakest precondition; the two declare one name twice,
so no module can import both.  Build it beside the root: `lake build MachToy +MachToy.Spec`.

On today's base the toy's first theorem is `MachToy.toy_safe_closed` (`MachToy/Safe.lean`):
every finite run of the machine with the toy kernel has no stuck thread.
-/
import MachToy.Kernel
import MachToy.RulesCheck
import MachToy.Devices
import MachToy.Disk
import MachToy.Flag
import MachToy.Harts
import MachToy.Slots
import MachToy.Boot
import MachToy.Safe
