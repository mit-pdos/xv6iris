/-
MachToy: the toy kernel verified on MachCSL's machine with Lantana (lane `mach-toy`;
`claude-notes/projects/liveness/mach-toy/plan.md`).  The library's root: it imports what only
the toy has.  The framework it stands on is `MachCSL`, re-checked in this package with a few
files replaced (`toy/REPLACED`).
-/
import MachToy.Kernel
import MachToy.RulesCheck
