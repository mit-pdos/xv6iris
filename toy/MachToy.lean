/-
MachToy: the toy kernel verified on MachCSL's machine with Lantana (lane `mach-toy`;
`claude-notes/projects/liveness/mach-toy/plan.md`).  The library's root: it imports what only
the toy has.  The framework it stands on is `MachCSL`, re-checked in this package with a few
files replaced (`toy/REPLACED`).

The theorem's statement is `MachToy.Spec`.  The toy's threads are proved in `Kernel`, `Devices`,
`Disk`, `Flag` and `Harts`, on the framework's base as the overlay has it, which stands on
Lantana's weakest precondition.  Stage M5 (the durable write) adds `Durable` (the durable fact,
the crash predicate and the write permit), `DiskReq` and `DiskServe` (the disk with the
kernel's request: its invariant, its root and its serving task), `HartBase` and `Driver` (the
primary's driver code).  `Disk`, the disk that nobody drives, stays beside them.

Task S2 adds `Readings` (the toy's tags, their layers and their readings on traces) and
`ItemsOnTraces` (items 2 to 6 from the readings, the half of the theorem that needs no program
logic, and the premise of adequacy at the toy's trace specification).  Task U3 adds
`TracePred` (the trace predicate of items 2 and 6, its guarantee, its birth and its hooks),
`UartPinned` (the first UART with pinned bytes, its step permits, the primary's three stores, the
set-up at a power-on) and `PrimaryPinned` (the primary's program with the pinned UART).  Task G2
adds `Group` (the toy's group: the link as a resource, its guarantee, the instance `toyGroup`,
and the lemmas by which each thread keeps the link).

Task M2b adds `HartsAtThread`: a boot client's use of `primary_safe` at the instance of the
primary's thread, the form the power thread forks.

Three modules are in the directory and not imported here: `Slots`, `Boot` and `Safe`.  They
assemble the threads into the client of a power-on and close `toy_safe_closed`, every finite
run of the machine with the toy kernel has no stuck thread, from the power thread's rule and
the adequacy theorem of the main tree's base (`MachCSL/Power.lean`, `MachCSL/Adequacy.lean`).
The theorem is proved at commit `59c43bbfd` (branch `agent/mach-toy-safe-iris`).  The overlay's
copies of those two files are on Lantana (task P1b: `powerRule`, `riscvPowerAdequacy_noPromise`);
the three modules come back when they are ported to them.
-/
import MachToy.Kernel
import MachToy.RulesCheck
import MachToy.Devices
import MachToy.Disk
import MachToy.Flag
import MachToy.Harts
import MachToy.Spec
import MachToy.Durable
import MachToy.DiskReq
import MachToy.DiskServe
import MachToy.HartBase
import MachToy.Driver
import MachToy.Readings
import MachToy.ItemsOnTraces
import MachToy.HartsAtThread
import MachToy.TracePred
import MachToy.UartPinned
import MachToy.PrimaryPinned
import MachToy.Group
