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
primary's thread, the form the power thread forks.  Task M2c adds `FlagWait`: the secondary's
load of the flag with a wait on the store's visibility, one lap, and the second phase of its wait.

Task T1e brings back `Slots`, `Boot` and `Safe` on the base on Lantana.  They assemble the
threads into the client of a power-on that makes no promise and close `toy_safe_closed`, item 1
of the toy's theorem: on every run that satisfies the bundle of hypotheses, no thread is ever
stuck.  They stand on the power thread's rule and the adequacy theorem of the overlay's base
(`MachCSL/Power.lean`, `MachCSL/Adequacy.lean`, `riscvPowerAdequacy_noPromise`).

Task M2d adds the first thread under a promise: `ToyHart` (a hart's instance with the toy's
group, and the two discharging resources), `FlagPromise` (the flag's invariant with the primary's
promise and its accessors), `SecondaryPromise` (a secondary that keeps `leaves x`) and
`BootPromise` (the boot's part of that promise).

Task M3h adds `UartStoreDead`: the primary's store of a byte to the first UART that keeps the
link, through the accessor that may answer that the era is over (`MachCSL/WpMmodeDevDead.lean`).

Task M3a adds `UartRoot`: the first UART's invariant for the link, its root under its standing
promise `pops b`, what the waiting primary gets, and the boot's part for the UART.  Task M2e adds
the primary under its promises: `PrimaryFront` (its operations on the UART's promises in front of
a step), `PrimaryWait` (its wait on the root's promises, for any loop), `PrimaryLoops` (its
instructions, the poll's and the halt's laps at a bill), `PrimaryThird` (the third byte and the
halt), `PrimaryDriver` (the driver and the poll), `PrimaryPromise` (the theorem from the kernel's
entry) and `PrimaryBoot` (the boot's part).

Task A4 adds `SlotsPromise` (the slots of the client with promises, its global formula, and its
boot hook as a statement, `ToyBootHook`) and `Theorem` (the toy's theorem, all six items, from
that boot hook: `toyTheorem_of_bootHook`, at the functor list `toyPGF`).

Task B6 adds `BootHookPromise` (the boot hook of the client with promises: the era's first
promises, the link at their tags, the twelve threads at their bills, `toyBootHookP`) and
`TheoremClosed` (the hook at every record, `toyBootHook_holds`, and the toy's theorem with no
hypothesis, `toy_theorem_closed`).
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
import MachToy.Slots
import MachToy.Boot
import MachToy.Safe
import MachToy.Group
import MachToy.FlagWait
import MachToy.ToyHart
import MachToy.FlagPromise
import MachToy.SecondaryPromise
import MachToy.BootPromise
import MachToy.UartStoreDead
import MachToy.UartRoot
import MachToy.PrimaryBoot
import MachToy.SlotsPromise
import MachToy.Theorem
import MachToy.TheoremClosed
