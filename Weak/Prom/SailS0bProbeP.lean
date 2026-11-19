/-
Weak/Prom: spike S-0b, ISOLATING PROBE (SailGate-review.md §1 "Is the stall robust?" item 1): the HEAD-ONLY kernel
walk (`cyHead`, SailS0Emit.lean) at a SYMBOLIC file `pf P rs`, counters PINNED (`cntPin`: minstret, mcycle, mtime, nextPC, minstret_increment).  Scratch: nothing imports it.
-/
import Weak.Prom.SailS0Emit

namespace Weak.Prom.SailS0b

open MachCSL Weak.Prom Weak.Prom.SailS0 LeanRV64D

/-- The counters pinned too. -/
def cntPin (P : RegPin) : RegPin :=
  ((((P.set .minstret 0#64).set .mcycle 0#64).set .mtime 0#64).set .nextPC 0#64).set .minstret_increment false

set_option profiler true in
set_option profiler.threshold 100 in
set_option maxHeartbeats 0 in
/-- hart 0, position 0 (`sw`), head at `pf (pinAt …) rs`. -/
theorem probeP_sw (la : LAns) (rs : RegFile) : (wkX mpText la (pf (cntPin (pinAt 0 0x80400000#64 false)) rs) ixNone [] cyHead).map
    (sumH (cntPin (pinAt 0 0x80400000#64 false))) = some (true, tm0 0 la, wh0 0, ixAt 0x00532023#32, la, 0x80400004#64, true, true) := by
  kernel_rfl

set_option profiler true in
set_option profiler.threshold 100 in
set_option maxHeartbeats 0 in
/-- hart 1, position 0 (`lw`, symbolic loaded data), head at `pf (pinAt …) rs`. -/
theorem probeP_lw (la : LAns) (rs : RegFile) : (wkX mpText la (pf (cntPin (pinAt 1 0x80410000#64 false)) rs) ixNone [] cyHead).map
    (sumH (cntPin (pinAt 1 0x80410000#64 false))) = some (true, tm1 0 la, wh1 0, ixAt 0x00032283#32, la.tl, 0x80410004#64, true, true) := by
  kernel_rfl

end Weak.Prom.SailS0b
