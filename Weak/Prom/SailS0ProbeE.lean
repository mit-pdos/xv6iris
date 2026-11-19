import Weak.Prom.SailS0Probe
import MachCSL.UCycleDefs
namespace Weak.Prom.SailS0
open MachCSL LeanRV64D Weak.Prom

def cfgPin : (r : Register) → Option (RegisterType r)
  | .cur_privilege => some .Machine
  | .mcountinhibit => some 0#32
  | .minstretcfg => some 0#64
  | .mcyclecfg => some 0#64
  | .hart_state => some (.HART_ACTIVE ())
  | .misa => some 0x8000000000141105#64
  | .mideleg => some 0#64
  | .sig_meip => some 0#1
  | .sig_seip => some 0#1
  | .mie => some 0#64
  | .mstatus => some 0x0000000a00000000#64
  | .pma_regions => some bootPMA
  | .pmpcfg_n => some (Vector.replicate 64 0#8)
  | .pmpaddr_n => some (Vector.replicate 64 0#64)
  | .htif_tohost_base => some none
  | .elp => some 0#1
  | .mseccfg => some 0#64
  | .mtimecmp => some 0#64
  | .menvcfg => some 0#64
  | .PC => some 0x80400000#64
  | .mip => some 0x80#64
  | .x5 => some 1#64
  | .x6 => some 0x80001000#64
  | .x7 => some 0x80002000#64
  | _ => none

def pf (P : (r : Register) → Option (RegisterType r)) (rs : RegFile) : RegFile := fun r => (P r).getD (rs r)

def tailPin : (r : Register) → Option (RegisterType r)
  | .nextPC => some 0x80400004#64
  | .minstret_increment => some true
  | r => cfgPin r

set_option profiler true in
set_option maxHeartbeats 0 in
theorem probeG (la : LAns) (rs : RegFile) : ((wk mpImg la (pf tailPin rs) ixNone
    (LeanRV64D.Functions.tick_clock ())).map (fun r => (r.2.1 .PC, r.2.1 .mip, r.2.2.2))) =
    some (0x80400000#64, 0x80#64, [.mcycle, .mtime, .mip]) := by
  kernel_rfl

set_option profiler true in
set_option maxHeartbeats 0 in
theorem probeH (la : LAns) (rs : RegFile) : ((wk mpImg la (pf tailPin rs) ixNone
    (ucEpilogue true >>= fun _ => pure ())).map (fun r => (r.2.1 .PC, r.2.2.2))) =
    some (0x80400004#64, [.PC, .minstret]) := by
  kernel_rfl
set_option profiler true in
set_option profiler.threshold 1 in
set_option maxHeartbeats 0 in
theorem probeE (la : LAns) (rs : RegFile) : ((wk mpImg la (pf cfgPin rs) ixNone (riscvStep false)).map (fun r => r.2.1 .PC)) = some 0x80400004#64 := by
  kernel_rfl
set_option profiler true in
set_option profiler.threshold 1 in
set_option maxHeartbeats 0 in
theorem probeF (la : LAns) (rs : RegFile) : ((wk mpImg la (pf cfgPin rs) ixNone (riscvStep true)).map (fun r => (r.2.1 .PC, r.2.1 .mip))) = some (0x80400004#64, 0x80#64) := by
  kernel_rfl
end Weak.Prom.SailS0
