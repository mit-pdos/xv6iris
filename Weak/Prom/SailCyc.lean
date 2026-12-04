/-
Weak/Prom: **the Sail cycle and the boundary pins** (plan of record rev 2, series U, §2 lane E): the generic part of
the S-0 spike's SailS0Emit.lean, moved here unchanged (fully qualified names kept), so that the kit no longer imports
the spike's `mpFF` binary, MachSail.lean or RefTests.lean.
* The pins: `mipv`, `cfgPin` (every register a cycle of the kit's instructions reads, other than `PC`, `mip`, the
  GPRs and the counters, at its power-on value), the file operations `pf`/`agree` (`pf_eq`, `agree_pf`), the
  power-on file `bootF`, and `SailS0b.mPin mt` (SailS0bLw.lean), the M-mode boundary pins.
* The cut of a cycle `riscvStep tick = cyHead >>= cyTail · tick` (`riscvStep_split`), the closed representative
  `rep`, `RegPin.set_same'`/`RegPin.set_ne`.
* The cycle's fixed templates: the tick's `tickTm`, the fetch's `fetchTm`.
(The spike's `boot_pins`, a kernel check of `cfgPin` against `bootF h` for harts 0 and 1, is deleted with the rest of
SailS0Emit.lean; plan rev 2 §1.1 replaces it by `SProg.file_agree` for all eight CPUs, lane B1.)
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Walk
import MachCSL.UCycleDefs
import MachCSL.BootRun
import MachCSL.ArchReset
import MachCSL.Platform
import Vtest.XState

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Weak (Image Dsrc paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL
open PLabel

/-! ## 1. The pins and the power-on file -/

/-- `mip.MTIP` set (after the first tick: `mtimecmp = 0`) or not. -/
def mipv (mt : Bool) : BitVec 64 := if mt then 0x80#64 else 0#64

/-- THE CONFIGURATION PINS: every register a cycle of these instructions reads, other than `PC`, `mip`, the GPRs
and the counters, at its power-on value (checked for harts 0, 1 by the spike's `boot_pins`). -/
def cfgPin : RegPin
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
  | _ => none

/-- A file with the pins written over it. -/
def pf (P : RegPin) (f : RegFile) : RegFile := fun r => (P r).getD (f r)

/-- A file agrees with the pins. -/
def agree (P : RegPin) (f : RegFile) : Prop := ∀ r v, P r = some v → f r = v

theorem pf_eq {P : RegPin} {f : RegFile} (h : agree P f) : pf P f = f := by
  funext r; unfold pf
  cases e : P r with
  | none => rfl
  | some v => exact (h r v e).symm

theorem agree_pf (P : RegPin) (f : RegFile) : agree P (pf P f) := fun r v e => by simp only [pf, e, Option.getD_some]

/-- The power-on file of hart `h` (`bootX` of U-base's MachSail.lean, deleted at PURGE). -/
def bootF (h : Nat) : RegFile :=
  ((bootRun (bootProg (BitVec.ofNat 64 h) bootPMA) Vtest.zeroRegs).map (·.2)).getD Vtest.zeroRegs

/-! ## 2. Cutting a cycle -/

/-- The head of a cycle: prelude, dispatch, fetch, decode, execute, the step's arm (MachCSL UCycleDefs). -/
noncomputable def cyHead : SailM Bool :=
  ucPrelude >>= fun hs => ucBody hs >>= fun st => ucArm st >>= fun _ => pure (ucRetired st)

/-- The tail: `tick_pc`, the `minstret` bump, the optional clock tick. -/
def cyTail (ret tick : Bool) : SailM Unit := ucEpilogue ret >>= fun _ => if tick then tick_clock () else pure ()

theorem riscvStep_split (tick : Bool) : riscvStep tick = cyHead >>= fun ret => cyTail ret tick := by
  simp only [riscvStep, uc_tryStep_eq, cyHead, cyTail, ucFinish, bind_assoc, pure_bind]

/-- The closed representative of the pins. -/
def rep (P : RegPin) : RegFile := pf P Vtest.zeroRegs

theorem RegPin.set_same' (P : RegPin) (r : Register) (v : RegisterType r) : P.set r v r = some v := by
  simp [RegPin.set]

theorem RegPin.set_ne (P : RegPin) {r q : Register} (v : RegisterType r) (h : q ≠ r) : P.set r v q = P q := by
  simp [RegPin.set, h]

/-! ## 3. The cycle's fixed templates -/

/-- The tick's templates (`mtime`, `mip`: tracked CSRs 49, 41; `mcycle` is untracked). -/
def tickTm (tick : Bool) : List Tm := if tick then [.lab (LRegW 49 []), .lab (LRegW 41 [])] else []

/-- The fetch template at `pc` of the word `w`. -/
def fetchTm (pc : Int) (w : BitVec 32) : Tm := .rd 4 w (fun tvs => LIFetch pc tvs)

end Weak.Prom.SailS0

namespace Weak.Prom.SailS0b

open MachCSL Weak.Prom Weak.Prom.SailS0
open LeanRV64D

/-- The boundary pins at M-mode: the power-on configuration (`cfgPin`) and `mip`. -/
def mPin (mt : Bool) : RegPin := cfgPin.set .mip (mipv mt)

end Weak.Prom.SailS0b
