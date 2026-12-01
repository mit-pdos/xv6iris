/-
Weak/Prom: **BaseSail** — the Sail-side helpers the emission (`Emit.lean`) and the Sail line take from the Rocq-era
port: the physical-address seam (`paZ` from `Weak/WeakInterp.lean`, `wbytes` from `Weak/WeakInterpProj.lean`) and the
instruction-bits / register-number helpers of the event language (`ibOfBvn`, `eregNum`, `ebarPark`, … from
`Weak/WeakEvLang.lean`).  Extracted verbatim (names, namespaces and proofs unchanged) when Weak/ was cut down to the
Sail line; the source modules are on the jj bookmark `weak-archive`.
-/
import Weak.Prom.Base
import MachCSL.Dev.Virtio
import MachCSL.DiskOf
import MachCSL.URunRW

-- ===== from Weak/WeakInterp.lean (the declarations Weak/Prom uses) =====
namespace Weak
open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
def paZ (a : PAddr) : Int := (a.toNat : Int)
end Weak

-- ===== from Weak/WeakInterpProj.lean (the declarations Weak/Prom uses) =====
namespace Weak
open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
def WeakInterpProj.wbytes (n : Nat) {w : Nat} (v : BitVec w) : List (BitVec 8) :=
  (List.range' 0 n).map (fun j : Nat => v.extractLsb' (8 * j) 8)
theorem wbytesLength (n : Nat) {w : Nat} (v : BitVec w) :
    (WeakInterpProj.wbytes n v).length = n := by
  simp [WeakInterpProj.wbytes]
end Weak

-- ===== from Weak/WeakEvLang.lean (the declarations Weak/Prom uses) =====
namespace Weak
open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
/-- The announced word, ZERO-EXTENDED to 32 bits (lossless: an RVC halfword has
`bits[1:0] ≠ 0b11`). -/
def ibOfBvn {n : Nat} (w : BitVec n) : BitVec 32 := BitVec.ofNat 32 w.toNat
/-- The architectural number of a GPR register (`x0` has no register; deviation 8). -/
def eregGprNum (r : Register) : Option Nat :=
  match r with
  | .x1 => some 1 | .x2 => some 2 | .x3 => some 3 | .x4 => some 4 | .x5 => some 5
  | .x6 => some 6 | .x7 => some 7 | .x8 => some 8 | .x9 => some 9 | .x10 => some 10
  | .x11 => some 11 | .x12 => some 12 | .x13 => some 13 | .x14 => some 14 | .x15 => some 15
  | .x16 => some 16 | .x17 => some 17 | .x18 => some 18 | .x19 => some 19 | .x20 => some 20
  | .x21 => some 21 | .x22 => some 22 | .x23 => some 23 | .x24 => some 24 | .x25 => some 25
  | .x26 => some 26 | .x27 => some 27 | .x28 => some 28 | .x29 => some 29 | .x30 => some 30
  | .x31 => some 31
  | _ => none
/-- ... AND THE NON-GPR DESTINATIONS THE DEPENDENCY TRACK KNOWS: `WeakDeps`' CSR
pseudo-registers (DEC-6).  `sstatus`/`sie`/`sip` are views of `mstatus`/`mie`/`mip`. -/
def eregCsrNum (r : Register) : Option Nat :=
  match r with
  | .satp => some (wcsr SATP)
  | .sepc => some (wcsr SEPC)
  | .mepc => some (wcsr MEPC)
  | .sscratch => some (wcsr SSCRATCH)
  | .mscratch => some (wcsr MSCRATCH)
  | .stvec => some (wcsr STVEC)
  | .mtvec => some (wcsr MTVEC)
  | .mstatus => some (wcsr MSTATUS)
  | .mie => some (wcsr MIE)
  | .mip => some (wcsr MIP)
  | .medeleg => some (wcsr MEDELEG)
  | .mideleg => some (wcsr MIDELEG)
  | .menvcfg => some (wcsr MENVCFG)
  | .mhartid => some (wcsr MHARTID)
  | .mtime => some (wcsr TIME)
  | .scause => some (wcsr SCAUSE)
  | .stval => some (wcsr STVAL)
  | .stimecmp => some (wcsr STIMECMP)
  | .mcounteren => some (wcsr MCOUNTEREN)
  | .pmpaddr_n => some (wcsr PMPADDR0)
  | .pmpcfg_n => some (wcsr PMPCFG0)
  | _ => none
def eregNum (r : Register) : Option Nat :=
  match eregCsrNum r with
  | some n => some n
  | none => eregGprNum r
def ebarNow (b : barrier_kind) : Option (Bool × Bool × Bool × Bool) :=
  match b with
  | .Barrier_RISCV_rw_rw => some (true, true, true, true)
  | .Barrier_RISCV_r_rw => some (true, false, true, true)
  | .Barrier_RISCV_r_r => some (true, false, true, false)
  | .Barrier_RISCV_rw_w => some (true, true, false, true)
  | .Barrier_RISCV_w_w => some (false, true, false, true)
  | .Barrier_RISCV_w_rw => some (false, true, true, true)
  | .Barrier_RISCV_rw_r => some (true, true, true, false)
  | .Barrier_RISCV_r_w => some (true, false, false, true)
  | .Barrier_RISCV_w_r => some (false, true, true, false)
  | .Barrier_RISCV_tso => some (true, false, true, false)
  | .Barrier_RISCV_i => none
def ebarPark (b : barrier_kind) : Option (Bool × Bool × Bool × Bool) :=
  match b with
  | .Barrier_RISCV_tso => some (true, true, false, true)
  | _ => none
end Weak
