/-
MachToy: the toy kernel's addresses.

The address of each of the kernel's 15 instructions, the flag's address and the first UART's.
They are plain constants with no import, so that both sides of the toy can name them: the
kernel's code facts (`MachToy/Kernel.lean`, on Iris-Lean's weakest precondition) and the
theorem's statement (`MachToy/Spec.lean`, on Lantana).  No module can import both of those
yet, because Lantana and Iris-Lean's weakest precondition declare one name twice.
-/

namespace MachToy

/-! ## The kernel's addresses -/

/-- Where every hart starts, at power-on, in machine mode: `auipc t1, 0x1`. -/
def pcEntry : BitVec 64 := 0x80000000#64
/-- `csrr t0, mhartid`. -/
def pcHartid : BitVec 64 := 0x80000004#64
/-- `beqz t0, primary`: the primary leaves, the secondaries fall through. -/
def pcSplit : BitVec 64 := 0x80000008#64
/-- `spin`: `ld t2, 0(t1)`, a plain load of the flag. -/
def pcSpin : BitVec 64 := 0x8000000c#64
/-- `beqz t2, spin`. -/
def pcSpinBr : BitVec 64 := 0x80000010#64
/-- `j sechalt`: a secondary is here for one cycle once it has left the spin. -/
def pcPastSpin : BitVec 64 := 0x80000014#64
/-- `sechalt`: `j .`, the secondaries' halt. -/
def pcSecHalt : BitVec 64 := 0x80000018#64
/-- `primary`: `lui t3, 0x10000`. -/
def pcPrimary : BitVec 64 := 0x8000001c#64
/-- `li t2, 0x41`. -/
def pcLiA : BitVec 64 := 0x80000020#64
/-- `sb t2, 0(t3)`: the first byte to the UART. -/
def pcSbA : BitVec 64 := 0x80000024#64
/-- `li t2, 0x42`. -/
def pcLiB : BitVec 64 := 0x80000028#64
/-- `sb t2, 0(t3)`: the second byte to the UART. -/
def pcSbB : BitVec 64 := 0x8000002c#64
/-- `li t2, 1`. -/
def pcLiOne : BitVec 64 := 0x80000030#64
/-- `sd t2, 0(t1)`: the store of the flag. -/
def pcStore : BitVec 64 := 0x80000034#64
/-- `j .`, the primary's halt. -/
def pcHalt : BitVec 64 := 0x80000038#64

/-- The flag: the 8-byte word that the primary stores and the secondaries load.  It lies past
the image's bytes, so it is zero at every power-on. -/
def flagAddr : BitVec 64 := 0x80001000#64
/-- The first UART, whose transmit register is at offset 0. -/
def uartAddr : BitVec 64 := 0x10000000#64

end MachToy
