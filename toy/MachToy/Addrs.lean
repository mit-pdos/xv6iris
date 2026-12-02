/-
MachToy: the toy kernel's addresses.

The address of each of the kernel's 30 instructions, the flag's address, the first UART's and
the disk's, and the layout of the one disk request the kernel submits.  They are plain
constants with no import, so that both sides of the toy can name them: the kernel's code facts
(`MachToy/Kernel.lean`) and the theorem's statement (`MachToy/Spec.lean`).  The two could not be
imported together while the base stood on Iris-Lean's weakest precondition, which declares one
name that Lantana declares too; since the base is on Lantana they can.

The request (stage M5) has two parts.  The part the disk only reads is bytes of the boot image,
at `0x80000800`, so every power-on loads it again: the descriptor table, the available ring, the
request's header and the 512 bytes of data.  The part the disk writes is RAM past the image,
which every power-on leaves zero: the status byte and the used ring.  Both parts sit apart from
the flag's word at `0x80001000`.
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

/-! ## The driver's addresses (stage M5)

The primary's code after the flag's store: six stores to the disk's registers, a loop that
polls the used index, the third byte to the first UART, and the halt.  `t4`, `t5`, `t6` are
`x29`, `x30`, `x31`. -/

/-- `lui t4, 0x10001`: `t4` is `0x10001000`, the disk's registers. -/
def pcDisk : BitVec 64 := 0x80000038#64
/-- The old name of `pcDisk`, from the kernel of stages M0 to M4, where the primary halted
here.  `MachToy/Flag.lean` and `MachToy/Harts.lean` still use it. -/
abbrev pcHalt : BitVec 64 := pcDisk
/-- `addi t5, t1, -0x800`: `t5` is `0x80000800`, the descriptor table. -/
def pcDescA : BitVec 64 := 0x8000003c#64
/-- `sw t5, 0x80(t4)`: the descriptor table's address, low word. -/
def pcDescW : BitVec 64 := 0x80000040#64
/-- `addi t5, t1, -0x7c0`: `t5` is `0x80000840`, the available ring. -/
def pcAvailA : BitVec 64 := 0x80000044#64
/-- `sw t5, 0x90(t4)`: the available ring's address, low word. -/
def pcAvailW : BitVec 64 := 0x80000048#64
/-- `addi t5, t1, 0x100`: `t5` is `0x80001100`, the used ring.  It stays there for the poll. -/
def pcUsedA : BitVec 64 := 0x8000004c#64
/-- `sw t5, 0xa0(t4)`: the used ring's address, low word. -/
def pcUsedW : BitVec 64 := 0x80000050#64
/-- `li t6, 4`. -/
def pcLiFour : BitVec 64 := 0x80000054#64
/-- `sw t6, 0x38(t4)`: the queue's size is 4. -/
def pcNumW : BitVec 64 := 0x80000058#64
/-- `sw t2, 0x44(t4)`: the queue is ready.  `t2` is still 1, the flag's value. -/
def pcReadyW : BitVec 64 := 0x8000005c#64
/-- `sw t6, 0x70(t4)`: the status is 4, "driver ready".  Stored last: from here the disk may pop
the request. -/
def pcStatusW : BitVec 64 := 0x80000060#64
/-- `poll`: `lhu t2, 2(t5)`, a plain load of the used index.  It may read a stale 0. -/
def pcPoll : BitVec 64 := 0x80000064#64
/-- `beqz t2, poll`. -/
def pcPollBr : BitVec 64 := 0x80000068#64
/-- `li t2, 0x43`. -/
def pcLiC : BitVec 64 := 0x8000006c#64
/-- `sb t2, 0(t3)`: the third byte to the UART. -/
def pcSbC : BitVec 64 := 0x80000070#64
/-- `j .`, the primary's halt. -/
def pcDone : BitVec 64 := 0x80000074#64

/-! ## Memory and devices -/

/-- The flag: the 8-byte word that the primary stores and the secondaries load.  It lies past
the image's bytes, so it is zero at every power-on. -/
def flagAddr : BitVec 64 := 0x80001000#64
/-- The first UART, whose transmit register is at offset 0. -/
def uartAddr : BitVec 64 := 0x10000000#64
/-- The disk's registers (`Virtio.base`). -/
def diskAddr : BitVec 64 := 0x10001000#64

/-! ## The disk request (stage M5)

The disk's queue has 4 entries; the request uses descriptors 0, 1 and 2, and the first entry
of the available ring. -/

/-- The descriptor table: descriptor `i` is the 16 bytes at `reqDesc + 16 * i`.  Image bytes. -/
def reqDesc : BitVec 64 := 0x80000800#64
/-- The available ring: flags, the index (1), and the entries (the first is 0).  Image bytes. -/
def reqAvail : BitVec 64 := 0x80000840#64
/-- The request's header: the type (1, a write), a reserved word, and the sector.  Image
bytes. -/
def reqHdr : BitVec 64 := 0x80000860#64
/-- The data, 512 bytes.  Image bytes. -/
def reqData : BitVec 64 := 0x80000880#64
/-- The status byte, which the disk writes.  Zero RAM. -/
def reqStatus : BitVec 64 := 0x80001080#64
/-- The used ring: flags, the used index at offset 2, and the entries from offset 4, which the
disk writes.  Zero RAM. -/
def reqUsed : BitVec 64 := 0x80001100#64

/-- The sector the kernel writes. -/
def toySector : Nat := 1

/-- The kernel's data: byte `j` of the sector is `j` mod 256. -/
def toyData : List (BitVec 8) := (List.range 512).map fun j => BitVec.ofNat 8 j

end MachToy
