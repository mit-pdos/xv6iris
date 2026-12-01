/-
THE TOY KERNEL'S LOADED IMAGE.  This file of the overlay replaces the main tree's
`MachCSL/KernelElf.lean`, which holds xv6's image.  It keeps that file's declarations and
its row format, so that `MachCSL.bootImage` (the language's power-on memory) is built from
the toy kernel's bytes and every linked file reads them as it reads xv6's.

The image is the 15 instructions of the toy kernel, 60 bytes at `[elfBase, elfEnd)`, written
by hand.  `toy/MachToy/Kernel.lean` names the instructions and proves what each decodes to.
The toy has no ELF and no `.bss`: the rest of RAM is zero at power-on, and so is the flag at
`0x80001000`.

Rows of 32 bytes, each one big-endian hex `Nat` (it reads like a hexdump line: the first
byte is the leftmost pair of digits), 128 rows to a page.  The words are little-endian in
memory, so the instruction word `0x00001317` is the row's first four bytes `17130000`.  The
second row holds the last 28 bytes of the image and 4 bytes of padding, which `bootByte`
does not read.  Nothing here may be unfolded by a tactic other than `decide +kernel`.
-/

namespace MachCSL.KernelElf

/-- The image's load address. -/
def elfBase : Nat := 0x80000000
/-- One past its last byte (15 instructions of 4 bytes). -/
def elfEnd : Nat := 0x8000003c
/-- One past its last byte in memory.  The toy has no `.bss`, so this is `elfEnd`. -/
def elfMemEnd : Nat := 0x8000003c

def page0 : List Nat := [
  0x17130000f32240f1638a020083330300e38e03fe6f0040006f000000370e0010,  -- 80000000
  0x9303100423007e009303200423007e0093031000233073006f00000000000000   -- 80000020
]

/-- The image, page by page. -/
def pages : List (List Nat) := [page0]

/-- Byte `j` (`j < 32`) of a big-endian row. -/
def rowByte (row j : Nat) : Nat := (row >>> (8 * (31 - j))) % 256

/-- The image byte at offset `off` from `elfBase` (zero past the dump). -/
def elfByte (off : Nat) : Nat :=
  rowByte ((pages.getD (off / 4096) []).getD (off % 4096 / 32) 0) (off % 32)

end MachCSL.KernelElf
