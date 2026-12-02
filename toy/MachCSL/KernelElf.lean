/-
THE TOY KERNEL'S LOADED IMAGE.  This file of the overlay replaces the main tree's
`MachCSL/KernelElf.lean`, which holds xv6's image.  It keeps that file's declarations and
its row format, so that `MachCSL.bootImage` (the language's power-on memory) is built from
the toy kernel's bytes and every linked file reads them as it reads xv6's.

The image is 2688 bytes at `[elfBase, elfEnd)`, written by hand, all in the kernel's one page.
Its first 120 bytes are the toy kernel's 30 instructions; `toy/MachToy/Kernel.lean` names them
and proves what each decodes to.  From `0x80000800` on it holds the one disk request the kernel
submits (stage M5): the descriptor table, the available ring, the request's header and 512
bytes of data.  The bytes between are zero.  The toy has no ELF and no `.bss`: the rest of RAM
is zero at power-on, and so are the flag at `0x80001000` and the status byte and used ring of
the request, past it.

Rows of 32 bytes, each one big-endian hex `Nat` (it reads like a hexdump line: the first
byte is the leftmost pair of digits), 128 rows to a page.  The words are little-endian in
memory, so the instruction word `0x00001317` is the row's first four bytes `17130000`.  The
fourth row holds the last 24 bytes of the code and 8 bytes of zero.  The 60 rows of zero
between the code and the request are written as one `List.replicate`.  Nothing here may be
unfolded by a tactic other than `decide +kernel`.
-/

namespace MachCSL.KernelElf

/-- The image's load address. -/
def elfBase : Nat := 0x80000000
/-- One past its last byte: the end of the request's data. -/
def elfEnd : Nat := 0x80000a80
/-- One past its last byte in memory.  The toy has no `.bss`, so this is `elfEnd`. -/
def elfMemEnd : Nat := 0x80000a80

/-- The code: 30 instructions, then 8 bytes of zero. -/
def codeRows : List Nat := [
  0x17130000f32240f1638a020083330300e38e03fe6f0040006f000000370e0010,  -- 80000000
  0x9303100423007e009303200423007e009303100023307300b71e0010130f0380,  -- 80000020
  0x23a0ee09130f038423a8ee09130f031023a0ee0b930f400023acfe0323a27e04,  -- 80000040
  0x23a8fe0783532f00e38e03fe9303300423007e006f0000000000000000000000   -- 80000060
]

/-- The disk request.  The descriptor table at `80000800`: descriptor 0 is the header (16
bytes at `80000860`, "next" 1), descriptor 1 the data (512 bytes at `80000880`, "next" 2),
descriptor 2 the status byte (1 byte at `80001080`, written by the disk); descriptor 3 is
zero.  The available ring at `80000840`: flags 0, index 1, first entry 0.  The header at
`80000860`: type 1 (a write), a reserved word 0, sector 1.  The data at `80000880`: byte `j`
is `j` mod 256. -/
def requestRows : List Nat := [
  0x6008008000000000100000000100010080080080000000000002000001000200,  -- 80000800
  0x8010008000000000010000000200000000000000000000000000000000000000,  -- 80000820
  0x0000010000000000000000000000000000000000000000000000000000000000,  -- 80000840
  0x0100000000000000010000000000000000000000000000000000000000000000,  -- 80000860
  0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f,  -- 80000880
  0x202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f,  -- 800008a0
  0x404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f,  -- 800008c0
  0x606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f,  -- 800008e0
  0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f,  -- 80000900
  0xa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf,  -- 80000920
  0xc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedf,  -- 80000940
  0xe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff,  -- 80000960
  0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f,  -- 80000980
  0x202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f,  -- 800009a0
  0x404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f,  -- 800009c0
  0x606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f,  -- 800009e0
  0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f,  -- 80000a00
  0xa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf,  -- 80000a20
  0xc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedf,  -- 80000a40
  0xe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff   -- 80000a60
]

/-- The image's first page: the code, 60 rows of zero (`80000080` to `80000800`), the
request. -/
def page0 : List Nat := codeRows ++ List.replicate 60 0 ++ requestRows

/-- The image, page by page. -/
def pages : List (List Nat) := [page0]

/-- Byte `j` (`j < 32`) of a big-endian row. -/
def rowByte (row j : Nat) : Nat := (row >>> (8 * (31 - j))) % 256

/-- The image byte at offset `off` from `elfBase` (zero past the dump). -/
def elfByte (off : Nat) : Nat :=
  rowByte ((pages.getD (off / 4096) []).getD (off % 4096 / 32) 0) (off % 32)

end MachCSL.KernelElf
