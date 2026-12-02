/-
MachToy: the toy kernel's code, read through the machine's boot image.

The toy kernel is 30 instructions of 4 bytes at `0x80000000`.  Its bytes are the boot image
of the overlay (`toy/MachCSL/KernelElf.lean`), and its addresses are in `MachToy/Addrs.lean`.
This file names the kernel's instructions, and proves for each instruction its decode fact:
the boot image holds the instruction's word at its address, and the decoder turns that word
into the instruction.
The decoder is the model's `ext_decode`, run by the read-only walk of
`MachCSL/DecodeBridge.lean` in machine and in supervisor mode.  The file also proves that the
eight bytes of the flag are zero at power-on.

The first 14 instructions are the kernel of stages M0 to M4, unchanged.  The other 16 are the
driver of stage M5, from `pcDisk` on: six stores to the disk's registers, a loop that polls the
used index, the third byte to the first UART, and the halt.

A section on the disk request says what the image holds for it.  The disk reads the request by
DMA, one field at a time; each field is image bytes, and the section gives each field's word
and what the model's decoders make of it (`ImgField`, `toyReq`).  The status byte and the used
ring, which the disk writes, are zero RAM at power-on.

The last section gives the kernel's text as a resource, `toyText`, and the lemma
`text_instr` that gives the instruction fact `instr pc false i` from it.  They are the toy's
counterparts of xv6's `kernelText` and `text_instr` (`Xv6/KernelText.lean`,
`Xv6/CodeTactics.lean`).
-/
import MachCSL.Instr
import MachCSL.DecodeBridge
import MachCSL.BootImage
import MachToy.Addrs

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

-- The decode walk reads the platform configuration through these two well-founded
-- definitions.  The elaborator's `rfl` must unfold them, as in xv6's code files.
attribute [local semireducible] LeanRV64D.Functions.hartSupports
  LeanRV64D.Functions.currentlyEnabled

/-! ## The instructions

`t0`, `t1`, `t2`, `t3` are `x5`, `x6`, `x7`, `x28`.  Each instruction is the AST the model's
decoder returns for its word.  A branch's and a jump's offset is relative to its own address. -/

/-- An instruction of the toy kernel: its address, its word, and the instruction the word
decodes to. -/
structure KInstr where
  pc : BitVec 64
  word : BitVec 32
  ins : instruction

/-- `80000000`: `auipc t1, 0x1`.  `t1` is `0x80001000`, the flag's address. -/
def kEntry : KInstr := ⟨pcEntry, 0x00001317#32, .UTYPE (0x1#20, regidx.Regidx 6#5, uop.AUIPC)⟩
/-- `80000004`: `csrr t0, mhartid`, which is `csrrs t0, mhartid, x0`. -/
def kHartid : KInstr :=
  ⟨pcHartid, 0xF14022F3#32, .CSRReg (0xF14#12, regidx.Regidx 0#5, regidx.Regidx 5#5, csrop.CSRRS)⟩
/-- `80000008`: `beqz t0, +0x14`, to `primary` at `8000001c`. -/
def kSplit : KInstr :=
  ⟨pcSplit, 0x00028A63#32, .BTYPE (0x14#13, regidx.Regidx 0#5, regidx.Regidx 5#5, bop.BEQ)⟩
/-- `8000000c`: `ld t2, 0(t1)`. -/
def kSpin : KInstr :=
  ⟨pcSpin, 0x00033383#32, .LOAD (0#12, regidx.Regidx 6#5, regidx.Regidx 7#5, false, 8)⟩
/-- `80000010`: `beqz t2, -4`, to `spin` at `8000000c`. -/
def kSpinBr : KInstr :=
  ⟨pcSpinBr, 0xFE038EE3#32, .BTYPE (0x1FFC#13, regidx.Regidx 0#5, regidx.Regidx 7#5, bop.BEQ)⟩
/-- `80000014`: `j +4`, to `sechalt` at `80000018`. -/
def kPastSpin : KInstr := ⟨pcPastSpin, 0x0040006F#32, .JAL (4#21, regidx.Regidx 0#5)⟩
/-- `80000018`: `j .`. -/
def kSecHalt : KInstr := ⟨pcSecHalt, 0x0000006F#32, .JAL (0#21, regidx.Regidx 0#5)⟩
/-- `8000001c`: `lui t3, 0x10000`.  `t3` is `0x10000000`, the first UART. -/
def kPrimary : KInstr :=
  ⟨pcPrimary, 0x10000E37#32, .UTYPE (0x10000#20, regidx.Regidx 28#5, uop.LUI)⟩
/-- `80000020`: `li t2, 0x41`, which is `addi t2, x0, 0x41`. -/
def kLiA : KInstr :=
  ⟨pcLiA, 0x04100393#32, .ITYPE (0x41#12, regidx.Regidx 0#5, regidx.Regidx 7#5, iop.ADDI)⟩
/-- `80000024`: `sb t2, 0(t3)`. -/
def kSbA : KInstr :=
  ⟨pcSbA, 0x007E0023#32, .STORE (0#12, regidx.Regidx 7#5, regidx.Regidx 28#5, 1)⟩
/-- `80000028`: `li t2, 0x42`. -/
def kLiB : KInstr :=
  ⟨pcLiB, 0x04200393#32, .ITYPE (0x42#12, regidx.Regidx 0#5, regidx.Regidx 7#5, iop.ADDI)⟩
/-- `8000002c`: `sb t2, 0(t3)`. -/
def kSbB : KInstr :=
  ⟨pcSbB, 0x007E0023#32, .STORE (0#12, regidx.Regidx 7#5, regidx.Regidx 28#5, 1)⟩
/-- `80000030`: `li t2, 1`. -/
def kLiOne : KInstr :=
  ⟨pcLiOne, 0x00100393#32, .ITYPE (1#12, regidx.Regidx 0#5, regidx.Regidx 7#5, iop.ADDI)⟩
/-- `80000034`: `sd t2, 0(t1)`. -/
def kStore : KInstr :=
  ⟨pcStore, 0x00733023#32, .STORE (0#12, regidx.Regidx 7#5, regidx.Regidx 6#5, 8)⟩

/-! ### The driver (stage M5)

`t4`, `t5`, `t6` are `x29`, `x30`, `x31`.  A store's tuple is the offset, the source and the
base; a load's is the offset, the base, the destination, "unsigned" and the width. -/

/-- `80000038`: `lui t4, 0x10001`.  `t4` is `0x10001000`, the disk's registers. -/
def kDisk : KInstr :=
  ⟨pcDisk, 0x10001EB7#32, .UTYPE (0x10001#20, regidx.Regidx 29#5, uop.LUI)⟩
/-- `8000003c`: `addi t5, t1, -0x800`.  `t5` is `0x80000800`, the descriptor table. -/
def kDescA : KInstr :=
  ⟨pcDescA, 0x80030F13#32, .ITYPE (0x800#12, regidx.Regidx 6#5, regidx.Regidx 30#5, iop.ADDI)⟩
/-- `80000040`: `sw t5, 0x80(t4)`, the descriptor table's address. -/
def kDescW : KInstr :=
  ⟨pcDescW, 0x09EEA023#32, .STORE (0x80#12, regidx.Regidx 30#5, regidx.Regidx 29#5, 4)⟩
/-- `80000044`: `addi t5, t1, -0x7c0`.  `t5` is `0x80000840`, the available ring. -/
def kAvailA : KInstr :=
  ⟨pcAvailA, 0x84030F13#32, .ITYPE (0x840#12, regidx.Regidx 6#5, regidx.Regidx 30#5, iop.ADDI)⟩
/-- `80000048`: `sw t5, 0x90(t4)`, the available ring's address. -/
def kAvailW : KInstr :=
  ⟨pcAvailW, 0x09EEA823#32, .STORE (0x90#12, regidx.Regidx 30#5, regidx.Regidx 29#5, 4)⟩
/-- `8000004c`: `addi t5, t1, 0x100`.  `t5` is `0x80001100`, the used ring. -/
def kUsedA : KInstr :=
  ⟨pcUsedA, 0x10030F13#32, .ITYPE (0x100#12, regidx.Regidx 6#5, regidx.Regidx 30#5, iop.ADDI)⟩
/-- `80000050`: `sw t5, 0xa0(t4)`, the used ring's address. -/
def kUsedW : KInstr :=
  ⟨pcUsedW, 0x0BEEA023#32, .STORE (0xA0#12, regidx.Regidx 30#5, regidx.Regidx 29#5, 4)⟩
/-- `80000054`: `li t6, 4`. -/
def kLiFour : KInstr :=
  ⟨pcLiFour, 0x00400F93#32, .ITYPE (4#12, regidx.Regidx 0#5, regidx.Regidx 31#5, iop.ADDI)⟩
/-- `80000058`: `sw t6, 0x38(t4)`, the queue's size. -/
def kNumW : KInstr :=
  ⟨pcNumW, 0x03FEAC23#32, .STORE (0x38#12, regidx.Regidx 31#5, regidx.Regidx 29#5, 4)⟩
/-- `8000005c`: `sw t2, 0x44(t4)`, the queue is ready. -/
def kReadyW : KInstr :=
  ⟨pcReadyW, 0x047EA223#32, .STORE (0x44#12, regidx.Regidx 7#5, regidx.Regidx 29#5, 4)⟩
/-- `80000060`: `sw t6, 0x70(t4)`, the status: driver ready. -/
def kStatusW : KInstr :=
  ⟨pcStatusW, 0x07FEA823#32, .STORE (0x70#12, regidx.Regidx 31#5, regidx.Regidx 29#5, 4)⟩
/-- `80000064`: `lhu t2, 2(t5)`, the used index. -/
def kPoll : KInstr :=
  ⟨pcPoll, 0x002F5383#32, .LOAD (2#12, regidx.Regidx 30#5, regidx.Regidx 7#5, true, 2)⟩
/-- `80000068`: `beqz t2, -4`, to `poll` at `80000064`. -/
def kPollBr : KInstr :=
  ⟨pcPollBr, 0xFE038EE3#32, .BTYPE (0x1FFC#13, regidx.Regidx 0#5, regidx.Regidx 7#5, bop.BEQ)⟩
/-- `8000006c`: `li t2, 0x43`. -/
def kLiC : KInstr :=
  ⟨pcLiC, 0x04300393#32, .ITYPE (0x43#12, regidx.Regidx 0#5, regidx.Regidx 7#5, iop.ADDI)⟩
/-- `80000070`: `sb t2, 0(t3)`. -/
def kSbC : KInstr :=
  ⟨pcSbC, 0x007E0023#32, .STORE (0#12, regidx.Regidx 7#5, regidx.Regidx 28#5, 1)⟩
/-- `80000074`: `j .`, the primary's halt. -/
def kDone : KInstr := ⟨pcDone, 0x0000006F#32, .JAL (0#21, regidx.Regidx 0#5)⟩

/-- The toy kernel's text, in address order. -/
def text : List KInstr :=
  [kEntry, kHartid, kSplit, kSpin, kSpinBr, kPastSpin, kSecHalt, kPrimary, kLiA, kSbA, kLiB,
   kSbB, kLiOne, kStore,
   kDisk, kDescA, kDescW, kAvailA, kAvailW, kUsedA, kUsedW, kLiFour, kNumW, kReadyW, kStatusW,
   kPoll, kPollBr, kLiC, kSbC, kDone]

/-! ## The decode facts -/

/-- The decode fact of an instruction `k`: the boot image holds `k`'s word at `k`'s address,
and the word decodes to `k`'s instruction.  The other fields are the side conditions of a
fetch of a full word that `instr` records. -/
structure KInstr.Decodes (k : KInstr) : Prop where
  /-- The boot image's bytes at `k.pc` are the word's, little-endian. -/
  bytes : ∀ j, j < 4 → bootByte (k.pc.toNat + j) = nthByte (n := 4) k.word j
  /-- The word lies in RAM. -/
  ram : inRam k.pc 4
  /-- The address is even. -/
  even : k.pc.toNat % 2 = 0
  /-- The word is a full instruction: its low half is not a compressed encoding. -/
  base : isRVC (BitVec.extractLsb' 0 16 k.word) = false
  /-- The instruction is one the decoder can produce. -/
  wf : instrWf k.ins
  /-- The decode walk in machine mode returns the instruction. -/
  walkM : runRead drefM (ext_decode k.word) = some (k.ins, true)
  /-- The decode walk in supervisor mode returns the instruction. -/
  walkS : runRead drefS (ext_decode k.word) = some (k.ins, true)

/-- Prove a decode fact: the kernel reads the bytes off the image, `decide` checks the side
conditions, and `rfl` runs the two decode walks. -/
macro "decodes_fact" : tactic =>
  `(tactic| exact
      { bytes := by decide +kernel
        ram := by unfold inRam ramBase ramEnd; decide
        even := by decide
        base := by decide
        wf := by decide
        walkM := rfl
        walkS := rfl })

theorem decode_entry : kEntry.Decodes := by decodes_fact
theorem decode_hartid : kHartid.Decodes := by decodes_fact
theorem decode_split : kSplit.Decodes := by decodes_fact
theorem decode_spin : kSpin.Decodes := by decodes_fact
theorem decode_spinBr : kSpinBr.Decodes := by decodes_fact
theorem decode_pastSpin : kPastSpin.Decodes := by decodes_fact
theorem decode_secHalt : kSecHalt.Decodes := by decodes_fact
theorem decode_primary : kPrimary.Decodes := by decodes_fact
theorem decode_liA : kLiA.Decodes := by decodes_fact
theorem decode_sbA : kSbA.Decodes := by decodes_fact
theorem decode_liB : kLiB.Decodes := by decodes_fact
theorem decode_sbB : kSbB.Decodes := by decodes_fact
theorem decode_liOne : kLiOne.Decodes := by decodes_fact
theorem decode_store : kStore.Decodes := by decodes_fact
theorem decode_disk : kDisk.Decodes := by decodes_fact
theorem decode_descA : kDescA.Decodes := by decodes_fact
theorem decode_descW : kDescW.Decodes := by decodes_fact
theorem decode_availA : kAvailA.Decodes := by decodes_fact
theorem decode_availW : kAvailW.Decodes := by decodes_fact
theorem decode_usedA : kUsedA.Decodes := by decodes_fact
theorem decode_usedW : kUsedW.Decodes := by decodes_fact
theorem decode_liFour : kLiFour.Decodes := by decodes_fact
theorem decode_numW : kNumW.Decodes := by decodes_fact
theorem decode_readyW : kReadyW.Decodes := by decodes_fact
theorem decode_statusW : kStatusW.Decodes := by decodes_fact
theorem decode_poll : kPoll.Decodes := by decodes_fact
theorem decode_pollBr : kPollBr.Decodes := by decodes_fact
theorem decode_liC : kLiC.Decodes := by decodes_fact
theorem decode_sbC : kSbC.Decodes := by decodes_fact
theorem decode_done : kDone.Decodes := by decodes_fact

/-- Every instruction of the text has its decode fact. -/
theorem text_decodes : ∀ k ∈ text, k.Decodes := by
  simp only [text, List.forall_mem_cons]
  exact ⟨decode_entry, decode_hartid, decode_split, decode_spin, decode_spinBr, decode_pastSpin,
    decode_secHalt, decode_primary, decode_liA, decode_sbA, decode_liB, decode_sbB, decode_liOne,
    decode_store, decode_disk, decode_descA, decode_descW, decode_availA, decode_availW,
    decode_usedA, decode_usedW, decode_liFour, decode_numW, decode_readyW, decode_statusW,
    decode_poll, decode_pollBr, decode_liC, decode_sbC, decode_done, fun _ h => nomatch h⟩

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- The decode fact in the form `instr` records it: the word decodes to the instruction at
every hart, fraction and configuration. -/
theorem KInstr.Decodes.decodesTo {k : KInstr} (h : k.Decodes) :
    decodesTo (GF := GF) (.F_Base k.word) k.ins :=
  decodesAll32_bridge k.word k.ins h.walkM h.walkS

/-- The decode fact's bytes, read through the boot image's map. -/
theorem KInstr.Decodes.image {k : KInstr} (h : k.Decodes) (j : Nat) (hj : j < 4) :
    bootImage[k.pc + BitVec.ofNat 64 j]? = some (nthByte (n := 4) k.word j) := by
  have hr := h.ram
  unfold inRam ramBase ramEnd at hr
  have ha : (k.pc + BitVec.ofNat 64 j).toNat = k.pc.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [bootImage_get?, ite_eq_left (by unfold inRam ramBase ramEnd; rw [ha]; omega), ha,
    h.bytes j hj]

/-! ## The flag at power-on -/

/-- Each of the flag's eight bytes is zero in the boot image. -/
theorem flag_bootByte (j : Nat) (hj : j < 8) : bootByte (flagAddr.toNat + j) = 0#8 :=
  bootByte_zero _ (by unfold KernelElf.elfEnd flagAddr; simp only [BitVec.toNat_ofNat]; omega)

/-- The flag's eight bytes, read through the boot image's map, are zero. -/
theorem flag_image (j : Nat) (hj : j < 8) :
    bootImage[flagAddr + BitVec.ofNat 64 j]? = some 0#8 := by
  have ha : (flagAddr + BitVec.ofNat 64 j).toNat = 0x80001000 + j := by
    unfold flagAddr
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hf : flagAddr.toNat = 0x80001000 := rfl
  rw [bootImage_get?, ite_eq_left (by unfold inRam ramBase ramEnd; rw [ha]; omega), ha, ← hf,
    flag_bootByte j hj]

/-! ## The disk request in the boot image

The disk reads the request by DMA, one field at a time: the available ring's index and its
first entry (the pop of `Virtio.body`), the three descriptors and the header's type and sector
(`Virtio.fetch`), and the data (`Virtio.capture`).  Each field is image bytes, so every
power-on loads it again.  `ImgField.Holds` says that the image holds a field's word; the
theorems `field_*` give it for each field, and the next section says what the model's decoders
make of the words.  The status byte and the used ring, which the disk writes, are RAM past the
image and zero at power-on (`status_bootByte`, `used_bootByte`). -/

/-- A field of the request: the `n` bytes of the boot image at `pa`, read as the little-endian
word `w`. -/
structure ImgField where
  pa : BitVec 64
  n : Nat
  w : BitVec (8 * n)

/-- The boot image holds the field: it lies in RAM, and its bytes are the word's. -/
structure ImgField.Holds (f : ImgField) : Prop where
  ram : inRam f.pa f.n
  bytes : ∀ j, j < f.n → bootByte (f.pa.toNat + j) = nthByte f.w j

/-- A field's bytes, read through the boot image's map. -/
theorem ImgField.Holds.image {f : ImgField} (h : f.Holds) (j : Nat) (hj : j < f.n) :
    bootImage[f.pa + BitVec.ofNat 64 j]? = some (nthByte f.w j) := by
  have hr := h.ram
  unfold inRam ramBase ramEnd at hr
  have ha : (f.pa + BitVec.ofNat 64 j).toNat = f.pa.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [bootImage_get?, ite_eq_left (by unfold inRam ramBase ramEnd; rw [ha]; omega), ha,
    h.bytes j hj]

/-- A descriptor's 16 bytes as a word: from the low end, the buffer's address, its length, the
flags and the index of the next descriptor.  `Virtio.descOf` reads them back. -/
def descWord (d : Virtio.VqDesc) : BitVec (8 * 16) := d.next ++ d.flags ++ d.len ++ d.addr

/-- Descriptor 0: the header, 16 bytes, chained to descriptor 1. -/
def toyDesc0 : Virtio.VqDesc := ⟨reqHdr, 16#32, 1#16, 1#16⟩
/-- Descriptor 1: the data, 512 bytes that the disk reads, chained to descriptor 2. -/
def toyDesc1 : Virtio.VqDesc := ⟨reqData, 512#32, 1#16, 2#16⟩
/-- Descriptor 2: the status byte, which the disk writes; the chain's end. -/
def toyDesc2 : Virtio.VqDesc := ⟨reqStatus, 1#32, 2#16, 0#16⟩

/-- The data as a word of 512 bytes. -/
def toyDataWord : BitVec (8 * 512) := bvOfBytes 512 toyData

/-- The available ring's index: 1, one request. -/
def fAvailIdx : ImgField := ⟨reqAvail + 2#64, 2, 1#16⟩
/-- The available ring's first entry: the request's head, descriptor 0. -/
def fAvailRing0 : ImgField := ⟨reqAvail + 4#64, 2, 0#16⟩
/-- Descriptor 0. -/
def fDesc0 : ImgField := ⟨reqDesc, 16, descWord toyDesc0⟩
/-- Descriptor 1. -/
def fDesc1 : ImgField := ⟨reqDesc + 16#64, 16, descWord toyDesc1⟩
/-- Descriptor 2. -/
def fDesc2 : ImgField := ⟨reqDesc + 32#64, 16, descWord toyDesc2⟩
/-- The header's type: 1, a write (`Virtio.blkTOut`). -/
def fHdrType : ImgField := ⟨reqHdr, 4, 1#32⟩
/-- The header's sector. -/
def fHdrSector : ImgField := ⟨reqHdr + 8#64, 8, BitVec.ofNat 64 toySector⟩
/-- The data. -/
def fData : ImgField := ⟨reqData, 512, toyDataWord⟩

/-- Every field of the request that the disk reads. -/
def reqFields : List ImgField :=
  [fAvailIdx, fAvailRing0, fDesc0, fDesc1, fDesc2, fHdrType, fHdrSector, fData]

/-- Prove that the image holds a small field: `decide` checks that it lies in RAM, and the
kernel reads its bytes off the image. -/
macro "field_fact" : tactic =>
  `(tactic| exact
      { ram := by unfold inRam ramBase ramEnd; decide
        bytes := by decide +kernel })

theorem field_availIdx : fAvailIdx.Holds := by field_fact
theorem field_availRing0 : fAvailRing0.Holds := by field_fact
theorem field_desc0 : fDesc0.Holds := by field_fact
theorem field_desc1 : fDesc1.Holds := by field_fact
theorem field_desc2 : fDesc2.Holds := by field_fact
theorem field_hdrType : fHdrType.Holds := by field_fact
theorem field_hdrSector : fHdrSector.Holds := by field_fact

/-- Byte `j` of the data is `j` mod 256. -/
theorem toyData_getD (j : Nat) (hj : j < 512) : toyData.getD j 0#8 = BitVec.ofNat 8 j := by
  simp [toyData, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

/-- The image's byte `j` of the data is `j` mod 256. -/
theorem data_bootByte : ∀ j, j < 512 → bootByte (reqData.toNat + j) = BitVec.ofNat 8 j := by
  decide +kernel

theorem field_data : fData.Holds where
  ram := by unfold fData inRam ramBase ramEnd; decide
  bytes j hj := by
    change j < 512 at hj
    change bootByte (reqData.toNat + j) = nthByte toyDataWord j
    rw [data_bootByte j hj, toyDataWord, nthByte_bvOfBytes 512 toyData j hj, toyData_getD j hj]

/-- The image holds every field of the request. -/
theorem reqFields_hold : ∀ f ∈ reqFields, f.Holds := by
  simp only [reqFields, List.forall_mem_cons]
  exact ⟨field_availIdx, field_availRing0, field_desc0, field_desc1, field_desc2, field_hdrType,
    field_hdrSector, field_data, fun _ h => nomatch h⟩

/-- The capture's bytes: the data word, read back byte by byte, is the data. -/
theorem bytesOf_toyDataWord : bytesOf toyDataWord = toyData := by
  apply List.ext_getElem (by simp [bytesOf, toyData])
  intro j h1 _
  have hj : j < 512 := by simpa [bytesOf] using h1
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [toyDataWord, nthByte_bvOfBytes 512 toyData j hj, toyData_getD j hj]
  simp [toyData]

/-- The status byte is zero at power-on: it lies past the image. -/
theorem status_bootByte : bootByte reqStatus.toNat = 0#8 :=
  bootByte_zero _ (by unfold KernelElf.elfEnd reqStatus; simp only [BitVec.toNat_ofNat]; omega)

/-- The used ring's 36 bytes (flags, index, and 4 entries of 8 bytes) are zero at power-on. -/
theorem used_bootByte (j : Nat) (hj : j < 36) : bootByte (reqUsed.toNat + j) = 0#8 :=
  bootByte_zero _ (by unfold KernelElf.elfEnd reqUsed; simp only [BitVec.toNat_ofNat]; omega)

/-- The layout: the image's request lies below the flag's word, and the status byte and the
used ring lie past it, apart from each other.  Every address is in RAM. -/
theorem request_layout :
    reqData.toNat + 512 ≤ flagAddr.toNat ∧ flagAddr.toNat + 8 ≤ reqStatus.toNat ∧
      reqStatus.toNat + 1 ≤ reqUsed.toNat ∧ inRam reqUsed 36 ∧ inRam reqStatus 1 := by
  unfold inRam ramBase ramEnd; decide

/-! ## The request, as the disk's model reads it

The disk's configuration once the driver's six stores have landed (`toyCfg`), and the request
record the disk's fetch builds from the fields (`toyReq`).  With that configuration the queue
is live and the disk writes through, and the queue's geometry finds the fields. -/

/-- The disk's configuration after the driver's six stores, from a reset disk: the three
addresses, the queue's size 4, the queue ready, the status "driver ready".  The features stay
0, so the disk writes through. -/
def toyCfg : VirtioCfg :=
  { Virtio.cfg0 with
    desc := reqDesc, avail := reqAvail, used := reqUsed, qnum := 4#32, ready := true,
    status := 4#32 }

/-- With the driver's configuration the queue is live and the write cache is off: a write
completes only once its sector has reached the image (`Virtio.completeOk`). -/
theorem toyCfg_live : Virtio.live toyCfg = true ∧ Virtio.wce toyCfg = false := by decide

/-- The queue's geometry at the driver's configuration finds the request's fields, and the used
ring's index and first entry. -/
theorem toyCfg_geometry :
    Virtio.availIdxAddr toyCfg = fAvailIdx.pa ∧ Virtio.availRingAddr toyCfg 0#16 = fAvailRing0.pa ∧
      Virtio.descAddr toyCfg 0 = fDesc0.pa ∧ Virtio.descAddr toyCfg 1 = fDesc1.pa ∧
      Virtio.descAddr toyCfg 2 = fDesc2.pa ∧ Virtio.usedIdxAddr toyCfg = reqUsed + 2#64 ∧
      Virtio.usedElemAddr toyCfg 0#16 = reqUsed + 4#64 := by decide

/-- The descriptors' words decode to the descriptors. -/
theorem descOf_toyDescs :
    Virtio.descOf (descWord toyDesc0) = toyDesc0 ∧ Virtio.descOf (descWord toyDesc1) = toyDesc1 ∧
      Virtio.descOf (descWord toyDesc2) = toyDesc2 := by decide

/-- The chain passes the fetch's checks at a queue of size 4: the head is in range, the first
two descriptors chain on to 1 and 2, the third ends the chain, and the data descriptor is not
device-writable. -/
theorem toyChain :
    (0#16 : BitVec 16).toNat < 4 ∧ toyDesc0.has Virtio.descFNext = true ∧ toyDesc0.next.toNat = 1 ∧
      toyDesc1.has Virtio.descFNext = true ∧ toyDesc1.next.toNat = 2 ∧
      toyDesc2.has Virtio.descFNext = false ∧ toyDesc1.has Virtio.descFWrite = false := by decide

/-- The request the disk's fetch builds at head 0. -/
def toyReq : VioReq :=
  { head := 0#16, type := 1#32, sector := BitVec.ofNat 64 toySector, buf := reqData,
    len := 512#32, status := reqStatus, wr := false }

/-- The fetch's record from the fields is `toyReq`. -/
theorem toyReq_of_fields :
    ({ head := 0#16, type := fHdrType.w, sector := fHdrSector.w, buf := toyDesc1.addr,
       len := toyDesc1.len, status := toyDesc2.addr, wr := toyDesc1.has Virtio.descFWrite } :
      VioReq) = toyReq := rfl

/-- What the model makes of the request: a write of one sector, the kernel's, whose status is
"ok" and whose used element's length is 1. -/
theorem toyReq_model :
    toyReq.type.toNat = Virtio.blkTOut ∧ Virtio.statusOf toyReq = 0#8 ∧
      Virtio.usedLen toyReq = 1#32 ∧ Virtio.reqSpan toyReq = 1 ∧
      Virtio.reqKey toyReq 0 = toySector ∧ Virtio.reqSectorLen toyReq 0 = 512 ∧
      Virtio.reqOff toyReq = Virtio.sectorSize * toySector := by decide

/-- The capture lays the data into the write cache, at the kernel's sector. -/
theorem cacheReq_toyReq (v : VirtioState) :
    (Virtio.cacheReq v toyReq toyData).cache = Virtio.alistSet v.cache toySector toyData := by
  have hs : Virtio.reqSpan toyReq = 1 := by decide
  have ht : (toyData.drop (Virtio.sectorSize * 0)).take (Virtio.reqSectorLen toyReq 0) = toyData := by
    rw [show Virtio.reqSectorLen toyReq 0 = 512 by decide, Nat.mul_zero, List.drop_zero]
    exact List.take_of_length_le (by simp [toyData])
  unfold Virtio.cacheReq
  rw [hs]
  simp only [List.range_one, List.foldl_cons, List.foldl_nil]
  rw [ht]
  rfl

/-- Once the kernel's sector holds the data, the drain of the same data leaves the image as it
is.  So the write of every later era keeps the image. -/
theorem diskWrite_toyData_self (dk : Nat → BitVec 8)
    (h : Virtio.diskRead dk (Virtio.sectorSize * toySector) 512 = toyData) :
    Virtio.diskWrite dk (Virtio.sectorSize * toySector) toyData = dk := by
  funext a
  unfold Virtio.diskWrite
  split
  · rename_i hle
    by_cases hlt : a - Virtio.sectorSize * toySector < 512
    · have hget : toyData[a - Virtio.sectorSize * toySector]? =
          some (dk (Virtio.sectorSize * toySector + (a - Virtio.sectorSize * toySector))) := by
        rw [← h]
        simp [Virtio.diskRead, hlt]
      rw [hget, Nat.add_sub_cancel' hle]
    · rw [List.getElem?_eq_none (by simp [toyData]; omega)]
  · rfl

/-! ## The text as a resource -/

/-- Every instruction of the text, and the half-word after its first, lies in the kernel's
one page, the page of `pcEntry`. -/
theorem text_page :
    ∀ k ∈ text, vpnOf k.pc = vpnOf pcEntry ∧ vpnOf (k.pc + 2#64) = vpnOf pcEntry := by
  decide

/-- **The toy kernel's text**: the execute claim of its page, and the bytes of every
instruction as never-written image bytes.  It is persistent. -/
def toyText : IProp GF := iprop% kmapRx pcEntry ∗ [∗list] k ∈ text, imgBytes k.pc 4 k.word

instance : Persistent (toyText (GF := GF)) := by
  unfold toyText
  infer_instance

/-- Two addresses of one page have the same execute claim. -/
theorem kmapRx_page {a b : BitVec 64} (h : vpnOf a = vpnOf b) : kmapRx (GF := GF) a = kmapRx b := by
  unfold kmapRx
  rw [h]

/-- The instruction of the text at `pc`, if there is one. -/
def textAt (pc : BitVec 64) : Option KInstr := text.find? fun k => k.pc == pc

/-- **The instruction fact from the text**: if the text holds `i` at `pc`, then `instr pc
false i`.  A proof closes the premise by `rfl` once `pc` and `i` are known, as in
`k_code (text_instr _ _ rfl) Htext`. -/
theorem text_instr (pc : BitVec 64) (i : instruction) (h : (textAt pc).map KInstr.ins = some i) :
    toyText (GF := GF) ⊢ instr pc false i := by
  obtain ⟨k, hfind, rfl⟩ := Option.map_eq_some_iff.1 h
  have hk : k ∈ text := List.mem_of_find?_eq_some hfind
  have hpc : k.pc = pc := by simpa using List.find?_some hfind
  subst hpc
  have hd := text_decodes k hk
  obtain ⟨hp0, hp2⟩ := text_page k hk
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hk
  unfold toyText
  iintro #⟨Hp, Ht⟩
  icases BigSepL.bigSepL_lookup hn $$ Ht with Hb
  unfold instr
  iexists FetchResult.F_Base k.word
  isplitl []
  · ipureintro; rfl
  isplitl []
  · ipureintro; exact hd.wf
  isplitl []
  · simp only [MachCSL.instrBytes]
    isplitl []
    · ipureintro; exact ⟨hd.ram, hd.even, hd.base⟩
    isplitl []
    · rw [kmapRx_page hp0]; iexact Hp
    isplitl []
    · rw [kmapRx_page hp2]; iexact Hp
    · iexact Hb
  · ipureintro
    exact hd.decodesTo

end MachToy
