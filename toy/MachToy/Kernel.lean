/-
MachToy: the toy kernel's code, read through the machine's boot image.

The toy kernel is 15 instructions of 4 bytes at `0x80000000`.  Its bytes are the boot image
of the overlay (`toy/MachCSL/KernelElf.lean`).  This file names the kernel's addresses and
its instructions, and proves for each instruction its decode fact: the boot image holds the
instruction's word at its address, and the decoder turns that word into the instruction.
The decoder is the model's `ext_decode`, run by the read-only walk of
`MachCSL/DecodeBridge.lean` in machine and in supervisor mode.  The file also proves that the
eight bytes of the flag are zero at power-on.

The last section gives the kernel's text as a resource, `toyText`, and the lemma
`text_instr` that gives the instruction fact `instr pc false i` from it.  They are the toy's
counterparts of xv6's `kernelText` and `text_instr` (`Xv6/KernelText.lean`,
`Xv6/CodeTactics.lean`).
-/
import MachCSL.Instr
import MachCSL.DecodeBridge
import MachCSL.BootImage

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode MachCSL
open LeanRV64D LeanRV64D.Functions

-- The decode walk reads the platform configuration through these two well-founded
-- definitions.  The elaborator's `rfl` must unfold them, as in xv6's code files.
attribute [local semireducible] LeanRV64D.Functions.hartSupports
  LeanRV64D.Functions.currentlyEnabled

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
/-- `80000038`: `j .`. -/
def kHalt : KInstr := ⟨pcHalt, 0x0000006F#32, .JAL (0#21, regidx.Regidx 0#5)⟩

/-- The toy kernel's text, in address order. -/
def text : List KInstr :=
  [kEntry, kHartid, kSplit, kSpin, kSpinBr, kPastSpin, kSecHalt, kPrimary, kLiA, kSbA, kLiB,
   kSbB, kLiOne, kStore, kHalt]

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
theorem decode_halt : kHalt.Decodes := by decodes_fact

/-- Every instruction of the text has its decode fact. -/
theorem text_decodes : ∀ k ∈ text, k.Decodes := by
  simp only [text, List.forall_mem_cons]
  exact ⟨decode_entry, decode_hartid, decode_split, decode_spin, decode_spinBr, decode_pastSpin,
    decode_secHalt, decode_primary, decode_liA, decode_sbA, decode_liB, decode_sbB, decode_liOne,
    decode_store, decode_halt, fun _ h => nomatch h⟩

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
