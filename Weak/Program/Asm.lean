/-
Weak/Program: **THE MNEMONICS AND THE LABEL RESOLVER**.

* §1 the locations of the litmus catalogue, physical RAM addresses below `codeBase 0`: `locX = 0x80001000` …
  `locD = 0x80007000` (RefTests' `X = 0x1000` … `D = 0x7000`, plus `0x80000000`), and `locW = 0x80004000`, a
  pointer value (it differs from `locZ` in byte 1 only, so a torn read of a pointer stays in {W, Z}).
* §2 the MNEMONICS (namespace `Program.Asm`): `abbrev`s that build the MODEL'S OWN values (`LeanRV64D.instruction`).
  They carry no semantics and no encoding (the encoding is `enc`, Program/Encode.lean).  Registers are numbers (`X n`),
  immediates are integers (`BitVec.ofInt`, so `-1` is all ones), branch and jump offsets are BYTE offsets relative to
  the instruction (the model's own form, `BTYPE`/`JAL`).  `fence pred succ` takes the model's 4-bit sets in the
  manual's order `I O R W` (`fWW = fence 0b0001 0b0001`, …).
* §3 `liSeq?`: herd's `li rd, v` (no register source): `addi` when `v` fits 12 signed bits; `lui` (+ `addiw` when
  the low part is not zero) for a sign-extended 32-bit value; the same on `v - 2^32` followed by `slli 32; srli 32`
  for `v < 2^32` (every RAM address: bit 31 is set).
* §4 THE ONE LABEL RESOLVER `assemble : List Item → Except String (List instruction)`: `li` expanded first, then
  every label is the index of the next instruction, and `b<op> rs1, rs2, L` / `jal rd, L` get the byte offset
  `4·(target − k)`, FORWARD OR BACKWARD; a label after the last instruction is the end idiom `j .` that
  `Program.code` appends.  Errors: an unknown or duplicate label, an offset out of the encoding's range (`BTYPE`
  `−4096 ≤ off < 4096`, `JAL` `−2^20 ≤ off < 2^20`), a `li` value outside `[−2^31, 2^32)`.  The hand rows
  (Program/Litmus.lean, checked against it by the kernel) and the litmus runner's herd parser (Litmus/Runner.lean) both use it.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Program.Program

namespace Weak.Program

open LeanRV64D LeanRV64D.Functions

/-! ## 1. Locations -/

def locX : Nat := 0x80001000
def locY : Nat := 0x80002000
def locZ : Nat := 0x80003000
def locA : Nat := 0x80004000
def locB : Nat := 0x80005000
def locC : Nat := 0x80006000
def locD : Nat := 0x80007000
/-- A pointer value (= `locA`; used as a value, never together with `locA` as a location). -/
def locW : Nat := 0x80004000

namespace Asm

/-! ## 2. The mnemonics -/

/-- Register `xn`. -/
abbrev X (n : Nat) : regidx := .Regidx (BitVec.ofNat 5 n)

/-! Loads `l{b,h,w,d}[u] rd, off(rs1)` (`LOAD (imm, rs1, rd, is_unsigned, width)`). -/
abbrev lb (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, Program.Asm.X rs1, Program.Asm.X rd, false, 1)
abbrev lbu (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, X rs1, X rd, true, 1)
abbrev lh (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, Program.Asm.X rs1, Program.Asm.X rd, false, 2)
abbrev lhu (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, X rs1, X rd, true, 2)
abbrev lw (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, Program.Asm.X rs1, Program.Asm.X rd, false, 4)
abbrev lwu (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, Program.Asm.X rs1, Program.Asm.X rd, true, 4)
abbrev ld (rd rs1 : Nat) (off : Int := 0) : instruction := .LOAD (BitVec.ofInt 12 off, Program.Asm.X rs1, Program.Asm.X rd, false, 8)

/-! Stores `s{b,h,w,d} rs2, off(rs1)` (`STORE (imm, rs2, rs1, width)`). -/
abbrev sb (rs2 rs1 : Nat) (off : Int := 0) : instruction := .STORE (BitVec.ofInt 12 off, Program.Asm.X rs2, Program.Asm.X rs1, 1)
abbrev sh (rs2 rs1 : Nat) (off : Int := 0) : instruction := .STORE (BitVec.ofInt 12 off, Program.Asm.X rs2, Program.Asm.X rs1, 2)
abbrev sw (rs2 rs1 : Nat) (off : Int := 0) : instruction := .STORE (BitVec.ofInt 12 off, Program.Asm.X rs2, Program.Asm.X rs1, 4)
abbrev sd (rs2 rs1 : Nat) (off : Int := 0) : instruction := .STORE (BitVec.ofInt 12 off, Program.Asm.X rs2, Program.Asm.X rs1, 8)

/-! OP-IMM `op rd, rs1, imm` (`ITYPE (imm, rs1, rd, op)`); shifts `SHIFTIOP (shamt, rs1, rd, op)`. -/
abbrev addi (rd rs1 : Nat) (imm : Int) : instruction := .ITYPE (BitVec.ofInt 12 imm, Program.Asm.X rs1, Program.Asm.X rd, .ADDI)
abbrev slti (rd rs1 : Nat) (imm : Int) : instruction := .ITYPE (BitVec.ofInt 12 imm, X rs1, X rd, .SLTI)
abbrev sltiu (rd rs1 : Nat) (imm : Int) : instruction := .ITYPE (BitVec.ofInt 12 imm, X rs1, X rd, .SLTIU)
abbrev xori (rd rs1 : Nat) (imm : Int) : instruction := .ITYPE (BitVec.ofInt 12 imm, X rs1, X rd, .XORI)
abbrev ori (rd rs1 : Nat) (imm : Int) : instruction := .ITYPE (BitVec.ofInt 12 imm, Program.Asm.X rs1, Program.Asm.X rd, .ORI)
abbrev andi (rd rs1 : Nat) (imm : Int) : instruction := .ITYPE (BitVec.ofInt 12 imm, X rs1, X rd, .ANDI)
abbrev slli (rd rs1 sh : Nat) : instruction := .SHIFTIOP (BitVec.ofNat 6 sh, X rs1, X rd, .SLLI)
abbrev srli (rd rs1 sh : Nat) : instruction := .SHIFTIOP (BitVec.ofNat 6 sh, X rs1, X rd, .SRLI)
abbrev srai (rd rs1 sh : Nat) : instruction := .SHIFTIOP (BitVec.ofNat 6 sh, X rs1, X rd, .SRAI)
/-- `mv rd, rs` = `addi rd, rs, 0`; `nop` = `addi x0, x0, 0`. -/
abbrev mv (rd rs : Nat) : instruction := addi rd rs 0
abbrev nop : instruction := addi 0 0 0

/-! OP `op rd, rs1, rs2` (`RTYPE (rs2, rs1, rd, op)`). -/
abbrev add (rd rs1 rs2 : Nat) : instruction := .RTYPE (Program.Asm.X rs2, Program.Asm.X rs1, Program.Asm.X rd, .ADD)
abbrev sub (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .SUB)
abbrev sll (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .SLL)
abbrev slt (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .SLT)
abbrev sltu (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .SLTU)
abbrev xor (rd rs1 rs2 : Nat) : instruction := .RTYPE (Program.Asm.X rs2, Program.Asm.X rs1, Program.Asm.X rd, .XOR)
abbrev srl (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .SRL)
abbrev sra (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .SRA)
abbrev or (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .OR)
abbrev and (rd rs1 rs2 : Nat) : instruction := .RTYPE (X rs2, X rs1, X rd, .AND)

/-- `lui rd, imm20` (`UTYPE (imm, rd, LUI)`); `addiw rd, rs1, imm` (`ADDIW (imm, rs1, rd)`). -/
abbrev lui (rd imm : Nat) : instruction := .UTYPE (BitVec.ofNat 20 imm, X rd, .LUI)
abbrev addiw (rd rs1 : Nat) (imm : Int) : instruction := .ADDIW (BitVec.ofInt 12 imm, X rs1, X rd)

/-! Branches `b<op> rs1, rs2, off` (`BTYPE (off, rs2, rs1, op)`, `off` in bytes); `jal rd, off`; `j off`. -/
abbrev beq (rs1 rs2 : Nat) (off : Int) : instruction := .BTYPE (BitVec.ofInt 13 off, Program.Asm.X rs2, Program.Asm.X rs1, .BEQ)
abbrev bne (rs1 rs2 : Nat) (off : Int) : instruction := .BTYPE (BitVec.ofInt 13 off, Program.Asm.X rs2, Program.Asm.X rs1, .BNE)
abbrev blt (rs1 rs2 : Nat) (off : Int) : instruction := .BTYPE (BitVec.ofInt 13 off, X rs2, X rs1, .BLT)
abbrev bge (rs1 rs2 : Nat) (off : Int) : instruction := .BTYPE (BitVec.ofInt 13 off, X rs2, X rs1, .BGE)
abbrev bltu (rs1 rs2 : Nat) (off : Int) : instruction := .BTYPE (BitVec.ofInt 13 off, X rs2, X rs1, .BLTU)
abbrev bgeu (rs1 rs2 : Nat) (off : Int) : instruction := .BTYPE (BitVec.ofInt 13 off, X rs2, X rs1, .BGEU)
abbrev jal (rd : Nat) (off : Int) : instruction := .JAL (BitVec.ofInt 21 off, Program.Asm.X rd)
abbrev j (off : Int) : instruction := Program.Asm.jal 0 off

/-! Fences: `fence pred, succ` (`FENCE (fm = 0, pred, succ, x0, x0)`, sets in the order `I O R W`); `fence.tso`. -/
abbrev fence (pred succ : BitVec 4) : instruction := .FENCE (0#4, pred, succ, Program.Asm.X 0, Program.Asm.X 0)
abbrev fRWRW : instruction := Program.Asm.fence 0b0011 0b0011
abbrev fRR : instruction := Program.Asm.fence 0b0010 0b0010
abbrev fRRW : instruction := Program.Asm.fence 0b0010 0b0011
abbrev fWW : instruction := Program.Asm.fence 0b0001 0b0001
abbrev fRWW : instruction := Program.Asm.fence 0b0011 0b0001
abbrev fenceTso : instruction := .FENCE_TSO ()

/-! Atomics (width `w` = 4 or 8): `lr.<w> rd, (rs1)`, `sc.<w> rd, rs2, (rs1)`, `amo<op>.<w> rd, rs2, (rs1)`. -/
abbrev lr (w : Int) (rd rs1 : Nat) (aq rl : Bool := false) : instruction := .LOADRES (aq, rl, Program.Asm.X rs1, w, Program.Asm.X rd)
abbrev sc (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction :=
  .STORECON (aq, rl, Program.Asm.X rs2, Program.Asm.X rs1, w, Program.Asm.X rd)
abbrev amo (op : amoop) (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction :=
  .AMO (op, aq, rl, Program.Asm.X rs2, Program.Asm.X rs1, w, Program.Asm.X rd)
abbrev amoswap (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := Program.Asm.amo .AMOSWAP w rd rs2 rs1 aq rl
abbrev amoadd (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := Program.Asm.amo .AMOADD w rd rs2 rs1 aq rl
abbrev amoxor (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := amo .AMOXOR w rd rs2 rs1 aq rl
abbrev amoand (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := amo .AMOAND w rd rs2 rs1 aq rl
abbrev amoor (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := Program.Asm.amo .AMOOR w rd rs2 rs1 aq rl
abbrev amomin (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := amo .AMOMIN w rd rs2 rs1 aq rl
abbrev amomax (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := amo .AMOMAX w rd rs2 rs1 aq rl
abbrev amominu (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := amo .AMOMINU w rd rs2 rs1 aq rl
abbrev amomaxu (w : Int) (rd rs2 rs1 : Nat) (aq rl : Bool := false) : instruction := amo .AMOMAXU w rd rs2 rs1 aq rl

/-! ## 3. `li` -/

/-- `lui rd, hi; addiw rd, rd, lo` for a sign-extended 32-bit `v` (`addiw` dropped when `lo = 0`). -/
def luiAddiw (rd : Nat) (v : Int) : List instruction :=
  let lo : Int := (v + 2048) % 4096 - 2048
  [lui rd ((v - lo) / 4096 % 1048576).toNat] ++ (if lo = 0 then [] else [addiw rd rd lo])

/-- **herd's `li rd, v`** (no register source); `none` outside `[−2^31, 2^32)`. -/
def liSeq? (rd : Nat) (v : Int) : Option (List instruction) :=
  if -2048 ≤ v ∧ v < 2048 then some [addi rd 0 v]
  else if -2147483648 ≤ v ∧ v < 2147483648 then some (luiAddiw rd v)
  else if 0 ≤ v ∧ v < 4294967296 then some (luiAddiw rd (v - 4294967296) ++ [slli rd rd 32, srli rd rd 32])
  else none

/-! ## 4. THE LABEL RESOLVER -/

/-- An assembly item: an instruction, `li rd, v`, a label, `b<op> rs1, rs2, L`, `jal rd, L` (`j L` = `jal x0, L`). -/
inductive Item where
  | ins (i : instruction)
  | li (rd : Nat) (v : Int)
  | lbl (l : String)
  | br (op : bop) (rs1 rs2 : Nat) (l : String)
  | jal (rd : Nat) (l : String)

/-- An instruction slot before resolution. -/
inductive Slot where
  | ins (i : instruction)
  | br (op : bop) (rs1 rs2 : Nat) (l : String)
  | jal (rd : Nat) (l : String)

/-- Pass 1 (from slot index `k`): `li` expanded; the slots and each label's slot index. -/
def layout (k : Nat) : List Item → Except String (List Slot × List (String × Nat))
  | [] => .ok ([], [])
  | .ins i :: its => do let (ss, ls) ← layout (k + 1) its; return (.ins i :: ss, ls)
  | .li rd v :: its =>
    match liSeq? rd v with
    | none => .error s!"li x{rd}, {v}: out of range"
    | some is => do let (ss, ls) ← layout (k + is.length) its; return (is.map .ins ++ ss, ls)
  | .lbl l :: its => do
    let (ss, ls) ← layout k its
    if (ls.lookup l).isSome then .error s!"duplicate label {l}" else return (ss, (l, k) :: ls)
  | .br op a b l :: its => do let (ss, ls) ← layout (k + 1) its; return (.br op a b l :: ss, ls)
  | .jal rd l :: its => do let (ss, ls) ← layout (k + 1) its; return (.jal rd l :: ss, ls)

/-- The byte offset from slot `k` to label `l`, if `l` is known and the offset is in `[−lim, lim)`. -/
def offTo (ls : List (String × Nat)) (k : Nat) (l : String) (lim : Int) : Except String Int :=
  match ls.lookup l with
  | none => .error s!"unknown label {l}"
  | some t =>
    let off : Int := 4 * ((t : Int) - k)
    if -lim ≤ off ∧ off < lim then .ok off else .error s!"label {l}: offset {off} out of range"

/-- Pass 2 (from slot index `k`): every branch and jump resolved. -/
def resolve (ls : List (String × Nat)) (k : Nat) : List Slot → Except String (List instruction)
  | [] => .ok []
  | .ins i :: ss => do return i :: (← resolve ls (k + 1) ss)
  | .br op a b l :: ss => do
    let off ← offTo ls k l 4096
    return .BTYPE (BitVec.ofInt 13 off, X b, X a, op) :: (← resolve ls (k + 1) ss)
  | .jal rd l :: ss => do
    let off ← offTo ls k l 1048576
    return .JAL (BitVec.ofInt 21 off, X rd) :: (← resolve ls (k + 1) ss)

/-- **THE LABEL RESOLVER**. -/
def assemble (items : List Item) : Except String (List instruction) := do
  let (ss, ls) ← layout 0 items
  resolve ls 0 ss

end Asm

end Weak.Program
