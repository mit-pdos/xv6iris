/-
Weak/Prom: **S-2 P1, THE PROGRAM FORM: an F program as a Sail binary** (plan `S2_plan.md` rev 3, P1: "an F program
(Weak/Mini/Prog.lean `MI`) → a binary image (code at `codeBase h`, data relocated as MachSail) + initial register files
(power-on file + pins + GPRs, as `mpRegs`); an assembler for F accepting BACKWARD branch/jump targets (MachSail
`asmInstr` rejects them) with per-class `asm = xxEnc` lemmas; the `j .` end idiom").

* `encF sz k i` — THE ASSEMBLER of one F instruction at index `k`: it IS the class encodings of S-1 (`aEnc`, `rEnc`,
  `lEnc`, `sEnc`, `fenceEnc`, `bEnc`, `jEnc`; SailKAlu/AluR/Ld/St/Fence/Br/Jal), so the `asm = xxEnc` lemmas are
  definitional (`encF_store`, … below, `rfl`).  Branch/jump targets are instruction indices, encoded as the PC-relative
  offset `4 (tgt - k)` bytes (halfword offset `2 (tgt - k)`), FORWARD OR BACKWARD.  Instructions outside the S-1
  classes (`alui .sub/.mul`, sizes other than 4/8 for which no leaf rule exists) still encode (RISC-V's table), but no
  leaf rule covers them.
* `codeF P h` — hart `h`'s words: its text, then the END IDIOM `j .` (`jEnc 0`).
* `textT P` — the TEXT RANGE (every hart's code bytes, `[codeBase h, codeBase h + 4·|codeF P h|)`); `imgF P locs` — the
  machine image: the text bytes, the F image's words (little-endian, `P.sz` bytes, at the relocated address), 0
  elsewhere.  The text image of the logic (SailLAdeq `textOf`) is `textOf (imgF P locs) (textT P)`.
* `regsF P locs h` — the START FILE: the power-on file (`bootF h`, MachSail `bootX`), every GPR `xi := reloc locs
  (P.reg0 h i)` (absent registers 0, as F), `PC := codeBase h`, then the M-mode pins `mPin false` written over (the
  power-on values, SailCyc.lean `cfgPin`).  `psF P locs` — the harts, at their boundaries `hartInit`.
* Relocation is MachSail's (its layout constants `OFF`, `codeBase`, `isLoc`, `reloc` now live here, plan rev 2
  lane E): `reloc locs v = v + 0x80000000` for `v` in a location's window (`locs`, the test's
  locations), else `v`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLLeaf
import Weak.Prom.SailKAluR
import Weak.Prom.LitProg

/-! ## Layout and relocation (MachSail.lean §1, moved here unchanged: plan rev 2 lane E; deleted in lane A1a) -/

namespace Weak.Prom.SailLit

def OFF : Nat := 0x80000000

def codeBase (h : Nat) : Nat := 0x80400000 + 0x10000 * h

/-- Is `v` an address in a location's window (`[a, a + 0x1000)`)? -/
def isLoc (locs : List Nat) (v : Nat) : Bool := locs.any (fun a => decide (a ≤ v) && decide (v < a + 0x1000))

def reloc (locs : List Nat) (v : Nat) : Nat := if isLoc locs v then v + OFF else v

end Weak.Prom.SailLit

namespace Weak.Prom.SailL

open MachCSL
open LeanRV64D
open Weak (Image)
open Weak.Prom
open Weak.Prom.SailS0 (bootF pf)
open Weak.Prom.SailLit (codeBase reloc)
open Weak.Prom.SailS0b (mPin wrX)
open Weak.Prom.SailK (aEnc lEnc sEnc fenceEnc fset bEnc jEnc rEnc)
open Weak.Mini

/-- The `funct3` of an OP-IMM / OP operation. -/
def aluF3 : MAlu → BitVec 3
  | .add => 0 | .sub => 0 | .sll => 1 | .slt => 2 | .sltu => 3 | .xor => 4 | .srl => 5 | .sra => 5 | .or => 6
  | .and => 7 | .mul => 0

/-- The `funct7` of an OP operation. -/
def aluF7 : MAlu → BitVec 7
  | .sub => 0x20 | .sra => 0x20 | .mul => 1 | _ => 0

/-- The `funct3` of a branch condition. -/
def brF3 : MBrC → BitVec 3
  | .eq => 0 | .ne => 1 | .lt => 4 | .ge => 5 | .ltu => 6 | .geu => 7

/-- The `funct3` of a load of `sz` bytes (`sgn`: sign-extending), of a store of `sz` bytes. -/
def ldF3 (sz : Nat) (sgn : Bool) : BitVec 3 :=
  (if sz = 1 then 0 else if sz = 2 then 1 else if sz = 4 then 2 else 3) + (if sgn || sz = 8 then 0 else 4)
def stF3 (sz : Nat) : BitVec 3 := if sz = 1 then 0 else if sz = 2 then 1 else if sz = 4 then 2 else 3

/-- A register number. -/
abbrev rg (r : Nat) : BitVec 5 := BitVec.ofNat 5 r

/-- **THE ASSEMBLER** of one F instruction at index `k` (program size `sz`). -/
def encF (sz k : Nat) : MI → BitVec 32
  | .alui op rd rs1 imm =>
    let imm' : BitVec 12 := match op with
      | .sra => 0x400 ||| BitVec.ofNat 12 (imm % 64)
      | .sll | .srl => BitVec.ofNat 12 (imm % 64)
      | _ => BitVec.ofNat 12 imm
    aEnc (aluF3 op) imm' (rg rs1) (rg rd)
  | .alu op rd rs1 rs2 => rEnc (aluF7 op) (aluF3 op) (rg rs2) (rg rs1) (rg rd)
  | .load sgn rd rs1 off => lEnc (ldF3 sz sgn) (BitVec.ofNat 12 off) (rg rs1) (rg rd)
  | .store rs2 rs1 off => sEnc (stF3 sz) (BitVec.ofNat 12 off) (rg rs2) (rg rs1)
  | .fence fs => fenceEnc (fset (BitVec.ofBool fs.pi) (BitVec.ofBool fs.po) fs.pr fs.pw)
      (fset (BitVec.ofBool fs.si) (BitVec.ofBool fs.so) fs.sr fs.sw)
  | .br c rs1 rs2 tgt => bEnc (brF3 c) (BitVec.ofInt 12 (2 * ((tgt : Int) - k))) (rg rs2) (rg rs1)
  | .jmp tgt => jEnc (BitVec.ofInt 20 (2 * ((tgt : Int) - k)))
  | .nop => aEnc 0 0 0 0

/-! The per-class `asm = xxEnc` lemmas (definitional). -/
theorem encF_store (sz k rs2 rs1 off : Nat) :
    encF sz k (.store rs2 rs1 off) = sEnc (stF3 sz) (BitVec.ofNat 12 off) (rg rs2) (rg rs1) := rfl
theorem encF_load (sz k rd rs1 off : Nat) (sgn : Bool) :
    encF sz k (.load sgn rd rs1 off) = lEnc (ldF3 sz sgn) (BitVec.ofNat 12 off) (rg rs1) (rg rd) := rfl
theorem encF_br (sz k : Nat) (c : MBrC) (rs1 rs2 tgt : Nat) :
    encF sz k (.br c rs1 rs2 tgt) = bEnc (brF3 c) (BitVec.ofInt 12 (2 * ((tgt : Int) - k))) (rg rs2) (rg rs1) := rfl
theorem encF_jmp (sz k tgt : Nat) : encF sz k (.jmp tgt) = jEnc (BitVec.ofInt 20 (2 * ((tgt : Int) - k))) := rfl

/-- Hart `h`'s words: its text, then the end idiom `j .`. -/
def codeF (P : MProg) (h : Nat) : List (BitVec 32) := (P.prog h).mapIdx (fun k i => encF P.sz k i) ++ [jEnc 0]

/-- Byte `o` of a word list (little-endian). -/
def wByteF (ws : List (BitVec 32)) (o : Nat) : BitVec 8 := (ws.getD (o / 4) 0).extractLsb' (8 * (o % 4)) 8

/-- The text byte at `a`: in hart `h`'s code region, its code byte. -/
def textByte (P : MProg) (a : Int) : Option (BitVec 8) :=
  (List.range P.harts.length).findSome? (fun h =>
    if (codeBase h : Int) ≤ a ∧ a < codeBase h + 4 * (codeF P h).length then
      some (wByteF (codeF P h) (a - codeBase h).toNat) else none)

/-- **THE TEXT RANGE** of `P`. -/
def textT (P : MProg) (a : Int) : Bool := (textByte P a).isSome

/-- The F image's byte at `a` (its words at the relocated addresses, `P.sz` bytes little-endian; 0 elsewhere). -/
def dataByte (P : MProg) (locs : List Nat) (a : Int) : BitVec 8 :=
  match P.img.find? (fun bv => decide ((reloc locs bv.1 : Int) ≤ a ∧ a < reloc locs bv.1 + P.sz)) with
  | some (b, v) => BitVec.ofNat 8 (v >>> (8 * (a - reloc locs b).toNat))
  | none => 0

/-- **THE MACHINE IMAGE** of `P`: the text, the F image, zero elsewhere. -/
def imgF (P : MProg) (locs : List Nat) : Image := fun a => some ((textByte P a).getD (dataByte P locs a))

/-- **THE START FILE** of hart `h`. -/
def regsF (P : MProg) (locs : List Nat) (h : Nat) : RegFile :=
  pf (mPin false) ((((List.range 31).foldl (fun f k => wrX f (rg (k + 1))
    (BitVec.ofNat 64 (reloc locs (P.reg0 h (k + 1))))) (bootF h)).set .PC (BitVec.ofNat 64 (codeBase h))))

/-- **THE HARTS** of `P` (at most `NCPU`), at their boundaries. -/
def psF (P : MProg) (locs : List Nat) : List HState :=
  ((List.finRange NCPU).take P.harts.length).map (fun c => hartInit c (regsF P locs c.val))

/-! ## Facts of the start state -/

theorem regsF_agree (P : MProg) (locs : List Nat) (h : Nat) : SailS0.agree (mPin false) (regsF P locs h) :=
  SailS0.agree_pf _ _

theorem regsF_pc (P : MProg) (locs : List Nat) (h : Nat) : regsF P locs h .PC = BitVec.ofNat 64 (codeBase h) := by
  simp [regsF, pf, mPin, SailS0.RegPin.set_ne, SailS0.cfgPin]

theorem regsF_gpr (P : MProg) (locs : List Nat) (h : Nat) (i : BitVec 5) :
    uxaXget (regsF P locs h) i = uxaXget (((List.range 31).foldl (fun f k => wrX f (rg (k + 1))
      (BitVec.ofNat 64 (reloc locs (P.reg0 h (k + 1))))) (bootF h))) i := by
  rw [regsF, SailS0b.uxaXget_mPin, SailS0b.uxaXget_set _ _ _ (by decide)]

end Weak.Prom.SailL
