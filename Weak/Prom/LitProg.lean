/-
Weak/Prom: **LitProg** — the litmus programs of the Sail line, in the small program syntax F: register/immediate ALU
operations, aligned single-size loads and stores, fences, branches (so loops), `jal x0` jumps, `nop`.  The ALU
operations `MAlu` and branch conditions `MBrC` with their evaluators, the instructions `MI` and programs `MProg`, and
three programs: `lbddP` (LB with data dependencies), `mpFFP` (MP + fence w,w + fence r,rw) and `loopP` (MP in a loop).
`Weak/Prom/SailLProg.lean` assembles them into Sail binaries.

Moved verbatim (names and namespaces unchanged) from Mini's `Val.lean`, `Prog.lean`, `LitLbdd.lean`, `LitMpFF.lean` and
`LitLoop.lean` when Weak/ was cut down to the Sail line; Mini's own machine, reference model, logic and equality proofs
are on the jj bookmark `weak-archive`.  (`MProg.wf`, mentioned below, was in Mini's `Ref.lean` and went with it.)
No `sorry`, no axiom, no `native_decide`.
-/

namespace Weak.Mini

/-- ALU operations (the full reference's `Ref.Alu`, RefOps.lean). -/
inductive MAlu where
  | add | sub | xor | or | and | sll | srl | sra | slt | sltu | mul
  deriving DecidableEq, Repr, Inhabited

/-- Branch conditions (`Ref.BrC`, RefOps.lean). -/
inductive MBrC where
  | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr, Inhabited

/-- `2^64` (`Ref.two64`, RefOps.lean). -/
def two64 : Nat := 18446744073709551616

/-- Signed less-than on `n`-bit values: flip the sign bit, compare unsigned (`Ref.sltN`, RefOps.lean). -/
def sltN (n a b : Nat) : Bool := decide ((a ^^^ 2 ^ (n - 1)) < (b ^^^ 2 ^ (n - 1)))

/-- RV64 integer ALU operations on 64-bit values (`Ref.aluOp`, RefOps.lean). -/
def MAlu.eval : MAlu → Nat → Nat → Nat
  | .add, a, b => (a + b) % two64
  | .sub, a, b => (a + (two64 - b % two64)) % two64
  | .xor, a, b => a ^^^ b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .sll, a, b => (a <<< (b % 64)) % two64
  | .srl, a, b => a >>> (b % 64)
  | .sra, a, b =>
      if a < 2 ^ 63 then a >>> (b % 64) else (a >>> (b % 64)) ||| (two64 - 2 ^ (64 - b % 64))
  | .slt, a, b => if sltN 64 a b then 1 else 0
  | .sltu, a, b => if a < b then 1 else 0
  | .mul, a, b => (a * b) % two64

/-- Branch conditions on 64-bit values (`Ref.brEval`, RefOps.lean). -/
def MBrC.eval : MBrC → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => sltN 64 a b
  | .ge, a, b => !sltN 64 a b
  | .ltu, a, b => decide (a < b)
  | .geu, a, b => !decide (a < b)

/-- Sign extension of an `sz`-byte value to 64 bits. -/
def sext (sz v : Nat) : Nat :=
  if sz < 8 ∧ 2 ^ (8 * sz - 1) ≤ v then v + (two64 - 2 ^ (8 * sz)) else v

end Weak.Mini

namespace Weak.Mini

/-- A FENCE's predecessor and successor sets (rvwmo.adoc: `fence pred, succ`; the full reference's `FenceSet`,
Ref.lean:69, has the same eight bits: device input/output and memory read/write, for each side). -/
structure MFence where
  pr : Bool
  pw : Bool
  pi : Bool
  po : Bool
  sr : Bool
  sw : Bool
  si : Bool
  so : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An instruction of the fragment F.  Branch and jump targets are instruction indices. -/
inductive MI where
  /-- `op rd, rs1, imm` (`addi`, `xori`, `ori`, `andi`, …; `li rd, v` is `addi rd, x0, v`). -/
  | alui (op : MAlu) (rd rs1 imm : Nat)
  /-- `op rd, rs1, rs2`. -/
  | alu (op : MAlu) (rd rs1 rs2 : Nat)
  /-- `l{w,d}`-style load `rd, off(rs1)` of the program's size; `sgn` = sign-extending. -/
  | load (sgn : Bool) (rd rs1 off : Nat)
  /-- `s{w,d}`-style store `rs2, off(rs1)` of the program's size. -/
  | store (rs2 rs1 off : Nat)
  /-- `fence pred, succ`. -/
  | fence (f : MFence)
  /-- `b<c> rs1, rs2, tgt`: to `tgt` if the condition holds, else the next instruction. -/
  | br (c : MBrC) (rs1 rs2 tgt : Nat)
  /-- `jal x0, tgt`. -/
  | jmp (tgt : Nat)
  | nop
  deriving DecidableEq, Repr, Inhabited

/-- A program of the fragment: the harts' texts, their initial registers, the WORD-valued image, the access size. -/
structure MProg where
  harts : List (List MI)
  /-- Per hart: initial `(register, value)` pairs; absent registers are 0. -/
  regs0 : List (List (Nat × Nat))
  /-- Initial memory, one value per `sz`-aligned word: `(address, value)`; absent words are 0. -/
  img : List (Nat × Nat)
  /-- The access size in bytes (every load and store). -/
  sz : Nat
  deriving Repr, Inhabited

/-- Hart `h`'s text (empty outside the harts). -/
def MProg.prog (P : MProg) (h : Nat) : List MI := (P.harts[h]?).getD []

/-- Hart `h`'s initial value of register `r`. -/
def MProg.reg0 (P : MProg) (h r : Nat) : Nat := (((P.regs0[h]?).getD []).lookup r).getD 0

/-- The initial value of the word at `a`. -/
def MProg.img0 (P : MProg) (a : Nat) : Nat := (P.img.lookup a).getD 0

end Weak.Mini

namespace Weak.Mini.Logic

open Weak.Mini

/-- RefTests.lean `lbdd` (:80) as an F program. -/
def lbddP : MProg where
  harts := [[.load true 5 6 0, .store 5 8 0], [.load true 5 6 0, .store 5 8 0]]
  regs0 := [[(6, 0x1000), (8, 0x2000)], [(6, 0x2000), (8, 0x1000)]]
  img := []
  sz := 4

/-- `fence w,w`. -/
def fWWm : MFence := ⟨false, true, false, false, false, true, false, false⟩
/-- `fence r,rw`. -/
def fRRWm : MFence := ⟨true, false, false, false, true, true, false, false⟩

/-- RefTests.lean `mpFF` (:111) as an F program. -/
def mpFFP : MProg where
  harts := [[.store 5 6 0, .fence fWWm, .store 5 7 0], [.load true 5 6 0, .fence fRRWm, .load true 7 8 0]]
  regs0 := [[(5, 1), (6, 0x1000), (7, 0x2000)], [(6, 0x2000), (8, 0x1000)]]
  img := []
  sz := 4

/-- `fence r,r`. -/
def fRRm : MFence := ⟨true, false, false, false, true, false, false, false⟩

/-- CoreLitLoop.lean `tLoop` as an F program. -/
def loopP : MProg where
  harts := [[.store 6 12 0, .fence fWWm, .store 6 13 0, .br .eq 0 0 0],
            [.load true 10 13 0, .fence fRRm, .load true 11 12 0, .br .eq 0 0 0]]
  regs0 := [[(6, 1), (12, 0x1000), (13, 0x2000)], [(12, 0x1000), (13, 0x2000)]]
  img := []
  sz := 4

end Weak.Mini.Logic
