/-
Weak/Prom: **the small litmus ISA's integer ALU and branch operations** (the litmus front end's §1, moved here
unchanged with their fully qualified names: plan of record rev 2, series U, lane E).  The Sail kit's
`SailK.aluVal`/`KAluI`/`KAluR` are indexed by `Ref.Alu` and `SailK.brCond`/`KBr` by `Ref.BrC` until lane A1a
re-keys them onto the model's own operations (plan rev 2 §1.2); this module let the kit build without the litmus
front end (deleted at PURGE).  It is deleted once A1a has re-keyed the kit.  Imports nothing.
No `sorry`, no axiom, no `native_decide`.
-/

namespace Weak.Prom.Ref

/-- Integer ALU operations (rvwmo.adoc listing: all carry from `rs1`/`rs2` to `rd`). -/
inductive Alu where
  | add | sub | xor | or | and | sll | srl | sra | slt | sltu | mul
  deriving DecidableEq, Repr, Inhabited

/-- Branch conditions. -/
inductive BrC where
  | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr, Inhabited

/-- `2^64`. -/
def two64 : Nat := 18446744073709551616

/-- Signed less-than on `n`-bit values (flip the sign bit, compare unsigned). -/
def sltN (n a b : Nat) : Bool := decide ((a ^^^ 2 ^ (n - 1)) < (b ^^^ 2 ^ (n - 1)))

def aluOp : Alu → Nat → Nat → Nat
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

def brEval : BrC → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => sltN 64 a b
  | .ge, a, b => !sltN 64 a b
  | .ltu, a, b => decide (a < b)
  | .geu, a, b => !decide (a < b)

end Weak.Prom.Ref
