/-
Weak/Prom: **THE ALLOWED-VERDICT ORACLE** (plan of record rev 2, series U, §1.8 item 2, §2 lane G; decisions Q8, Q12,
Q14).  A DRIVER, not a proof module: it is not imported by `Weak.lean` and is listed in `tools/ci/lint_allow.txt`.
Its verdicts are DIFFERENTIAL EVIDENCE, NOT THEOREMS.  Run it as

  `lake env lean --run Weak/Prom/SailOracle.lean <repo> <herd.logs> <shard> <shards> [cap=8] [only=<substr>]
     [nopr] [rows] [budget=<n>] [paths=<n>] [walkonly] [prof]`

where `<repo>` is a checkout of `litmus-tests-riscv` (`08728edc`; kept OUT of the committed tree) and `<herd.logs>`
a herd log (`Observation <name> <Never|Sometimes|Always>` lines).

## The pipeline (one construct per step, nothing else)

1. PARSE (§1–§3, rewritten from U-base `LitmusParse`): a herd `.litmus` file into the model's own instructions through
   THE label resolver `Prog.Asm.assemble` (SAsm.lean), then THE program `Prog.SProg` (locations at the RAM addresses
   `locX` … `locD`, others at `0x80010000 + 0x1000·k`; initial GPRs and bytes as declared).  Scope selection as
   `notes/progress/S0P3.md:14-17` (the U-base parser's scope, then at most `cap` memory instructions, then no Zalasr
   `l*.aq`/`s*.rl`: the model has no such instruction, Mem.lean:222–255).
2. WALK (§5): each hart is driven ONE INSTRUCTION AT A TIME by THE walker `SailS0.wkX` over the model's cycle
   `riscvStepP Pr false` (SailExec.lean; compiled through `subst_cone%` and `Vtest.Model`'s `compile_cone%`), from
   `SProg.start`, against the image `SProg.img` (fetches) and a load-answer stream.  A step's labels are `LInstr`, the
   instances of the walk's templates (a read's answer bytes with timestamp 0), and the boundary's `LExFail` after an
   SC (Emit `bndStepP`): by `walk_run` (SailS0WalkRun.lean) every such stream IS a program-half run
   `progRun (PF.anyFab (pstepV2P Pr))` at every platform, with faithful fetches (every one: the walker tests Emit's
   exclusive-access guards, so a memory-level SC failure is included).  A walk failure (`none`), a trap, an
   `amocas` or a CMO STOPS the path (counted; a stop reachable by a consistent execution makes the test intractable).
   FENCE.TSO: `wkX` has no arm for Emit's parked half (`ebarPark`; plan class A6, optional), so a program with a
   FENCE.TSO is walked over `splitTso` (the cycle with `.barrier tso` replaced by `.barrier r_r; .barrier rw_w`),
   which yields exactly Emit's two labels, `barLabel tso` then the parked `LFence` emitted at the next step
   (`hstepP`'s parked arm).  Such tests are flagged `tso` in the output.  A walk is a function of the hart's choices so far
   (answers, SC outcomes): walks are cached on them (`walkC`), across answers and across the domain's rounds.
3. ENUMERATE (§4–§5): every load-like read (`LLoad`/`LExLoad`/`LAmoLd`) branches over the ANSWER DOMAIN: the initial
   bytes and every store value seen (byte-wise when stores overlap partially); every SC write over the SC OUTCOME
   `sc ∈ {true, false}`; the reservation platform is `Pr := fun _ => true` (with `Pr a = false` an SC only fails
   without a write: the same events as `sc = false`, a failed SC being one `scFail` with no dependency).  The domain is
   a fixpoint over rounds, stopped at convergence or after `N + 1` rounds, `N` the store-like instructions: a value of
   a consistent execution is written by a chain of at most `N` stores (data, address and control dependencies and
   rf only go forward in gmo, rules 9–12), so the last round's domain holds every value a consistent execution reads.
4. CHECK (§6): for every combination of per-hart complete paths, `Ref.execOf img Ls g` over the gmo candidates `g`
   of `Ref.lins` (the value-independent `Ref.staticOrd`) and THE reference's decidable check `Ref.refCoreB`
   (`refCoreB_sound`/`_complete`: `refCoreB X = true ↔ rvwmoRef X`).  The candidates are enumerated depth-first
   exactly as `lins` lists them; a prefix is cut when a load's bytes differ from what the load value axiom gives
   whatever the rest of gmo (`valOk`: the gmo-latest earlier store, or the po-latest po-earlier store not yet
   placed, which rule 1 puts later in gmo), so a cut candidate fails `refCoreB` (switch `nopr` disables the cut).
   Every surviving candidate is decided by `refCoreB` itself.  The verdict on the condition's body is herd's:
   `Never` (no consistent execution satisfies it), `Always` (all do, and one exists), `Sometimes`.  A hart with no
   complete path, or no consistent execution at all, makes the test INTRACTABLE (never a verdict).
5. COMPARE (driver output; aggregation and the U-base comparison by `notes/progress/U-G.md`'s script): with herd's
   verdict for the test.

`rows` mode: the SLitmus programs against their repository files (the same encoded words, registers and bytes, or
the deviation of plan Q14), each run under the file's condition (plan Q14: deviated programs against herd's verdict
for the original).

No `sorry`, no axiom, no `native_decide`, no `implemented_by` (nothing here is proved; nothing proved depends on it).
-/
import Weak.Prom.SLitmus
import Weak.Prom.RefStream
import Weak.Prom.SailS0WalkX
import Std.Data.HashMap

namespace Weak.Prom.SailOracle

open MachCSL LeanRV64D LeanRV64D.Functions
open Weak (Image)
open Weak.Prom Weak.Prom.SailS0 Weak.Prom.Prog
open PLabel

/-! ## 1. Text utilities (from U-base `LitmusParse`) -/

abbrev Str := List Char

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

def trimL (s : Str) : Str := ((s.dropWhile isWs).reverse.dropWhile isWs).reverse

def splitOnC (c : Char) : Str → List Str
  | [] => [[]]
  | x :: t => if x == c then [] :: splitOnC c t else
      match splitOnC c t with
      | [] => [[x]]
      | w :: ws => (x :: w) :: ws

def startsWithL (s p : Str) : Bool := s.take p.length == p

/-- Remove `(* … *)` comments. -/
def stripComments : Str → Str
  | '(' :: '*' :: t => skip t
  | c :: t => c :: stripComments t
  | [] => []
where
  skip : Str → Str
    | '*' :: ')' :: t => stripComments t
    | _ :: t => skip t
    | [] => []

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseNatL (base : Nat) (s : Str) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind (fun a => (hexVal c).bind (fun d => if d < base then some (a * base + d) else none)))
    (some 0)

/-- A (possibly negative, possibly hex) number. -/
def parseInt (s : Str) : Option Int :=
  match s with
  | '-' :: t => (parseNatS t).map (fun v => -(v : Int))
  | _ => (parseNatS s).map Int.ofNat
where
  parseNatS (s : Str) : Option Nat :=
    match s with
    | '0' :: 'x' :: t => parseNatL 16 t
    | '0' :: 'X' :: t => parseNatL 16 t
    | _ => parseNatL 10 s

def two64 : Nat := 2 ^ 64

/-- An integer as a 64-bit two's-complement natural. -/
def toU64 (v : Int) : Nat := (v % (two64 : Int)).toNat

/-! ## 2. Registers, locations, the init block -/

def abiNames : List (String × Nat) :=
  [("zero", 0), ("ra", 1), ("sp", 2), ("gp", 3), ("tp", 4), ("t0", 5), ("t1", 6), ("t2", 7), ("s0", 8), ("fp", 8),
   ("s1", 9), ("a0", 10), ("a1", 11), ("a2", 12), ("a3", 13), ("a4", 14), ("a5", 15), ("a6", 16), ("a7", 17),
   ("s2", 18), ("s3", 19), ("s4", 20), ("s5", 21), ("s6", 22), ("s7", 23), ("s8", 24), ("s9", 25), ("s10", 26),
   ("s11", 27), ("t3", 28), ("t4", 29), ("t5", 30), ("t6", 31)]

def parseReg (s : Str) : Option Nat :=
  match s with
  | 'x' :: t => (parseNatL 10 t).bind (fun n => if n < 32 then some n else none)
  | _ => (abiNames.find? (fun p => p.1.toList == s)).map (·.2)

/-- The catalogue's locations (SAsm §1); every other name at `0x80010000 + 0x1000·k` by first appearance. -/
def fixedLocs : List (Str × Nat) :=
  [(['x'], locX), (['y'], locY), (['z'], locZ), (['a'], locA), (['b'], locB), (['c'], locC), (['d'], locD)]

def extraBase : Nat := 0x80010000

/-- Parser state: the location table (name, address, width). -/
structure PS where
  locs : List (Str × Nat × Nat) := []
  extra : Nat := 0

def PS.addr (ps : PS) (n : Str) : PS × Nat :=
  match ps.locs.find? (fun l => l.1 == n) with
  | some l => (ps, l.2.1)
  | none =>
    match fixedLocs.find? (fun l => l.1 == n) with
    | some l => ({ ps with locs := ps.locs ++ [(n, l.2, 4)] }, l.2)
    | none =>
      let a := extraBase + 0x1000 * ps.extra
      ({ locs := ps.locs ++ [(n, a, 4)], extra := ps.extra + 1 }, a)

def PS.setWidth (ps : PS) (n : Str) (w : Nat) : PS :=
  let (ps, _) := ps.addr n
  { ps with locs := ps.locs.map (fun l => if l.1 == n then (l.1, l.2.1, w) else l) }

def PS.width (ps : PS) (n : Str) : Nat := ((ps.locs.find? (fun l => l.1 == n)).map (·.2.2)).getD 4

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- A value: a number, or a location name (its address). -/
def PS.value (ps : PS) (s : Str) : Option (PS × Int) :=
  match parseInt s with
  | some v => some (ps, v)
  | none => if s.head?.map isIdentStart == some true then some (let (p, a) := ps.addr s; (p, (a : Int))) else none

def typeWidth (t : Str) : Option Nat :=
  if t == "uint64_t".toList || t == "int64_t".toList then some 8
  else if t == "uint32_t".toList || t == "int32_t".toList || t == "int".toList then some 4
  else if t == "uint16_t".toList || t == "int16_t".toList || t == "short".toList then some 2
  else if t == "uint8_t".toList || t == "int8_t".toList || t == "char".toList then some 1
  else none

structure Init where
  regs : List (Nat × Nat × Int) := []
  mem : List (Nat × Nat × Int) := []

def splitWords (s : Str) : List Str := (splitOnC ' ' s).filter (fun w => !w.isEmpty)

/-- One init item (trimmed, no `;`). -/
def initItem (ps : PS) (ini : Init) (it : Str) : Except String (PS × Init) :=
  if it.isEmpty then .ok (ps, ini) else
  match splitWords it with
  | t :: rest =>
    match typeWidth t with
    | some w =>
      let body := rest.foldl (fun acc x => acc ++ x) []
      match splitOnC '=' body with
      | [lhs] => if lhs.contains ':' then .ok (ps, ini) else .ok (ps.setWidth lhs w, ini)
      | [lhs, rhs] =>
        if lhs.contains ':' then .ok (ps, ini) else
        let ps := ps.setWidth lhs w
        match ps.value rhs with
        | some (ps, v) => let (ps, a) := ps.addr lhs; .ok (ps, { ini with mem := ini.mem ++ [(a, w, v)] })
        | none => .error s!"bad init value {String.ofList rhs}"
      | _ => .error s!"bad declaration {String.ofList it}"
    | none =>
      let body := it.filter (fun c => !isWs c)
      match splitOnC '=' body with
      | [lhs, rhs] =>
        match splitOnC ':' lhs with
        | [p, reg] =>
          match parseNatL 10 p, parseReg reg, ps.value rhs with
          | some h, some rg, some (ps, v) => .ok (ps, { ini with regs := ini.regs ++ [(h, rg, v)] })
          | _, _, _ => .error s!"bad register init {String.ofList it}"
        | [loc] =>
          match ps.value rhs with
          | some (ps, v) =>
            let w := ps.width loc
            let (ps, a) := ps.addr loc
            .ok (ps, { ini with mem := ini.mem ++ [(a, w, v)] })
          | none => .error s!"bad init {String.ofList it}"
        | _ => .error s!"bad init {String.ofList it}"
      | _ => .error s!"bad init {String.ofList it}"
  | [] => .ok (ps, ini)

/-! ## 3. Instructions (the model's own, through `Asm`), the program table, the condition -/

/-- A parsed instruction cell: an assembler item, or a Zalasr access (no Sail form: out of the Sail scope). -/
inductive PI where
  | it (i : Asm.Item)
  | zalasr (s : String)

def PI.isMem : PI → Bool
  | .zalasr _ => true
  | .it (.ins (.LOAD _)) | .it (.ins (.STORE _)) | .it (.ins (.LOADRES _)) | .it (.ins (.STORECON _))
  | .it (.ins (.AMO _)) => true
  | _ => false

/-- A store-like instruction (a store, SC or AMO: the domain's round bound). -/
def PI.isStoreLike : PI → Bool
  | .it (.ins (.STORE _)) | .it (.ins (.STORECON _)) | .it (.ins (.AMO _)) => true
  | _ => false

def operands (s : Str) : List Str := (splitOnC ',' s).map trimL

/-- `off(reg)` or `(reg)`. -/
def parseMem (s : Str) : Option (Int × Nat) :=
  match splitOnC '(' s with
  | [off, rest] =>
    let reg := rest.takeWhile (· != ')')
    let o := if (trimL off).isEmpty then some 0 else parseInt (trimL off)
    match o, parseReg (trimL reg) with
    | some o, some r => some (o, r)
    | _, _ => none
  | _ => none

/-- A FENCE set, the model's 4-bit order `I O R W`. -/
def fenceBits (s : Str) : BitVec 4 :=
  BitVec.ofNat 4 ((if s.contains 'i' then 8 else 0) + (if s.contains 'o' then 4 else 0) +
    (if s.contains 'r' then 2 else 0) + (if s.contains 'w' then 1 else 0))

def lk {α : Type} (tbl : List (String × α)) (m : Str) : Option α := (tbl.find? (fun p => p.1.toList == m)).map (·.2)

def ropT : List (String × rop) :=
  [("add", .ADD), ("sub", .SUB), ("xor", .XOR), ("or", .OR), ("and", .AND), ("sll", .SLL), ("srl", .SRL),
   ("sra", .SRA), ("slt", .SLT), ("sltu", .SLTU)]
def iopT : List (String × iop) :=
  [("addi", .ADDI), ("xori", .XORI), ("ori", .ORI), ("andi", .ANDI), ("slti", .SLTI), ("sltiu", .SLTIU)]
def sopT : List (String × sop) := [("slli", .SLLI), ("srli", .SRLI), ("srai", .SRAI)]
def bopT : List (String × bop) :=
  [("beq", .BEQ), ("bne", .BNE), ("blt", .BLT), ("bge", .BGE), ("bltu", .BLTU), ("bgeu", .BGEU)]
def amoT : List (String × amoop) :=
  [("amoswap", .AMOSWAP), ("amoadd", .AMOADD), ("amoxor", .AMOXOR), ("amoand", .AMOAND), ("amoor", .AMOOR),
   ("amomin", .AMOMIN), ("amomax", .AMOMAX), ("amominu", .AMOMINU), ("amomaxu", .AMOMAXU)]
/-- Loads: width and `is_unsigned`. -/
def loadT : List (String × Nat × Bool) :=
  [("lb", (1, false)), ("lbu", (1, true)), ("lh", (2, false)), ("lhu", (2, true)), ("lw", (4, false)),
   ("lwu", (4, true)), ("ld", (8, false))]
def storeT : List (String × Nat) := [("sb", 1), ("sh", 2), ("sw", 4), ("sd", 8)]

def widthOf (w : Str) : Option Int := if w == ['w'] then some 4 else if w == ['d'] then some 8 else none

/-- Annotation suffixes `.aq`, `.rl`, `.aqrl`, `.aq.rl`. -/
def annots (sfx : List Str) : Option (Bool × Bool) :=
  sfx.foldl (fun acc x => acc.bind (fun (a, r) =>
    if x == "aq".toList then some (true, r) else if x == "rl".toList then some (a, true)
    else if x == "aqrl".toList then some (true, true) else none)) (some (false, false))

def fits12 (v : Int) : Bool := decide (-2048 ≤ v ∧ v < 2048)

/-- One instruction (a cell's text after its labels). -/
def parseInstr (ps : PS) (s : Str) : Except String (PS × PI) :=
  let s := trimL s
  let mnem := s.takeWhile (fun c => !isWs c)
  let ops := operands (trimL (s.drop mnem.length))
  let bad : Except String (PS × PI) := .error s!"unsupported: {String.ofList s}"
  let ok (i : instruction) : Except String (PS × PI) := .ok (ps, .it (.ins i))
  match splitOnC '.' mnem with
  | [m] =>
    if m == "nop".toList then ok Asm.nop else
    if m == "fence".toList then
      match ops with
      | [p, q] => ok (Asm.fence (fenceBits p) (fenceBits q))
      | _ => bad
    else if let some (w, u) := lk loadT m then
      match ops with
      | [rd, mem] => match parseReg rd, parseMem mem with
        | some rd, some (o, r1) => if fits12 o then ok (.LOAD (BitVec.ofInt 12 o, Asm.X r1, Asm.X rd, u, w)) else bad
        | _, _ => bad
      | _ => bad
    else if let some w := lk storeT m then
      match ops with
      | [rs2, mem] => match parseReg rs2, parseMem mem with
        | some rs2, some (o, r1) => if fits12 o then ok (.STORE (BitVec.ofInt 12 o, Asm.X rs2, Asm.X r1, w)) else bad
        | _, _ => bad
      | _ => bad
    else if let some op := lk ropT m then
      match ops.mapM parseReg with
      | some [rd, a, b] => ok (.RTYPE (Asm.X b, Asm.X a, Asm.X rd, op))
      | _ => bad
    else if let some op := lk iopT m then
      match ops with
      | [rd, a, imm] => match parseReg rd, parseReg a, parseInt imm with
        | some rd, some a, some v => if fits12 v then ok (.ITYPE (BitVec.ofInt 12 v, Asm.X a, Asm.X rd, op)) else bad
        | _, _, _ => bad
      | _ => bad
    else if let some op := lk sopT m then
      match ops with
      | [rd, a, imm] => match parseReg rd, parseReg a, parseNatL 10 imm with
        | some rd, some a, some v => if v < 64 then ok (.SHIFTIOP (BitVec.ofNat 6 v, Asm.X a, Asm.X rd, op)) else bad
        | _, _, _ => bad
      | _ => bad
    else if let some op := lk bopT m then
      match ops with
      | [a, b, l] => match parseReg a, parseReg b with
        | some a, some b => .ok (ps, .it (.br op a b (String.ofList l)))
        | _, _ => bad
      | _ => bad
    else if m == "li".toList then
      match ops with
      | [rd, v] => match parseReg rd, ps.value v with
        | some rd, some (ps, v) => .ok (ps, .it (.li rd v))
        | _, _ => bad
      | _ => bad
    else if m == "mv".toList then
      match ops.mapM parseReg with
      | some [rd, a] => ok (Asm.mv rd a)
      | _ => bad
    else if m == "beqz".toList || m == "bnez".toList then
      match ops with
      | [a, l] => match parseReg a with
        | some a => .ok (ps, .it (.br (if m == "beqz".toList then .BEQ else .BNE) a 0 (String.ofList l)))
        | none => bad
      | _ => bad
    else if m == "j".toList then
      match ops with
      | [l] => .ok (ps, .it (.jal 0 (String.ofList l)))
      | _ => bad
    else bad
  | m :: sfx =>
    if m == "fence".toList && sfx == ["tso".toList] then ok Asm.fenceTso else
    if m == "fence".toList && sfx == [['i']] then ok (.FENCEI (0#12, Asm.X 0, Asm.X 0)) else
    if (lk loadT m).isSome || (lk storeT m).isSome then
      -- Zalasr `l*.aq` / `s*.rl`: no Sail instruction
      match annots sfx with
      | some _ => .ok (ps, .zalasr (String.ofList mnem))
      | none => bad
    else
    match sfx with
    | w :: an =>
      match widthOf w, annots an with
      | some wd, some (aq, rl) =>
        if m == "lr".toList then
          match ops with
          | [rd, mem] => match parseReg rd, parseMem mem with
            | some rd, some (0, r1) => ok (Asm.lr wd rd r1 aq rl)
            | _, _ => bad
          | _ => bad
        else if m == "sc".toList then
          match ops with
          | [rd, rs2, mem] => match parseReg rd, parseReg rs2, parseMem mem with
            | some rd, some rs2, some (0, r1) => ok (Asm.sc wd rd rs2 r1 aq rl)
            | _, _, _ => bad
          | _ => bad
        else match lk amoT m with
          | some op =>
            match ops with
            | [rd, rs2, mem] => match parseReg rd, parseReg rs2, parseMem mem with
              | some rd, some rs2, some (0, r1) => ok (Asm.amo op wd rd rs2 r1 aq rl)
              | _, _, _ => bad
            | _ => bad
          | none => bad
      | _, _ => bad
    | [] => bad
  | [] => bad

/-- One cell: optional labels `L:`, then an optional instruction. -/
def parseCell (ps : PS) (c : Str) : Except String (PS × List Str × Option PI) :=
  let c := trimL c
  if c.isEmpty then .ok (ps, [], none) else
  match splitOnC ':' c with
  | [lab, rest] =>
    if (trimL lab).all (fun ch => ch.isAlphanum || ch == '_') && !(trimL lab).isEmpty then
      if (trimL rest).isEmpty then .ok (ps, [trimL lab], none) else
      match parseInstr ps rest with
      | .ok (ps, i) => .ok (ps, [trimL lab], some i)
      | .error e => .error e
    else .error s!"bad cell {String.ofList c}"
  | [_] => match parseInstr ps c with
    | .ok (ps, i) => .ok (ps, [], some i)
    | .error e => .error e
  | _ => .error s!"bad cell {String.ofList c}"

/-- A hart's items in order (labels first in their cell). -/
def hartItems (cells : List (List Str × Option PI)) : List PI :=
  cells.flatMap fun (ls, i) => ls.map (fun l => PI.it (.lbl (String.ofList l))) ++ i.toList

/-- The U-base parser's scope: a branch or jump to a label at or before it is out of scope ("backward branch"). -/
def backward (its : List PI) : Bool :=
  (its.foldl (fun (acc : List String × Bool) i =>
    match i with
    | .it (.lbl l) => (l :: acc.1, acc.2)
    | .it (.br _ _ _ l) | .it (.jal _ l) => (acc.1, acc.2 || acc.1.contains l)
    | _ => acc) ([], false)).2

/-- The condition (herd's body). -/
inductive OC where
  | tt
  | reg (h r v : Nat)
  | mem (a sz v : Nat)
  | and (p q : OC)
  | or (p q : OC)
  | not (p : OC)
  deriving Repr, Inhabited

/-- Evaluation: final registers `fr h r`, final bytes `fm x`. -/
def OC.eval (fr : Nat → Nat → Nat) (fm : Nat → Nat) : OC → Bool
  | .tt => true
  | .reg h r v => fr h r == v % two64
  | .mem a sz v => leVal ((List.range sz).map (fun k => fm (a + k))) == v % 2 ^ (8 * sz)
  | .and p q => p.eval fr fm && q.eval fr fm
  | .or p q => p.eval fr fm || q.eval fr fm
  | .not p => !p.eval fr fm

/-- Evaluation on the registers alone (`none`: it depends on the final memory). -/
def OC.eval3 (fr : Nat → Nat → Nat) : OC → Option Bool
  | .tt => some true
  | .reg h r v => some (fr h r == v % two64)
  | .mem .. => none
  | .and p q => match p.eval3 fr, q.eval3 fr with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or p q => match p.eval3 fr, q.eval3 fr with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .not p => (p.eval3 fr).map (!·)

inductive Tok where
  | lp | rp | andT | orT | notT | eq
  | word (s : Str)
  deriving BEq, Inhabited

def tokenizeF : Nat → Str → List Tok
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, '(' :: t => .lp :: tokenizeF n t
  | n + 1, ')' :: t => .rp :: tokenizeF n t
  | n + 1, '/' :: '\\' :: t => .andT :: tokenizeF n t
  | n + 1, '\\' :: '/' :: t => .orT :: tokenizeF n t
  | n + 1, '~' :: t => .notT :: tokenizeF n t
  | n + 1, '=' :: t => .eq :: tokenizeF n t
  | n + 1, c :: t =>
    if isWs c || c == '\n' then tokenizeF n t else
    let w := (c :: t).takeWhile (fun ch => !(isWs ch || ch == '\n' || ch == '(' || ch == ')' || ch == '=' ||
      ch == '/' || ch == '\\' || ch == '~'))
    if w.isEmpty then tokenizeF n t else
    let rest := (c :: t).drop w.length
    (if w == "not".toList then Tok.notT else Tok.word w) :: tokenizeF n rest

def tokenize (s : Str) : List Tok := tokenizeF (s.length + 1) s

/-- Fuel-bounded recursive descent; `/\` binds tighter than `\/`. -/
def parseOr (ps : PS) : Nat → List Tok → Option (OC × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match parseAnd ps n ts with
    | some (a, .orT :: rest) => (parseOr ps n rest).map (fun (b, r) => (.or a b, r))
    | r => r
where
  parseAnd (ps : PS) : Nat → List Tok → Option (OC × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match parseAtom ps n ts with
      | some (a, .andT :: rest) => (parseAnd ps n rest).map (fun (b, r) => (.and a b, r))
      | r => r
  parseAtom (ps : PS) : Nat → List Tok → Option (OC × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match ts with
      | .notT :: rest => (parseAtom ps n rest).map (fun (a, r) => (.not a, r))
      | .lp :: rest =>
        match parseOr ps n rest with
        | some (a, .rp :: r) => some (a, r)
        | _ => none
      | .word w :: rest =>
        if w == "true".toList then some (.tt, rest) else
        if w == "false".toList then some (.not .tt, rest) else
        match rest with
        | .eq :: .word v :: r =>
          match splitOnC ':' w with
          | [p, reg] =>
            match parseNatL 10 p, parseReg reg, ps.value v with
            | some h, some rg, some (_, vv) => some (.reg h rg (toU64 vv), r)
            | _, _, _ => none
          | [loc] =>
            match ps.value v with
            | some (_, vv) =>
              let (_, a) := ps.addr loc
              some (.mem a (ps.width loc) (toU64 vv), r)
            | none => none
          | _ => none
        | _ => none
      | _ => none

/-- A parsed test. -/
structure LT where
  name : String
  quant : String
  harts : List (List PI)
  regs : List (Nat × Nat × Int)
  mem : List (Nat × Nat × Int)
  cond : OC
  back : Bool

def lines (s : Str) : List Str := splitOnC '\n' s

def parseLitmus (src : String) : Except String LT := do
  let s := stripComments src.toList
  let ls := (lines s).map trimL
  let hdr := (ls.find? (fun l => !l.isEmpty)).getD []
  let name ← match splitWords hdr with
    | [arch, n] => if arch == "RISCV".toList then pure (String.ofList n) else throw "not RISCV"
    | _ => throw "bad header"
  let body := s.dropWhile (· != '{')
  if body.isEmpty then throw "no init block"
  let initTxt := (body.drop 1).takeWhile (· != '}')
  let after := (body.drop 1).dropWhile (· != '}') |>.drop 1
  let items := (splitOnC ';' (initTxt.map (fun c => if c == '\n' then ';' else c))).map trimL
  let (ps, ini) ← items.foldlM (fun (acc : PS × Init) it => initItem acc.1 acc.2 it) ({}, {})
  let als := (lines after).map trimL
  let isQ := fun (l : Str) => startsWithL l "exists".toList || startsWithL l "~exists".toList ||
    startsWithL l "forall".toList
  let progL := (als.takeWhile (fun l => !isQ l)).filter (fun l => !l.isEmpty && !startsWithL l "locations".toList)
  let condL := als.dropWhile (fun l => !isQ l)
  let condTxt := trimL (condL.foldl (fun a l => a ++ [' '] ++ l) [])
  let (quant, condBody) :=
    if startsWithL condTxt "~exists".toList then ("~exists", condTxt.drop 7)
    else if startsWithL condTxt "exists".toList then ("exists", condTxt.drop 6)
    else ("forall", condTxt.drop 6)
  let rows := progL.map (fun l => (splitOnC '|' (l.filter (· != ';'))).map trimL)
  let nthreads := match rows.head? with | some h => h.length | none => 0
  if nthreads == 0 then throw "no program"
  let (ps, cells) ← (rows.drop 1).foldlM (fun (acc : PS × List (List (List Str × Option PI))) row => do
      let (ps, cs) := acc
      let mut ps := ps
      let mut out : List (List Str × Option PI) := []
      for c in row do
        let (ps', labs, i) ← parseCell ps c
        ps := ps'
        out := out ++ [(labs, i)]
      pure (ps, cs ++ [out])) (ps, [])
  let harts := (List.range nthreads).map (fun t => hartItems (cells.map (fun row => (row[t]?).getD ([], none))))
  let cond ← match parseOr ps 1000 (tokenize condBody) with
    | some (c, []) => pure c
    | _ => throw s!"bad condition {String.ofList condBody}"
  pure { name, quant, harts, regs := ini.regs, mem := ini.mem, cond, back := harts.any backward }

/-- The test's program (THE assembler; `none` items are impossible here: Zalasr is filtered before). -/
def LT.prog (t : LT) : Except String SProg := do
  let harts ← t.harts.mapM fun its => Asm.assemble (its.filterMap fun | .it i => some i | .zalasr _ => none)
  let regs := (List.range t.harts.length).map fun h =>
    (t.regs.filter (·.1 == h)).map fun (_, r, v) => (BitVec.ofNat 5 r, BitVec.ofInt 64 v)
  let mem := t.mem.flatMap fun (a, w, v) =>
    (List.range w).map fun k => (a + k, BitVec.ofNat 8 (toU64 v >>> (8 * k)))
  pure { harts, regs, mem }

/-! ## 4. The image, the answer domain -/

/-- The image as a table (`SProg.img` re-encodes the hart's code at every byte); checked equal to `SProg.img` on
every text and data byte, and outside both (`img 0`). -/
def fastImg (P : SProg) : Image :=
  let m : Std.HashMap Int (BitVec 8) := P.mem.foldl (fun m (a, b) => if m.contains a then m else m.insert a b) {}
  let m := (List.range P.harts.length).foldl (fun m h =>
    ((P.words h).zipIdx).foldl (fun m (w, k) =>
      (List.range 4).foldl (fun m j => m.insert ((codeBase h + 4 * k + j : Nat) : Int) (w.extractLsb' (8 * j) 8)) m)
      m) m
  fun a => some (m.getD a 0)

def imgOk (P : SProg) (F : Image) : Bool :=
  let txt := (List.range P.harts.length).flatMap fun h =>
    (List.range (4 * (P.code h).length)).map fun o => ((codeBase h + o : Nat) : Int)
  (0 :: txt ++ P.mem.map (fun p => (p.1 : Int))).all fun a => F a == P.img a

/-- The initial byte as the reference reads it (`Ref.execOf`'s initial memory). -/
def imgN (F : Image) (x : Nat) : Nat := ((F (x : Int)).map BitVec.toNat).getD 0

def product : List (List Nat) → List (List Nat)
  | [] => [[]]
  | c :: cs => c.flatMap fun v => (product cs).map (v :: ·)

/-- THE ANSWER DOMAIN of an `n`-byte read at `a`: the initial bytes and the bytes of every store seen (`S`: base and
bytes); byte-wise when some store overlaps the read without matching it. -/
def candsOf (F : Image) (S : List (Nat × List Nat)) (a n : Nat) : List (List Nat) :=
  let init := (List.range n).map fun k => imgN F (a + k)
  let touch := S.filter fun s => decide (s.1 < a + n ∧ a < s.1 + s.2.length)
  if touch.all (fun s => s.1 == a && s.2.length == n) then (init :: touch.map (·.2)).eraseDups
  else product ((List.range n).map fun k =>
    let x := a + k
    (imgN F x :: (touch.filter (fun s => decide (s.1 ≤ x ∧ x < s.1 + s.2.length))).map
      (fun s => s.2.getD (x - s.1) 0)).eraseDups)

def storeOf? : PLabel → Option (Nat × List Nat)
  | .LStore _ _ b d _ _ => some (b.toNat, d.map BitVec.toNat)
  | .LExStore _ _ b d _ _ => some (b.toNat, d.map BitVec.toNat)
  | .LAmoSt _ b d _ _ => some (b.toNat, d.map BitVec.toNat)
  | _ => none

/-! ## 5. THE WALK, one instruction at a time -/

/-- FENCE.TSO's two halves as two barriers: Emit's node step emits `barLabel tso` (`LFence r r`, `ebarNow`) and parks
`ebarPark tso` (`rw,w`) in `fn`, which `hstepP`'s parked arm emits as `LFence` at the very next step; `wkX` has no
arm for a parked half (plan class A6, optional), so a FENCE.TSO program is walked over this rewriting of the cycle,
which gives exactly those two labels in that order (`r_r`, `rw_w`: `ebarNow` = `ebarNow tso`, `ebarPark tso`). -/
def splitTso {X : Type} : SailM X → SailM X
  | .pure x => .pure x
  | .impure (.ok (.barrier .Barrier_RISCV_tso)) k =>
    .impure (.ok (.barrier .Barrier_RISCV_r_r)) fun _ =>
      .impure (.ok (.barrier .Barrier_RISCV_rw_w)) fun _ => splitTso (k ())
  | .impure e k => .impure e fun r => splitTso (k r)

/-- One cycle of the model at platform `Pr` (no clock tick: it writes only the timer registers 41/49, `tickTm`), walked
by THE walker from a boundary (`tso`: over `splitTso`, for a program with a FENCE.TSO). -/
def walk1 (F : Image) (Pr : BitVec 64 → Bool) (tso : Bool) (la : LAns) (sc : Bool) (rs : RegFile) :
    Option (XRes Unit) :=
  wkX F la sc rs ixNone [] (if tso then splitTso (riscvStepP Pr false) else riscvStepP Pr false)

/-- The answer stream: every read answered with `bs`. -/
def laOf (bs : List Nat) : LAns := fun _ j => BitVec.ofNat 8 (bs.getD j 0)

/-- A template's instance: a read's answers are the bytes of its word, timestamp 0 (`Tm.ok`). -/
def tmLab : Tm → PLabel
  | .lab l => l
  | .rd n w mk => mk ((List.range n).map fun j => (0, nthByte w j))

/-- A load-like read: base and width (fetches excluded). -/
def readOf? : PLabel → Option (Int × Nat)
  | .LLoad _ _ b tvs _ => some (b, tvs.length)
  | .LExLoad _ _ b tvs _ => some (b, tvs.length)
  | .LAmoLd _ b tvs _ => some (b, tvs.length)
  | _ => none

def isExW : PLabel → Bool
  | .LExStore .. | .LExFail => true
  | _ => false

/-- A hart path: its labels, its final register file, its events, and why it stopped (`none`: it reached `j .`). -/
structure HP where
  labs : Array PLabel
  rs : RegFile
  stop : Option String
  evs : List Ref.Ev := []

structure HCtx where
  F : Image
  Pr : BitVec 64 → Bool
  tso : Bool
  lo : Nat
  endPC : Nat
  cands : Nat → Nat → List (List Nat)

/-- A walk's key: the hart's choices so far (answer bytes without trailing zeros, SC outcome), newest first.  The
walk from the start is deterministic given them, so a cached walk is reused across answers (the discovery walk is
the all-zero answer's) and across the domain's rounds. -/
abbrev WKey := List (List Nat × Bool)

abbrev WCache := Std.HashMap WKey (Option (XRes Unit))

/-- Trailing zero bytes are `laOf`'s default answer. -/
def normAns (v : List Nat) : List Nat := (v.reverse.dropWhile (· == 0)).reverse

/-- THE WALK of one instruction, cached. -/
def walkC (c : HCtx) (key : WKey) (v : List Nat) (sc : Bool) (rs : RegFile) : StateM WCache (Option (XRes Unit)) := do
  let k := (normAns v, sc) :: key
  match (← get)[k]? with
  | some r => pure r
  | none =>
    let r := walk1 c.F c.Pr c.tso (laOf v) sc rs
    modify (·.insert k r)
    pure r

/-- Every path of a hart from `rs` (fuel: instructions left; `key`: the choices that led here). -/
partial def explore (c : HCtx) (fuel : Nat) (rs : RegFile) (acc : Array PLabel) (key : WKey) :
    StateM WCache (List HP) := do
  let pc := (rs .PC : BitVec 64).toNat
  if pc == c.endPC then return [⟨acc, rs, none, []⟩]
  if fuel == 0 then return [⟨acc, rs, some "fuel", []⟩]
  if pc < c.lo || pc > c.endPC || pc % 4 != 0 then return [⟨acc, rs, some "pc", []⟩]
  match ← walkC c key [] true rs with
  | none => return [⟨acc, rs, some "walk", []⟩]
  | some (_, tms0, _) =>
    let ls0 := tms0.map tmLab
    let reads := ls0.filterMap readOf?
    if reads.length > 1 then return [⟨acc, rs, some "multi-read", []⟩]
    let ans : List (List Nat) := match reads with
      | [] => [[]]
      | (b, n) :: _ => c.cands b.toNat n
    let scs := if ls0.any isExW then [true, false] else [true]
    let mut out : List HP := []
    for v in ans do
      for sc in scs do
        match ← walkC c key v sc rs with
        | none => out := out ++ [⟨acc, rs, some "walk", []⟩]
        | some (_, tms, g, ix, _) =>
          if ix.trapped then out := out ++ [⟨acc, rs, some "trap", []⟩]
          else if isAmocas ix.bits || (cboKind ix.bits).isSome then out := out ++ [⟨acc, rs, some "amocas/cmo", []⟩]
          else
            let fin : List PLabel := if isSC ix.bits && !ix.trapped && !ix.scEnd then [LExFail] else []
            out := out ++ (← explore c (fuel - 1) g ((acc.push LInstr).append (tms.map tmLab ++ fin).toArray)
              ((normAns v, sc) :: key))
    return out

/-! ## 6. THE CHECK: `execOf` over the `lins` candidates, decided by `refCoreB` -/

/-- `Ref.execOf img Ls g` with the events precomputed (`evs = Ls.map evsOf`; `execOf_evs` below). -/
def execE (F : Image) (evs : List (List Ref.Ev)) (g : List Ref.EvId) : Ref.Exec := ⟨imgN F, [], evs, g⟩

theorem execOf_evs (F : Image) (Ls : List (List PLabel)) (g : List Ref.EvId) :
    execE F (Ls.map Ref.evsOf) g = Ref.execOf F Ls g := rfl

/-- A memory event, flattened. -/
structure EI where
  h : Nat
  i : Nat
  ld : Bool
  st : Bool
  pa : Nat
  sz : Nat
  rdat : List Nat
  wdat : List Nat
  deriving Inhabited

def touchesE (e : EI) (x : Nat) : Bool := decide (e.pa ≤ x ∧ x < e.pa + e.sz)
def wbE (e : EI) (x : Nat) : Nat := e.wdat.getD (x - e.pa) 0

/-- The memory events (`Ref.memOps` order). -/
def eventsOf (evs : List (List Ref.Ev)) : Array EI :=
  ((evs.zipIdx).flatMap fun (l, h) => (l.zipIdx).filterMap fun (e, i) =>
    if e.sk.kind.isMem then some ⟨h, i, e.sk.kind.isLoad, e.sk.kind.isStore, e.pa, e.sk.sz, e.rdat, e.wdat⟩
    else none).toArray

/-- Every load byte is an initial byte or a byte some store of another hart, or an earlier store of its own, writes. -/
def preOk (E : Array EI) (img : Nat → Nat) : Bool :=
  E.all fun e => !e.ld || (List.range e.sz).all fun k =>
    let x := e.pa + k
    let want := e.rdat.getD k 0
    img x == want || E.any (fun w => w.st && touchesE w x && wbE w x == want && (w.h != e.h || w.i < e.i))

/-- THE CUT: placing load `e` after the prefix `pref`, each byte must be the load value axiom's, whatever the rest of
gmo: the po-latest po-earlier store of its hart not yet placed (it will be gmo-later than the prefix, and rule 1 orders
those stores by po), else the prefix's gmo-latest store, else the initial byte. -/
def valOk (E : Array EI) (img : Nat → Nat) (placed : Array Bool) (pref : Array Nat) (e : EI) : Bool :=
  (List.range e.sz).all fun k =>
    let x := e.pa + k
    let want := e.rdat.getD k 0
    let upo := (List.range E.size).foldl (fun (acc : Option Nat) j =>
      let w := E[j]!
      if w.st && w.h == e.h && w.i < e.i && !placed[j]! && touchesE w x then
        match acc with
        | some j' => if E[j']!.i < w.i then some j else acc
        | none => some j
      else acc) none
    match upo with
    | some j => wbE E[j]! x == want
    | none =>
      match pref.toList.reverse.find? (fun j => E[j]!.st && touchesE E[j]! x) with
      | some j => wbE E[j]! x == want
      | none => img x == want

structure DSt where
  nodes : Nat := 0
  fT : Bool := false
  fF : Bool := false
  stop : Bool := false
  over : Bool := false
  cons : Nat := 0

structure DCtx where
  E : Array EI
  ids : Array Ref.EvId
  rel : Array (Array Bool)
  img : Nat → Nat
  budget : Nat
  /-- A complete candidate: `none` if `refCoreB` rejects it, else the condition's value on it. -/
  final : List Ref.EvId → Option Bool
  r3 : Option Bool
  prune : Bool

/-- The candidates of `Ref.lins rel` in its order (an element is placed when no unplaced element must precede it),
depth first, with THE CUT. -/
partial def dfs (c : DCtx) (placed : Array Bool) (pref : Array Nat) (st : DSt) : DSt :=
  if st.stop || st.over then st else
  let n := c.E.size
  if pref.size == n then
    match c.final (pref.toList.map (c.ids[·]!)) with
    | none => st
    | some o =>
      let st := { st with cons := st.cons + 1 }
      let st := if o then { st with fT := true } else { st with fF := true }
      if c.r3.isSome || (st.fT && st.fF) then { st with stop := true } else st
  else
    (List.range n).foldl (fun st j =>
      if st.stop || st.over || placed[j]! then st else
      if (List.range n).any (fun a => !placed[a]! && c.rel[a]![j]!) then st else
      let st := { st with nodes := st.nodes + 1 }
      if st.nodes > c.budget then { st with over := true } else
      let e := c.E[j]!
      if c.prune && e.ld && !valOk c.E c.img placed pref e then st else
      dfs c (placed.set! j true) (pref.push j) st) st

/-- Search one combination of hart paths. -/
def searchCombo (F : Image) (cond : OC) (ps : List HP) (prune : Bool) (budget : Nat) (st : DSt) : DSt :=
  let evs := ps.map (·.evs)
  let fr := fun h r => ((ps[h]?.map fun p => (uxaXget p.rs (BitVec.ofNat 5 r)).toNat).getD 0)
  let r3 := cond.eval3 fr
  let need := match r3 with
    | some true => !st.fT
    | some false => !st.fF
    | none => !(st.fT && st.fF)
  if !need then st else
  let E := eventsOf evs
  if !preOk E (imgN F) then st else
  let X0 := execE F evs []
  let ids : Array Ref.EvId := E.map fun e => (e.h, e.i)
  let rel := ids.map fun a => ids.map fun b => Ref.staticOrd X0.ids X0.sk (Ref.isIo X0) a b
  let final := fun g =>
    let X := execE F evs g
    if Ref.refCoreB X then some (cond.eval fr (Ref.finalByte X)) else none
  let ctx : DCtx := ⟨E, ids, rel, imgN F, budget, final, r3, prune⟩
  let st' := dfs ctx (Array.replicate E.size false) #[] { st with stop := false }
  { st' with stop := false }

/-- All combinations of one path per hart (stop when both outcomes are found or the budget is spent). -/
partial def combos (F : Image) (cond : OC) (prune : Bool) (budget : Nat) :
    List (List HP) → List HP → DSt → DSt
  | [], chosen, st => searchCombo F cond chosen.reverse prune budget st
  | ps :: rest, chosen, st =>
    ps.foldl (fun st p => if st.over || (st.fT && st.fF) then st else combos F cond prune budget rest (p :: chosen) st)
      st

/-- Is a stopped prefix reached by a consistent execution (with complete paths of the other harts)? -/
partial def reachable (F : Image) (budget : Nat) : List (List HP) → List HP → DSt → DSt
  | [], chosen, st => searchCombo F .tt chosen.reverse true budget st
  | ps :: rest, chosen, st =>
    ps.foldl (fun st p => if st.over || st.fT then st else reachable F budget rest (p :: chosen) st) st

/-! ## 7. One test -/

inductive Vd where
  | never | sometimes | always | noexec
  deriving BEq

def Vd.str : Vd → String
  | .never => "Never" | .sometimes => "Sometimes" | .always => "Always" | .noexec => "NoExec"

structure TRes where
  vd : Option Vd
  why : String := ""
  info : String := ""

/-- Drive one program: the domain rounds, the hart paths, the check. -/
def runProg (P : SProg) (cond : OC) (nStore : Nat) (prune : Bool) (budget maxPaths : Nat) (walkOnly := false) :
    TRes := Id.run do
  let tso := P.harts.any (·.any fun | .FENCE_TSO _ => true | _ => false)
  let F := fastImg P
  if !imgOk P F then return { vd := none, why := "image" }
  let starts := P.start.map (·.rs)
  let Pr : BitVec 64 → Bool := fun _ => true
  let hp (S : List (Nat × List Nat)) (cs : List WCache) : List (List HP) × List WCache :=
    ((starts.zipIdx).zip cs).map (fun ((rs, h), w) =>
      let c : HCtx := ⟨F, Pr, tso, codeBase h, P.endPC h, candsOf F S⟩
      (explore c ((P.prog h).length + 1) rs #[] []).run w) |>.unzip
  let mut S : List (Nat × List Nat) := []
  let (paths0, cs0) := hp S (starts.map fun _ => {})
  let mut paths := paths0
  let mut caches := cs0
  let mut rounds := 1
  let mut conv := false
  for _ in List.range (nStore + 1) do
    if paths.any (·.length > maxPaths) then break
    let S' := (S ++ paths.flatMap (·.flatMap fun p => p.labs.toList.filterMap storeOf?)).eraseDups
    if S'.length == S.length then
      conv := true
      break
    if rounds > nStore then break
    S := S'
    let (p', c') := hp S caches
    paths := p'
    caches := c'
    rounds := rounds + 1
  let nP := paths.map (·.length)
  if paths.any (·.length > maxPaths) then
    return { vd := none, why := "paths", info := s!"paths={nP}" }
  let pathsE := paths.map (·.map fun p => { p with evs := Ref.evsOf p.labs.toList })
  let done := pathsE.map (·.filter (·.stop.isNone))
  let stopped := pathsE.map (·.filter (·.stop.isSome))
  if walkOnly then return { vd := none, why := "walkonly", info := s!"paths={nP} rounds={rounds} labels={
    (pathsE.flatten.map (·.labs.size)).sum}" }
  let why0 := (stopped.flatten.map (·.stop.getD "")).eraseDups
  if done.any (·.isEmpty) then
    return { vd := none, why := s!"no-complete-path{why0}", info := s!"paths={nP} rounds={rounds}" }
  let st := combos F cond prune budget done [] {}
  let info := s!"paths={nP} rounds={rounds} conv={conv} dom={S.length} nodes={st.nodes} cons={st.cons}"
  if st.over then return { vd := none, why := "budget", info }
  if st.cons == 0 then return { vd := none, why := "no-consistent-execution", info }
  -- stops: each stopped prefix must be unreachable by a consistent execution
  let mut why := ""
  let mut nStop := 0
  for h in List.range pathsE.length do
    for p in stopped.getD h [] do
      nStop := nStop + 1
      let others := (done.zipIdx).map fun (d, k) => if k == h then [p] else d
      let r := reachable F budget others [] {}
      if r.over then why := "budget(stop)"
      else if r.fT then why := s!"stop-reachable({p.stop.getD ""})"
  let info := info ++ s!" stops={nStop}"
  if why != "" then return { vd := none, why, info }
  let vd := if st.fT && st.fF then Vd.sometimes else if st.fT then .always else if st.fF then .never else .noexec
  return { vd := some vd, info }

/-! ## 8. The driver -/

def Vd.ofHerd (s : String) : Option Vd :=
  if s == "Never" then some .never else if s == "Sometimes" then some .sometimes
  else if s == "Always" then some .always else none

partial def walkDir (dir : System.FilePath) : IO (List System.FilePath) := do
  let mut out := []
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← walkDir e.path)
    else if e.path.extension == some "litmus" then out := out ++ [e.path]
  return out

def argVal (args : List String) (key : String) (d : String) : String :=
  match args.find? (·.startsWith (key ++ "=")) with
  | some a => String.ofList (a.toList.drop (key.length + 1))
  | none => d

/-- The catalogue rows against their repository files (plan Q14). -/
def rowFiles : List (String × SProg) :=
  [("BASIC_2_THREAD/LB.litmus", Lit.lb), ("BASIC_2_THREAD/MP.litmus", Lit.mp), ("BASIC_2_THREAD/SB.litmus", Lit.sb),
   ("BASIC_2_THREAD/LB+datas.litmus", Lit.lbDatas), ("BASIC_2_THREAD/LB+ctrls.litmus", Lit.lbCtrls),
   ("SAFE/MP+fence.w.w+fence.r.rw.litmus", Lit.mpFF), ("SAFE/MP+fence.w.w+addr.litmus", Lit.mpFAddr),
   ("BASIC_2_THREAD/SB+fence.rw.rws.litmus", Lit.sbFF),
   ("SAFE/2+2W+fence.w.ws.litmus", Lit.w22F), ("CO/CoWW.litmus", Lit.coWW), ("CO/CoWR0.litmus", Lit.coWR0),
   ("HAND/CoWR.litmus", Lit.coWR), ("CO/CoRW1.litmus", Lit.coRW1), ("CO/CoRW2.litmus", Lit.coRW2),
   ("CO/CoRR.litmus", Lit.coRR), ("SAFE/ISA2+fence.rw.rws.litmus", Lit.isa2F),
   ("SAFE/WRC+fence.rw.rws.litmus", Lit.wrcF), ("SAFE/IRIW+fence.r.rws.litmus", Lit.iriwF)]

/-- The deviated rows (plan Q14): addrpo under its forbidden outcome `ob 0 0 1 ∧ ob 1 0 locZ` (as final registers
`0:a0 = 1 ∧ 1:a1 = locZ`), mpPtr under `true` (every run; a stop reachable by a consistent execution is reported). -/
def handRows : List (String × SProg × OC × Nat) :=
  [("addrpo(0:a0=1/\\1:a1=z)", Lit.addrpo, .and (.reg 0 10 1) (.reg 1 11 locZ), 2),
   ("mpPtr(true)", Lit.mpPtr, .tt, 1)]

def wordsOf (P : SProg) : List (List (Option (BitVec 32))) := (List.range P.harts.length).map fun h => (P.code h).map enc

def regsN (P : SProg) : List (List (Nat × Nat)) :=
  P.regs.map fun l => ((l.map fun (r, v) => (r.toNat, v.toNat)).filter (·.2 != 0)).mergeSort (fun a b => a.1 ≤ b.1)

def memN (P : SProg) : List (Nat × Nat) :=
  ((P.mem.map fun (a, b) => (a, b.toNat)).filter (·.2 != 0)).mergeSort (fun a b => a.1 ≤ b.1)

/-- One output line, flushed (shard outputs are read while a run is in progress). -/
def out (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let repo : System.FilePath := args.headD "."
  let herdF := args.getD 1 ""
  let shard := (args.getD 2 "0").toNat!
  let nsh := (args.getD 3 "1").toNat!
  let cap := (argVal args "cap" "8").toNat!
  let only := argVal args "only" ""
  let prune := !args.contains "nopr"
  let walkOnly := args.contains "walkonly"
  let budget := (argVal args "budget" "20000000").toNat!
  let maxPaths := (argVal args "paths" "20000").toNat!
  let logs ← IO.FS.readFile herdF
  let obs : Std.HashMap String String := (logs.splitOn "\n").foldl (fun m l =>
    match l.splitOn " " with
    | "Observation" :: n :: v :: _ => m.insert n v
    | _ => m) {}
  out s!"herd observations: {obs.size}; shard {shard}/{nsh}; cap {cap}; prune {prune}; budget {budget}"
  if args.contains "rows" then
    for (f, R) in rowFiles do
      match parseLitmus (← IO.FS.readFile (repo / "tests" / "non-mixed-size" / f)) with
      | .error e => out s!"ROW {f}: parse {e}"
      | .ok lt =>
        match lt.prog with
        | .error e => out s!"ROW {f}: assemble {e}"
        | .ok P =>
          let same := wordsOf P == wordsOf R && regsN P == regsN R && memN P == memN R
          let ns := (lt.harts.foldl (fun a h => a + (h.filter (·.isStoreLike)).length) 0)
          let r1 := runProg P lt.cond ns prune budget maxPaths
          let r2 := runProg R lt.cond ns prune budget maxPaths
          let hv := (obs.get? lt.name).getD "none"
          out s!"ROW {f} {lt.name} same={same} file={(r1.vd.map Vd.str).getD r1.why} row={(r2.vd.map Vd.str).getD r2.why} herd={hv} [{r2.info}]"
    -- the two deviated rows of plan Q14 (manual tests, no herd verdict): addrpo's forbidden outcome, mpPtr's runs
    for (nm, R, c, ns) in handRows do
      let r := runProg R c ns prune budget maxPaths
      out s!"ROW {nm} row={(r.vd.map Vd.str).getD r.why} [{r.info}]"
    return 0
  let files ← walkDir (repo / "tests" / "non-mixed-size")
  let files := (files.mergeSort (fun a b => a.toString ≤ b.toString)).zipIdx
  let files := files.filter fun (f, k) => k % nsh == shard && (only == "" || (f.toString.splitOn only).length > 1)
  let mut cnt : Std.HashMap String Nat := {}
  for (f, _) in files do
    let rel := String.ofList (f.toString.toList.drop ((repo / "tests" / "non-mixed-size").toString.length + 1))
    let bump := fun (m : Std.HashMap String Nat) (k : String) => m.insert k ((m.getD k 0) + 1)
    match parseLitmus (← IO.FS.readFile f) with
    | .error e =>
      cnt := bump cnt "parse"
      out s!"SCOPE parse {rel}: {e}"
    | .ok lt =>
      let nMem := lt.harts.foldl (fun a h => a + (h.filter (·.isMem)).length) 0
      if lt.back then
        cnt := bump cnt "parse"
        out s!"SCOPE parse {rel}: backward branch"
      else if nMem > cap then
        cnt := bump cnt "cap"
        out s!"SCOPE cap {rel}: {nMem} memory instructions > {cap}"
      else if lt.harts.any (·.any fun | .zalasr _ => true | _ => false) then
        cnt := bump cnt "zalasr"
        out s!"SCOPE zalasr {rel}"
      else
        match lt.prog with
        | .error e =>
          cnt := bump cnt "asm"
          out s!"SCOPE asm {rel}: {e}"
        | .ok P =>
          if P.harts.length > NCPU || !(List.range P.harts.length).all (fun h => (P.code h).all fun i => (enc i).isSome)
          then
            cnt := bump cnt "wf"
            out s!"SCOPE wf {rel}: unencodable or more than {NCPU} harts"
          else
            if args.contains "prof" then
              let a0 ← IO.monoMsNow
              let F ← IO.lazyPure fun _ => fastImg P
              let ok ← IO.lazyPure fun _ => imgOk P F
              let a1 ← IO.monoMsNow
              let st ← IO.lazyPure fun _ => P.start.map (·.rs)
              let a2 ← IO.monoMsNow
              let n ← IO.lazyPure fun _ => (st.map fun rs =>
                (walk1 F (fun _ => true) false (laOf []) true rs).isSome).length
              let a3 ← IO.monoMsNow
              let tr ← IO.lazyPure fun _ => (P.harts.map fun l => l.map fun i => (enc i).isSome).length
              let a4 ← IO.monoMsNow
              out s!"PROF {rel} img={a1 - a0}({ok}) start={a2 - a1} walk1x{n}={a3 - a2} enc={a4 - a3}+{tr}"
            let t0 ← IO.monoMsNow
            let nStore := lt.harts.foldl (fun a h => a + (h.filter (·.isStoreLike)).length) 0
            let r ← IO.lazyPure fun _ => runProg P lt.cond nStore prune budget maxPaths walkOnly
            let t1 ← IO.monoMsNow
            let hv := obs.get? lt.name
            let fi := (if lt.harts.any (·.any fun | .it (.ins (.FENCEI _)) => true | _ => false) then " fencei" else "") ++
              (if lt.harts.any (·.any fun | .it (.ins (.FENCE_TSO _)) => true | _ => false) then " tso" else "")
            match r.vd with
            | none =>
              cnt := bump cnt "intractable"
              out s!"INTRACTABLE {rel} {lt.name} {r.why} herd={hv.getD "none"} {r.info} ms={t1 - t0}{fi}"
            | some v =>
              cnt := bump cnt "run"
              let cmp := match hv.bind Vd.ofHerd with
                | none => "noherd"
                | some hv' => if hv' == v then "eq" else "DIFF"
              cnt := bump cnt cmp
              out s!"RES {rel} {lt.name} {v.str} herd={hv.getD "none"} {cmp} {r.info} ms={t1 - t0}{fi}"
  out s!"SUMMARY files={files.length} {cnt.toList.mergeSort (fun a b => a.1 ≤ b.1)}"
  return 0

end Weak.Prom.SailOracle

def main (args : List String) : IO UInt32 := Weak.Prom.SailOracle.main args
