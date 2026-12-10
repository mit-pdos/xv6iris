/-
Weak/Litmus: **THE ALLOWED-VERDICT ORACLE**.  A DRIVER, not a proof module: it is not imported by `Weak.lean` and is
listed in `tools/ci/lint_allow.txt`.
Its verdicts are DIFFERENTIAL EVIDENCE, NOT THEOREMS.  Run it as

  `lake env lean --run Weak/Litmus/Runner.lean <repo> <herd.logs> <shard> <shards> [cap=8] [only=<substr>]
     [nopr] [rows | ledger] [bytewise] [seed] [budget=<n>] [paths=<n>] [walkonly] [prof] [xlog=<log>]`

where `<repo>` is a checkout of `litmus-tests-riscv` (`08728edc`; kept OUT of the committed tree) and `<herd.logs>`
a herd log (`Observation <name> <Never|Sometimes|Always>` lines).

## The pipeline (one construct per step, nothing else)

1. PARSE (§1–§3): a herd `.litmus` file into the model's own instructions through
   THE label resolver `Program.Asm.assemble` (Program/Asm.lean), then THE program `Program.Program` (locations at the RAM addresses
   `locX` … `locD`, others at `0x80010000 + 0x1000·k`; initial GPRs and bytes as declared).  Scope selection as
   `notes/progress/S0P3.md:14-17` (no backward branch, then at most `cap` memory instructions, then no Zalasr
   `l*.aq`/`s*.rl`: the model has no such instruction, Mem.lean:222–255).
2. WALK (§5): each hart is driven ONE INSTRUCTION AT A TIME by THE walker `Walk.walk` over the model's cycle
   `riscvStepP Pr false` (Emit/Model.lean; compiled through `subst_cone%` and `Vtest.Model`'s `compile_cone%`), from
   `Program.start`, against the image `Program.img` (fetches) and a load-answer stream.  A step's labels are `LInstr`, the
   instances of the walk's templates (a read's answer bytes with timestamp 0), and the boundary's `LExFail` after an
   SC (Emit `boundaryStep`): by `walk_run` (Walk/Run.lean) every such stream IS a program-half run
   `progRun (PromiseMach.anyFab (step Pr))` at every platform, with faithful fetches (every one: the walker tests Emit's
   exclusive-access guards, so a memory-level SC failure is included).  A walk failure (`none`), a trap, an
   `amocas` or a CMO STOPS the path (counted; a stop reachable by a consistent execution makes the test intractable).
   FENCE.TSO: the walker's barrier arm emits `barLabel tso` and then the parked half (`parkTm (ebarPark tso)`, the
   `LFence rw w` that `stepHart`'s parked arm emits at the next step), and `walk_inv_park`/`walk_run` cover it, so a
   FENCE.TSO program is walked like any other.  Such tests are flagged `tso` in the output.  A walk is a function of
   the hart's choices so far (answers, SC outcomes): walks are cached on them (`walkC`), across answers and across
   the domain's rounds.
3. ENUMERATE (§4–§5): every load-like read (`LLoad`/`LExLoad`/`LAmoLd`) branches over the ANSWER DOMAIN: the initial
   bytes and every store value seen (byte-wise when stores overlap partially); every SC write over the SC OUTCOME
   `sc ∈ {true, false}`; the reservation platform is `Pr := fun _ => true` (with `Pr a = false` an SC only fails
   without a write: the same events as `sc = false`, a failed SC being one `scFail` with no dependency).  The domain is
   a fixpoint over rounds, stopped at convergence or after `N + 1` rounds, `N` the store-like instructions: a value of
   a consistent execution is written by a chain of at most `N` stores (data, address and control dependencies and
   rf only go forward in gmo, rules 9–12), so the last round's domain holds every value a consistent execution reads.
4. CHECK (§6): for every combination of per-hart complete paths, `Spec.execOf img Ls g` over the gmo candidates `g`
   of `Spec.lins` (the value-independent `Spec.staticOrd`) and THE reference's decidable check `Spec.refCoreB`
   (`refCoreB_sound`/`_complete`: `refCoreB X = true ↔ rvwmoRef X`).  The candidates are enumerated depth-first
   exactly as `lins` lists them; a prefix is cut when a load's bytes differ from what the load value axiom gives
   whatever the rest of gmo (`valOk`: the gmo-latest earlier store, or the po-latest po-earlier store not yet
   placed, which rule 1 puts later in gmo), so a cut candidate fails `refCoreB` (switch `nopr` disables the cut).
   Every surviving candidate is decided by `refCoreB` itself.  The verdict on the condition's body is herd's:
   `Never` (no consistent execution satisfies it), `Always` (all do, and one exists), `Sometimes`.  A hart with no
   complete path, or no consistent execution at all, makes the test INTRACTABLE (never a verdict).
5. COMPARE (driver output; aggregation and comparison by `notes/progress/U-G.md`'s script): with herd's
   verdict for the test.

`rows` mode: the Program.Litmus programs against their repository files (the same encoded words, registers and bytes, or
a recorded deviation, `handRows`), each run under the file's condition (deviated programs against herd's verdict
for the original); then the hand rows (`handRows`: programs with no repository file, each under its own condition).

`ledger` mode (§8; notes/progress/I5.md): the U-base tests whose notes/progress/U-ledger.md entries the litmus runner
closes, each run under its U-base condition and compared with U-base's verdict (FORBIDDEN: `Never`; ALLOWED:
`Sometimes`/`Always`), twice: over every execution, and over the executions in THE completeness scope only
(`inScopeB`: `Spec.InScope` decided; `rvwmo_complete_sail` would make a consistent one a machine-v2 run, no witness is
kernel-checked here); a row with a repository file (under `tests/`, mixed-size ones included) also runs the file and
checks it equal to the row; the six `mach_` oracle rows' files run the same two ways (`GFILE`); and the DSL
self-checks (against Program.Litmus; against the parser).  `only=<name>` selects one row by name; `bytewise` makes the answer
domain byte-wise everywhere (a check of the whole-store shortcut, as `nopr` checks the cut); `seed` adds the
condition's constants to every read's domain (a check that the domain fixpoint, not the reference, does not decide a
verdict); `xlog=<log>` adds a second `Observation` log.  The corpus and `rows` modes are unchanged by the three
switches' defaults.

No `sorry`, no axiom, no `native_decide`, no `implemented_by` (nothing here is proved; nothing proved depends on it).
-/
import Weak.Program.Litmus
import Weak.Program.LitmusTrap
import Weak.Program.LitmusCheck
import Weak.Spec.SailStreams
import Std.Data.HashMap

namespace Weak.Litmus.Runner

open Weak.Emit Weak.PromiseMach

open MachCSL LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image)
open Weak.Walk Weak.Program
open PLabel

/-! ## 1. Text utilities -/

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

/-- The catalogue's locations (Program.Asm §1); every other name at `0x80010000 + 0x1000·k` by first appearance. -/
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

/-- The parser's scope: a branch or jump to a label at or before it is out of scope ("backward branch"). -/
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

/-- The condition's constants: the SEEDED answer domain's extra answers (switch `seed`, `ledger` mode). -/
def OC.consts : OC → List Nat
  | .tt => []
  | .reg _ _ v => [v]
  | .mem _ _ v => [v]
  | .and p q => p.consts ++ q.consts
  | .or p q => p.consts ++ q.consts
  | .not p => p.consts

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
def LT.prog (t : LT) : Except String Program := do
  let harts ← t.harts.mapM fun its => Asm.assemble (its.filterMap fun | .it i => some i | .zalasr _ => none)
  let regs := (List.range t.harts.length).map fun h =>
    (t.regs.filter (·.1 == h)).map fun (_, r, v) => (BitVec.ofNat 5 r, BitVec.ofInt 64 v)
  let mem := t.mem.flatMap fun (a, w, v) =>
    (List.range w).map fun k => (a + k, BitVec.ofNat 8 (toU64 v >>> (8 * k)))
  pure { harts, regs, mem }

/-! ## 4. The image, the answer domain -/

/-- The image as a table (`Program.img` re-encodes the hart's code at every byte); checked equal to `Program.img` on
every text and data byte, and outside both (`img 0`). -/
def fastImg (P : Program) : Image :=
  let m : Std.HashMap Int (BitVec 8) := P.mem.foldl (fun m (a, b) => if m.contains a then m else m.insert a b) {}
  let m := (List.range P.harts.length).foldl (fun m h =>
    ((P.words h).zipIdx).foldl (fun m (w, k) =>
      (List.range 4).foldl (fun m j => m.insert ((codeBase h + 4 * k + j : Nat) : Int) (w.extractLsb' (8 * j) 8)) m)
      m) m
  fun a => some (m.getD a 0)

def imgOk (P : Program) (F : Image) : Bool :=
  let txt := (List.range P.harts.length).flatMap fun h =>
    (List.range (4 * (P.code h).length)).map fun o => ((codeBase h + o : Nat) : Int)
  (0 :: txt ++ P.mem.map (fun p => (p.1 : Int))).all fun a => F a == P.img a

/-- The initial byte as the reference reads it (`Spec.execOf`'s initial memory). -/
def imgN (F : Image) (x : Nat) : Nat := ((F (x : Int)).map BitVec.toNat).getD 0

def product : List (List Nat) → List (List Nat)
  | [] => [[]]
  | c :: cs => c.flatMap fun v => (product cs).map (v :: ·)

/-- `v` as an `n`-byte little-endian answer. -/
def leBytes (v n : Nat) : List Nat := (List.range n).map fun k => (v >>> (8 * k)) % 256

/-- THE ANSWER DOMAIN of an `n`-byte read at `a`: the initial bytes and the bytes of every store seen (`S`: base and
bytes); byte-wise when some store overlaps the read without matching it, or always when `bw` (switch `bytewise`:
when every touching store matches the read exactly, the load value axiom gives each byte the same candidate stores,
so the whole-store domain loses no consistent execution; `bw` checks that shortcut, as `nopr` checks the cut).
`seeds` (switch `seed`): extra whole answers, the condition's constants; more answers only add candidates, each
decided by `preOk`/`refCoreB`, so a seeded run can reveal an incomplete domain and never hide an execution.  `[]`
in the corpus and `rows` modes: today's list in today's order. -/
def candsOf (F : Image) (S : List (Nat × List Nat)) (bw : Bool) (seeds : List Nat) (a n : Nat) :
    List (List Nat) :=
  let init := (List.range n).map fun k => imgN F (a + k)
  let touch := S.filter fun s => decide (s.1 < a + n ∧ a < s.1 + s.2.length)
  let base :=
    if !bw && touch.all (fun s => s.1 == a && s.2.length == n) then (init :: touch.map (·.2)).eraseDups
    else product ((List.range n).map fun k =>
      let x := a + k
      (imgN F x :: (touch.filter (fun s => decide (s.1 ≤ x ∧ x < s.1 + s.2.length))).map
        (fun s => s.2.getD (x - s.1) 0)).eraseDups)
  if seeds.isEmpty then base else (base ++ seeds.map (leBytes · n)).eraseDups

def storeOf? : PLabel → Option (Nat × List Nat)
  | .LStore _ _ b d _ _ => some (b.toNat, d.map BitVec.toNat)
  | .LExStore _ _ b d _ _ => some (b.toNat, d.map BitVec.toNat)
  | .LAmoSt _ b d _ _ => some (b.toNat, d.map BitVec.toNat)
  | _ => none

/-! ## 5. THE WALK, one instruction at a time -/

/-- One cycle of the model at platform `Pr` (no clock tick: it writes only the timer registers 41/49, `tickTm`), walked
by THE walker from a boundary (a FENCE.TSO's parked half included: the walker's barrier arm). -/
def walk1 (F : Image) (Pr : BitVec 64 → Bool) (la : LAns) (sc : Bool) (rs : RegFile) : Option (XRes Unit) :=
  walk F la sc rs ixNone [] (riscvStepP Pr false)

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
  evs : List Spec.Ev := []

structure HCtx where
  F : Image
  Pr : BitVec 64 → Bool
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
    let r := walk1 c.F c.Pr (laOf v) sc rs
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

/-- `Spec.execOf img Ls g` with the events precomputed (`evs = Ls.map evsOf`; `execOf_evs` below). -/
def execE (F : Image) (evs : List (List Spec.Ev)) (g : List Spec.EvId) : Spec.Exec := ⟨imgN F, [], evs, g⟩

theorem execOf_evs (F : Image) (Ls : List (List PLabel)) (g : List Spec.EvId) :
    execE F (Ls.map Spec.evsOf) g = Spec.execOf F Ls g := rfl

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

/-- The memory events (`Spec.memOps` order). -/
def eventsOf (evs : List (List Spec.Ev)) : Array EI :=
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
  ids : Array Spec.EvId
  rel : Array (Array Bool)
  img : Nat → Nat
  budget : Nat
  /-- A complete candidate: `none` if `refCoreB` rejects it, else the condition's value on it. -/
  final : List Spec.EvId → Option Bool
  r3 : Option Bool
  prune : Bool

/-- The candidates of `Spec.lins rel` in its order (an element is placed when no unplaced element must precede it),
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

instance (X : Spec.Exec) : Decidable (Complete.singleSize X) := by unfold Complete.singleSize; infer_instance

instance (img : Image) (Ls : List (List PLabel)) (g : List Spec.EvId) : Decidable (Spec.InScope img Ls g) := by
  unfold Spec.InScope; infer_instance

/-- THE COMPLETENESS SCOPE of a combination of hart paths: `Spec.InScope` (Spec/SailStreams.lean: every label `cmpOk`, NA-6
single size `Complete.singleSize`, `Spec.amoSrcOk` of every stream) DECIDED, not restated.  None of its clauses reads the
gmo candidate (`inScope_g`), so `[]` stands for every one.  Evidence only, like every verdict here: `rvwmo_complete_sail`
would make an in-scope RVWMO-consistent execution a machine-v2 run (no witness is kernel-checked by this driver). -/
def inScopeB (F : Image) (ps : List HP) : Bool := decide (Spec.InScope F (ps.map (·.labs.toList)) [])

/-- That remark, checked: the scope does not depend on the gmo candidate. -/
theorem inScope_g (img : Image) (Ls : List (List PLabel)) (g g' : List Spec.EvId) :
    Spec.InScope img Ls g ↔ Spec.InScope img Ls g' := Iff.rfl

/-- Search one combination of hart paths (`scope`: only if it is in the completeness scope, `inScopeB`). -/
def searchCombo (F : Image) (cond : OC) (ps : List HP) (prune : Bool) (budget : Nat) (scope : Bool) (st : DSt) :
    DSt :=
  if scope && !inScopeB F ps then st else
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
  let ids : Array Spec.EvId := E.map fun e => (e.h, e.i)
  let rel := ids.map fun a => ids.map fun b => Spec.staticOrd X0.ids X0.sk (Spec.isIo X0) a b
  let final := fun g =>
    let X := execE F evs g
    if Spec.refCoreB X then some (cond.eval fr (Spec.finalByte X)) else none
  let ctx : DCtx := ⟨E, ids, rel, imgN F, budget, final, r3, prune⟩
  let st' := dfs ctx (Array.replicate E.size false) #[] { st with stop := false }
  { st' with stop := false }

/-- All combinations of one path per hart (stop when both outcomes are found or the budget is spent). -/
partial def combos (F : Image) (cond : OC) (prune : Bool) (budget : Nat) (scope : Bool) :
    List (List HP) → List HP → DSt → DSt
  | [], chosen, st => searchCombo F cond chosen.reverse prune budget scope st
  | ps :: rest, chosen, st =>
    ps.foldl (fun st p => if st.over || (st.fT && st.fF) then st else
      combos F cond prune budget scope rest (p :: chosen) st) st

/-- Is a stopped prefix reached by a consistent execution (with complete paths of the other harts)? -/
partial def reachable (F : Image) (budget : Nat) : List (List HP) → List HP → DSt → DSt
  | [], chosen, st => searchCombo F .tt chosen.reverse true budget false st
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

/-- Drive one program: the domain rounds, the hart paths, the check (`scope`: over the executions in the completeness
scope only; `bytewise`: the byte-wise answer domain; `seeds`: extra answers, `candsOf`; all off in the corpus and
`rows` modes). -/
def runProg (P : Program) (cond : OC) (nStore : Nat) (prune : Bool) (budget maxPaths : Nat) (walkOnly := false)
    (scope := false) (bytewise := false) (seeds : List Nat := []) : TRes := Id.run do
  let F := fastImg P
  if !imgOk P F then return { vd := none, why := "image" }
  let starts := P.start.map (·.rs)
  let Pr : BitVec 64 → Bool := fun _ => true
  let hp (S : List (Nat × List Nat)) (cs : List WCache) : List (List HP) × List WCache :=
    ((starts.zipIdx).zip cs).map (fun ((rs, h), w) =>
      let c : HCtx := ⟨F, Pr, codeBase h, P.endPC h, candsOf F S bytewise seeds⟩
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
  let pathsE := paths.map (·.map fun p => { p with evs := Spec.evsOf p.labs.toList })
  let done := pathsE.map (·.filter (·.stop.isNone))
  let stopped := pathsE.map (·.filter (·.stop.isSome))
  if walkOnly then return { vd := none, why := "walkonly", info := s!"paths={nP} rounds={rounds} labels={
    (pathsE.flatten.map (·.labs.size)).sum}" }
  let why0 := (stopped.flatten.map (·.stop.getD "")).eraseDups
  if done.any (·.isEmpty) then
    return { vd := none, why := s!"no-complete-path{why0}", info := s!"paths={nP} rounds={rounds}" }
  let st := combos F cond prune budget scope done [] {}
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

/-! ## 8. THE LEDGER ROWS (the oracle rows of notes/progress/U-ledger.md §13 outside the corpus run)

The 27 tests of notes/progress/U-final.md §8, entry 8 (7 forbidden rows, 20 allowed tests), two U-base tests whose
theorems are recorded losses but whose SPEC-level claim this driver decides (`mixSca`, Q5; `tornT`, Q9: evidence only,
their classification is unchanged; tornT always with the byte-wise answer domain, since its whole-store domain has no
torn value), one row that is NOT U-base's (`lbMisaObs`, evidence only: lbMisa with hart 0's first load kept, the
outcome U-base's docstring states), and ten DSL SELF-CHECKS (U-base bodies whose Program.Litmus translation exists).  Every
body below is U-base's `Weak/Litmus/RefTests.lean` (`tornT`: `MachTornWit.lean`) VERBATIM at `uvsxwtovlovs`, under the
DSL of this section, which maps U-base's small ISA (its `RefProg.lean` `Instr`) to the model's own instructions
through `Program.Asm`, and U-base's addresses `X = 0x1000` … `D = 0x7000` to `locX` … `locD` (Program.Litmus's deviation; the
parser puts the litmus names `x` … `d` at the same addresses).  Two DEVIATIONS, both in lbMisa: U-base's small-ISA
read `.csrr 10 misaV` is `csrr 10 misaV`, the model's `csrrs a0, misa, x0`; and `misaV` is the model's boot `misa`
(MachCSL/BootReset.lean:77), checked against the start file at run time (U-base chose `0x101105`).  The verdict a row
expects is U-base's: FORBIDDEN (`forbiddenRef`) is `Never`; ALLOWED (`allowedRef`) is `Sometimes` or `Always`. -/
namespace Ledger

def X : Nat := locX
def Y : Nat := locY
def Z : Nat := locZ
def A : Nat := locA
def B : Nat := locB
def C : Nat := locC
def D : Nat := locD

/-- A ledger test as data (`RefProg.lean`'s `Test`, without its I/O regions: none of these has one). -/
structure Test where
  harts : List (List instruction)
  regs0 : List (List (Nat × Nat))
  img : List (Nat × Nat)
  cond : OC

def mk (harts : List (List instruction)) (regs0 : List (List (Nat × Nat))) (img : List (Nat × Nat)) (cond : OC) :
    Test := ⟨harts, regs0, img, cond⟩

/-- `n`-byte little-endian initial value `v` at `a` (RefTests.lean's `ini`). -/
def ini (a v : Nat) (n : Nat := 8) : List (Nat × Nat) := (List.range n).map fun k => (a + k, (v >>> (8 * k)) % 256)
def r (h reg v : Nat) : OC := .reg h reg v
def m4 (a v : Nat) : OC := .mem a 4 v
def ands : List OC → OC
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (ands ps)

/-! The small ISA as the model's instructions (RefTests.lean:31–57; its loads sign-extend, as `Asm`'s). -/
def lw (rd rs1 : Nat) (off : Nat := 0) : instruction := Asm.lw rd rs1 off
def ld (rd rs1 : Nat) (off : Nat := 0) : instruction := Asm.ld rd rs1 off
def lh (rd rs1 : Nat) (off : Nat := 0) : instruction := Asm.lh rd rs1 off
def sw (rs2 rs1 : Nat) (off : Nat := 0) : instruction := Asm.sw rs2 rs1 off
def sd (rs2 rs1 : Nat) (off : Nat := 0) : instruction := Asm.sd rs2 rs1 off
def sh (rs2 rs1 : Nat) (off : Nat := 0) : instruction := Asm.sh rs2 rs1 off
def sb (rs2 rs1 : Nat) (off : Nat := 0) : instruction := Asm.sb rs2 rs1 off
def ori (rd rs1 imm : Nat) : instruction := Asm.ori rd rs1 imm
def addi (rd rs1 imm : Nat) : instruction := Asm.addi rd rs1 imm
def li (rd v : Nat) : instruction := Asm.addi rd 0 v
def xor (rd rs1 rs2 : Nat) : instruction := Asm.xor rd rs1 rs2
def add (rd rs1 rs2 : Nat) : instruction := Asm.add rd rs1 rs2
def fRWRW : instruction := Asm.fRWRW
def fRR : instruction := Asm.fRR
def fWW : instruction := Asm.fWW
def amoswapW (aq rl : Bool) (rd rs2 rs1 : Nat) : instruction := Asm.amoswap 4 rd rs2 rs1 aq rl
def amoaddW (aq rl : Bool) (rd rs2 rs1 : Nat) : instruction := Asm.amoadd 4 rd rs2 rs1 aq rl
def lrW (rd rs1 : Nat) : instruction := Asm.lr 4 rd rs1
def lrD (rd rs1 : Nat) : instruction := Asm.lr 8 rd rs1
def scW (rd rs2 rs1 : Nat) (rl : Bool := false) : instruction := Asm.sc 4 rd rs2 rs1 false rl
def scD (rd rs2 rs1 : Nat) : instruction := Asm.sc 8 rd rs2 rs1
/-- The small ISA's `.csrr rd v` (a read of a CSR no instruction writes): `Asm.csrr` at `misa` (`0x301`), the model's
`csrrs rd, misa, x0`; its value is the model's (`_v`, the small ISA's, is unused). -/
def csrr (rd _v : Nat) : instruction := Asm.csrr rd 0x301#12
/-- DEVIATION: the model's boot `misa` (MachCSL/BootReset.lean:77, MachCSL/HwConfig.lean:50);
RefTests.lean's `0x101105`. -/
def misaV : Nat := 0x8000000000141105

/-- The test as THE program (`Program.Lit.mk`, as Program.Litmus builds its rows). -/
def Test.prog (T : Test) : Program := Lit.mk T.harts T.regs0 (T.img.map fun (a, b) => (a, BitVec.ofNat 8 b))

/-! ### The bodies (RefTests.lean's, verbatim; `ledger_diff.py` checks them) -/

-- RefTests.lean:84
def lbDatas : Test := mk [[lw 5 6, xor 7 5 5, ori 7 7 1, sw 7 8], [lw 5 6, xor 7 5 5, ori 7 7 1, sw 7 8]]
  [[(6, X), (8, Y)], [(6, Y), (8, X)]] [] (ands [r 0 5 1, r 1 5 1])

-- RefTests.lean:98
def lbLrsc : Test := mk [[ld 10 8, lrD 11 9, scD 12 10 9, sd 12 18], [ld 13 18, sd 13 8]]
  [[(8, X), (9, Y), (18, Z)], [(8, X), (18, Z)]] (ini X 1 ++ ini Z 1) (ands [r 0 10 0, r 1 13 0])

-- RefTests.lean:124
def mpAmoRlAq : Test := mk [[li 6 1, sw 6 8, amoswapW false true 0 6 9], [amoswapW true false 10 0 9, lw 11 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (ands [r 1 10 1, r 1 11 0])

-- RefTests.lean:146
def sbFF : Test := mk [[sw 5 6, fRWRW, lw 7 8], [sw 5 6, fRWRW, lw 7 8]]
  [[(5, 1), (6, X), (8, Y)], [(5, 1), (6, Y), (8, X)]] [] (ands [r 0 7 0, r 1 7 0])

-- RefTests.lean:161
def datarfi : Test :=
  mk [[li 6 1, sw 6 8, fWW, sw 6 9], [lw 10 9, sw 10 18, lw 11 18, xor 12 11 11, add 8 8 12, lw 13 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y), (18, Z)]] [] (ands [r 1 10 1, r 1 13 0])

-- RefTests.lean:167
def datacoirfi : Test :=
  mk [[li 6 1, sw 6 8, fWW, sw 6 9],
      [li 6 1, lw 10 9, sw 10 18, sw 6 18, lw 11 18, xor 12 11 11, add 8 8 12, lw 13 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y), (18, Z)]] [] (ands [r 1 10 1, r 1 13 0])

-- RefTests.lean:190
def frirfi : Test :=
  mk [[li 6 1, sw 6 8, fWW, sw 6 9], [li 7 2, lw 10 9, sw 7 9, lw 11 9, xor 28 11 11, add 8 8 28, lw 12 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (ands [r 1 10 1, r 1 11 2, r 1 12 0])

-- RefTests.lean:237
def parInc : Test := mk [[li 5 1, amoaddW false false 10 5 6], [li 5 1, amoaddW false false 10 5 6]]
  [[(6, X)], [(6, X)]] [] (m4 X 1)

-- RefTests.lean:245
def isa2 : Test := mk [[sw 5 6, sw 5 7], [lw 5 6, sw 7 8], [lw 5 6, lw 7 8]]
  [[(5, 1), (6, X), (7, Y)], [(6, Y), (7, 1), (8, Z)], [(6, Z), (8, X)]] [] (ands [r 1 5 1, r 2 5 1, r 2 7 0])

-- RefTests.lean:253
def wrc : Test := mk [[sw 5 6], [lw 5 6, sw 7 8], [lw 5 6, lw 7 8]]
  [[(5, 1), (6, X)], [(6, X), (7, 1), (8, Y)], [(6, Y), (8, X)]] [] (ands [r 1 5 1, r 2 5 1, r 2 7 0])

-- RefTests.lean:263
def iriw : Test :=
  mk [[sw 5 6], [lw 5 6, lw 7 8], [sw 5 6], [lw 5 6, lw 7 8]]
  [[(5, 1), (6, X)], [(6, X), (8, Y)], [(5, 1), (6, Y)], [(6, Y), (8, X)]] []
  (ands [r 1 5 1, r 1 7 0, r 3 5 1, r 3 7 0])

-- RefTests.lean:278
def mpAmoData : Test := mk [[li 7 2, amoswapW false false 10 7 8, addi 5 10 5, sw 5 9], [lw 11 9, fRR, lw 12 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (ands [r 1 11 5, r 1 12 0])

-- RefTests.lean:289
def lbAmoPo : Test := mk [[li 5 2, amoswapW false false 10 5 8, li 6 1, sw 6 9], [lw 11 9, sw 11 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (ands [r 1 11 1, r 0 10 1])

-- RefTests.lean:294
def lbAmoAd : Test := mk [[lw 10 9, li 5 0x41, amoswapW false false 0 5 8], [lw 11 8, sw 11 9]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] (ini X 1 4) (ands [r 0 10 0x41, r 1 11 0x41])

-- RefTests.lean:298
def lrsc : Test := mk [[lrW 10 8, scW 11 12 8]] [[(8, X), (12, 7)]] [] (r 0 11 0)

-- RefTests.lean:301
def lrldsc : Test := mk [[lrW 10 8, ld 5 9, scW 11 12 8]] [[(8, X), (9, Y), (12, 7)]] [] (r 0 11 0)

-- RefTests.lean:305
def mixSca : Test := mk [[sb 5 8], [sh 5 8], [lh 10 8]] [[(5, 1), (8, X)], [(5, 0x0202), (8, X)], [(8, X)]] []
  (ands [r 2 10 0x0201, .mem X 1 2])

-- RefTests.lean:309
def lrsdsc_a : Test := mk [[lrD 10 8, sd 6 8, scD 28 7 8]] [[(8, X), (6, 1), (7, 2)]] [] (r 0 28 0)

-- RefTests.lean:310
def lrsdsc_b : Test := mk [[lrD 10 8, sw 6 8 4, scD 28 7 8]] [[(8, X), (6, 1), (7, 2)]] [] (r 0 28 0)

-- RefTests.lean:311
def lrsdsc_c : Test := mk [[lrW 10 8, sw 6 8 4, scW 28 7 8]] [[(8, X), (6, 1), (7, 2)]] [] (r 0 28 0)

-- RefTests.lean:312
def lrsdsc_d : Test := mk [[lrW 10 8, sw 6 8 4, addi 8 8 8, scW 28 7 8]] [[(8, X), (6, 1), (7, 2)]] [] (r 0 28 0)

-- RefTests.lean:315
def lrAmoSc : Test := mk [[lrW 10 8, li 29 1, amoaddW false false 5 29 9, scW 11 12 8]]
  [[(8, X), (9, Y), (12, 7)]] [] (r 0 11 0)

-- RefTests.lean:319
def lrScSc : Test := mk [[lrW 10 8, scW 11 12 8, scW 13 14 8]] [[(8, X), (12, 7), (14, 9)]] []
  (ands [r 0 11 1, r 0 13 0])

-- RefTests.lean:325
def lbMisa : Test := mk [[ld 10 8, csrr 10 misaV, sd 10 9], [ld 11 9, sd 11 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (ands [r 0 10 misaV, r 1 11 misaV])

-- NOT a RefTests.lean body: lbMisa with hart 0's loaded value kept (`mv a5, a0` before the `csrr`), under the outcome
-- its docstring states, "both loads = M" (RefTests.lean:322-323), which its condition cannot observe
-- (`a0` is overwritten).  ALLOWED iff the `csrr`'s write of `a0` carries no dependency on the load (misa is outside
-- THE CSR table, PromiseMach/Base.lean `csrReg`: role D-4), so hart 0's store is not ordered after its load.
def lbMisaObs : Test := mk [[ld 10 8, addi 15 10 0, csrr 10 misaV, sd 10 9], [ld 11 9, sd 11 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (ands [r 0 15 misaV, r 1 11 misaV])

-- RefTests.lean:346
def lbRel : Test := mk [[lw 10 8, li 5 1, amoswapW false true 0 5 9], [lw 11 9, sw 11 8]]
  [[(8, X), (9, Y)], [(8, X), (9, Y)]] [] (r 0 10 1)

-- RefTests.lean:351
def updStuck : Test :=
  mk [[lw 10 8, li 6 1, amoaddW false false 11 6 18, addi 5 11 1, sw 5 9],
      [lw 12 9, sw 12 8, li 6 1, amoaddW false false 0 6 18]]
  [[(8, X), (9, Y), (18, Z)], [(8, X), (9, Y), (18, Z)]] [] (ands [r 0 10 1, r 0 11 0])

-- RefTests.lean:377
def disjLists : Test := mk [[ld 10 8, sd 8 10], [ld 11 9, sd 9 11]] [[(8, A)], [(9, B)]] (ini A C ++ ini B D)
  (ands [r 0 10 B, r 1 11 A])

-- RefTests.lean:383
def mix26a : Test := mk [[sh 2 1], [lh 2 1]] [[(1, X), (2, 0x1110)], [(1, X)]] [] (r 1 2 0x1100)

-- RefTests.lean:386
def mix26b : Test := mk [[sb 1 4, fRWRW, sb 2 4 1], [lh 2 4]] [[(4, X), (1, 0x10), (2, 0x11)], [(4, X)]] []
  (r 1 2 0x1100)

-- RefTests.lean:390
def mix26c : Test := mk [[sb 2 1], [lh 2 1, lh 3 1], [sh 2 1]] [[(1, X), (2, 0x20)], [(1, X)], [(1, X), (2, 0x1110)]]
  [] (ands [.mem X 2 0x1120, r 1 2 0x0020, r 1 3 0x1120])

-- RefTests.lean:395
def mix26d : Test := mk [[sw 2 1, sb 3 1 2, lw 4 1]] [[(1, X), (2, 0x13121110), (3, 0x22)]] [] (r 0 4 0x13221110)

-- RefTests.lean:396
def mix26dNot : Test := { mix26d with cond := .not (r 0 4 0x13221110) }

-- RefTests.lean:399
def mix26e : Test :=
  mk [[lw 10 8, fRWRW, sw 6 9],
      [lw 11 9, amoswapW false true 12 6 18, ld 13 18, lw 14 18 4, xor 15 14 14, add 8 8 15, sw 6 8]]
  [[(8, X), (9, Y), (6, 1)], [(8, X), (9, Y), (18, Z), (6, 1)]] []
  (ands [r 0 10 1, r 1 11 1, r 1 12 0, r 1 13 1, r 1 14 0])

-- RefTests.lean:406
def mix26f : Test :=
  mk [[lw 10 8, fRWRW, sw 6 9], [ld 11 9, lw 12 9 4, xor 13 12 12, add 8 8 13, sw 6 8]]
  [[(8, X), (9, Y), (6, 1)], [(8, X), (9, Y), (6, 1)]] [] (ands [r 0 10 1, r 1 11 1, r 1 12 0])

-- RefTests.lean:411
def mix26g : Test :=
  mk [[lw 10 8, fRWRW, sw 6 9], [sw 6 9 4, ld 11 9, lw 12 9 4, xor 13 12 12, add 8 8 13, sw 6 8]]
  [[(8, X), (9, Y), (6, 1)], [(8, X), (9, Y), (6, 1)]] [] (ands [r 0 10 1, r 1 11 0x100000001, r 1 12 1])

-- RefTests.lean:416
def mix26h : Test :=
  mk [[lrD 5 6, ori 7 0 1, scW 8 7 6], [lrD 5 6, ori 7 0 1, addi 9 6 4, scW 8 7 9]] [[(6, X)], [(6, X)]] []
  (ands [.mem X 8 0x100000001, r 0 5 0, r 0 8 0, r 1 5 0, r 1 8 0])

-- RefTests.lean:421
def mix26i : Test :=
  mk [[lrD 5 6, ori 7 0 1, sw 7 6, scW 8 7 9 true], [lrD 5 6, ori 7 0 1, sw 7 6 4, scW 8 7 9 true]]
  [[(6, X), (9, Y)], [(6, X), (9, Z)]] []
  (ands [.mem X 8 0x100000001, m4 Y 1, m4 Z 1, r 0 5 0, r 0 8 0, r 1 5 0, r 1 8 0])

-- MachTornWit.lean:32
def tornT : Test := mk [[sw 11 12, lw 10 12], [sw 11 12]]
  [[(11, 0x01010101), (12, X)], [(11, 0x02020202), (12, X)]] [] (r 0 10 0x02020201)

/-- A ledger row: the body's name, the test, its expected verdict (`true`: FORBIDDEN), and the repository file
(relative to `tests/`) it is structurally equal to (U-verdicts.md §1: 31/31), or the nearest corpus test (isa2, wrc;
notes/progress/U-ledger.md §13.2). -/
structure Row where
  name : String
  t : Test
  forbidden : Bool
  file : Option String
  /-- Evidence only: no notes/progress/U-ledger.md entry takes this row
    as its successor (mixSca: Q5; tornT: Q9; lbMisaObs). -/
  evid : Bool
  /-- Always the byte-wise answer domain (`candsOf`'s `bw`). -/
  bytewise : Bool

def Row.of (name : String) (t : Test) (forbidden : Bool) (file : Option String := none) (evid := false)
    (bytewise := false) : Row :=
  ⟨name, t, forbidden, file, evid, bytewise⟩

def rows : List Row :=
  [.of "mix26a" mix26a true (some "mixed-size/SF_THESIS/HAND/MP+sis.litmus"),
   .of "mix26b" mix26b true (some "mixed-size/SF_THESIS/HAND/MP+fence.rw.rw+si.litmus"),
   .of "mix26c" mix26c true (some "mixed-size/SF_THESIS/HAND/WRR+2W+sis.litmus"),
   .of "mix26dNot" mix26dNot true (some "mixed-size/SF_THESIS/HAND/MIX1.litmus"),
   .of "mix26h" mix26h true (some "mixed-size/HAND/LR-SC-mixed1.litmus"),
   .of "mix26i" mix26i true (some "mixed-size/HAND/LR-SC-mixed2.litmus"),
   .of "disjLists" disjLists true,
   .of "datacoirfi" datacoirfi false,
   .of "frirfi" frirfi false,
   .of "isa2" isa2 false (some "non-mixed-size/SF_THESIS/BASIC/ISA2.litmus"),
   .of "wrc" wrc false (some "non-mixed-size/SF_THESIS/BASIC/WRC.litmus"),
   .of "iriw" iriw false,
   .of "lbAmoPo" lbAmoPo false,
   .of "lbAmoAd" lbAmoAd false,
   .of "lrsc" lrsc false,
   .of "lrldsc" lrldsc false,
   .of "lrsdsc_a" lrsdsc_a false,
   .of "lrsdsc_b" lrsdsc_b false,
   .of "lrsdsc_c" lrsdsc_c false,
   .of "lrsdsc_d" lrsdsc_d false,
   .of "lrAmoSc" lrAmoSc false,
   .of "updStuck" updStuck false,
   .of "mix26d" mix26d false (some "mixed-size/SF_THESIS/HAND/MIX1.litmus"),
   .of "mix26e" mix26e false,
   .of "mix26f" mix26f false,
   .of "mix26g" mix26g false,
   .of "lbMisa" lbMisa false,
   .of "mixSca" mixSca true (evid := true),
   .of "tornT" tornT true (evid := true) (bytewise := true),
   .of "lbMisaObs" lbMisaObs false (evid := true)]

/-- THE DSL SELF-CHECK: ledger bodies with a reviewed Program.Litmus translation (`prog_wf`); each must give the same words,
registers and bytes as its `Program.Lit` row.  Every DSL helper above is exercised: `li`, `lw`/`sw`, `ld`/`sd`,
`lh`/`sh`/`sb`, `ori`, `addi`, `xor`, `add`, the three fences, `amoswapW` with aq and with rl, `amoaddW`,
`lrW`/`scW`, `lrD`/`scD`, `ini`. -/
def dslChecks : List (String × Test × Program) :=
  [("lbLrsc", lbLrsc, Lit.lbLrsc),
   ("lrScSc", lrScSc, Lit.lrScSc),
   ("mpAmoRlAq", mpAmoRlAq, Lit.mpAmoRlAq),
   ("parInc", parInc, Lit.parInc),
   ("datarfi", datarfi, Lit.datarfi),
   ("lbDatas", lbDatas, Lit.lbDatas),
   ("mpAmoData", mpAmoData, Lit.mpAmoData),
   ("sbFF", sbFF, Lit.sbFF),
   ("lbRel", lbRel, Lit.lbRel),
   ("mixSca", mixSca, Lit.mixSca)]

/-- THE DSL'S ASSEMBLY CHECK: the DSL applications no self-check row covers (offsets, `sc.w.rl`, `lr.d`, …), each
against the corpus-validated parser (`parseInstr`, §3) on the same assembly text: the same encoded word.  `csrr` has
no parser form; lbMisa's own verdict checks it (a wrong field order makes `0:x10 = misaV` false: MISMATCH). -/
def dslAsm : List (String × instruction) :=
  [("lw x14,4(x18)", lw 14 18 4), ("lw x12,4(x9)", lw 12 9 4), ("sw x6,4(x8)", sw 6 8 4), ("sw x6,4(x9)", sw 6 9 4),
   ("sw x7,4(x6)", sw 7 6 4), ("sb x2,1(x4)", sb 2 4 1), ("lh x2,0(x1)", lh 2 1), ("sh x2,0(x1)", sh 2 1),
   ("ld x13,0(x18)", ld 13 18), ("sd x10,0(x9)", sd 10 9), ("ori x7,x0,1", ori 7 0 1), ("addi x9,x6,4", addi 9 6 4),
   ("lr.d x5,(x6)", lrD 5 6), ("sc.w x8,x7,(x6)", scW 8 7 6), ("sc.w.rl x8,x7,(x9)", scW 8 7 9 true),
   ("sc.d x28,x7,(x8)", scD 28 7 8), ("amoswap.w.rl x12,x6,(x18)", amoswapW false true 12 6 18)]

/-- The six `mach_` oracle rows (notes/progress/U-ledger.md §13.4), whose MACHINE level is argued without the
completeness scope ("a verdict implies a consistent execution", notes/progress/U-ledger.md:997): their files, run
over every execution and over the in-scope ones, so that every `mach_` oracle row's level is decided by one rule.
Evidence only. -/
def gFiles : List (String × String) :=
  [("mach_sbFwd", "non-mixed-size/HAND/SB+rfi-fence.r.rs.litmus"), ("mach_ppoca", "non-mixed-size/HAND/PPOCA.litmus"),
   ("mach_datacoirfiR", "non-mixed-size/HAND/MP+fence.w.w+data-wsi-rfi-addr.litmus"),
   ("mach_rsw", "non-mixed-size/HAND/RSW.litmus"), ("mach_w22", "non-mixed-size/BASIC_2_THREAD/2+2W.litmus"),
   ("mach_addrpoR_exec", "non-mixed-size/HAND/LB+fence.r.rw+addr-po.litmus")]

end Ledger

/-- A store-like instruction of THE program (the domain's round bound, as `PI.isStoreLike` for parsed tests). -/
def isStoreI : instruction → Bool
  | .STORE _ | .STORECON _ | .AMO _ => true
  | _ => false

/-! ## 9. The driver -/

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

/-- The catalogue rows against their repository files. -/
def rowFiles : List (String × Program) :=
  [("BASIC_2_THREAD/LB.litmus", Lit.lb), ("BASIC_2_THREAD/MP.litmus", Lit.mp), ("BASIC_2_THREAD/SB.litmus", Lit.sb),
   ("BASIC_2_THREAD/LB+datas.litmus", Lit.lbDatas), ("BASIC_2_THREAD/LB+ctrls.litmus", Lit.lbCtrls),
   ("SAFE/MP+fence.w.w+fence.r.rw.litmus", Lit.mpFF), ("SAFE/MP+fence.w.w+addr.litmus", Lit.mpFAddr),
   ("BASIC_2_THREAD/SB+fence.rw.rws.litmus", Lit.sbFF),
   ("SAFE/2+2W+fence.w.ws.litmus", Lit.w22F), ("CO/CoWW.litmus", Lit.coWW), ("CO/CoWR0.litmus", Lit.coWR0),
   ("HAND/CoWR.litmus", Lit.coWR), ("CO/CoRW1.litmus", Lit.coRW1), ("CO/CoRW2.litmus", Lit.coRW2),
   ("CO/CoRR.litmus", Lit.coRR), ("SAFE/ISA2+fence.rw.rws.litmus", Lit.isa2F),
   ("SAFE/WRC+fence.rw.rws.litmus", Lit.wrcF), ("SAFE/IRIW+fence.r.rws.litmus", Lit.iriwF)]

/-- The hand rows (no repository file): the deviated rows, addrpo under its forbidden outcome `ob 0 0 1 ∧ ob 1 0 locZ`
(as final registers `0:a0 = 1 ∧ 1:a1 = locZ`), mpPtr under `true`; and mpCheck (Program/LitmusCheck.lean) and its
fence-free positive control mpCheckNoF under `true`.  Under `true` every run counts, and a stop (here: hart 1's trap
at the illegal instruction) reachable by a consistent execution is reported (`stop-reachable(<why>)`): mpCheck's must
not be (the spec-side counterpart of `mpCheck_forbidden`, which has no `_rvwmo`), mpCheckNoF's must be (its check
fires under RVWMO without the fences; were it not reachable, a slip would have made the bad branch unreachable and
mpCheck's verdict trivially true).  The last field is the store count (the answer domain's round bound). -/
def handRows : List (String × Program × OC × Nat) :=
  [("addrpo(0:a0=1/\\1:a1=z)", Lit.addrpo, .and (.reg 0 10 1) (.reg 1 11 locZ), 2),
   ("mpPtr(true)", Lit.mpPtr, .tt, 1),
   ("mpCheck(true)", Lit.mpCheck, .tt, 2),
   ("mpCheckNoF(true)", Lit.mpCheckNoF, .tt, 2)]

def wordsOf (P : Program) : List (List (Option (BitVec 32))) := (List.range P.harts.length).map fun h => (P.code h).map enc

def regsN (P : Program) : List (List (Nat × Nat)) :=
  P.regs.map fun l => ((l.map fun (r, v) => (r.toNat, v.toNat)).filter (·.2 != 0)).mergeSort (fun a b => a.1 ≤ b.1)

def memN (P : Program) : List (Nat × Nat) :=
  ((P.mem.map fun (a, b) => (a, b.toNat)).filter (·.2 != 0)).mergeSort (fun a b => a.1 ≤ b.1)

/-- One output line, flushed (shard outputs are read while a run is in progress). -/
def out (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- A verdict, an intractable one as `INTR:<why>` (space-free). -/
def vdStr (r : TRes) : String := (r.vd.map Vd.str).getD ("INTR:" ++ r.why.replace " " "")

/-- A ledger row's repository file: its own verdict under its own condition, its structural equality with the row (the
same encoded words, registers and bytes), herd's observation.  The fields are space-free. -/
def ledgerFile (repo : System.FilePath) (obs : Std.HashMap String String) (P : Program) (f : String)
    (prune bw seed : Bool) (budget maxPaths : Nat) : IO String := do
  let p := repo / "tests" / f
  if !(← p.pathExists) then return s!"file={f} fileV=missing same=- herd=none"
  match parseLitmus (← IO.FS.readFile p) with
  | .error _ => return s!"file={f} fileV=parse same=- herd=none"
  | .ok lt =>
    let hv := (obs.get? lt.name).getD "none"
    match lt.prog with
    | .error _ => return s!"file={f} fileV=asm same=- herd={hv}"
    | .ok Q =>
      let same := wordsOf Q == wordsOf P && regsN Q == regsN P && memN Q == memN P
      let nq := lt.harts.foldl (fun a h => a + (h.filter (·.isStoreLike)).length) 0
      let sd := if seed then lt.cond.consts else []
      let r := runProg Q lt.cond nq prune budget maxPaths (bytewise := bw) (seeds := sd)
      return s!"file={f} fileV={vdStr r} same={same} herd={hv}"

/-- ONE LEDGER ROW: its verdict under the body's condition over every execution and over the in-scope ones (`in=`),
the expectation from the row's verdict (`forbidden`), its file, its flags; one `LEDGER` line (notes/progress/I5.md,
the record). -/
def ledgerRow (repo : System.FilePath) (obs : Std.HashMap String String) (row : Ledger.Row) (prune bw0 seed : Bool)
    (budget maxPaths : Nat) (walkOnly : Bool) : IO Unit := do
  let P := row.t.prog
  let key := s!"ROW/{row.name}"
  if !(P.harts.length ≤ NCPU && (List.range P.harts.length).all fun h => (P.code h).all fun i => (enc i).isSome) then
    out s!"LEDGER {key} SCOPE wf"
    return
  let csr := P.harts.any (·.any fun | .CSRReg _ => true | _ => false)
  let misa := P.start.map fun s => (s.rs .misa : BitVec 64).toNat
  if csr && !misa.all (· == Ledger.misaV) then
    out s!"LEDGER {key} SCOPE misa={misa}"
    return
  let ns := (P.harts.map fun h => (h.filter isStoreI).length).foldl (· + ·) 0
  let bw := bw0 || row.bytewise
  let sd := if seed then row.t.cond.consts else []
  let sc := P.harts.any (·.any fun | .STORECON _ => true | _ => false)
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure fun _ => runProg P row.t.cond ns prune budget maxPaths walkOnly (bytewise := bw) (seeds := sd)
  let ri ← IO.lazyPure fun _ =>
    runProg P row.t.cond ns prune budget maxPaths walkOnly (scope := true) (bytewise := bw) (seeds := sd)
  let t1 ← IO.monoMsNow
  let ex := match r.vd with
    | none => "INTR"
    | some v => if (row.forbidden && v == Vd.never) || (!row.forbidden && (v == Vd.sometimes || v == Vd.always))
        then "ok" else "MISMATCH"
  let fi ← match row.file with
    | none => pure "file=hand fileV=- same=- herd=none"
    | some f => ledgerFile repo obs P f prune bw seed budget maxPaths
  let ub := if row.forbidden then "FORBIDDEN" else "ALLOWED"
  let fl := ",".intercalate ((if row.evid then ["evid"] else []) ++ (if bw then ["bytewise"] else []) ++
    (if seed then ["seed"] else []) ++ (if csr then ["csr"] else []) ++ (if sc then ["sc"] else []))
  let fl := if fl == "" then "-" else fl
  out s!"LEDGER {key} {ub} {vdStr r} in={vdStr ri} expect={ex} {fi} flags={fl} [{r.info}] in[{ri.info}] ms={t1 - t0}"

/-- ONE `mach_` ORACLE-ROW FILE (`Ledger.gFiles`) over every execution and over the in-scope ones: the level of a
`mach_` oracle row (one `GFILE` line, under the file's own condition). -/
def ledgerGFile (repo : System.FilePath) (nm f : String) (prune bw seed : Bool) (budget maxPaths : Nat) : IO Unit := do
  let p := repo / "tests" / f
  if !(← p.pathExists) then
    out s!"LEDGER GFILE/{nm} file={f} missing"
    return
  match parseLitmus (← IO.FS.readFile p) with
  | .error _ => out s!"LEDGER GFILE/{nm} file={f} parse"
  | .ok lt =>
    match lt.prog with
    | .error _ => out s!"LEDGER GFILE/{nm} file={f} asm"
    | .ok Q =>
      let nq := lt.harts.foldl (fun a h => a + (h.filter (·.isStoreLike)).length) 0
      let sd := if seed then lt.cond.consts else []
      let r := runProg Q lt.cond nq prune budget maxPaths (bytewise := bw) (seeds := sd)
      let ri := runProg Q lt.cond nq prune budget maxPaths (scope := true) (bytewise := bw) (seeds := sd)
      out s!"LEDGER GFILE/{nm} file={f} {vdStr r} in={vdStr ri} [{r.info}] in[{ri.info}]"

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
  let xlog := argVal args "xlog" ""
  let logs ← if xlog == "" then pure logs else pure (logs ++ "\n" ++ (← IO.FS.readFile xlog))
  let obs : Std.HashMap String String := (logs.splitOn "\n").foldl (fun m l =>
    match l.splitOn " " with
    | "Observation" :: n :: v :: _ => m.insert n v
    | _ => m) {}
  out s!"herd observations: {obs.size}; shard {shard}/{nsh}; cap {cap}; prune {prune}; budget {budget}"
  if args.contains "ledger" then
    let bw := args.contains "bytewise"
    let seed := args.contains "seed"
    if shard == 0 then
      for (nm, T, R) in Ledger.dslChecks do
        let P := T.prog
        out s!"DSL {nm} same={wordsOf P == wordsOf R && regsN P == regsN R && memN P == memN R}"
      for (s, i) in Ledger.dslAsm do
        let same := match parseInstr {} s.toList with
          | .ok (_, .it (.ins j)) => (enc i).isSome && enc j == enc i
          | _ => false
        out s!"DSLASM {s} same={same}"
    for (row, k) in Ledger.rows.zipIdx do
      if k % nsh == shard && (only == "" || row.name == only) then
        ledgerRow repo obs row prune bw seed budget maxPaths walkOnly
    for ((nm, f), j) in Ledger.gFiles.zipIdx do
      if (Ledger.rows.length + j) % nsh == shard && (only == "" || nm == only) then
        ledgerGFile repo nm f prune bw seed budget maxPaths
    out s!"SUMMARY ledger shard {shard}/{nsh}"
    return 0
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
    -- the hand rows (no herd verdict): addrpo's forbidden outcome, mpPtr's runs, mpCheck's and mpCheckNoF's runs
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
                (walk1 F (fun _ => true) (laOf []) true rs).isSome).length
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

end Weak.Litmus.Runner

def main (args : List String) : IO UInt32 := Weak.Litmus.Runner.main args
