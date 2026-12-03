/-
Weak/Prom: **Base** — the vocabulary machine v2 takes from the Rocq-era port: the byte image and dependency sources
(`Image`, `Dsrc`, `writesIn`, `latest`, … from `Weak/WeakMem.lean`) and syntactic dependency tracking (`deps*`,
`dsrcOfNum`, `OpRoles`, … from `Weak/WeakDeps.lean`).  Extracted verbatim (names, namespaces and proofs unchanged) when
Weak/ was cut down to the Sail line; the source modules are on the jj bookmark `weak-archive`.  The Sail-side helpers
are in `Weak/Prom/BaseSail.lean`.  Imports exactly what `WeakMem.lean` imported, so nothing downstream of
`Machine.lean` sees more of MachCSL than before.
-/
import MachCSL.SetSolver
import MachCSL.StdppList
import MachCSL.Rel
-- ===== from Weak/WeakMem.lean (the declarations Weak/Prom uses) =====
namespace Weak
open MachCSL MachCSL.Stdpp Iris.Std
/-- THE DEPENDENCY SOURCE VOCABULARY (deps design §2.2).  `DReg r`: a general-
purpose register (PARM's `rmap` entry); `DLdRes`: this instruction's load result
(PARM's `res`, banked in `wLdv` and reset by `LInstr`).  Register names (Rocq
`wreg`) and agents (Rocq `agent`) are `Nat`. -/
inductive Dsrc where
  | DReg (r : Nat)
  | DLdRes
  deriving DecidableEq, Inhabited
/-- The era-initial image: a partial function on addresses (see the Rocq note:
the interpreter converts at the seam, so this is a function, not a map). -/
abbrev Image : Type := Int → Option (BitVec 8)
/-- W13 (E) (D45 RULED (a) [OWN.16]): the kind of an I/O-class event.  `rd`/`wr` are a hart's
MMIO load/store; `dev` is a device-side fabric move (a PLIC pin delivery, a disk START/COMMIT, a
UART-thread move — D49 RULED (a): emitted in the ISSUING row).  The ISA is silent on `dev`
events (model-only, STRONGER than silence, D45). -/
inductive IoKind where
  | rd
  | wr
  | dev
  deriving DecidableEq, Inhabited
end Weak

-- ===== from Weak/WeakDeps.lean (the declarations Weak/Prom uses) =====
namespace Weak
/-- Bits `[hi:lo]` of the word, as a nonnegative `Int` (deviation 3). -/
def ibits (w : BitVec 32) (hi lo : Nat) : Int :=
  (((w.toNat >>> lo) % 2 ^ (hi - lo + 1) : Nat) : Int)
inductive OpRoles where
  | ORnone
  | ORload   (rd rs1 : Int)
  | ORstore  (rs1 rs2 : Int)
  | ORamo    (rd rs1 rs2 : Int)
  | ORbranch (rs1 rs2 : Int)
  | ORjalr   (rd rs1 : Int)
  | ORjal    (rd : Int)
  | ORalu    (rd : Int) (srcs : List Int)
  /-- DEC-6: a Zicsr access.  `p` is the CSR's PSEUDO-REGISTER, written from `srcs`; `rd` is
  the GPR destination that receives the OLD `p` (`rd = 0` — xv6's `csrw` — means there is
  none).  TWO destinations, which is why it needs a constructor of its own: `depsRd` hands
  out the first, `depsRd2` the second.  A PURE read (`csrr rd,csr`) writes no CSR and stays
  an ordinary `ORalu rd [p]`. -/
  | ORcsr    (p : Int) (srcs : List Int) (rd : Int)
  deriving DecidableEq, Inhabited, Repr
open OpRoles
/-- `x0` IS NEVER A SOURCE AND NEVER A DESTINATION.  Every consumer goes through this and
`dsrcOfNum`, so the rule is implemented once. -/
def wregOfNum (n : Int) : Option Nat :=
  if n = 0 then none else some n.toNat
def dsrcOfNum (n : Int) : List Dsrc :=
  match wregOfNum n with
  | some r => [.DReg r]
  | none => []
def dsrcsOfNums (l : List Int) : List Dsrc :=
  (l.map dsrcOfNum).flatten
/-- THE `satp` PSEUDO-REGISTER (DEC-5).  `32` is one past `x31`; `wreg` is `Nat` and every
consumer of it (`WeakMem.Wstate.wRegv`, `WeakRvwmoConf.ds_prov`) is a map read through a
default, so the number is simply a fresh key — there is no 32-entry structure anywhere to
overflow. -/
def SATP : Int := 32
/-! ... AND THE REST OF THE CSR FILE (DEC-6).  `32 .. 52`, one per CSR the image touches,
with the S-&M-aliases sharing a key because they are the same physical register (`sstatus`
is a view of `mstatus`).  Every one is `≥ 32`, so `wregOfNum` never drops one and none can
collide with a GPR. -/
def SEPC       : Int := 33
def MEPC       : Int := 34
def SSCRATCH   : Int := 35
def MSCRATCH   : Int := 36
def STVEC      : Int := 37
def MTVEC      : Int := 38
/-- `sstatus` too — one physical CSR. -/
def MSTATUS    : Int := 39
/-- `sie` too. -/
def MIE        : Int := 40
/-- `sip` too. -/
def MIP        : Int := 41
def MEDELEG    : Int := 42
def MIDELEG    : Int := 43
def PMPADDR0   : Int := 44
def PMPCFG0    : Int := 45
def MCOUNTEREN : Int := 46
def MENVCFG    : Int := 47
def MHARTID    : Int := 48
def TIME       : Int := 49
def SCAUSE     : Int := 50
def STVAL      : Int := 51
def STIMECMP   : Int := 52
/-- The `wreg` a pseudo-register number denotes.  `wreg` is `Nat` and every consumer is a map
read through a default, so these are simply fresh keys (DEC-5's note, unchanged). -/
def wcsr (n : Int) : Nat := n.toNat
/-- ppo 11 — the CONTROL sources: a conditional branch's two comparands and an indirect jump's
base register.  Emitted at the ANNOUNCE node (`LInstr`), so it fires on the TAKEN AND THE
NOT-TAKEN arm alike (PARM's `step_if` is likewise unconditional). -/
def depsCtrl (r : OpRoles) : List Dsrc :=
  match r with
  | ORbranch rs1 rs2 => dsrcsOfNums [rs1, rs2]
  | ORjalr _ rs1 => dsrcOfNum rs1
  | _ => []
/-- THE ADDRESS SOURCES of a memory access — the ONE place a base register is read as such,
for EVERY memory role (load, store, AMO alike).  Two consumers sit on top of it and they want
different halves of D-8: `depsAsrc` (the ppo-9 operand list that goes on the memory LABEL)
masks the load arm off, `depsRd` (F5', below) uses it raw. -/
def depsAddr (r : OpRoles) : List Dsrc :=
  match r with
  | ORload _ rs1 | ORstore rs1 _ | ORamo _ rs1 _ => dsrcOfNum rs1
  | _ => []
/-- ppo 10 — the DATA sources of a store. -/
def depsVsrc (r : OpRoles) : List Dsrc :=
  match r with
  | ORstore _ rs2 => dsrcOfNum rs2
  | ORamo _ _ rs2 => dsrcOfNum rs2
  | _ => []
/-- PARM's `step_assign` — the destination register and the sources whose views it inherits.
`none` means "this instruction has no dependency destination", in which case every `RegWrite`
of it stays `LSilent`.

* `ORload` — F5', TRANSITIVE PROVENANCE THROUGH LOAD ADDRESSES.  RVWMO rule 9 orders a load
  after the registers its ADDRESS was computed from, and rules 9/10 order a later store after
  the load's RESULT; composing them, the store depends on the address registers too.  D-8
  keeps those sources OFF the `LLoad` label (the PTE read is indistinguishable there), so the
  composition has to be recorded on the RESULT REGISTER instead: `rd`'s provenance is the load
  event PLUS the load's address sources — the very list `depsAddr` hands a store.  Composing
  rules 9 and 10 is RVWMO-honest, so this only raises a dependency view / adds a dep edge,
  never removes one.
* `ORamo` — needs no such patch: its address sources are already on the `LAmoLd`/`LAmoSt`
  LABELS (`depsAsrc`), so a chain through an AMO's `rd` is pinned by two dep edges and gmo's
  transitivity.
* `ORjal`/`ORjalr` — D-4/DEC-3: the link value is PC-derived, so no source — but the write
  still OVERWRITES `rd`'s view, which is PARM's `step_assign`.
* `ORcsr` — DEC-6: the CSR destination.  `p ≥ 32`, so `wregOfNum` always succeeds; the GPR
  destination is `depsRd2`'s. -/
def depsRd (r : OpRoles) : Option (Nat × List Dsrc) :=
  match r with
  | ORload rd rs1 =>
      match wregOfNum rd with
      | some w => some (w, .DLdRes :: depsAddr (ORload rd rs1))
      | none => none
  | ORamo rd _ _ =>
      match wregOfNum rd with
      | some w => some (w, [.DLdRes])
      | none => none
  | ORjal rd | ORjalr rd _ =>
      match wregOfNum rd with
      | some w => some (w, [])
      | none => none
  | ORalu rd srcs =>
      match wregOfNum rd with
      | some w => some (w, dsrcsOfNums srcs)
      | none => none
  | ORcsr p srcs _ =>
      match wregOfNum p with
      | some w => some (w, dsrcsOfNums srcs)
      | none => none
  | ORnone | ORstore _ _ | ORbranch _ _ => none
/-- THE SECOND DESTINATION (DEC-6).  Only a Zicsr access has one: a `csrrw/csrrs/csrrc(+i)`
with `rd ≠ x0` also writes `rd`, with the CSR's OLD value — so `rd` inherits the CSR
pseudo-register's provenance.  `none` for every other role, which is why
`WeakEvLang.erw_of`'s extra lookup changes nothing outside the CSR forms. -/
def depsRd2 (r : OpRoles) : Option (Nat × List Dsrc) :=
  match r with
  | ORcsr p _ rd =>
      match wregOfNum rd with
      | some w => some (w, dsrcOfNum p)
      | none => none
  | _ => none
/-- THE TABLE: the CSR number xv6 touches ↦ its pseudo-register.  Anything NOT here is D-4
(no role at all) — that is where the un-modelled remainder of the 4096-entry CSR space lives.
`sstatus`/`mstatus`, `sie`/`mie` and `sip`/`mip` deliberately share a row: they are one
physical register, and the Sail model has only the M-mode one. -/
def csrReg (c : Int) : Option Int :=
  match c with
  | 0x180 => some SATP
  | 0x141 => some SEPC
  | 0x341 => some MEPC
  | 0x140 => some SSCRATCH
  | 0x340 => some MSCRATCH
  | 0x105 => some STVEC
  | 0x305 => some MTVEC
  | 0x100 | 0x300 => some MSTATUS
  | 0x104 | 0x304 => some MIE
  | 0x144 | 0x344 => some MIP
  | 0x302 => some MEDELEG
  | 0x303 => some MIDELEG
  | 0x3b0 => some PMPADDR0
  | 0x3a0 => some PMPCFG0
  | 0x306 => some MCOUNTEREN
  | 0x30a => some MENVCFG
  | 0xf14 => some MHARTID
  | 0xc01 => some TIME
  | 0x142 => some SCAUSE
  | 0x143 => some STVAL
  | 0x14d => some STIMECMP
  | _ => none
/-- The funct12 fields of the two returns. -/
def f12Sret : Int := 0x102
def f12Mret : Int := 0x302
/-- A Zicsr access on a TABLE CSR `p`.  `ORcsr p srcs rd` carries both destinations; `rd = 0`
(xv6's `csrw`) collapses it to the CSR alone. -/
def depsOfCsr (p : Int) (w : BitVec 32) : OpRoles :=
  let rd  := ibits w 11 7
  let rs1 := ibits w 19 15
  match ibits w 14 12 with
  | 1 => ORcsr p [rs1] rd                 -- csrrw  — xv6's `csrw csr,rs1`
  | 5 => ORcsr p [] rd                    -- csrrwi — an immediate source
  | 2 | 3 =>                              -- csrrs / csrrc
      if rs1 = 0
      then ORalu rd [p]                   --   `csrr rd,csr` — a pure read
      else ORcsr p [rs1, p] rd            --   a read-modify-write
  | 6 | 7 =>                              -- csrrsi / csrrci
      if rs1 = 0
      then ORalu rd [p]
      else ORcsr p [p] rd
  | _ => ORnone                           -- funct3 = 000/100: not Zicsr
/-- THE WHOLE SYSTEM OPCODE.  Three cases: the two returns (a JALR-LIKE role on the
resumption-PC CSR, so `depsCtrl` picks it up — DEC-6), a Zicsr access on a table CSR, and D-4
for everything else.  Not a CSR access (`funct3 = 0`): `sret`/`mret` resume at `sepc`/`mepc`,
the role is `ORjalr 0 <that CSR>`, whose `depsCtrl` is the base register — the existing
control path, no new machinery; link register `x0`: neither writes a GPR;
`ecall`/`ebreak`/`wfi`/`sfence.vma` keep D-4. -/
def depsOfSystem (w : BitVec 32) : OpRoles :=
  let c := ibits w 31 20
  if ibits w 14 12 = 0
  then
    (if c = f12Sret then ORjalr 0 SEPC
     else if c = f12Mret then ORjalr 0 MEPC
     else ORnone)
  else match csrReg c with
       | some p => depsOfCsr p w
       | none => ORnone                   -- D-4: a CSR outside the table
def depsOfBase (w : BitVec 32) : OpRoles :=
  let rd  := ibits w 11 7
  let rs1 := ibits w 19 15
  let rs2 := ibits w 24 20
  match ibits w 6 0 with
  | 3  => ORload rd rs1                   -- LOAD:      lb/lh/lw/ld/...
  | 35 => ORstore rs1 rs2                 -- STORE:     sb/sh/sw/sd
  | 99 => ORbranch rs1 rs2                -- BRANCH
  | 103 => ORjalr rd rs1                  -- JALR
  | 111 => ORjal rd                       -- JAL
  | 55 => ORalu rd []                     -- LUI
  | 23 => ORalu rd []                     -- AUIPC
  | 19 => ORalu rd [rs1]                  -- OP-IMM
  | 27 => ORalu rd [rs1]                  -- OP-IMM-32
  | 51 => ORalu rd [rs1, rs2]             -- OP     (incl. M)
  | 59 => ORalu rd [rs1, rs2]             -- OP-32  (incl. M)
  | 47 =>                                 -- AMO (A extension)
      if ibits w 31 27 = 2
      then ORload rd rs1                  --   lr.w / lr.d
      else ORamo rd rs1 rs2               --   sc.*, amo*.*
  | 115 => depsOfSystem w                 -- SYSTEM (Zicsr, sret/mret)
  | _ => ORnone       -- MISC-MEM (fence), F/D, anything unrecognised
/-! ### 4b. The C extension.

The three quadrants, by `op = bits[1:0]` and `funct3 = bits[15:13]`.  A primed register field
`rd'`/`rs1'`/`rs2'` denotes `x8 + field`. -/
def creg (n : Int) : Int := 8 + n
def depsOfC0 (w : BitVec 32) : OpRoles :=
  let rd_  := creg (ibits w 4 2)
  let rs1_ := creg (ibits w 9 7)
  match ibits w 15 13 with
  | 0 => -- c.addi4spn rd', sp, nzuimm.  `nzuimm = 0` (bits `[12:5]`) is the RESERVED
         -- encoding — in particular the all-zero halfword, which is the canonical illegal
         -- instruction — so it takes no role.
      if ibits w 12 5 = 0 then ORnone else ORalu rd_ [2]
  | 2 => ORload rd_ rs1_                  -- c.lw
  | 3 => ORload rd_ rs1_                  -- c.ld
  | 6 => ORstore rs1_ rd_                 -- c.sw
  | 7 => ORstore rs1_ rd_                 -- c.sd
  | _ => ORnone                           -- c.fld/c.fsd/reserved
def depsOfC1 (w : BitVec 32) : OpRoles :=
  let rd   := ibits w 11 7
  let rd_  := creg (ibits w 9 7)
  let rs2_ := creg (ibits w 4 2)
  match ibits w 15 13 with
  | 0 => ORalu rd [rd]                    -- c.addi (c.nop at rd = 0)
  | 1 => ORalu rd [rd]                    -- c.addiw (RV64; DEC-1)
  | 2 => ORalu rd []                      -- c.li
  | 3 => if rd = 2
         then ORalu 2 [2]                 -- c.addi16sp
         else ORalu rd []                 -- c.lui
  | 4 =>
      match ibits w 11 10 with
      | 0 => ORalu rd_ [rd_]              -- c.srli
      | 1 => ORalu rd_ [rd_]              -- c.srai
      | 2 => ORalu rd_ [rd_]              -- c.andi
      | _ =>
          if ibits w 12 12 = 0
          then ORalu rd_ [rd_, rs2_]      -- c.sub/c.xor/c.or/c.and
          else if ibits w 6 5 ≤ 1
               then ORalu rd_ [rd_, rs2_] -- c.subw/c.addw
               else ORnone                -- reserved
  | 5 => ORnone                           -- c.j — jal x0, no rd
  | 6 => ORbranch rd_ 0                   -- c.beqz
  | 7 => ORbranch rd_ 0                   -- c.bnez
  | _ => ORnone
def depsOfC2 (w : BitVec 32) : OpRoles :=
  let rd  := ibits w 11 7
  let rs2 := ibits w 6 2
  match ibits w 15 13 with
  | 0 => ORalu rd [rd]                    -- c.slli
  | 2 => ORload rd 2                      -- c.lwsp
  | 3 => ORload rd 2                      -- c.ldsp
  | 4 =>
      if ibits w 12 12 = 0
      then (if rs2 = 0
            then ORjalr 0 rd              -- c.jr rs1
            else ORalu rd [rs2])          -- c.mv
      else (if rs2 = 0
            then (if rd = 0
                  then ORnone             -- c.ebreak
                  else ORjalr 1 rd)       -- c.jalr — link is x1
            else ORalu rd [rd, rs2])      -- c.add
  | 6 => ORstore 2 rs2                    -- c.swsp
  | 7 => ORstore 2 rs2                    -- c.sdsp
  | _ => ORnone                           -- c.fldsp/c.fsdsp/reserved
def depsOfBits (w : BitVec 32) : OpRoles :=
  match ibits w 1 0 with
  | 0 => depsOfC0 w
  | 1 => depsOfC1 w
  | 2 => depsOfC2 w
  | _ => depsOfBase w
/-- THE TOTAL FORM the language uses: no announced word yet (the hart is at an instruction
boundary, or the fetch has not been announced) means NO dependency role — the safe
under-approximation again. -/
def depsOfIb (ib : Option (BitVec 32)) : OpRoles :=
  match ib with
  | some w => depsOfBits w
  | none => ORnone
end Weak
