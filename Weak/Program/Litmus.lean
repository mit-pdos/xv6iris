/-
Weak/Program: **THE LITMUS CATALOGUE** over the one program representation `Program`: `Program.Lit.<test> : Program` for
exactly the programs a theorem uses —
* the 31 rows (30 programs: oota42 is stated over `Lit.lbdd`): lbdd, mpFF, lbCtrls, mpFFrr, sbFF, isa2F,
  wrcF, iriwF, w22F, coWW, coWR0, coWR, coRW1, coRW2, coRR, coRR2, lbDatas, mpFAddr, datarfi, addrpo, mixSca, mpPtr,
  mpAmoRlAq, mpFAmo, mpAmoCtrl, amoStorePart, mpAmoData, parInc, lbLrsc, lrScSc;
* `mpLoop` (`mpLoop_forbidden`);
* ten further rows: lbCtrlsBeq, wsub, armWeak, coh, seqT, lbfd59, rng, lbAcq, lbRel, ramAq (none needs Zalasr:
  lbAcq/lbRel/ramAq use the aq/rl bits of an AMO, which the model has);
* `mp`, `lb`, `sb` (the allowed witnesses `ref_{mp,lb,sb}_allowed`).
Every other test is the litmus runner's (Litmus/Runner.lean, not a theorem): herd's litmus tests, and, in its `ledger`
mode, the ledger rows that have no theorem (their programs in the driver: notes/progress/I5.md).  Each program here is
translated from its reference test (`RefTests`, `RefLitmus2` for ramAq; the sources:
notes/progress/I7-history-complete.md) with the same registers, widths and values, and is proved well formed
(`prog_wf`).

DEVIATIONS from RefTests, each also on the test:
* RAM ADDRESSES: RefTests' `X = 0x1000` … `D = 0x7000` are `locX = 0x80001000` … `locD = 0x80007000` (Program.Asm).
* THE END IDIOM: every hart's code ends with `j .` (`Program.code`); RefTests' harts just end.
* BRANCH TARGETS are the model's byte offsets, computed by THE resolver `Asm.assemble` (RefTests: absolute
  instruction indices); every row with a branch or jump is checked against `assemble` by the kernel (`<row>_asm`).
  lbfd59's `j` past the last instruction (RefTests `.jmp 7`) is a jump to the `j .`.
* `li r, v` with a small `v` is `addi r, x0, v`, as in RefTests' DSL.
* addrpo: hart 1's POINTER load is `lwu` (RefTests `lw`): `lw` would sign-extend `0x80003000` to a non-RAM address.
* mpPtr: hart 1's `li t, &z` is herd's expansion of a value ≥ 2^31 (`Asm.liSeq?`): `lui; slli 32; srli 32`
  (RefTests' single `addi` fitted only its small address `0x3000`); checked by the kernel (`mpPtr_asm`).
`lbdd_words`, `mpFF_words`, `mpLoop_words`: the encoded words of those three programs, as hex literals (kernel).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Program.Asm

namespace Weak.Program.Lit

open LeanRV64D LeanRV64D.Functions
open Weak.Program.Asm (lbu lh lhu lw lwu ld sh sw sd addi ori xor add beq bne j fRWRW fRR fRRW fWW fRWW lr sc amoswap
    amoadd amoor lui slli srli assemble Item)

/-- A program from RefTests-style data: registers and values as numbers. -/
def mk (harts : List (List instruction)) (regs : List (List (Nat × Nat))) (mem : List (Nat × BitVec 8) := []) :
    Program :=
  { harts, regs := regs.map (·.map fun p => (BitVec.ofNat 5 p.1, BitVec.ofNat 64 p.2)), mem }

/-- `n`-byte little-endian initial value `v` at `a` (RefTests `ini`). -/
def ini (a v : Nat) (n : Nat := 8) : List (Nat × BitVec 8) :=
  (List.range n).map fun k => (a + k, BitVec.ofNat 8 (v >>> (8 * k)))

/-! ## The 31 rows -/

/-- Row 2, LB+data+data (RefTests `lbdd`). -/
def lbdd : Program := Program.Lit.mk [[Program.Asm.lw 5 6, Program.Asm.sw 5 8], [Program.Asm.lw 5 6, Program.Asm.sw 5 8]] [[(6, locX), (8, locY)], [(6, locY), (8, locX)]]

/-- Row 8, `SAFE/MP+fence.w.w+fence.r.rw` (RefTests `mpFF`). -/
def mpFF : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.fWW, Program.Asm.sw 5 7], [Program.Asm.lw 5 6, fRRW, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX), (7, locY)], [(6, locY), (8, locX)]]

/-- Row 4, `BASIC_2_THREAD/LB+ctrls` (RefTests `lbCtrls`; `bne` to the next instruction). -/
def lbCtrls : Program := Program.Lit.mk [[Program.Asm.lw 5 6, Program.Asm.bne 5 0 4, Program.Asm.sw 7 8], [Program.Asm.lw 5 6, Program.Asm.bne 5 0 4, Program.Asm.sw 7 8]]
  [[(6, locX), (7, 1), (8, locY)], [(6, locY), (7, 1), (8, locX)]]

/-- Row 8′, the `fence r,r` reader (RefTests `mpFFrr`). -/
def mpFFrr : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.fWW, Program.Asm.sw 5 7], [Program.Asm.lw 5 6, Program.Asm.fRR, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX), (7, locY)], [(6, locY), (8, locX)]]

/-- Row 13, `BASIC_2_THREAD/SB+fence.rw.rws` (RefTests `sbFF`). -/
def sbFF : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.fRWRW, Program.Asm.lw 7 8], [Program.Asm.sw 5 6, Program.Asm.fRWRW, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX), (8, locY)], [(5, 1), (6, locY), (8, locX)]]

/-- Row 24, `SAFE/ISA2+fence.rw.rws` (RefTests `isa2F`). -/
def isa2F : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.fRWRW, Program.Asm.sw 5 7], [Program.Asm.lw 5 6, Program.Asm.fRWRW, Program.Asm.sw 7 8], [Program.Asm.lw 5 6, Program.Asm.fRWRW, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX), (7, locY)], [(6, locY), (7, 1), (8, locZ)], [(6, locZ), (8, locX)]]

/-- Row 24, `SAFE/WRC+fence.rw.rws` (RefTests `wrcF`). -/
def wrcF : Program := Program.Lit.mk [[Program.Asm.sw 5 6], [Program.Asm.lw 5 6, Program.Asm.fRWRW, Program.Asm.sw 7 8], [Program.Asm.lw 5 6, Program.Asm.fRWRW, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX)], [(6, locX), (7, 1), (8, locY)], [(6, locY), (8, locX)]]

/-- Row 25, `SAFE/IRIW+fence.r.rws` (RefTests `iriwF`). -/
def iriwF : Program := Program.Lit.mk [[Program.Asm.sw 5 6], [Program.Asm.lw 5 6, fRRW, Program.Asm.lw 7 8], [Program.Asm.sw 5 6], [Program.Asm.lw 5 6, fRRW, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX)], [(6, locX), (8, locY)], [(5, 1), (6, locY)], [(6, locY), (8, locX)]]

/-- Row 21′, `SAFE/2+2W+fence.w.ws` (RefTests `w22F`). -/
def w22F : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.fWW, Program.Asm.sw 7 8], [Program.Asm.sw 5 6, Program.Asm.fWW, Program.Asm.sw 7 8]]
  [[(5, 2), (6, locX), (7, 1), (8, locY)], [(5, 2), (6, locY), (7, 1), (8, locX)]]

/-- Row 22, `CO/CoWW` (RefTests `coWW`). -/
def coWW : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.sw 7 6]] [[(5, 1), (6, locX), (7, 2)]]

/-- Row 22, `CO/CoWR0` (RefTests `coWR0`). -/
def coWR0 : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.lw 7 6]] [[(5, 1), (6, locX)]]

/-- Row 22, `HAND/CoWR` (RefTests `coWR`, doublewords). -/
def coWR : Program := Program.Lit.mk [[Program.Asm.sd 5 6, Program.Asm.ld 7 6], [Program.Asm.sd 5 6]] [[(5, 1), (6, locX)], [(5, 2), (6, locX)]]

/-- Row 22, `CO/CoRW1` (RefTests `coRW1`). -/
def coRW1 : Program := Program.Lit.mk [[Program.Asm.lw 5 6, Program.Asm.sw 7 6]] [[(6, locX), (7, 1)]]

/-- Row 22, `CO/CoRW2` (RefTests `coRW2`). -/
def coRW2 : Program := Program.Lit.mk [[Program.Asm.sw 5 6], [Program.Asm.lw 5 6, Program.Asm.sw 7 6]] [[(5, 1), (6, locX)], [(6, locX), (7, 2)]]

/-- Row 22, `CO/CoRR` (RefTests `coRR`). -/
def coRR : Program := Program.Lit.mk [[Program.Asm.sw 5 6], [Program.Asm.lw 5 6, Program.Asm.lw 7 6]] [[(5, 1), (6, locX)], [(6, locX)]]

/-- Row 22, CoRR2 (SLR §2.3, four harts; RefTests `coRR2`). -/
def coRR2 : Program := Program.Lit.mk [[Program.Asm.addi 5 0 1, Program.Asm.sw 5 6], [Program.Asm.addi 5 0 2, Program.Asm.sw 5 6], [Program.Asm.lw 10 6, Program.Asm.lw 11 6], [Program.Asm.lw 10 6, Program.Asm.lw 11 6]]
  [[(6, locX)], [(6, locX)], [(6, locX)], [(6, locX)]]

/-- Row 3, `BASIC_2_THREAD/LB+datas` (RefTests `lbDatas`; fake dependency `xor; ori`). -/
def lbDatas : Program := Program.Lit.mk [[Program.Asm.lw 5 6, Program.Asm.xor 7 5 5, Program.Asm.ori 7 7 1, Program.Asm.sw 7 8], [Program.Asm.lw 5 6, Program.Asm.xor 7 5 5, Program.Asm.ori 7 7 1, Program.Asm.sw 7 8]]
  [[(6, locX), (8, locY)], [(6, locY), (8, locX)]]

/-- Row 9, `SAFE/MP+fence.w.w+addr` (RefTests `mpFAddr`). -/
def mpFAddr : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.fWW, Program.Asm.sw 5 7], [Program.Asm.lw 5 6, Program.Asm.xor 7 5 5, Program.Asm.add 10 9 7, Program.Asm.lw 8 10]]
  [[(5, 1), (6, locX), (7, locY)], [(6, locY), (9, locX)]]

/-- Row 16, manual `litmus_datarfi` (RefTests `datarfi`). -/
def datarfi : Program :=
  Program.Lit.mk [[Program.Asm.addi 6 0 1, Program.Asm.sw 6 8, Program.Asm.fWW, Program.Asm.sw 6 9], [Program.Asm.lw 10 9, Program.Asm.sw 10 18, Program.Asm.lw 11 18, Program.Asm.xor 12 11 11, Program.Asm.add 8 8 12, Program.Asm.lw 13 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY), (18, locZ)]]

/-- Row 18, manual `litmus:addrdatarfi_no` (RefTests `addrpo`): H0 `lw a0,0(s0); fence rw,rw; sw s2,0(s1)` ‖
H1 `li t1,1; lwu a1,0(s1); lw a2,0(a1); sw t1,0(s0)`, `s2 = &z`.  DEVIATION: hart 1's pointer load is `lwu`
(RefTests `lw`; `lw` would sign-extend `locZ = 0x80003000`). -/
def addrpo : Program := Program.Lit.mk [[Program.Asm.lw 10 8, Program.Asm.fRWRW, Program.Asm.sw 18 9], [Program.Asm.addi 6 0 1, lwu 11 9, Program.Asm.lw 12 11, Program.Asm.sw 6 8]]
  [[(8, locX), (9, locY), (18, locZ)], [(8, locX), (9, locY)]]

/-- Row 32 (= 26j), mixed-size SCA (RefTests `mixSca`): A `sb 1,(x)` ‖ B `sh 0x0202,(x)` ‖ C `lh a0,(x)`. -/
def mixSca : Program := Program.Lit.mk [[Program.Asm.sb 5 8], [Program.Asm.sh 5 8], [Program.Asm.lh 10 8]]
  [[(5, 1), (8, locX)], [(5, 0x0202), (8, locX)], [(8, locX)]]

/-- Row 38 (`mpPtr`): `p = locA` holds `&x` initially; H0 `ld a0,(p); ld a1,0(a0)` ‖
H1 `li t,&z; sd t,(p)`.  DEVIATION: `li t,&z` is herd's expansion `lui; slli 32; srli 32` (`mpPtr_asm`). -/
def mpPtr : Program := mk [[ld 10 8, ld 11 10], [lui 5 0x80003, slli 5 5 32, srli 5 5 32, sd 5 8]]
  [[(8, locA)], [(8, locA)]] (ini locA locX)

/-- Row 10, MP+amo.rl+amo.aq (RefTests `mpAmoRlAq`): H0 `li t1,1; sw t1,(x); amoswap.w.rl x0,t1,(y)` ‖
H1 `amoswap.w.aq a0,x0,(y); lw a1,(x)`. -/
def mpAmoRlAq : Program :=
  Program.Lit.mk [[Program.Asm.addi 6 0 1, Program.Asm.sw 6 8, amoswap 4 0 6 9 (rl := true)], [amoswap 4 10 0 9 (aq := true), Program.Asm.lw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 11, MP+fence.rw.w-amo+amo-fence.r.rw (RefTests `mpFAmo`). -/
def mpFAmo : Program :=
  Program.Lit.mk [[Program.Asm.addi 5 0 1, Program.Asm.sw 5 8, fRWW, amoswap 4 0 5 9], [Program.Asm.addi 7 0 2, amoswap 4 10 7 9, fRRW, Program.Asm.lw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 28c, MP+amo-ctrl+fence.r.r (RefTests `mpAmoCtrl`; `bnez a0,L; L:`). -/
def mpAmoCtrl : Program :=
  Program.Lit.mk [[Program.Asm.addi 5 0 2, amoswap 4 10 5 8, Program.Asm.bne 10 0 4, Program.Asm.addi 6 0 1, Program.Asm.sw 6 9], [Program.Asm.lw 11 9, Program.Asm.fRR, Program.Asm.lw 12 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 11b, AMO-store-part+fence.r.rw (RefTests `amoStorePart`). -/
def amoStorePart : Program :=
  Program.Lit.mk [[Program.Asm.addi 5 0 1, amoswap 4 10 5 9, fRRW, Program.Asm.addi 28 0 2, Program.Asm.sw 28 18], [Program.Asm.lw 10 18, Program.Asm.fRR, Program.Asm.lw 11 9]]
  [[(9, locY), (18, locZ)], [(9, locY), (18, locZ)]]

/-- Row 28, MP+amo-data+fence.r.r (RefTests `mpAmoData`). -/
def mpAmoData : Program :=
  Program.Lit.mk [[Program.Asm.addi 7 0 2, amoswap 4 10 7 8, Program.Asm.addi 5 10 5, Program.Asm.sw 5 9], [Program.Asm.lw 11 9, Program.Asm.fRR, Program.Asm.lw 12 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 23, Par-Inc (RefTests `parInc`): `amoadd.w _,1,(x)` ‖ same. -/
def parInc : Program := Program.Lit.mk [[Program.Asm.addi 5 0 1, amoadd 4 10 5 6], [Program.Asm.addi 5 0 1, amoadd 4 10 5 6]] [[(6, locX)], [(6, locX)]]

/-- Row 5, manual `litmus_lb_lrsc` (RefTests `lbLrsc`; doubleword LR/SC; init `x = z = 1`). -/
def lbLrsc : Program := Program.Lit.mk [[Program.Asm.ld 10 8, Program.Asm.lr 8 11 9, Program.Asm.sc 8 12 10 9, Program.Asm.sd 12 18], [Program.Asm.ld 13 18, Program.Asm.sd 13 8]]
  [[(8, locX), (9, locY), (18, locZ)], [(8, locX), (18, locZ)]] (Program.Lit.ini locX 1 ++ Program.Lit.ini locZ 1)

/-- Row 37, LR;SC-fail;SC (RefTests `lrScSc`): `lr.w a0,(x); sc.w a1,a2,(x); sc.w a3,a4,(x)`. -/
def lrScSc : Program := Program.Lit.mk [[Program.Asm.lr 4 10 8, Program.Asm.sc 4 11 12 8, Program.Asm.sc 4 13 14 8]] [[(8, locX), (12, 7), (14, 9)]]

/-! ## `mpLoop` -/

/-- MP in a loop (`mpLoop_forbidden`): H0 `sw x6,0(x12); fence w,w; sw x6,0(x13);
beq x0,x0,L` ‖ H1 `lw x10,0(x13); fence r,r; lw x11,0(x12); beq x0,x0,L`, `L` the loop head (BACKWARD, −12). -/
def mpLoop : Program := Program.Lit.mk [[Program.Asm.sw 6 12, Program.Asm.fWW, Program.Asm.sw 6 13, Program.Asm.beq 0 0 (-12)], [Program.Asm.lw 10 13, Program.Asm.fRR, Program.Asm.lw 11 12, Program.Asm.beq 0 0 (-12)]]
  [[(6, 1), (12, locX), (13, locY)], [(12, locX), (13, locY)]]

/-! ## Ten further rows -/

/-- Row 4′, the `beq` variant of LB+ctrls (RefTests `lbCtrlsBeq`). -/
def lbCtrlsBeq : Program := Program.Lit.mk [[Program.Asm.lw 5 6, Program.Asm.beq 5 0 4, Program.Asm.sw 7 8], [Program.Asm.lw 5 6, Program.Asm.beq 5 0 4, Program.Asm.sw 7 8]]
  [[(6, locX), (7, 1), (8, locY)], [(6, locY), (7, 1), (8, locX)]]

/-- Row 52, write subsumption (RefTests `wsub`). -/
def wsub : Program := Program.Lit.mk [[Program.Asm.addi 6 0 3, Program.Asm.addi 7 0 1, Program.Asm.sw 6 8, Program.Asm.fWW, Program.Asm.sw 7 9], [Program.Asm.addi 28 0 2, Program.Asm.lw 10 9, Program.Asm.sw 10 8, Program.Asm.sw 28 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 53, ARM-weak (Promising'17, three harts; RefTests `armWeak`). -/
def armWeak : Program := Program.Lit.mk [[Program.Asm.lw 10 8, Program.Asm.addi 5 0 1, Program.Asm.sw 5 8], [Program.Asm.lw 11 8, Program.Asm.sw 11 9], [Program.Asm.lw 12 9, Program.Asm.sw 12 8]]
  [[(8, locX)], [(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 57, COH (RefTests `coh`). -/
def coh : Program := Program.Lit.mk [[Program.Asm.addi 5 0 1, Program.Asm.sw 5 8, Program.Asm.lw 10 8], [Program.Asm.addi 5 0 2, Program.Asm.sw 5 8, Program.Asm.lw 10 8]] [[(8, locX)], [(8, locX)]]

/-- Row 58, SEQ (RefTests `seqT`): H0 `lw a,(x); li t,1; beq a,t,L; sw t,(x); L: lw u,(x); sw u,(y)`. -/
def seqT : Program := Program.Lit.mk [[Program.Asm.lw 10 8, Program.Asm.addi 5 0 1, Program.Asm.beq 10 5 8, Program.Asm.sw 5 8, Program.Asm.lw 11 8, Program.Asm.sw 11 9], [Program.Asm.lw 12 9, Program.Asm.sw 12 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 59, LBfd (RefTests `lbfd`): H0 `lw a,(x); bnez a,L1; li t,1; sw t,(y); j L2; L1: li t,1; sw t,(y); L2:`;
`L2` is the end idiom `j .`. -/
def lbfd59 : Program :=
  Program.Lit.mk [[Program.Asm.lw 10 8, Program.Asm.bne 10 0 16, Program.Asm.addi 5 0 1, Program.Asm.sw 5 9, Program.Asm.j 12, Program.Asm.addi 5 0 1, Program.Asm.sw 5 9], [Program.Asm.lw 11 9, Program.Asm.sw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 60, RNG (RefTests `rng`). -/
def rng : Program := Program.Lit.mk [[Program.Asm.lw 10 8, Program.Asm.addi 5 10 1, Program.Asm.sw 5 9], [Program.Asm.lw 11 9, Program.Asm.sw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 54, LBa (RefTests `lbAcq`): H0 `amoor.w.aq a0,x0,(x); li t,1; sw t,(y)`. -/
def lbAcq : Program := Program.Lit.mk [[amoor 4 10 0 8 (aq := true), Program.Asm.addi 5 0 1, Program.Asm.sw 5 9], [Program.Asm.lw 11 9, Program.Asm.sw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- Row 55, LBr (RefTests `lbRel`): H0 `lw a0,(x); li t,1; amoswap.w.rl x0,t,(y)`. -/
def lbRel : Program := Program.Lit.mk [[Program.Asm.lw 10 8, Program.Asm.addi 5 0 1, amoswap 4 0 5 9 (rl := true)], [Program.Asm.lw 11 9, Program.Asm.sw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-- RAM-AQ (RefLitmus2 `ramAq`): H0 `li t,1; amoswap.w.aq a0,t,(x); li t2,1; sw t2,(y)` ‖
H1 `lw b0,(y); fence r,r; lw b1,(x)`. -/
def ramAq : Program :=
  Program.Lit.mk [[Program.Asm.addi 5 0 1, amoswap 4 10 5 8 (aq := true), Program.Asm.addi 7 0 1, Program.Asm.sw 7 9], [Program.Asm.lw 10 9, Program.Asm.fRR, Program.Asm.lw 11 8]]
  [[(8, locX), (9, locY)], [(8, locX), (9, locY)]]

/-! ## The allowed witnesses -/

/-- Row 7, `BASIC_2_THREAD/MP` (RefTests `mp`). -/
def mp : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.sw 5 7], [Program.Asm.lw 5 6, Program.Asm.lw 7 8]] [[(5, 1), (6, locX), (7, locY)], [(6, locY), (8, locX)]]

/-- Row 1, `BASIC_2_THREAD/LB` (RefTests `lb`). -/
def lb : Program := Program.Lit.mk [[Program.Asm.lw 5 6, Program.Asm.sw 7 8], [Program.Asm.lw 5 6, Program.Asm.sw 7 8]]
  [[(6, locX), (7, 1), (8, locY)], [(6, locY), (7, 1), (8, locX)]]

/-- Row 12, `BASIC_2_THREAD/SB` (RefTests `sbT`). -/
def sb : Program := Program.Lit.mk [[Program.Asm.sw 5 6, Program.Asm.lw 7 8], [Program.Asm.sw 5 6, Program.Asm.lw 7 8]]
  [[(5, 1), (6, locX), (8, locY)], [(5, 1), (6, locY), (8, locX)]]

/-! ## Well-formedness -/

theorem lbdd_wf : lbdd.wf := by prog_wf
theorem mpFF_wf : mpFF.wf := by prog_wf
theorem lbCtrls_wf : lbCtrls.wf := by prog_wf
theorem mpFFrr_wf : mpFFrr.wf := by prog_wf
theorem sbFF_wf : sbFF.wf := by prog_wf
theorem isa2F_wf : isa2F.wf := by prog_wf
theorem wrcF_wf : wrcF.wf := by prog_wf
theorem iriwF_wf : iriwF.wf := by prog_wf
theorem w22F_wf : w22F.wf := by prog_wf
theorem coWW_wf : coWW.wf := by prog_wf
theorem coWR0_wf : coWR0.wf := by prog_wf
theorem coWR_wf : coWR.wf := by prog_wf
theorem coRW1_wf : coRW1.wf := by prog_wf
theorem coRW2_wf : coRW2.wf := by prog_wf
theorem coRR_wf : coRR.wf := by prog_wf
theorem coRR2_wf : coRR2.wf := by prog_wf
theorem lbDatas_wf : lbDatas.wf := by prog_wf
theorem mpFAddr_wf : mpFAddr.wf := by prog_wf
theorem datarfi_wf : datarfi.wf := by prog_wf
theorem addrpo_wf : addrpo.wf := by prog_wf
theorem mixSca_wf : mixSca.wf := by prog_wf
theorem mpPtr_wf : mpPtr.wf := by prog_wf
theorem mpAmoRlAq_wf : mpAmoRlAq.wf := by prog_wf
theorem mpFAmo_wf : mpFAmo.wf := by prog_wf
theorem mpAmoCtrl_wf : mpAmoCtrl.wf := by prog_wf
theorem amoStorePart_wf : amoStorePart.wf := by prog_wf
theorem mpAmoData_wf : mpAmoData.wf := by prog_wf
theorem parInc_wf : parInc.wf := by prog_wf
theorem lbLrsc_wf : lbLrsc.wf := by prog_wf
theorem lrScSc_wf : lrScSc.wf := by prog_wf
theorem mpLoop_wf : mpLoop.wf := by prog_wf
theorem lbCtrlsBeq_wf : lbCtrlsBeq.wf := by prog_wf
theorem wsub_wf : wsub.wf := by prog_wf
theorem armWeak_wf : armWeak.wf := by prog_wf
theorem coh_wf : coh.wf := by prog_wf
theorem seqT_wf : seqT.wf := by prog_wf
theorem lbfd59_wf : lbfd59.wf := by prog_wf
theorem rng_wf : rng.wf := by prog_wf
theorem lbAcq_wf : lbAcq.wf := by prog_wf
theorem lbRel_wf : lbRel.wf := by prog_wf
theorem ramAq_wf : ramAq.wf := by prog_wf
theorem mp_wf : mp.wf := by prog_wf
theorem lb_wf : lb.wf := by prog_wf
theorem sb_wf : sb.wf := by prog_wf

/-! ## The branches and `li` through THE resolver (kernel) -/

theorem lbCtrls_asm : (assemble [.ins (lw 5 6), .br .BNE 5 0 "L", .lbl "L", .ins (sw 7 8)],
    assemble [.ins (lw 5 6), .br .BNE 5 0 "L", .lbl "L", .ins (sw 7 8)]) =
      (.ok (lbCtrls.prog 0), .ok (lbCtrls.prog 1)) := by kernel_rfl
theorem lbCtrlsBeq_asm : (assemble [.ins (lw 5 6), .br .BEQ 5 0 "L", .lbl "L", .ins (sw 7 8)],
    assemble [.ins (lw 5 6), .br .BEQ 5 0 "L", .lbl "L", .ins (sw 7 8)]) =
      (.ok (lbCtrlsBeq.prog 0), .ok (lbCtrlsBeq.prog 1)) := by kernel_rfl
theorem mpAmoCtrl_asm : assemble [.li 5 2, .ins (amoswap 4 10 5 8), .br .BNE 10 0 "L", .lbl "L", .li 6 1,
    .ins (sw 6 9)] = .ok (mpAmoCtrl.prog 0) := by kernel_rfl
theorem seqT_asm : assemble [.ins (lw 10 8), .li 5 1, .br .BEQ 10 5 "L", .ins (sw 5 8), .lbl "L", .ins (lw 11 8),
    .ins (sw 11 9)] = .ok (seqT.prog 0) := by kernel_rfl
theorem lbfd59_asm : assemble [.ins (lw 10 8), .br .BNE 10 0 "L1", .li 5 1, .ins (sw 5 9), .jal 0 "L2",
    .lbl "L1", .li 5 1, .ins (sw 5 9), .lbl "L2"] = .ok (lbfd59.prog 0) := by kernel_rfl
theorem mpLoop_asm : (assemble [.lbl "L", .ins (sw 6 12), .ins fWW, .ins (sw 6 13), .br .BEQ 0 0 "L"],
    assemble [.lbl "L", .ins (lw 10 13), .ins fRR, .ins (lw 11 12), .br .BEQ 0 0 "L"]) =
      (.ok (mpLoop.prog 0), .ok (mpLoop.prog 1)) := by kernel_rfl
theorem mpPtr_asm : assemble [.li 5 locZ, .ins (sd 5 8)] = .ok (mpPtr.prog 1) := by kernel_rfl

/-! ## The binaries (kernel): the words of `lbdd`, `mpFF`, `mpLoop` -/

theorem lbdd_words : (lbdd.words 0, lbdd.words 1) =
    ([0x32283#32, 0x542023#32, 0x6f#32], [0x32283#32, 0x542023#32, 0x6f#32]) := by decide +kernel
theorem mpFF_words : (mpFF.words 0, mpFF.words 1) =
    ([0x532023#32, 0x110000f#32, 0x53a023#32, 0x6f#32], [0x32283#32, 0x230000f#32, 0x42383#32, 0x6f#32]) := by
  decide +kernel
theorem mpLoop_words : (mpLoop.words 0, mpLoop.words 1) =
    ([0x662023#32, 0x110000f#32, 0x66a023#32, 0xfe000ae3#32, 0x6f#32],
     [0x6a503#32, 0x220000f#32, 0x62583#32, 0xfe000ae3#32, 0x6f#32]) := by decide +kernel

end Weak.Program.Lit
