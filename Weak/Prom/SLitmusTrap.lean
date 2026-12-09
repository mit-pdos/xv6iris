/-
Weak/Prom: **THE TRAP-PATH PROGRAMS** (plan item 6, notes/HANDOFF.md §4; notes/progress/I6.md): `Prog.Lit.trapLb`
and `Prog.Lit.trapOota`, with the two Zicsr mnemonics they use.  Same namespaces and conventions as `SAsm`/`SLitmus`
(RAM addresses `locX`…, the `j .` end idiom of `SProg.code`, `prog_wf`); a separate leaf module so that nothing above
`SLitmus` rebuilds.
* `csrw csr, rs1` = `csrrw x0, csr, rs1` and `csrr rd, csr` = `csrrs rd, csr, x0`: the model's own
  `CSRReg (csr, rs1, rd, op)` (Defs.lean:449; `execute_CSRReg`, InstsEnd.lean:18609-18611; `doCSR`,
  ZicsrInsts.lean:22238: with `rd = x0` a `csrrw` does not read the CSR, with `rs1 = x0` a `csrrs` does not write it).
* Each program's hart 0 installs its own M-mode trap handler with `csrw mtvec` (the power-on `mtvec` is 0, SProg.lean
  `file_mtvec_eq`, where fetches fault forever).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SLitmus

namespace Weak.Prom.Prog.Asm

open LeanRV64D LeanRV64D.Functions

/-- `csrw csr, rs1` (`csrrw x0, csr, rs1`). -/
abbrev csrw (csr : BitVec 12) (rs1 : Nat) : instruction := .CSRReg (csr, X rs1, X 0, .CSRRW)
/-- `csrr rd, csr` (`csrrs rd, csr, x0`). -/
abbrev csrr (rd : Nat) (csr : BitVec 12) : instruction := .CSRReg (csr, X 0, X rd, .CSRRS)
/-- `mtvec`, the M-mode trap vector (direct mode: the handler's address, 4-aligned). -/
abbrev csrMtvec : BitVec 12 := 0x305
/-- `mtval`, the M-mode trap value (a load access fault writes the faulting address, PlatformConfig.lean:4507). -/
abbrev csrMtval : BitVec 12 := 0x343

end Weak.Prom.Prog.Asm

namespace Weak.Prom.Prog.Lit

open LeanRV64D LeanRV64D.Functions
open Weak.Prom.Prog.Asm (lw lwu sw fRWRW csrw csrr csrMtvec csrMtval)

/-- **trapLb** (plan item 6; notes/HANDOFF.md §4): LOAD BUFFERING THROUGH A TRAP HANDLER.
H0 `csrw mtvec, t2; lwu a1, 0(s0); lb a2, 0(a1); sw t1, 0(s1)` ‖ H1 `lw a0, 0(s1); fence rw,rw; sw t1, 0(s0)`;
`s0 = &x`, `s1 = &y`, `t1 = 1`, `t2 = codeBase 0 + 12`: the handler is H0's `sw`, the instruction right after the
dereference, so it runs whether or not the dereference faults.  `x = &z` initially (4 bytes): the dereference reads RAM
when `a1 = &z` and is a LOAD ACCESS FAULT when `a1 = 1` (address 1 is in no `bootPMA` region; the model's PMA check
throws before any memory request, Mem.lean:264-269, :406-411).  It is addrpo (row 18) with the harts swapped, the
stored pointer `1` for `&z`, and `mtvec` at the store.  (`lb` is written `Asm.lb`: `lb` is the program `Lit.lb`.) -/
def trapLb : SProg := mk [[csrw csrMtvec 7, lwu 11 8, Asm.lb 12 11, sw 6 9], [lw 10 9, fRWRW, sw 6 8]]
  [[(6, 1), (7, codeBase 0 + 12), (8, locX), (9, locY)], [(6, 1), (8, locX), (9, locY)]] (ini locX locZ 4)

/-- **trapOota** (plan item 6): AN OUT-OF-THIN-AIR VALUE THROUGH `mtval`.  H0 `csrw mtvec, t2; lwu a1, 0(s0);
lb a2, 0(a1); csrr a3, mtval; sw a3, 0(s1)` ‖ H1 `lw a0, 0(s1); sw a0, 0(s0)`; `t2 = codeBase 0 + 12` (the handler is
the `csrr`), `x = &z` initially.  No store writes 42 unless its hart read 42 (cf. `oota42`, `Lit.lbdd`); a dereference
of 42 faults and writes `mtval := 42`. -/
def trapOota : SProg := mk [[csrw csrMtvec 7, lwu 11 8, Asm.lb 12 11, csrr 13 csrMtval, sw 13 9], [lw 10 9, sw 10 8]]
  [[(7, codeBase 0 + 12), (8, locX), (9, locY)], [(8, locX), (9, locY)]] (ini locX locZ 4)

theorem trapLb_wf : trapLb.wf := by prog_wf
theorem trapOota_wf : trapOota.wf := by prog_wf

end Weak.Prom.Prog.Lit
