/-
Weak/Program: **THE CHECKED MESSAGE-PASSING PROGRAM** `Program.Lit.mpCheck` (the owner's request: "a new version of
this litmus [mpFF] that checks in the reader that the data and the flag are the same, by invoking an illegal
instruction if they aren't", "in addition" to mpFF), and its fence-free POSITIVE CONTROL `Program.Lit.mpCheckNoF`
(driver evidence only: the litmus runner must see its check fire).  A separate leaf module (the `LitmusTrap` pattern),
so that nothing above `Program.Litmus` rebuilds.  Same namespaces and conventions as `Program.Asm`/`Program.Litmus`
(RAM addresses `locX`…, the `j .` end idiom of `Program.code`, `prog_wf`, branch targets checked against THE resolver
`Asm.assemble` by the kernel).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Program.Litmus

namespace Weak.Program.Lit

open LeanRV64D LeanRV64D.Functions
open Weak.Program.Asm (lw sw beq bne j fWW fRRW assemble Item)

/-- **mpCheck**: row 8's mpFF (MP+fence.w.w+fence.r.rw) whose READER CHECKS what it read and runs an illegal
instruction if the check fails.  H0 `sw x5,0(x6); fence w,w; sw x5,0(x7)` (mpFF's writer, `x5 = 1`) ‖
H1 `lw x5,0(x6); fence r,rw; lw x7,0(x8); beq x5,x0,done; bne x5,x7,bad; j done; bad: ILLEGAL 0; done:`, with
`x = locX`, `y = locY`, `x5` the flag, `x7` the data.  The check is "if the flag is set, the data equals it" (plain
`x5 = x7` fails on a legal run: flag 0, data 1).  `done` is the end idiom `j .` that `Program.code` appends
(`endPC 1`), reached by a `j` over `bad`, so that a run that passes the check runs to its end (`ranL`).
The program text holds `ILLEGAL 0` (the model's constructor, Defs.lean:346) as the word `0` (`encdec_forwards`,
PlatformConfig.lean:4269).  The model fetches 4 bytes there (Ziccif, aligned PC: Fetch.lean:253-265) and decodes the
parcel `0x0000` as `C_ILLEGAL` (`isRVC 0x0000`, Fetch.lean:214-215; `C_ADDI4SPN` needs `nzimm ≠ 0`,
InstsEnd.lean:13011-13018), which executes `Illegal_Instruction` (InstsEnd.lean:18555-18556): illegal under any
`misa.C`.  `mpCheck_forbidden` states that no hart (0 or 1) FETCHES that address or enters a trap (`O_mpCheck`),
so the verdict does not depend on the decoder. -/
def mpCheck : Program :=
  mk [[sw 5 6, fWW, sw 5 7], [lw 5 6, fRRW, lw 7 8, beq 5 0 16, bne 5 7 8, j 8, .ILLEGAL 0]]
    [[(5, 1), (6, locX), (7, locY)], [(6, locY), (8, locX)]]

/-- **The address of mpCheck's illegal instruction**: hart 1's code index 6 (`0x80410018`). -/
def mpCheckBad : Nat := codeBase 1 + 4 * 6

theorem mpCheck_wf : mpCheck.wf := by prog_wf

/-- The illegal instruction is at `mpCheckBad` (kernel). -/
theorem mpCheckBad_ins : (mpCheck.code 1)[6]? = some (.ILLEGAL 0) ∧ mpCheckBad = 0x80410018 := ⟨rfl, rfl⟩

/-- The branches through THE resolver (kernel): `done` after the last instruction is the end idiom. -/
theorem mpCheck_asm : assemble [.ins (lw 5 6), .ins fRRW, .ins (lw 7 8), .br .BEQ 5 0 "done", .br .BNE 5 7 "bad",
    .jal 0 "done", .lbl "bad", .ins (.ILLEGAL 0), .lbl "done"] = .ok (mpCheck.prog 1) := by kernel_rfl

/-- The encoded words (kernel): hart 0 is mpFF's (`mpFF_words`); the bad word is `0`. -/
theorem mpCheck_words : (mpCheck.words 0, mpCheck.words 1) =
    ([0x532023#32, 0x110000f#32, 0x53a023#32, 0x6f#32],
     [0x32283#32, 0x230000f#32, 0x42383#32, 0x28863#32, 0x729463#32, 0x80006f#32, 0#32, 0x6f#32]) := by
  decide +kernel

/-- **mpCheckNoF** (POSITIVE CONTROL; driver evidence, no theorem): mpCheck WITHOUT its two fences, i.e. plain MP,
under which RVWMO lets the reader see the flag set with stale data, so its check CAN fire.  The litmus runner must
report a REACHABLE trap stop for it (`Weak/Litmus/Runner.lean`, `handRows`): a slip that made mpCheck's `bad`
unreachable (a register, a hart-0 address, a branch offset) would show up here.  H0 `sw x5,0(x6); sw x5,0(x7)` ‖
H1 `lw x5,0(x6); lw x7,0(x8); beq x5,x0,done; bne x5,x7,bad; j done; bad: ILLEGAL 0; done:`. -/
def mpCheckNoF : Program :=
  mk [[sw 5 6, sw 5 7], [lw 5 6, lw 7 8, beq 5 0 16, bne 5 7 8, j 8, .ILLEGAL 0]]
    [[(5, 1), (6, locX), (7, locY)], [(6, locY), (8, locX)]]

theorem mpCheckNoF_wf : mpCheckNoF.wf := by prog_wf

/-- mpCheckNoF's branches through THE resolver (kernel): beq@2 → 6 is 16, bne@3 → 5 is 8, jal@4 → 6 is 8. -/
theorem mpCheckNoF_asm : assemble [.ins (lw 5 6), .ins (lw 7 8), .br .BEQ 5 0 "done", .br .BNE 5 7 "bad",
    .jal 0 "done", .lbl "bad", .ins (.ILLEGAL 0), .lbl "done"] = .ok (mpCheckNoF.prog 1) := by kernel_rfl

end Weak.Program.Lit
