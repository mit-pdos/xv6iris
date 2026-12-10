/-
Weak/Spec: **THE TRAP PATH AND RULE 13, AT THE LABEL LEVEL** (notes/progress/I6.md).

Owner ruling [OWN.P6] reads ppo rule 13 over MEMORY OPERATIONS (`Spec.rule13`, Spec/Rvwmo.lean:248-256; the formal appendix's
`r13 = [R];addr;[M];po;[W]`).  The prose says "there exists some instruction m between a and b in program order such
that m has an address dependency on a" (rvwmo.adoc:301-302).  In scope (Zicbom CMOs are outside `InScope`; hint and
`sfence.vma` operands aside) the readings differ exactly on instructions that resolve an address but give rise to no
memory operation: a data access that FAULTS (no memory label, Emit/Step.lean:536-552; no event, Spec/Streams.lean `bStep`) and
a FAILED SC (rvwmo.adoc:82; its `scFail` event is no memory operation), counting the trapping instruction as an
instruction of the hart's dynamic stream (program order, Spec/Rvwmo.lean:23-24; mm-explanatory.adoc:1063-1065 supports it).
Each pair below: RVWMO ALLOWS the cycle on the stream with `t = []`, and FORBIDS it when the instruction `m`
contributes rule 13's literal edge `t`, fed as a control source of the later stores (the builder adds an `LCtrl`'s
sources to every later event's `cdep`, Spec/Streams.lean:200; rule 11 then orders `a` before every later store,
Spec/Rvwmo.lean:245-246: exactly the pairs literal rule 13 orders, with `m` the trapping instruction).
These are FIXED label streams: they state the two readings' difference and do not track the emission.  The trap entry
`rsFault []` is the label sequence of an M-mode load access fault as the walker emits it (recorded and checked in
notes/progress/I6.md §4).
* LB THROUGH A TRAP HANDLER (`rsLbTrap`): hart 0 `r1 = load x; load [r1]` (faults), the handler stores `y = 1`;
  hart 1 `load y; fence rw,rw; store x = 1` (the program: notes/progress/I6.md).
* AN OUT-OF-THIN-AIR VALUE THROUGH `mtval` (`rsOotaTrap`): the dereference of 42 faults, the handler stores `mtval` to
  `y`, hart 1 copies `y` to `x`.  Allowed because the trap's `xtval` write carries no sources (a register that is
  not the instruction's decoded destination gets `[]`, Emit/Step.lean:38-41, :299-313) and, in M-mode, `mtval` is
  moreover untracked (Emit/Base.lean:57-82; `csrr rd, mtval` is outside the CSR table, PromiseMach/Base.lean:177-199).  In S-mode
  `stval` IS tracked and the value still flows with no dependency.
* LB THROUGH A FAILED SC (`rsLbScFail`): K1-c, the case [OWN.P6] was ruled on (notes/progress/S0P1.md:44-59).
Fetch labels are omitted, as in Spec.Streams §5.  Sail-free: imports `Spec.Streams` only.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Spec.Streams

namespace Weak.Spec

open Weak.PromiseMach

open Weak.PromiseMach (Dsrc)

/-- A data access that FAULTS, and its M-mode trap entry (SysControl.lean:768-786): the instruction's first `nextPC`
write (`LCtrl (depsCtrl ORload) = LCtrl []`, Emit/Step.lean:501, PromiseMach/Base.lean:107-111), NO memory label (the PMA check throws
before any request, Mem.lean:264-269, :406-411), `mstatus` ×3 and `mepc` (`LRegW 39 []`, `LRegW 34 []`; `mcause`,
`mtval` and `cur_privilege` are untracked, so silent), the trap's `nextPC := mtvec` write with control sources `t`,
the boundary.  `t = []`: no ordering through the faulting access ([OWN.P6]).  `t = [.DReg a]`, `a` the
access's address register: rule 13 read literally. -/
def rsFault (t : List Dsrc) : List PLabel :=
  [.LCtrl [], .LRegW 39 [], .LRegW 39 [], .LRegW 39 [], .LRegW 34 [], .LCtrl t, .LInstr]

/-- `sw xd, 0(xa)` writing the low byte `v` (4 bytes, little-endian). -/
def rsSwD (d a : Nat) (x : Int) (v : BitVec 8) : List PLabel :=
  [.LStore false false x [v, 0, 0, 0] [.DReg a] [.DReg d], .LCtrl [], .LInstr]

/-- LB through a trap handler: hart 0 `lw x10,0(x8)` answered 1 (x), the faulting dereference of `x10`, the handler's
`sw x5,0(x9)` (y := 1); hart 1 `lw x7,0(x6)` answered 1 (y), `fence rw,rw`, `sw x5,0(x8)` (x := 1). -/
def rsLbTrap (t : List Dsrc) : List (List PLabel) :=
  [rsLw 10 8 rsX 1 ++ rsFault t ++ rsSw 9 rsY,
   rsLw 7 6 rsY 1 ++ rsFence true true true true ++ rsSw 8 rsX]

/-- **[OWN.P6] on the trap path: ALLOWED** for the fixed stream `rsLbTrap []` (gmo: the handler's store, hart 1's load,
hart 1's store, hart 0's load; the faulting access has no event and its trap entry no control source, so nothing
orders hart 0's load before the handler's store). -/
theorem rs_lbTrap_allowed :
    (∀ L ∈ rsLbTrap [], StreamOk rsImg L) ∧ ∃ g, rvwmoRef (execOf rsImg (rsLbTrap []) g) :=
  ⟨streamsOk_of (by decide +kernel), ⟨[(0, 1), (1, 0), (1, 2), (0, 0)], refCoreB_sound _ (by decide +kernel)⟩⟩

/-- **Rule 13 read literally on the trap path: FORBIDDEN** (the faulting access orders hart 0's load before every
later store, the handler's included: a cycle with hart 1's fence and the two reads-from). -/
theorem rs_lbTrapLit_forbidden :
    (∀ L ∈ rsLbTrap [.DReg 10], StreamOk rsImg L) ∧ ∀ g, ¬ rvwmoRef (execOf rsImg (rsLbTrap [.DReg 10]) g) :=
  ⟨streamsOk_of (by decide +kernel), streamForbidB_sound (by decide +kernel)⟩

/-- An out-of-thin-air value through `mtval`: hart 0 `lw x10,0(x8)` answered 42 (x), the faulting dereference of `x10`
(42 is in no PMA region; `mtval := 42`, silent), the handler's `csrr x13, mtval` (`ORnone`: `LRegW 13 []`) and
`sw x13,0(x9)` (y := 42); hart 1 `lw x7,0(x6)` answered 42 (y), `sw x7,0(x8)` (x := 42). -/
def rsOotaTrap (t : List Dsrc) : List (List PLabel) :=
  [rsLw 10 8 rsX 42 ++ rsFault t ++ [.LRegW 13 [], .LCtrl [], .LInstr] ++ rsSwD 13 9 rsY 42,
   rsLw 7 6 rsY 42 ++ rsSwD 7 8 rsX 42]

/-- **[OWN.P6] with trap CSR writes carrying no dependency: an OUT-OF-THIN-AIR value is ALLOWED** for the fixed
stream `rsOotaTrap []` (gmo: the handler's store, hart 1's load, hart 1's store, hart 0's load; hart 1's pair is
ordered by its data dependency, hart 0's by nothing). -/
theorem rs_ootaTrap_allowed :
    (∀ L ∈ rsOotaTrap [], StreamOk rsImg L) ∧ ∃ g, rvwmoRef (execOf rsImg (rsOotaTrap []) g) :=
  ⟨streamsOk_of (by decide +kernel), ⟨[(0, 1), (1, 0), (1, 1), (0, 0)], refCoreB_sound _ (by decide +kernel)⟩⟩

/-- **Rule 13 read literally: the out-of-thin-air value is FORBIDDEN** (as for `oota42`'s LB+data+data). -/
theorem rs_ootaTrapLit_forbidden :
    (∀ L ∈ rsOotaTrap [.DReg 10], StreamOk rsImg L) ∧ ∀ g, ¬ rvwmoRef (execOf rsImg (rsOotaTrap [.DReg 10]) g) :=
  ⟨streamsOk_of (by decide +kernel), streamForbidB_sound (by decide +kernel)⟩

/-- `sc.w x11, x5, 0(x9)` that FAILS (no reservation): its `nextPC` write, the failure `LExFail` (Emit/Step.lean:480, or the
boundary's end-of-SC one, :414), `rd := 1` with no sources (a failed SC's `rd` gets `[]`, Emit/Step.lean:299-301), control
sources `t`, the boundary. -/
def rsScFail (t : List Dsrc) : List PLabel := [.LCtrl [], .LExFail, .LRegW 11 [], .LCtrl t, .LInstr]

/-- K1-c's shape: hart 0 `lw x10,0(x8)` (x) answered 1, `xor x7,x10,x10`, `add x9,x8,x7` (a false address
dependency), the failing `sc.w x11,x5,0(x9)`, `sw x5,0(x12)` (y := 1); hart 1 as in `rsLbTrap`. -/
def rsLbScFail (t : List Dsrc) : List (List PLabel) :=
  [rsLw 10 8 rsX 1 ++ [.LCtrl [], .LRegW 7 [.DReg 10, .DReg 10], .LInstr] ++
     [.LCtrl [], .LRegW 9 [.DReg 8, .DReg 7], .LInstr] ++ rsScFail t ++ rsSw 12 rsY,
   rsLw 7 6 rsY 1 ++ rsFence true true true true ++ rsSw 8 rsX]

/-- **[OWN.P6] on a failed SC: ALLOWED** for the fixed stream `rsLbScFail []` (the `scFail` event is no memory
operation and has no address dependency; herd and the formal appendix say Sometimes, notes/progress/U-verdicts.md:84-90). -/
theorem rs_lbScFail_allowed :
    (∀ L ∈ rsLbScFail [], StreamOk rsImg L) ∧ ∃ g, rvwmoRef (execOf rsImg (rsLbScFail []) g) :=
  ⟨streamsOk_of (by decide +kernel), ⟨[(0, 2), (1, 0), (1, 2), (0, 0)], refCoreB_sound _ (by decide +kernel)⟩⟩

/-- **Rule 13 read literally on a failed SC: FORBIDDEN** (the draft reference's K1-c verdict before [OWN.P6]). -/
theorem rs_lbScFailLit_forbidden :
    (∀ L ∈ rsLbScFail [.DReg 9], StreamOk rsImg L) ∧ ∀ g, ¬ rvwmoRef (execOf rsImg (rsLbScFail [.DReg 9]) g) :=
  ⟨streamsOk_of (by decide +kernel), streamForbidB_sound (by decide +kernel)⟩

end Weak.Spec
