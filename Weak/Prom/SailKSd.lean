/-
Weak/Prom: **S-1 class C2, `sd` over the Sail model** (plan `S1_plan.md` rev 3, §2 C2): the 8-byte store, the same
proof as `sw_class` (SailKSt.lean `st_proof`) on the 8-byte memory path (`pmaRam8`, `pageIn8`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKSt

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C2 `sd rs2, imm(rs1)`** (plan §3 shape). -/
theorem sd_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (imm : BitVec 12) (rs2 rs1 : BitVec 5)
    (hp : KPre F mt f (sEnc 3#3 imm rs2 rs1)) (ha : KAddr (memA f imm rs1) 8) :
    KStep F mt tick la f (sEnc 3#3 imm rs2 rs1)
      (stTm (f .PC) (memA f imm rs1) (sEnc 3#3 imm rs2 rs1) 8 (uxaXget f rs2) rs2 rs1) (f .PC + 4) f := by
  st_proof 3#3 sd_split

#print axioms sd_class

end Weak.Prom.SailK
