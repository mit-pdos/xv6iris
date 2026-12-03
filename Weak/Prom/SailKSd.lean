/-
Weak/Prom: **S-1 class C2, `sd` over the Sail model** (plan `S1_plan.md` rev 3, §2 C2; plan of record rev 2 §1.2): the
8-byte store, the same proof as `sw_class` (SailKSt.lean `st_proof`) on the 8-byte memory path (`pmaRam8`, `pageIn8`),
stated over the model's own `STORE` through the encoder.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKSt

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option profiler true in
/-- **C2 `sd rs2, imm(rs1)`** (plan §3 shape). -/
theorem sd_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 8) : KStoreP P F mt tick la f w 8 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 8 3#3 rfl, Option.some.injEq] at he
  st_proof 8
kfix% sd_classP sd_class

#print axioms sd_class

end Weak.Prom.SailK
