/-
Weak/Prom: **S-1 classes C1/C2, the widths below the doubleword** (plan `S1_plan.md` rev 3, §2 C1/C2; plan of record
rev 2 §1.2): loads `lb`, `lh`, `lw`, `lbu`, `lhu`, `lwu` and stores `sb`, `sh`, in the §3 shape of `ld_class`/
`sw_class` (SailKLd `ld_proof`, SailKSt `st_proof`), stated over the model's own `LOAD`/`STORE` through the encoder.
`lw` is here, one more width of the same proof: S-0b's four-walk `lw_class` and its `lw_k` restatement are deleted
(plan rev 2 §1.2, "the `lw` dedup").
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKLd
import Weak.Prom.SailKSt

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lw rd, imm(rs1)`**. -/
theorem lw_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 4)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4) :
    KLoadP P F mt tick la f w 4 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 4 (by decide) 2#3 rfl, Option.some.injEq] at he
  ld_proof 4
kfix% lw_classP lw_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lb`**. -/
theorem lb_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 1)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 1) :
    KLoadP P F mt tick la f w 1 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 1 (by decide) 0#3 rfl, Option.some.injEq] at he
  ld_proof 1
kfix% lb_classP lb_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lh`**. -/
theorem lh_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 2)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 2) :
    KLoadP P F mt tick la f w 2 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 2 (by decide) 1#3 rfl, Option.some.injEq] at he
  ld_proof 2
kfix% lh_classP lh_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lbu`**. -/
theorem lbu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 1) :
    KLoadP P F mt tick la f w 1 false imm rs1 rd := by
  rw [enc_loadU rs1 rd imm true 1 (by decide) 4#3 rfl, Option.some.injEq] at he
  ld_proof 1
kfix% lbu_classP lbu_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lhu`**. -/
theorem lhu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 2)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 2) :
    KLoadP P F mt tick la f w 2 false imm rs1 rd := by
  rw [enc_loadU rs1 rd imm true 2 (by decide) 5#3 rfl, Option.some.injEq] at he
  ld_proof 2
kfix% lhu_classP lhu_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C1 `lwu`**. -/
theorem lwu_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 4)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4) :
    KLoadP P F mt tick la f w 4 false imm rs1 rd := by
  rw [enc_loadU rs1 rd imm true 4 (by decide) 6#3 rfl, Option.some.injEq] at he
  ld_proof 4
kfix% lwu_classP lwu_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C2 `sb rs2, imm(rs1)`**. -/
theorem sb_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 1)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 1) : KStoreP P F mt tick la f w 1 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 1 0#3 rfl, Option.some.injEq] at he
  st_proof 1
kfix% sb_classP sb_class

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **C2 `sh rs2, imm(rs1)`**. -/
theorem sh_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 2)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 2) : KStoreP P F mt tick la f w 2 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 2 1#3 rfl, Option.some.injEq] at he
  st_proof 2
kfix% sh_classP sh_class

#print axioms lw_class
#print axioms lb_class
#print axioms lh_class
#print axioms lbu_class
#print axioms lhu_class
#print axioms lwu_class
#print axioms sb_class
#print axioms sh_class

end Weak.Prom.SailK
