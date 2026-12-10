/-
Weak/Instr: **the load and store widths below the doubleword**: loads `lb`, `lh`, `lw`, `lbu`, `lhu`, `lwu` and stores
`sb`, `sh`, in the statement shape of `ld_class`/`sw_class` (Instr.Load `ld_proof`, Instr.Store `st_proof`), stated over the
model's own `LOAD`/`STORE` through the encoder.
`lw` is here, one more width of the same proof.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Instr.Load
import Weak.Instr.Store

namespace Weak.Instr

open MachCSL Weak.Walk Weak.Program
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak.PromiseMach (Image dsrcOfNum)
open Weak.Emit (paZ ibOfBvn)
open PromiseMach.PLabel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lw rd, imm(rs1)`**. -/
theorem lw_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 4)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4) :
    LoadStep P F mt tick la f w 4 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 4 (by decide) 2#3 rfl, Option.some.injEq] at he
  ld_proof 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lb`**. -/
theorem lb_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 1)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 1) :
    LoadStep P F mt tick la f w 1 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 1 (by decide) 0#3 rfl, Option.some.injEq] at he
  ld_proof 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lh`**. -/
theorem lh_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 2)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 2) :
    LoadStep P F mt tick la f w 2 true imm rs1 rd := by
  rw [enc_loadU rs1 rd imm false 2 (by decide) 1#3 rfl, Option.some.injEq] at he
  ld_proof 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lbu`**. -/
theorem lbu_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 1) :
    LoadStep P F mt tick la f w 1 false imm rs1 rd := by
  rw [enc_loadU rs1 rd imm true 1 (by decide) 4#3 rfl, Option.some.injEq] at he
  ld_proof 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lhu`**. -/
theorem lhu_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 2)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 2) :
    LoadStep P F mt tick la f w 2 false imm rs1 rd := by
  rw [enc_loadU rs1 rd imm true 2 (by decide) 5#3 rfl, Option.some.injEq] at he
  ld_proof 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`lwu`**. -/
theorem lwu_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs1 rd : BitVec 5}
    {w : BitVec 32} (he : enc (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 4)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4) :
    LoadStep P F mt tick la f w 4 false imm rs1 rd := by
  rw [enc_loadU rs1 rd imm true 4 (by decide) 6#3 rfl, Option.some.injEq] at he
  ld_proof 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`sb rs2, imm(rs1)`**. -/
theorem sb_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 1)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 1) : StoreStep P F mt tick la f w 1 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 1 0#3 rfl, Option.some.injEq] at he
  st_proof 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`sh rs2, imm(rs1)`**. -/
theorem sh_class (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    {imm : BitVec 12} {rs2 rs1 : BitVec 5}
    {w : BitVec 32} (he : enc (.STORE (imm, .Regidx rs2, .Regidx rs1, 2)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (memA f imm rs1) 2) : StoreStep P F mt tick la f w 2 imm rs2 rs1 := by
  rw [enc_storeU rs1 rs2 imm 2 1#3 rfl, Option.some.injEq] at he
  st_proof 2

end Weak.Instr
