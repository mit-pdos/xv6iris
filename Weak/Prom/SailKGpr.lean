/-
Weak/Prom: **S-1, the GPR leaves of the shared kit** (plan `S1_plan.md` rev 3, §5 "shared kit: `xk_rX`/`xk_wX`/`rdLab`/
`rdIx` generalised from S-0b's `lw` channel to `ixL w` under a roles hypothesis"), and over the post-exclusive
channel family `ixG w s a b` (`kxRXG`/`kxWXG`/`kWrTmG`, lane A1b).  The roles hypothesis is `capFree w`
(the instruction is no Zicsr read-modify-write, so no register read captures a CSR view, Emit.lean `csrCapture`).
32 closed cases each (the widest split, as S-0b).  Split from SailKKit.lean so that edits to the kit do not re-check
the 64 case walks.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0bLw

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open PLabel

/-- The roles hypothesis of the GPR leaves: the instruction is no Zicsr read-modify-write (no CSR capture). -/
def capFree (w : BitVec 32) : Bool :=
  match v2Roles (some w) with
  | .ORcsr _ _ _ => false
  | _ => true

theorem capFree_cap {w : BitVec 32} (hc : capFree w = true) (r : Register) : csrCapture (ixL w) r = none := by
  unfold capFree at hc; unfold csrCapture
  simp only [ixL, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => rw [h] at hc; cases hc
  · rfl

theorem kRdLab {w : BitVec 32} (hc : capFree w = true) (r : Register) : labTm (rdLab (ixL w) r) = [] := by
  simp [rdLab, capFree_cap hc, labTm, isSil]

theorem kRdIx {w : BitVec 32} (hc : capFree w = true) (r : Register) : rdIx (ixL w) r = ixL w := by
  simp [rdIx, capFree_cap hc]

theorem capFree_capG {w : BitVec 32} (hc : capFree w = true) (s : Bool) (a : Option (Int × List (BitVec 8)))
    (b : Bool) (r : Register) : csrCapture (ixG w s a b) r = none := by
  unfold capFree at hc; unfold csrCapture
  simp only [ixG, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => rw [h] at hc; cases hc
  · rfl

/-- `kRdLab` over the channel family `ixG`. -/
theorem kRdLabG {w : BitVec 32} (hc : capFree w = true) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool)
    (r : Register) : labTm (rdLab (ixG w s a b) r) = [] := by
  simp [rdLab, capFree_capG hc, labTm, isSil]

/-- `kRdIx` over the channel family `ixG`. -/
theorem kRdIxG {w : BitVec 32} (hc : capFree w = true) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool)
    (r : Register) : rdIx (ixG w s a b) r = ixG w s a b := by
  simp [rdIx, capFree_capG hc]

set_option maxHeartbeats 4000000 in
/-- **GPR read** at a symbolic index, inside any capture-free channel `ixL w` (S-0b `xk_rX`, generalised). -/
theorem kxRX (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (wd : List Register) (w : BitVec 32)
    (hc : capFree w = true) (i : BitVec 5) :
    wkX F la sc rs (ixL w) wd (rX_bits (.Regidx i)) =
      some (uxaXget rs i, [], rs, ixL w, [], (gprR i).flatMap (rdRec wd), la) := by
  have h1 := kRdLab hc; have h2 := kRdIx hc
  rcases uxa_bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (xk_run [h1, h2] <;> (try simp [gprR, uxaGprs]) <;> rfl)

set_option maxHeartbeats 4000000 in
/-- **GPR write** at a symbolic index, inside any channel `ixL w` (S-0b `xk_wX`, generalised). -/
theorem kxWX (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (wd : List Register) (w : BitVec 32) (i : BitVec 5)
    (v : BitVec 64) :
    wkX F la sc rs (ixL w) wd (wX_bits (.Regidx i) v) =
      some ((), (gprR i).flatMap (fun r => labTm (wrLab (ixL w) r)), wrX rs i v, ixL w, gprR i, [], la) := by
  rcases uxa_bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (xk_run <;> refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) <;> funext r <;>
    simp only [wrX] <;> split)
  all_goals first
    | rfl
    | (rw [set_pf]; rfl)
    | (next h => exact RegFile.set_other _ _ _ _ (by rintro rfl; simp [uxaGprs] at h))

set_option maxHeartbeats 4000000 in
/-- The write-back's template at a symbolic destination (32 closed cases): one `LRegW rd (sources)` unless `x0`. -/
theorem kWrTm (w : BitVec 32) (rd : BitVec 5) :
    (gprR rd).flatMap (fun r => labTm (wrLab (ixL w) r)) =
      (if rd = 0 then [] else [.lab (LRegW rd.toNat (regSrcs (some w) false rd.toNat))]) := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [gprR, uxaGprs, labTm, isSil, wrLab, Weak.eregNum, Weak.eregCsrNum, Weak.eregGprNum]

set_option maxHeartbeats 4000000 in
/-- **GPR read over the channel family** `ixG w s a b` (the post-exclusive channels; 32 closed cases). -/
theorem kxRXG (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (wd : List Register) (w : BitVec 32)
    (hc : capFree w = true) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) (i : BitVec 5) :
    wkX F la sc rs (ixG w s a b) wd (rX_bits (.Regidx i)) =
      some (uxaXget rs i, [], rs, ixG w s a b, [], (gprR i).flatMap (rdRec wd), la) := by
  have h1 := kRdLabG hc s a b; have h2 := kRdIxG hc s a b
  rcases uxa_bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (xk_run [h1, h2] <;> (try simp [gprR, uxaGprs]) <;> rfl)

set_option maxHeartbeats 4000000 in
/-- **GPR write over the channel family** `ixG w s a b` (32 closed cases). -/
theorem kxWXG (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (wd : List Register) (w : BitVec 32)
    (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) (i : BitVec 5) (v : BitVec 64) :
    wkX F la sc rs (ixG w s a b) wd (wX_bits (.Regidx i) v) =
      some ((), (gprR i).flatMap (fun r => labTm (wrLab (ixG w s a b) r)), wrX rs i v, ixG w s a b, gprR i, [],
        la) := by
  rcases uxa_bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (xk_run <;> refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) <;> funext r <;>
    simp only [wrX] <;> split)
  all_goals first
    | rfl
    | (rw [set_pf]; rfl)
    | (next h => exact RegFile.set_other _ _ _ _ (by rintro rfl; simp [uxaGprs] at h))

set_option maxHeartbeats 4000000 in
/-- `kWrTm` over the channel family: the write-back's template carries the SC's success `s`. -/
theorem kWrTmG (w : BitVec 32) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) (rd : BitVec 5) :
    (gprR rd).flatMap (fun r => labTm (wrLab (ixG w s a b) r)) =
      (if rd = 0 then [] else [.lab (LRegW rd.toNat (regSrcs (some w) s rd.toNat))]) := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [gprR, uxaGprs, labTm, isSil, wrLab, Weak.eregNum, Weak.eregCsrNum, Weak.eregGprNum]

/-- GPR `rd`'s register list holds GPRs only. -/
theorem gprR_gpr (rd : BitVec 5) : ∀ r ∈ gprR rd, r ∈ uxaGprs := by
  intro r hr
  unfold gprR at hr
  split at hr
  · cases hr
  · simp only [Option.mem_toList, Option.mem_def] at hr
    exact List.mem_of_getElem? hr

/-- A register a head may write: the prelude's `minstret_increment`, `nextPC`, or a GPR. -/
def okW (r : Register) : Bool := r == .minstret_increment || r == .nextPC || uxaGprs.contains r

theorem gprR_okW (rd : BitVec 5) : (gprR rd).all okW = true := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

end Weak.Prom.SailK
