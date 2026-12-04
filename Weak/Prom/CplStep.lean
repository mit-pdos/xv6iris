/-
Weak/Prom: **THE UNIFORM INSTRUCTION STEP** for the corollaries of lane C4 (plan of record rev 2, series U, §1.2
"Program cover", §1.8 item 3, §2 "Lane C4").

The class lemmas (SailK*.lean) each conclude a step predicate `KStepXP` with their own templates, next PC, frame and
end channel.  This file states them ONCE, as functions of the instruction, the PC and the GPR values `x`:
* `tmI` (the templates), `pcI` (the next PC), `wrI` (the GPR write), `ixI` (the end channel), `fCI` (the frame);
* `KSideU` — the side condition (`SailK.KSide` for the dispatch of `kstepI_sound`; the AMO, LR and SC classes'
  width and access premises);
* **`kstepU`** — `enc i = some w`, `KPre`, `KSideU` give `KStepXP` at every reservation predicate, `tick`, SC outcome
  and load-answer stream with exactly these data, and the end channel is a boundary (`HL.bndOk`).  The proof is the
  class lemmas (`kstepI_sound`, `amo_classP`, `lr_classP`, `sc_classP`) — no new semantics.
Lane C4 uses `kstepU` twice: the scope cover (CplScope.lean: every run of a program is in the completeness scope)
and the run builder (CplExec.lean: a concrete RVWMO execution of a program).
Scope (the kit's): M-mode, no translation, aligned RAM accesses, no devices, single size per access; fetch from the
image.  No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKCoverL
import Weak.Prom.SailKAmo

namespace Weak.Prom.Cor

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.SailK
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ dsrcsOfNums)
open Weak.Prom.Prog (enc)
open PLabel

/-! ## 1. The data of an instruction's step -/

/-- **THE TEMPLATES** of instruction `i` at PC `pc`, GPR values `x`, word `w`, stream `la`, SC outcome `sc` and
reservation predicate `Pr` (each arm is its class lemma's). -/
def tmI (Pr : BitVec 64 → Bool) (pc : BitVec 64) (x : BitVec 5 → BitVec 64) (w : BitVec 32) (la : LAns) (sc : Bool) :
    instruction → List Tm
  | .STORE (imm, .Regidx rs2, .Regidx rs1, n) =>
      stTm pc (x rs1 + BitVec.signExtend 64 imm) w n.toNat (x rs2) rs2 rs1
  | .LOAD (imm, .Regidx rs1, .Regidx rd, _, n) => ldTm pc (x rs1 + BitVec.signExtend 64 imm) w n.toNat rs1 rd la
  | .ITYPE (_, .Regidx rs1, .Regidx rd, _) => aluTm pc w rd (dsrcsOfNums [rs1.toNat])
  | .SHIFTIOP (_, .Regidx rs1, .Regidx rd, _) => aluTm pc w rd (dsrcsOfNums [rs1.toNat])
  | .RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, _) => aluTm pc w rd (dsrcsOfNums [rs1.toNat, rs2.toNat])
  | .BTYPE (_, .Regidx rs2, .Regidx rs1, op) => brTm pc w rs1 rs2 (bCond op (x rs1) (x rs2))
  | .JAL _ => jalTm pc w
  | .UTYPE (_, .Regidx rd, _) => aluTm pc w rd (dsrcsOfNums [])
  | .ADDIW (_, .Regidx rs1, .Regidx rd) => aluTm pc w rd (dsrcsOfNums [rs1.toNat])
  | .FENCE (_, pred, succ, _, _) => fenceTm pc w pred succ
  | .AMO (op, aq, rl, .Regidx rs2, .Regidx rs1, n, .Regidx rd) =>
      amoTm pc (x rs1) w n.toNat aq rl rs2 rs1 rd (amoData op n.toNat (x rs2) (la 0)) la
  | .LOADRES (aq, rl, .Regidx rs1, n, .Regidx rd) => lrTm pc (x rs1) w n.toNat aq (aq && rl) rs1 rd la
  | .STORECON (_, _, .Regidx rs2, .Regidx rs1, n, .Regidx rd) =>
      scTm pc w (scEx (Pr (x rs1)) sc (x rs1) n.toNat (x rs2) rs2 rs1) rd (scSrcs (Pr (x rs1) && sc))
  | _ => []

/-- **THE NEXT PC**. -/
def pcI (pc : BitVec 64) (x : BitVec 5 → BitVec 64) : instruction → BitVec 64
  | .BTYPE (imm, .Regidx rs2, .Regidx rs1, op) =>
      if bCond op (x rs1) (x rs2) then bTgt pc (imm.extractLsb' 1 12) else pc + 4
  | .JAL (imm, _) => jTgt pc (imm.extractLsb' 1 20)
  | _ => pc + 4

/-- **THE GPR WRITE** (`none`: the file is unchanged). -/
def wrI (Pr : BitVec 64 → Bool) (x : BitVec 5 → BitVec 64) (la : LAns) (sc : Bool) :
    instruction → Option (BitVec 5 × BitVec 64)
  | .LOAD (_, .Regidx _, .Regidx rd, u, n) => some (rd, ldVal (!u) n.toNat (la 0))
  | .ITYPE (imm, .Regidx rs1, .Regidx rd, op) => some (rd, iVal op (x rs1) imm)
  | .SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op) => some (rd, sVal op (x rs1) sh)
  | .RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op) => some (rd, rVal op (x rs1) (x rs2))
  | .UTYPE (imm, .Regidx rd, _) => some (rd, sign_extend (m := 64) (imm ++ 0x000#12))
  | .ADDIW (imm, .Regidx rs1, .Regidx rd) =>
      some (rd, sign_extend (m := 64) (Sail.BitVec.extractLsb (x rs1 + sign_extend (m := 64) imm) 31 0))
  | .AMO (_, _, _, .Regidx _, .Regidx _, n, .Regidx rd) => some (rd, ldVal true n.toNat (la 0))
  | .LOADRES (_, _, .Regidx _, n, .Regidx rd) => some (rd, ldVal true n.toNat (la 0))
  | .STORECON (_, _, .Regidx _, .Regidx rs1, _, .Regidx rd) => some (rd, scVal (Pr (x rs1) && sc))
  | _ => none

/-- **THE END CHANNEL**. -/
def ixI (Pr : BitVec 64 → Bool) (x : BitVec 5 → BitVec 64) (w : BitVec 32) (la : LAns) (sc : Bool) :
    instruction → Ix
  | .AMO (_, _, _, .Regidx _, .Regidx rs1, n, .Regidx _) => ixA w (x rs1) n.toNat la
  | .STORECON (_, _, .Regidx _, .Regidx rs1, _, .Regidx _) => ixG w (Pr (x rs1) && sc) none (Pr (x rs1))
  | _ => ixL w

/-- **THE FRAME** of a GPR write. -/
def fCI (f : RegFile) : Option (BitVec 5 × BitVec 64) → RegFile
  | none => f
  | some (rd, v) => wrX f rd v

/-- `amoop.AMOCAS`, decided. -/
def isCas : amoop → Bool
  | .AMOCAS => true
  | _ => false

/-- An SC (`STORECON`): its end channel is the end of an SC, not a clean boundary. -/
def isScI : instruction → Bool
  | .STORECON _ => true
  | _ => false

/-- **THE SIDE CONDITION**: `SailK.KSide` (the dispatch of `kstepI_sound`), and the AMO (not AMOCAS; `.w`/`.d`), LR
(`.w`/`.d`) and SC (`.w`/`.d`, no release) classes' width and access premises. -/
def KSideU (f : RegFile) : instruction → Prop
  | .AMO (op, _, _, .Regidx _, .Regidx rs1, n, .Regidx _) =>
      isCas op = false ∧ (n = 4 ∨ n = 8) ∧ KAddr (uxaXget f rs1) n.toNat
  | .LOADRES (_, _, .Regidx rs1, n, .Regidx _) => (n = 4 ∨ n = 8) ∧ KAddr (uxaXget f rs1) n.toNat
  | .STORECON (_, rl, .Regidx _, .Regidx rs1, n, .Regidx _) =>
      rl = false ∧ (n = 4 ∨ n = 8) ∧ KAddr (uxaXget f rs1) n.toNat
  | i => KSide f i

/-- The end channel of an instruction's step: a clean boundary, or (an SC) the end of an SC. -/
def BndU (i : instruction) (ix : Ix) : Prop := (isScI i = false → bndClean ix) ∧ (isScI i = true → ScEnd ix)

theorem BndU.bndOk {i : instruction} {ix : Ix} (h : BndU i ix) : bndOk ix := by
  cases hs : isScI i
  · exact .inl (h.1 hs)
  · exact (h.2 hs).bndOk

/-! ## 2. The uniform step -/

set_option maxHeartbeats 1000000 in
/-- **THE UNIFORM STEP** (the class lemmas, dispatched on the instruction): from an M-mode boundary at word `w` of
`enc i` with the side condition, at every reservation predicate `Pr`, `tick`, stream `la` and SC outcome `sc`, the
cycle walks to `tmI` (then the tick's templates), ends at `ixI` (a boundary; a clean one but after an SC), PC `pcI`,
frame `fCI`. -/
theorem kstepU (Pr : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile)
    {i : instruction} {w : BitVec 32} (he : enc i = some w) (hp : KPre F mt f w) (hs : KSideU f i) :
    KStepXP Pr F mt tick la sc f w (ixI Pr (uxaXget f) w la sc i) (tmI Pr (f .PC) (uxaXget f) w la sc i)
        (pcI (f .PC) (uxaXget f) i) (fCI f (wrI Pr (uxaXget f) la sc i)) ∧
      BndU i (ixI Pr (uxaXget f) w la sc i) := by
  cases i with
  | AMO x =>
    obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    obtain ⟨hop, hn, ha⟩ := hs
    have h := amo_classP Pr F mt tick la f op (by intro e; subst e; exact absurd hop (by decide)) aq rl hn he hp ha
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | LOADRES x =>
    obtain ⟨aq, rl, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    obtain ⟨hn, ha⟩ := hs
    have h := lr_classP Pr F mt tick la f aq rl hn he hp ha
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | STORECON x =>
    obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    obtain ⟨rfl, hn, ha⟩ := hs
    have h := sc_classP Pr F mt tick la f (n := n.toNat)
      (by rcases hn with rfl | rfl <;> simp) he hp ha sc
    exact ⟨h.1, fun e => absurd e (by simp [isScI]), fun _ => h.2⟩
  | STORE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | LOAD x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | ITYPE x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | SHIFTIOP x =>
    obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | RTYPE x =>
    obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | BTYPE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | JAL x =>
    obtain ⟨imm, ⟨rd⟩⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | UTYPE x =>
    obtain ⟨imm, ⟨rd⟩, op⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | ADDIW x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | FENCE x =>
    obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
    have h := kstepI_sound Pr F mt tick la f he hp hs
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | _ => exact False.elim hs

/-! ## 3. GPR reads after a write -/

/-- A GPR write is read back (`x0` reads `0`). -/
theorem uxaXget_wrX_self (f : RegFile) (rd : BitVec 5) (v : BitVec 64) (h : rd ≠ 0) : uxaXget (wrX f rd v) rd = v := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h
  all_goals rfl

/-- **THE GPRS AFTER A WRITE**. -/
theorem uxaXget_wrX (f : RegFile) (rd r : BitVec 5) (v : BitVec 64) :
    uxaXget (wrX f rd v) r = if r = rd ∧ rd ≠ 0 then v else uxaXget f r := by
  by_cases h1 : r = rd
  · subst h1
    by_cases h0 : r = 0
    · subst h0; rw [if_neg (by simp)]; rfl
    · rw [if_pos ⟨rfl, h0⟩]; exact uxaXget_wrX_self f r v h0
  · rw [if_neg (by simp [h1])]
    exact LineCov.uxaXget_wrX_ne f v (Ne.symm h1)

/-- The GPRs after the frame of a write. -/
theorem uxaXget_fCI (f : RegFile) (wr : Option (BitVec 5 × BitVec 64)) (r : BitVec 5) :
    uxaXget (fCI f wr) r = match wr with
      | none => uxaXget f r
      | some (rd, v) => if r = rd ∧ rd ≠ 0 then v else uxaXget f r := by
  cases wr with
  | none => rfl
  | some p => obtain ⟨rd, v⟩ := p; exact uxaXget_wrX f rd r v

end Weak.Prom.Cor
