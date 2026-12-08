/-
Weak/Prom: **THE INSTRUCTION DISPATCH** (plan item 3; U-final §8 items 1, 17; lane C4's uniform step, plan of record
rev 2 §1.2, §1.8 item 3).

The class lemmas (SailK*.lean) each conclude a step predicate `KStepXP` with their own templates, next PC, frame and
end channel.  This file states them ONCE, as functions of the instruction, the PC and the GPR values `x`:
* `tmI` (the templates), `pcI` (the next PC), `wrI` (the GPR write), `ixI` (the end channel), `fCI` (the frame);
* `KSideU` — the side condition of the instruction's class lemma beyond `enc i = some w` and `KPre` (an access's
  `KAddr`, a width the kit covers, an even branch/jump offset, `jal`'s `x0` destination, a FENCE's encoding fields and
  the `pause` exclusion; AMO not AMOCAS, SC without release), `False` outside the kit's classes;
* **`kstepU`** — `enc i = some w`, `KPre`, `KSideU` give `KStepXP` at every reservation predicate, `tick`, SC outcome
  and load-answer stream with exactly these data, and the end channel is a boundary (`HL.bndOk`).  ONE split on the
  instruction's constructor; each arm is one per-form dispatch (SailKStepI.lean, `amo_classP`, `lr_classP`,
  `sc_classP`: the split by width or operation, written once) or one class lemma — no new semantics.  Every class of
  the kit: plain loads/stores, OP-IMM, shifts, OP, branches, `jal x0`, `lui`, `addiw`, FENCE, FENCE.TSO, LR, SC, AMO.
It imports only the class lemmas (below the logic and the rows).  Clients: the scope covers (CplScope.lean) and the
run builder (CplExec.lean); the logic's leaves use the per-form dispatch.  (File name and namespace are lane C4's;
plan item 7 renames.)
Scope (the kit's): M-mode, no translation, aligned RAM accesses, no devices, single size per access; fetch from the
image.  No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKStepI
import Weak.Prom.SailKAmo
import Weak.Prom.SailKFenceTso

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
  | .FENCE_TSO _ => fenceTsoTm pc w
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

/-- **THE SIDE CONDITION** of an instruction's class lemma beyond `enc i = some w` and `KPre`; `False` outside the
classes `kstepU` dispatches. -/
def KSideU (f : RegFile) : instruction → Prop
  | .STORE (imm, .Regidx _, .Regidx rs1, n) => (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) ∧ KAddr (memA f imm rs1) n.toNat
  | .LOAD (imm, .Regidx rs1, .Regidx _, u, n) =>
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 8 ∧ u = false)) ∧ KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) n.toNat
  | .ITYPE _ | .SHIFTIOP _ | .RTYPE _ | .ADDIW _ | .FENCE_TSO _ => True
  | .BTYPE (imm, _, _, _) => imm.getLsbD 0 = false
  | .JAL (imm, .Regidx rd) => rd = 0 ∧ imm.getLsbD 0 = false
  | .UTYPE (_, _, op) => op = .LUI
  | .FENCE (fm, pred, succ, .Regidx rs1, .Regidx rd) => fm = 0 ∧ rs1 = 0 ∧ rd = 0 ∧ (pred ≠ 1#4 ∨ succ ≠ 0#4)
  | .AMO (op, _, _, .Regidx _, .Regidx rs1, n, .Regidx _) =>
      isCas op = false ∧ (n = 4 ∨ n = 8) ∧ KAddr (uxaXget f rs1) n.toNat
  | .LOADRES (_, _, .Regidx rs1, n, .Regidx _) => (n = 4 ∨ n = 8) ∧ KAddr (uxaXget f rs1) n.toNat
  | .STORECON (_, rl, .Regidx _, .Regidx rs1, n, .Regidx _) =>
      rl = false ∧ (n = 4 ∨ n = 8) ∧ KAddr (uxaXget f rs1) n.toNat
  | _ => False

/-- The end channel of an instruction's step: a clean boundary, or (an SC) the end of an SC. -/
def BndU (i : instruction) (ix : Ix) : Prop := (isScI i = false → bndClean ix) ∧ (isScI i = true → ScEnd ix)

theorem BndU.bndOk {i : instruction} {ix : Ix} (h : BndU i ix) : bndOk ix := by
  cases hs : isScI i
  · exact .inl (h.1 hs)
  · exact (h.2 hs).bndOk

/-! ## 2. The dispatch -/

/-- A class conclusion (at the instruction's own clean channel `ixL w`) at one SC outcome, in the uniform step's
form: any instruction but an SC. -/
theorem kstepU_of {Pr : BitVec 64 → Bool} {F : Image} {mt tick : Bool} {la : LAns} {f : RegFile} {w : BitVec 32}
    {tm : List Tm} {pc' : BitVec 64} {fC : RegFile} {i : instruction} (sc : Bool)
    (h : KStepP Pr F mt tick la f w tm pc' fC) (hi : isScI i = false) :
    KStepXP Pr F mt tick la sc f w (ixL w) tm pc' fC ∧ BndU i (ixL w) :=
  ⟨h.1 sc, fun _ => h.2, fun e => by rw [hi] at e; cases e⟩

set_option maxHeartbeats 1000000 in
/-- **THE INSTRUCTION DISPATCH** (the class lemmas, dispatched on the instruction): from an M-mode boundary at word
`w` of `enc i` with the side condition, at every reservation predicate `Pr`, `tick`, stream `la` and SC outcome `sc`,
the cycle walks to `tmI` (then the tick's templates), ends at `ixI` (a boundary; a clean one but after an SC), PC
`pcI`, frame `fCI`. -/
theorem kstepU (Pr : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile)
    {i : instruction} {w : BitVec 32} (he : enc i = some w) (hp : KPre F mt f w) (hs : KSideU f i) :
    KStepXP Pr F mt tick la sc f w (ixI Pr (uxaXget f) w la sc i) (tmI Pr (f .PC) (uxaXget f) w la sc i)
        (pcI (f .PC) (uxaXget f) i) (fCI f (wrI Pr (uxaXget f) la sc i)) ∧
      BndU i (ixI Pr (uxaXget f) w la sc i) := by
  cases i with
  | STORE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
    obtain ⟨hn, ha⟩ := hs
    exact kstepU_of sc (store_classP Pr F mt tick la f hn he hp ha) (by rfl)
  | LOAD x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
    obtain ⟨hn, ha⟩ := hs
    exact kstepU_of sc (load_classP Pr F mt tick la f hn he hp ha) (by rfl)
  | ITYPE x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    exact kstepU_of sc (itype_classP Pr F mt tick la f he hp) (by rfl)
  | SHIFTIOP x =>
    obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    exact kstepU_of sc (shift_classP Pr F mt tick la f he hp) (by rfl)
  | RTYPE x =>
    obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    exact kstepU_of sc (rtype_classP Pr F mt tick la f he hp) (by rfl)
  | BTYPE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
    have hb : imm.getLsbD 0 = false := hs
    rw [even13 hb] at he
    exact kstepU_of sc (btype_classP Pr F mt tick la f he hp) (by rfl)
  | JAL x =>
    obtain ⟨imm, ⟨rd⟩⟩ := x
    obtain ⟨hrd, hb⟩ := hs
    subst hrd
    rw [even21 hb] at he
    exact kstepU_of sc (jal_classP Pr F mt tick la f he hp) (by rfl)
  | UTYPE x =>
    obtain ⟨imm, ⟨rd⟩, op⟩ := x
    have hop : op = .LUI := hs
    subst hop
    exact kstepU_of sc (lui_classP Pr F mt tick la f he hp) (by rfl)
  | ADDIW x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := x
    exact kstepU_of sc (addiw_classP Pr F mt tick la f he hp) (by rfl)
  | FENCE x =>
    obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
    obtain ⟨hfm, hr1, hrd, hnp⟩ := hs
    subst hfm hr1 hrd
    exact kstepU_of sc (fence_classP Pr F mt tick la f he hnp hp) (by rfl)
  | FENCE_TSO u =>
    cases u
    exact kstepU_of sc (fence_tso_classP Pr F mt tick la f he hp) (by rfl)
  | AMO x =>
    obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    obtain ⟨hop, hn, ha⟩ := hs
    have h := amo_classP Pr F mt tick la f op (by intro e; subst e; exact absurd hop (by decide)) aq rl hn he hp ha
    exact ⟨h.1 sc, fun _ => h.2, fun e => by simp [isScI] at e⟩
  | LOADRES x =>
    obtain ⟨aq, rl, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    obtain ⟨hn, ha⟩ := hs
    exact kstepU_of sc (lr_classP Pr F mt tick la f aq rl hn he hp ha) (by rfl)
  | STORECON x =>
    obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    obtain ⟨rfl, hn, ha⟩ := hs
    have h := sc_classP Pr F mt tick la f (n := n.toNat)
      (by rcases hn with rfl | rfl <;> simp) he hp ha sc
    exact ⟨h.1, fun e => absurd e (by simp [isScI]), fun _ => h.2⟩
  | _ => exact False.elim hs

end Weak.Prom.Cor
