/-
Weak/Prom: **the pure inversions of emission v2** (plan of record rev 2, series U, §1 "Havoc"; lane E).

Moved here unchanged (fully qualified names kept) so that the Sail line no longer imports HartLift (track (a)):
* HartLift.lean §4 — the register read and write labels and channels `rdLab`/`rdIx`/`wrLab`/`wrIx`, the inversions of
  the program step at each event head (`pstepV2_node`, `_regRead`, `_regWrite`, `_instrAnnounce`,
  `_branchAnnounce`, `_cycleCount`, `_message`, `_getCycleCount`, `_choose`, `_barrier`; stated at a free
  reservation predicate `P`, over `pstepV2P P`, under their earlier names), the clean boundary
  `bndClean`/`bndClean_none`; NEW (lane A1b) `bndOk`: clean, or only an SC's `LExFail` pending.  The parked FENCE.TSO
  half and the clean boundary are inverted at `P` in SailS0WalkRun.lean (`pstepV2P_park`, `pstepV2P_bndClean`).
  (`rdLab_q`/`wrLab_q`/`barLabel_q` were not moved: they were about HartLift's `quietLab`, deleted with it at PURGE.)
* SailS0Walk.lean §4 — the RAM arms the walker takes, `SailS0.inv_memRead`/`inv_memWrite`/`inv_sil`.
* NEW: `sailErr s` — the hart sits at a Sail error node.  Emission v2's node dispatch has NO step there (Emit.lean
  `hnodeStepP`'s `.impure (.error _) _` arm is `False`; a parked FENCE.TSO half still steps and keeps the node,
  `pstepV2P_park`, so error nodes are absorbing: SailLLogic.lean `HL.sailErr_stable`): per [OWN.P8]/[OWN.P9] a run
  reaching it is HAVOC (every observation possible), so a verdict over valid runs must also show that no valid run
  reaches one (`Prog.NoHavoc`, SRow.lean; item 1).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.Emit

namespace Weak.Prom.HL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc depsCtrl ibOfBvn eregNum ebarPark)
open Weak.Prom
open PLabel
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D

/-! ## 4. Inversions of emission v2 at each event head (pure) -/

/-- The label of a register read (FIX S0rest-F1: the first read of a Zicsr read-modify-write's CSR captures the old
CSR view into `csrOldKey`; every other read is silent). -/
def rdLab (ix : Ix) (r : Register) : PLabel :=
  match csrCapture ix r with
  | some n => LRegW csrOldKey [.DReg n]
  | none => LSilent

/-- The channel after a register read. -/
def rdIx (ix : Ix) (r : Register) : Ix :=
  match csrCapture ix r with
  | some _ => { ix with csrOld := true }
  | none => ix

/-- The label of a register write (M19, FC-4): `nextPC` ↦ the syntactic control label, a tracked register ↦
`LRegW` with its sources, any other register ↦ `LSilent`. -/
def wrLab (ix : Ix) (r : Register) : PLabel :=
  if r = .nextPC then LCtrl (depsCtrl (v2Roles ix.bits))
  else match eregNum r with
    | some num => LRegW num (regSrcs ix.bits ix.scOk num)
    | none => LSilent

/-- The channel after a register write (FC-5: a write of `mcause`/`scause` marks the trap). -/
def wrIx (ix : Ix) (r : Register) : Ix :=
  { ix with trapped := ix.trapped || decide (r = .mcause ∨ r = .scause) }

section inv

variable {P : BitVec 64 → Bool} {cpu : CPU} {rs : RegFile} {ix : Ix} {d d' : DevStates} {l : PLabel} {h' : HState}

/-- With no parked fence half, the hart step is the node dispatch (and A-AMO-adj, dropped here). -/
theorem pstepV2_node {m : SailM Unit} (h : pstepV2P P ⟨cpu, m, rs, none, ix⟩ d l h' d') :
    h'.cpu = cpu ∧ hnodeStepP P ⟨cpu, m, rs, none, ix⟩ d l h' d' := by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨h1, h2⟩

theorem pstepV2_regRead {r : Register} {k : RegisterType r → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.regRead r)) k, rs, none, ix⟩ d l h' d') :
    l = rdLab ix r ∧ h' = ⟨cpu, k (rs r), rs, none, rdIx ix r⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  obtain ⟨_, h⟩ := h
  unfold rdLab rdIx
  split at h
  · rename_i n hn
    rw [hn]
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, h2⟩
  · rename_i hn
    rw [hn]
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, h2⟩

theorem pstepV2_regWrite {r : Register} {v : RegisterType r} {k : PUnit → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.regWrite r v)) k, rs, none, ix⟩ d l h' d') :
    l = wrLab ix r ∧ h' = ⟨cpu, k PUnit.unit, rs.set r v, none, wrIx ix r⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  obtain ⟨_, h2, h3⟩ := h
  refine ⟨?_, h2⟩
  unfold wrLab
  split at h3
  · rename_i hr; rw [if_pos hr]; exact h3
  · rename_i hr; rw [if_neg hr]
    split at h3
    · rename_i num hn; rw [hn]; exact h3
    · rename_i hn; rw [hn]; exact h3

/-- A silent event of the dispatch (the announces and markers): `LSilent`, the continuation at `()`. -/
theorem pstepV2_instrAnnounce {n : Nat} {w : BitVec n} {k : Unit → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.instrAnnounce n w)) k, rs, none, ix⟩ d l h' d') :
    l = LSilent ∧ h' = ⟨cpu, k (), rs, none, { ix with bits := some (ibOfBvn w) }⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  exact ⟨h.1, h.2.2⟩

theorem pstepV2_branchAnnounce {n : Nat} {a : BitVec n} {k : Unit → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.branchAnnounce n a)) k, rs, none, ix⟩ d l h' d') :
    l = LSilent ∧ h' = ⟨cpu, k (), rs, none, ix⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  exact ⟨h.1, h.2.2⟩

theorem pstepV2_cycleCount {k : Unit → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok .cycleCount) k, rs, none, ix⟩ d l h' d') :
    l = LSilent ∧ h' = ⟨cpu, k (), rs, none, ix⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  exact ⟨h.1, h.2.2⟩

theorem pstepV2_message {s : String} {k : Unit → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.message s)) k, rs, none, ix⟩ d l h' d') :
    l = LSilent ∧ h' = ⟨cpu, k (), rs, none, ix⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  exact ⟨h.1, h.2.2⟩

/-- [OWN.P1] C-S constant row: the cycle counter answers ANY value (MachCSL: `0`). -/
theorem pstepV2_getCycleCount {k : Nat → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok .getCycleCount) k, rs, none, ix⟩ d l h' d') :
    l = LSilent ∧ ∃ c : Nat, h' = ⟨cpu, k c, rs, none, ix⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  obtain ⟨c, h1, _, h3⟩ := h
  exact ⟨h1, c, h3⟩

theorem pstepV2_choose {p : Sail.Primitive} {k : p.reflect → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.choose p)) k, rs, none, ix⟩ d l h' d') :
    l = LSilent ∧ ∃ ch, h' = ⟨cpu, k ch, rs, none, ix⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  obtain ⟨ch, h1, _, h3⟩ := h
  exact ⟨h1, ch, h3⟩

/-- A barrier: its applied-now label (M6), the FENCE.TSO second half parked. -/
theorem pstepV2_barrier {b : barrier_kind} {k : Unit → SailM Unit}
    (h : pstepV2P P ⟨cpu, .impure (.ok (.barrier b)) k, rs, none, ix⟩ d l h' d') :
    l = barLabel b ∧ h' = ⟨cpu, k (), rs, ebarPark b, ix⟩ := by
  obtain ⟨_, h⟩ := pstepV2_node h
  simp only [hnodeStepP] at h
  exact ⟨h.1, h.2.2⟩

/-- THE BOUNDARY IS CLEAN: no end-of-instruction event is pending (the end-of-SC `LExFail`, the failed-`amocas`
write-back, the Zicbom operation; Emit.lean `bndStepP`'s first three arms). -/
def bndClean (ix : Ix) : Prop :=
  (isSC ix.bits = false ∨ ix.trapped = true ∨ ix.scEnd = true) ∧
  ((cboKind ix.bits).isNone = true ∨ ix.trapped = true ∨ ix.cmoDone = true) ∧
  (isAmocas ix.bits = false ∨ ix.amoRd = none ∨ ix.amoWr = true ∨ ix.wbDone = true ∨ ix.trapped = true)

/-- A boundary whose end-of-instruction events are done (`bndClean`), or whose only pending one is the SC's
`LExFail` (M16 (c1); lane A1b, the program cover: SailS0WalkRun.lean `pstepV2P_bndSC`). -/
def bndOk (ix : Ix) : Prop :=
  bndClean ix ∨ (isSC ix.bits = true ∧ ix.trapped = false ∧ ix.scEnd = false ∧ bndClean { ix with scEnd := true })

/-- `ixNone` is clean. -/
theorem bndClean_none : bndClean ixNone := by
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

end inv

/-! ## 5. The Sail error node (havoc) -/

/-- The hart sits at a Sail ERROR node: emission v2's node dispatch takes no step there (Emit.lean `hnodeStepP`; a
parked FENCE.TSO half still steps and keeps the node, SailS0WalkRun.lean `pstepV2P_park`), and per [OWN.P8]/[OWN.P9]
reaching it is HAVOC. -/
def sailErr (s : HState) : Prop := ∃ e k, s.m = .impure (.error e) k

end Weak.Prom.HL

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.HL
open PLabel

/-! ## The RAM arms the walker takes (SailS0Walk.lean §4) -/

section inv

variable {P : BitVec 64 → Bool} {cpu : CPU} {rs : RegFile} {ix : Ix} {d d' : DevStates} {l : PLabel} {h' : HState}

theorem inv_memRead {n va : Nat} {req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak}
    {k : Result ((BitVec (8 * n)) × Option Bool) Unit → SailM Unit} (hd : devAddr req.pa = false)
    (h : pstepV2P P ⟨cpu, .impure (.ok (.memRead n va req)) k, rs, none, ix⟩ d l h' d') :
    h'.cpu = cpu ∧ ramRead ⟨cpu, .impure (.ok (.memRead n va req)) k, rs, none, ix⟩ n req.pa req.access_kind k l h' := by
  obtain ⟨h1, h2⟩ := pstepV2_node h
  simp only [hnodeStepP, hd, Bool.false_eq_true, ↓reduceIte] at h2
  exact ⟨h1, h2.2⟩

theorem inv_memWrite {n va : Nat} {req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak}
    {k : Result (Option Bool) Unit → SailM Unit} {v : BitVec (8 * n)} (hv : req.value = some v)
    (hd : devAddr req.pa = false)
    (h : pstepV2P P ⟨cpu, .impure (.ok (.memWrite n va req)) k, rs, none, ix⟩ d l h' d') :
    h'.cpu = cpu ∧ ramWrite ⟨cpu, .impure (.ok (.memWrite n va req)) k, rs, none, ix⟩ n req.pa req.access_kind v k
      l h' := by
  obtain ⟨h1, h2⟩ := pstepV2_node h
  simp only [hnodeStepP, hv, hd, Bool.false_eq_true, ↓reduceIte] at h2
  exact ⟨h1, h2.2⟩

/-- The silent arms with an unchanged channel. -/
theorem inv_sil {o : Outcome Register RegisterType} {k : o.ret → SailM Unit} (u : o.ret)
    (hs : hnodeStepP P ⟨cpu, .impure (.ok o) k, rs, none, ix⟩ d l h' d' → l = LSilent ∧ h' = ⟨cpu, k u, rs, none, ix⟩)
    (h : pstepV2P P ⟨cpu, .impure (.ok o) k, rs, none, ix⟩ d l h' d') : l = LSilent ∧ h' = ⟨cpu, k u, rs, none, ix⟩ :=
  hs (pstepV2_node h).2

end inv

end Weak.Prom.SailS0
