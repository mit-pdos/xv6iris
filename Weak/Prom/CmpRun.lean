/-
Weak/Prom: **completeness S3a — the run assembly for `rvwmo_complete`** (plan rev 7 §0 "(T-cmp)", §6, §8 S3a;
the theorem itself is in Weak/Prom/CmpMain.lean).

    rvwmo_complete : progS3bB T = true → T.runAll chs = some trs → condsOk ν trs = true →
      rvwmoRef (conc T trs ν g) → singleSize (conc T trs ν g) → platformOrd (conc T trs ν g) →
      ∃ run, PF.validRun litStep (testImg T) () (progs T) (memOf (conc T trs ν g)) run ∧ promisesFirst run.evs ∧
        run.cfg.pcAgs.length = T.harts.length ∧ allDone run.cfg ∧ (∀ h, machRow (run.trace h) = refRow (conc T trs ν g) h) ∧
        (∀ h r, regOf run.cfg h r = finalReg trs ν h r) ∧
        (∀ a n, finalMem (testImg T) (memOf (conc T trs ν g)) a n = refFinalMem (conc T trs ν g) a n)

Every execution the REFERENCE allows (an execution of the litmus test `T` in RefProg.lean's sense: per-hart paths
`trs`, load values `ν`, a global memory order `g`, path conditions holding, `rvwmoRef`) of an S3b program (S3a's
subset plus Zalasr `l*.aq[rl]`/`s*.[aq]rl`, LR/SC, AMOs with every aq/rl combination; no I/O; NA-6 single-size) is a VALID RUN of machine v2 over the same program (MachCert.lean's
`litStep` on `progs T`) whose final memory is the execution's stores in gmo order, in PROMISES-FIRST form, in which
every hart finishes, with the SAME per-hart observations: the same answered bytes of every load in program order
(`machRow = refRow`; so `run.obsLoad = refObsLoad`, `obsLoad_eq`), the same final registers and the same final
memory.  No program-specific premise (kill criterion K3).

The run (Pulte AtoP.v): promise every message of `memOf X` in order (`promsRun`, MachFactor.lean), then run each
hart's reference path to completion, hart after hart (`sim_hart`, lifted by `solo_lift`).
MOVED (plan of record rev 2, series U, lane C1), names unchanged, to the generic completeness kernel Weak/Prom/CplRun.lean:
`set_self_of`, `traceOf_st`, and `solo_lift`/`statePhase`, GENERALISED there from `litStep` to any program half
at a fixed fabric (the `litStep` instance: `pstep := litStep`, `d0 := ()`).  What remains here is the path glue.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CmpSim

namespace Weak.Prom.Cmp

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Mach Weak.Prom.Mach.Cert
open Weak.Prom.Ref
open PLabel

/-! ## 1. Paths -/

theorem runFrom_spec (T : Test) : ∀ (chs : List (List Bool)) (k : Nat) (trs : List SSt),
    T.runFrom k chs = some trs →
      trs.length = chs.length ∧ ∀ i (hi : i < trs.length), ∃ ch, T.runH (k + i) ch = some trs[i]
  | [], k, trs, H => by
    simp only [Test.runFrom, Option.some.injEq] at H
    subst H; exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | c :: cs, k, trs, H => by
    unfold Test.runFrom at H
    cases h1 : T.runH k c with
    | none => rw [h1] at H; cases H
    | some s =>
      cases h2 : T.runFrom (k + 1) cs with
      | none => rw [h1, h2] at H; cases H
      | some rs =>
        rw [h1, h2] at H
        simp only [Option.some.injEq] at H
        subst H
        obtain ⟨l1, l2⟩ := runFrom_spec T cs (k + 1) rs h2
        refine ⟨by simp [l1], fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨c, by simpa using h1⟩
        | succ i =>
          obtain ⟨ch, hch⟩ := l2 i (by simpa using hi)
          exact ⟨ch, by rw [show k + (i + 1) = k + 1 + i by omega]; simpa using hch⟩

theorem runAll_spec {T : Test} {chs : List (List Bool)} {trs : List SSt} (H : T.runAll chs = some trs) :
    trs.length = T.harts.length ∧ ∀ i (hi : i < trs.length), ∃ ch, T.runH i ch = some trs[i] := by
  unfold Test.runAll at H
  by_cases hl : chs.length = T.harts.length
  · rw [if_pos hl] at H
    obtain ⟨l1, l2⟩ := runFrom_spec T chs 0 trs H
    exact ⟨l1.trans hl, fun i hi => by simpa using l2 i hi⟩
  · rw [if_neg hl] at H; cases H

/-! ## 2. Stores write at least one byte (scope) -/

theorem stepI_stSz {h n : Nat} {s : SSt} {i : Instr} (hok : instrS3a i = true)
    (hs : ∀ se ∈ s.evs, se.sk.kind.isStore = true → 0 < se.sk.sz) :
    (∀ s', stepI h n s i = .next s' → ∀ se ∈ s'.evs, se.sk.kind.isStore = true → 0 < se.sk.sz) ∧
    (∀ t f, stepI h n s i = .fork t f →
      (∀ se ∈ t.evs, se.sk.kind.isStore = true → 0 < se.sk.sz) ∧
      (∀ se ∈ f.evs, se.sk.kind.isStore = true → 0 < se.sk.sz)) := by
  cases i with
  | alui => refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
            simp only [stepI, Ref.StepR.next.injEq] at e; subst e; simpa using hs
  | alu => refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
           simp only [stepI, Ref.StepR.next.injEq] at e; subst e; simpa using hs
  | csrr => refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
            simp only [stepI, Ref.StepR.next.injEq] at e; subst e; simpa using hs
  | nop => refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
           simp only [stepI, Ref.StepR.next.injEq] at e; subst e; simpa using hs
  | fencei => refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
              simp only [stepI, Ref.StepR.next.injEq] at e; subst e; simpa using hs
  | jmp tgt =>
    refine ⟨fun s' e => ?_, fun t f e => by simp only [stepI] at e; split at e <;> cases e⟩
    simp only [stepI] at e; split at e
    · cases e
    · simp only [Ref.StepR.next.injEq] at e; subst e; simpa using hs
  | br c rs1 rs2 tgt =>
    refine ⟨fun s' e => (by simp only [stepI] at e; split at e <;> cases e), fun t f e => ?_⟩
    simp only [stepI] at e; split at e
    · cases e
    · simp only [Ref.StepR.fork.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨hs, hs⟩
  | load sz sgn rd rs1 off =>
    refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
    simp only [stepI, Ref.StepR.next.injEq] at e; subst e
    intro se hse hst
    simp only [SSt.adv_evs, SSt.wr_evs, SSt.emit_evs, List.mem_append, List.mem_singleton] at hse
    rcases hse with hse | rfl
    · exact hs se hse hst
    · cases hst
  | store sz rs2 rs1 off =>
    refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
    simp only [stepI, Ref.StepR.next.injEq] at e; subst e
    intro se hse hst
    simp only [SSt.adv_evs, SSt.emit_evs, List.mem_append, List.mem_singleton] at hse
    rcases hse with hse | rfl
    · exact hs se hse hst
    · simp only [instrS3a, Bool.and_eq_true] at hok
      exact (szOk_le hok.1.1).1
  | fence fs =>
    refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
    simp only [stepI, Ref.StepR.next.injEq] at e; subst e
    intro se hse hst
    simp only [SSt.adv_evs, SSt.emit_evs, List.mem_append, List.mem_singleton] at hse
    rcases hse with hse | rfl
    · exact hs se hse hst
    · cases hst
  | fenceTso =>
    refine ⟨fun s' e => ?_, fun t f e => by simp [stepI] at e⟩
    simp only [stepI, Ref.StepR.next.injEq] at e; subst e
    intro se hse hst
    simp only [SSt.adv_evs, SSt.emit_evs, List.mem_append, List.mem_singleton] at hse
    rcases hse with (hse | rfl) | rfl
    · exact hs se hse hst
    · cases hst
    · cases hst
  | loadAq => simp [instrS3a] at hok
  | storeRl => simp [instrS3a] at hok
  | loadAqPc => simp [instrS3a] at hok
  | storeRlPc => simp [instrS3a] at hok
  | lr => simp [instrS3a] at hok
  | sc => simp [instrS3a] at hok
  | amo => simp [instrS3a] at hok

theorem symRun_stSz (p : List Instr) (hp : ∀ i ∈ p, instrS3a i = true) (h : Nat) :
    ∀ (fuel : Nat) (s : SSt) (ch : List Bool) (sf : SSt), symRun p h fuel s ch = some sf →
      (∀ se ∈ s.evs, se.sk.kind.isStore = true → 0 < se.sk.sz) →
      ∀ se ∈ sf.evs, se.sk.kind.isStore = true → 0 < se.sk.sz
  | 0, s, ch, sf, H, _ => by simp [symRun] at H
  | fuel + 1, s, ch, sf, H, hs => by
    unfold symRun at H
    by_cases hpc : s.pc = p.length
    · rw [if_pos hpc] at H
      split at H
      · cases H; exact hs
      · cases H
    · rw [if_neg hpc] at H
      cases hi : p[s.pc]? with
      | none => rw [hi] at H; cases H
      | some i =>
        rw [hi] at H
        simp only at H
        have hsz := stepI_stSz (h := h) (n := p.length) (hp i (List.mem_of_getElem? hi)) hs
        cases he : stepI h p.length s i with
        | stuck => rw [he] at H; cases H
        | next s' =>
          rw [he] at H
          exact symRun_stSz p hp h fuel s' ch sf H (hsz.1 s' he)
        | fork t f =>
          rw [he] at H
          simp only at H
          cases ch with
          | nil => cases H
          | cons b ch' =>
            cases b
            · exact symRun_stSz p hp h fuel f ch' sf H (hsz.2 t f he).2
            · exact symRun_stSz p hp h fuel t ch' sf H (hsz.2 t f he).1

end Weak.Prom.Cmp
