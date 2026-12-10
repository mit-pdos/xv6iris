/-
Weak/Litmus: **THE CHECKED MESSAGE-PASSING ROW `mpCheck`**: its outcome `O_mpCheck` and the lemmas its verdict
`mpCheck_forbidden` (Litmus/MessagePassing.lean) uses.  The program `Program.Lit.mpCheck` (Program/LitmusCheck.lean)
is mpFF whose reader CHECKS what it read: `lw x5,(y); fence r,rw; lw x7,(x); beq x5,x0,done; bne x5,x7,bad; j done;
bad: ILLEGAL 0; done:` (`done` the end idiom `j .`).  The verdict: no hart (0 or 1) fetches the illegal instruction
or enters a trap.
* Hart 0 is mpFF's writer, proved over `Logic.ΨN` with the ΨN leaves (`wp_swN`, `wp_fenceN`, `wp_spinPN`;
  `Hart.hartWW`'s proof): `Q0C`, i.e. `qWW` (mpFF's `R0`) of its memory entries, and no fetch at `Lit.mpCheckBad`, no
  `mepc` write among its labels.
* Hart 1 proves, over the invariant with labels `Logic.ΨN` (Logic/LeafN.lean), `RC = EC ∨ QC`: on its good paths
  `QC` (no fulfilled write, no fetch at `Lit.mpCheckBad`, no `mepc` write), and at the TAKEN `bne` it is DOOMED into
  the persistent escape `EC` ("my labels start with the failing prefix `badPfx`, the flag is not 0 and the data is
  not the flag"; `Logic.wp_doom`).  No view reasoning in the logic.
* The run level refutes the escape (`mpc_noEsc`): hart 1's solo run, cut at its two loads, its fence, its `LRegW 7`
  and its taken `bne`'s first `LCtrl` (`mpc_reader`, `mpc_reader_cut`): the fence orders the loads, and RVWMO
  RULE 11 at the machine (the `bne`'s `LCtrl` reads `x7`, which took the data load's result; Walk/Ctrl.lean) puts
  every fulfil of hart 1 above every timestamp both loads read; so every message at or below that bound is hart 0's
  (`mpc_authors`), hence `x := 1`, or `y := 1` above an `x := 1` (`mpc_hart0`, through the one-author
  `Logic.frozen_below`); byte-wise, a set flag forces the data to equal it (`mpc_core`, with no global `noCmo`).
* No escape: both harts' invariants hold unguarded (`Logic.unguard_of`), so neither stream has a fetch at
  `Lit.mpCheckBad` or a `mepc` write (`QC_noBad`); `NoHavoc` from `Logic.noHavocRun_ofS`.
Scope: the Sail-level statement is about M-mode programs (the boot pins); there is no spec-level `_rvwmo` verdict (the
bad branch's trap path is outside the scope cover: `sideB (.ILLEGAL _) = false`, Complete/Scope.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Program.LitmusCheck
import Weak.Complete.Exec
import Weak.Logic.LeafN
import Weak.Logic.Escape
import Weak.Walk.Ctrl
import Weak.Litmus.Proof.MpFF
import Weak.Litmus.Proof.ValueCopy

namespace Weak.Litmus

/-- **`O_mpCheck`** (about BOTH harts, 0 and 1): some hart `h < 2` FETCHED the illegal instruction (a fetch label at
`Lit.mpCheckBad`, hart 1's code index 6: for hart 1, its check failed), or some hart `h < 2` ENTERED A TRAP, of any
cause: every M-mode trap entry writes the tracked CSR `mepc` (`writeReg mepc`,
model/Lean_RV64D/LeanRV64D/SysControl.lean:780; key `wcsr MEPC = 34`), and mpCheck has no CSR instruction, so a hart
writes `mepc` only by entering a trap.  mpCheck has two harts: hart 0 is mpFF's writer (then `j .`), hart 1 the
checking reader. -/
def O_mpCheck (T : Nat → List PromiseMach.PLabel) (_B : Nat → Nat) : Prop :=
  ∃ h, h < 2 ∧ ∃ l ∈ T h, Complete.fetchAt (Program.Lit.mpCheckBad : Int) l = true ∨
    ∃ s, l = .LRegW (PromiseMach.wcsr PromiseMach.MEPC) s

end Weak.Litmus

namespace Weak.Litmus.MpCheck

open Weak.Emit Weak.Logic Weak.PromiseMach
open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum Trace PEv obsOf PFRun PFRun.trace PFRun.fulfils PFRun.traceWf exU tidAt
  qWW qWW_writer)
open Weak.Emit (paZ bndClean bndClean_none)
open Weak.Walk (nsl)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. The row's vocabulary -/

/-- The data (`x = locX`) and the flag (`y = locY`). -/
abbrev xC : Int := 0x80001000
abbrev yC : Int := 0x80002000
/-- The address of hart 1's illegal instruction (`0x80410018`). -/
abbrev badA : Int := (Program.Lit.mpCheckBad : Int)

/-- Hart 0's two messages (`memStep.store` writes `stClass false = .plain`). -/
def msgX : PMsg := ⟨xC, Instr.stBytes 4 1, some 0, .plain⟩
def msgY : PMsg := ⟨yC, Instr.stBytes 4 1, some 0, .plain⟩

/-- What hart 1's failing prefix's labels carry: five fetch answers, five ticks, the two loads' answers. -/
structure BadAns where
  f0 : List (Nat × BitVec 8)
  f1 : List (Nat × BitVec 8)
  f2 : List (Nat × BitVec 8)
  f3 : List (Nat × BitVec 8)
  f4 : List (Nat × BitVec 8)
  k0 : Bool
  k1 : Bool
  k2 : Bool
  k3 : Bool
  k4 : Bool
  /-- The flag `y` (`lw x5,0(x6)`). -/
  t0 : List (Nat × BitVec 8)
  /-- The data `x` (`lw x7,0(x8)`). -/
  t1 : List (Nat × BitVec 8)

/-- **THE FAILING PREFIX**: the non-silent labels of hart 1's instructions 0-4 when `beq x5,x0` is NOT taken and
`bne x5,x7` IS taken, spelled as the leaves (Logic/LeafN.lean) emit them, each behind its boundary `LInstr`: the
fetch at `paZ (pcAt 1 k)`, the load address source `dsrcOfNum ((r5 n).toNat)`; the load ADDRESS is `yC`/`xC`. -/
def badPfx (a : BadAns) : List PLabel :=
  (LInstr :: LIFetch (paZ (Instr.LineCov.pcAt 1 0)) a.f0 :: LCtrl [] ::
      LLoad false false yC a.t0 (dsrcOfNum ((r5 6).toNat : Int)) :: (ldW (r5 5) ++ tickL a.k0)) ++
  (LInstr :: LIFetch (paZ (Instr.LineCov.pcAt 1 1)) a.f1 :: ((LCtrl [] :: Instr.fenceLs 2#4 3#4) ++ tickL a.k1)) ++
  (LInstr :: LIFetch (paZ (Instr.LineCov.pcAt 1 2)) a.f2 :: LCtrl [] ::
      LLoad false false xC a.t1 (dsrcOfNum ((r5 8).toNat : Int)) :: (ldW (r5 7) ++ tickL a.k2)) ++
  (LInstr :: LIFetch (paZ (Instr.LineCov.pcAt 1 3)) a.f3 :: (brL (r5 5) (r5 0) false ++ tickL a.k3)) ++
  (LInstr :: LIFetch (paZ (Instr.LineCov.pcAt 1 4)) a.f4 :: (brL (r5 5) (r5 7) true ++ tickL a.k4))

/-- **THE ESCAPE** (persistent: appending keeps the witness). -/
def EC (_ev : Trace) (ls : List PLabel) : Prop :=
  ∃ (a : BadAns) (rest : List PLabel), ls = badPfx a ++ rest ∧ a.t0.length = 4 ∧ a.t1.length = 4 ∧
    obsOf a.t0 ≠ 0 ∧ obsOf a.t0 ≠ obsOf a.t1

/-- Not a trap entry: not a write of `mepc`. -/
def noTrapL (l : PLabel) : Bool :=
  match l with
  | .LRegW r _ => r != wcsr MEPC
  | _ => true

/-- **HART 1's GOOD-PATH INVARIANT**: no fulfilling memory entry, no fetch at `mpCheckBad`, no `mepc` write. -/
def QC (ev : Trace) (ls : List PLabel) : Prop :=
  (∀ e ∈ ev, e.2 = none) ∧ ∀ l ∈ ls, Complete.fetchAt badA l = false ∧ noTrapL l = true

abbrev RC : Trace → List PLabel → Prop := fun ev ls => EC ev ls ∨ QC ev ls

/-- **HART 0's INVARIANT**: mpFF's writer invariant `R0` of its memory entries, and no fetch at `mpCheckBad`, no
`mepc` write. -/
def Q0C (ev : Trace) (ls : List PLabel) : Prop :=
  R0 ev ∧ ∀ l ∈ ls, Complete.fetchAt badA l = false ∧ noTrapL l = true

/-- The run-level families (hart 0: `Q0C`, mpFF's writer invariant `R0` and the labels). -/
def EsC (h : Nat) (τ : Trace) : Prop := h = 1 ∧ EC (memEvS τ) (nsl τ)
def QsC : Nat → Trace → Prop
  | 0 => fun τ => Q0C (memEvS τ) (nsl τ)
  | 1 => fun τ => QC (memEvS τ) (nsl τ)
  | _ => fun τ => memEvS τ = []

/-- The bound of the run-level refutation: every timestamp both reads touched, and the cited invalidate view. -/
def tsMax (t : List (Nat × BitVec 8)) : Nat := t.foldr (fun p m => max p.1 m) 0
def bnd (a : BadAns) (vi : Nat) : Nat := max (tsMax a.t0) (max (tsMax a.t1) vi)

/-! ## 2. Small lemmas -/

theorem EC_append {ev ls} (h : EC ev ls) (ev' : Trace) (ls' : List PLabel) : EC (ev ++ ev') (ls ++ ls') := by
  obtain ⟨a, rest, rfl, h1, h2, h3, h4⟩ := h
  exact ⟨a, rest ++ ls', by simp, h1, h2, h3, h4⟩

/-- Every leaf obligation of `mpc_h1`: no fulfilled entry, and no label that fetches at `badA` or writes `mepc`. -/
theorem RC_step {ev ls ev' ls'} (h : RC ev ls) (h1 : ∀ e ∈ ev', e.2 = none)
    (h2 : ∀ l ∈ ls', Complete.fetchAt badA l = false ∧ noTrapL l = true) : RC (ev ++ ev') (ls ++ ls') := by
  rcases h with h | ⟨q1, q2⟩
  · exact .inl (EC_append h ev' ls')
  · refine .inr ⟨fun e he => ?_, fun l hl => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact q1 e he
      · exact h1 e he
    · rcases List.mem_append.1 hl with hl | hl
      · exact q2 l hl
      · exact h2 l hl

/-- `badPfx` never ends in a store (its last label is the `bne`'s `LCtrl` or the tick's `LRegW 41 []`). -/
theorem EC_store {ev ls a} (h : EC ev (ls ++ [LStore false false a [0#8] [] []])) : EC ev ls := by
  obtain ⟨b, rest, he, h1, h2, h3, h4⟩ := h
  rcases List.eq_nil_or_concat rest with rfl | ⟨r, x, rfl⟩
  · exfalso
    rw [List.append_nil] at he
    have hl := congrArg List.getLast? he
    rw [List.getLast?_concat, badPfx, List.getLast?_append] at hl
    cases hk : b.k4 <;> simp [brL, tickL, hk] at hl
  · rw [List.concat_eq_append, ← List.append_assoc] at he
    exact ⟨b, r, List.append_inj_left' he rfl, h1, h2, h3, h4⟩

theorem EsC_append (h : Nat) : ∀ τ e, EsC h τ → EsC h (τ ++ [e]) := by
  rintro τ e ⟨rfl, hE⟩
  refine ⟨rfl, ?_⟩
  rw [memEvS_append, Walk.nsl_append]
  exact EC_append hE _ _

theorem EsC_store {h τ a} : EsC h (τ ++ [(LStore false false a [0#8] [] [], some 1)]) → EsC h τ := by
  rintro ⟨rfl, hE⟩
  refine ⟨rfl, EC_store (ev := memEvS (τ ++ [(LStore false false a [0#8] [] [], some 1)])) (a := a) ?_⟩
  rw [Walk.nsl_append] at hE
  exact hE

theorem QsC_nil : ∀ h, QsC h []
  | 0 => show Q0C [] [] from ⟨trivial, fun _ hl => (nomatch hl)⟩
  | 1 => show QC [] [] from ⟨fun _ he => (nomatch he), fun _ hl => (nomatch hl)⟩
  | _ + 2 => rfl

/-- mpFF's `stX_off` at mpCheck's text (`text_data`). -/
theorem stXY_off :
    wrOff Program.Lit.mpCheck.text (LStore false false xC (Instr.stBytes 4 1) [.DReg 6] [.DReg 5]) ∧
    wrOff Program.Lit.mpCheck.text (LStore false false yC (Instr.stBytes 4 1) [.DReg 7] [.DReg 5]) := by
  refine ⟨fun b d hlw j hj => ?_, fun b d hlw j hj => ?_⟩ <;>
  · simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl⟩ := hlw
    have h4 : (Instr.stBytes 4 1).length = 4 := rfl
    rw [h4] at hj
    exact Program.text_data _ (by simp only [Program.codeBase, xC, yC]; omega)

/-- Hart 0's writes are off the text: `wrOff_of` + `qWW_writer` + `stXY_off`. -/
theorem R0_off (τ : Trace) (hq : R0 (memEvS τ)) : ∀ e ∈ τ, e.2.isSome = true → wrOff Program.Lit.mpCheck.text e.1 :=
  wrOff_of (R := R0) (fun ev hR e he hs => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    rcases qWW_writer hR he ht with rfl | ⟨rfl, _⟩
    · exact stXY_off.1
    · exact stXY_off.2) hq

/-- Writes off the text: 0 by `R0_off`; 1 because `QC` makes every memory entry `none`; ≥ 2 have no memory
entry. -/
theorem QsC_off : ∀ h τ, QsC h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff Program.Lit.mpCheck.text e.1
  | 0, τ, hq => R0_off τ hq.1
  | 1, τ, hq => wrOff_of (R := fun ev => ∀ e ∈ ev, e.2 = none)
      (fun ev hR e he hs => by rw [hR e he] at hs; cases hs) hq.1
  | n + 2, τ, hq => wrOff_of (R := fun ev => ev = []) (fun ev hR e he _ => by rw [hR] at he; cases he) hq

/-- A fetch and an `LRegW` are non-silent, so they are in `nsl τ`; a silent entry neither fetches nor writes `mepc`.
The body is `O_mpCheck`'s at `T h := τ.map (·.1)`; the premise is the label half of `QC` (hart 1) and of `Q0C`
(hart 0). -/
theorem QC_noBad {τ : Trace} (h : ∀ l ∈ nsl τ, Complete.fetchAt badA l = false ∧ noTrapL l = true) :
    ¬ ∃ l ∈ τ.map (·.1), Complete.fetchAt badA l = true ∨ ∃ s, l = .LRegW (wcsr MEPC) s := by
  rintro ⟨l, hl, hO⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  cases hs : Walk.isSil e.1 with
  | true =>
    have e0 : e.1 = LSilent := by revert hs; cases e.1 <;> simp [Walk.isSil]
    rw [e0] at hO
    rcases hO with hO | ⟨s, hO⟩ <;> cases hO
  | false =>
    obtain ⟨hf, hn⟩ := h _ (Walk.nsl_mem he hs)
    rcases hO with hO | ⟨s, hO⟩
    · rw [hf] at hO; cases hO
    · rw [hO] at hn; simp [noTrapL] at hn

/-- A 4-byte signed load's value is the answer word sign-extended (`obsOf_answers`; `toInt_signExtend_of_le`). -/
theorem ldVal4_obs {la la' : Nat → BitVec 8} {t t' : List (Nat × BitVec 8)}
    (ha : answers 4 (Walk.wordOf la 4) t) (ha' : answers 4 (Walk.wordOf la' 4) t') :
    (Instr.ldVal true 4 la = 0#64 ↔ obsOf t = 0) ∧
      (Instr.ldVal true 4 la = Instr.ldVal true 4 la' ↔ obsOf t = obsOf t') := by
  have hs : ∀ x y : BitVec 32, x.signExtend 64 = y.signExtend 64 ↔ x = y := fun x y =>
    ⟨fun e => BitVec.eq_of_toInt_eq (by
      rw [← BitVec.toInt_signExtend_of_le (v := 64) (by decide), e, BitVec.toInt_signExtend_of_le (by decide)]),
      fun e => by rw [e]⟩
  have hz : (0#32).signExtend 64 = 0#64 := by decide
  rw [obsOf_answers ha, obsOf_answers ha']
  simp only [Instr.ldVal, if_true]
  refine ⟨?_, ?_⟩
  · rw [← hz, hs]
    exact ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq (by rw [e]; rfl)⟩
  · rw [hs]
    exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩

/-! ## 3. The harts -/

/-- A good-path label: not a fetch at `badA`, not a `mepc` write. -/
abbrev okL (l : PLabel) : Prop := Complete.fetchAt badA l = false ∧ noTrapL l = true

theorem ok_regW {r : Nat} {s : List Dsrc} (hr : r ≠ 34) : okL (LRegW r s) :=
  ⟨rfl, by simp only [noTrapL, wcsr, MEPC, bne_iff_ne, ne_eq]; omega⟩

theorem ok_tick (k : Bool) : ∀ l ∈ tickL k, okL l := by
  cases k
  · intro l hl; cases hl
  · intro l hl
    simp only [tickL, if_true, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact ok_regW (by decide)

/-- The labels of a plain load after its fetch. -/
theorem ok_lw {a : Int} {tvs : List (Nat × BitVec 8)} {s : List Dsrc} (rd : BitVec 5) (k : Bool) :
    ∀ l ∈ LCtrl [] :: LLoad false false a tvs s :: (ldW rd ++ tickL k), okL l := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨rfl, rfl⟩
  rcases List.mem_append.1 hl with hl | hl
  · unfold ldW at hl
    split at hl
    · cases hl
    · rw [List.mem_singleton.1 hl]; exact ok_regW (Nat.ne_of_lt (Nat.lt_of_lt_of_le rd.isLt (by decide)))
  · exact ok_tick k l hl

/-- The labels of a fence after its fetch. -/
theorem ok_fence (pred succ : BitVec 4) (k : Bool) :
    ∀ l ∈ (LCtrl [] :: Instr.fenceLs pred succ) ++ tickL k, okL l := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ := Instr.fenceLs_fence l hl; exact ⟨rfl, rfl⟩
  · exact ok_tick k l hl

/-- The labels of a branch after its fetch. -/
theorem ok_br (rs1 rs2 : BitVec 5) (b k : Bool) : ∀ l ∈ brL rs1 rs2 b ++ tickL k, okL l := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · unfold brL at hl
    split at hl <;> simp at hl <;> rcases hl with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · exact ok_tick k l hl

/-- The labels of `jal x0` after its fetch. -/
theorem ok_jal (k : Bool) : ∀ l ∈ [LCtrl [], LCtrl []] ++ tickL k, okL l := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · exact ok_tick k l hl

/-- One instruction's labels, its fetch not at `badA`. -/
theorem ok_ins {pc : Int} (hpc : (pc == badA) = false) {tvs : List (Nat × BitVec 8)} {L : List PLabel}
    (hL : ∀ l ∈ L, okL l) : ∀ l ∈ LInstr :: LIFetch pc tvs :: L, okL l := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨hpc, rfl⟩
  exact hL l hl

theorem pfx_cons {a : PLabel} {l1 l2 : List PLabel} (h : l1 <+: l2) : a :: l1 <+: a :: l2 :=
  (List.prefix_cons_inj a).2 h

/-- A quiet obligation: a prefix of good-path labels, no memory entry. -/
theorem RC_q {ev ls ls' L} (h : RC ev ls) (hp : ls' <+: L) (hL : ∀ l ∈ L, okL l) : RC ev (ls ++ ls') := by
  have := RC_step h (ev' := []) (fun _ he => nomatch he) (fun l hl => hL l (hp.subset hl))
  rwa [List.append_nil] at this

/-- A load's obligation: its unfulfilled memory entry, a prefix of good-path labels. -/
theorem RC_ld {ev ls ls' L} {e : PEv} (h : RC ev ls) (he : e.2 = none) (hp : ls' <+: L) (hL : ∀ l ∈ L, okL l) :
    RC (ev ++ [e]) (ls ++ ls') :=
  RC_step h (fun e' h' => by rw [List.mem_singleton.1 h']; exact he) (fun l hl => hL l (hp.subset hl))

/-- The labels of a plain store after its fetch. -/
theorem ok_st {a : Int} {d : List (BitVec 8)} {s s' : List Dsrc} (k : Bool) :
    ∀ l ∈ LCtrl [] :: LStore false false a d s s' :: tickL k, okL l := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨rfl, rfl⟩
  exact ok_tick k l hl

/-- Hart 0's obligations: `R0` of the new memory entries, a prefix of good-path labels. -/
theorem Q0C_step {ev ls ev' ls' L} (h : Q0C ev ls) (hR : R0 ev') (hp : ls' <+: L) (hL : ∀ l ∈ L, okL l) :
    Q0C ev' (ls ++ ls') :=
  ⟨hR, fun l hl => by
    rcases List.mem_append.1 hl with hl | hl
    · exact h.2 l hl
    · exact hL l (hp.subset hl)⟩

theorem offJ8 : (BitVec.ofInt 21 8 : BitVec 21) = 4#20 ++ 0#1 := by decide

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

open Weak.Instr.LineCov (pcAt pcAt_succ uxaXget_wrX_ne)

/-- **Hart 0**: mpFF's writer `sw x5,0(x6); fence w,w; sw x5,0(x7); j .` over `ΨN` (`Hart.hartWW`'s proof with the
ΨN leaves): `Q0C`, i.e. `qWW` (mpFF's `R0`) of its memory entries, and no fetch at `mpCheckBad`, no `mepc` write. -/
theorem mpc_h0 (M : List PMsg) (c : CPU) (hc : c.val = 0) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.mpCheck.img M 0 (ΨN Program.Lit.mpCheck.txt Q0C)
      (hartInit c (Program.Lit.mpCheck.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hP := Program.Lit.mpCheck_wf
  have hh : 0 < Program.Lit.mpCheck.harts.length := by decide
  have hprog : Program.Lit.mpCheck.prog 0 =
      [Hart.swI (r5 5) (r5 6), Hart.fenceI 1#4 1#4, Hart.swI (r5 5) (r5 7)] := rfl
  have hcode := Hart.code_eq hprog
  have hx5 : uxaXget (Program.Lit.mpCheck.file c) (r5 5) = 1#64 := by rw [Program.file_gpr, hc]; decide
  have hx6 : uxaXget (Program.Lit.mpCheck.file c) (r5 6) = 0x80001000#64 := by rw [Program.file_gpr, hc]; decide
  have hx7 : uxaXget (Program.Lit.mpCheck.file c) (r5 7) = 0x80002000#64 := by rw [Program.file_gpr, hc]; decide
  have hlab0 : stLab (Program.Lit.mpCheck.file c) 4 (BitVec.ofInt 12 0) (r5 5) (r5 6) =
      LStore false false xC (Instr.stBytes 4 1) [.DReg 6] [.DReg 5] := by
    simp only [stLab, Hart.memA0, hx6, hx5] <;> rfl
  have hp0 : (paZ (Program.Lit.mpCheck.file c .PC) == badA) = false := by rw [Hart.pc0 hc]; decide
  -- `sw x5,0(x6)` (the data)
  iapply (wp_swN (R := Q0C) (imm := BitVec.ofInt 12 0) (rs2 := r5 5) (rs1 := r5 6) (ws := psInit) (τ := [])
    bndClean_none (Hart.enc_sw (r5 5) (r5 6))
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (Hart.enc_sw (r5 5) (r5 6)) (Program.file_agree _ _) (Hart.pc0 hc))
    (by rw [Hart.memA0, hx6]; exact Loc.kaX)
    (fun tvs ls hp hR => Q0C_step hR hR.1 (pfx_cons hp) (ok_ins hp0 (fun l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨rfl, rfl⟩)))
    (fun tick tvs vf ts ls hst hls hR => Q0C_step hR (by
        rw [hlab0]
        dsimp only [R0, qWW, q2, memEvS, List.filter, List.nil_append]
        exact ⟨ts, by have := hst.2.2; omega, rfl⟩)
      (pfx_cons (pfx_cons (pfx_cons (pfx_cons hls)))) (ok_ins hp0 (ok_st tick))))
  iframe Hst
  inext
  iintro %tick %tvs %vf %tx %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %_ %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [hlab0] at hev1
  have hpc1' : g1 .PC = pcAt 0 1 := by rw [hpc1, Hart.pc0 hc, pcAt_succ]
  have hp1 : (paZ (g1 .PC) == badA) = false := by rw [hpc1']; decide
  -- `fence w,w`
  iapply (wp_fenceN (R := Q0C) (pred := 1#4) (succ := 1#4) hcl1 (Hart.enc_fence 1#4 1#4) (by decide)
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (Hart.enc_fence 1#4 1#4) hag1 hpc1')
    (fun tick tvs ls hp hR => Q0C_step hR hR.1 (pfx_cons hp) (ok_ins hp1 (ok_fence _ _ tick))))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %_ %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt 0 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hp2 : (paZ (g2 .PC) == badA) = false := by rw [hpc2']; decide
  have hb : uxaXget g2 (r5 7) = 0x80002000#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, hx7]
  have hdb : uxaXget g2 (r5 5) = 1#64 := by rw [uxaXget_frame hfr2, uxaXget_frame hfr1, hx5]
  have hlab1 : stLab g2 4 (BitVec.ofInt 12 0) (r5 5) (r5 7) =
      LStore false false yC (Instr.stBytes 4 1) [.DReg 7] [.DReg 5] := by
    simp only [stLab, Hart.memA0, hb, hdb] <;> rfl
  -- the order fact: `tx` is below the store floor after the fence
  have hvw : tx ≤ ws2.wVwNew := by
    rw [hws2, show Instr.fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick2) false false)
    rw [(fpost_v ..).2.1, hws1, (qWs_v ..).2.1]
    exact stPost_vw ..
  -- `sw x5,0(x7)` (the flag)
  iapply (wp_swN (R := Q0C) (imm := BitVec.ofInt 12 0) (rs2 := r5 5) (rs1 := r5 7) (ws := ws2) (τ := tr2) hcl2 (Hart.enc_sw (r5 5) (r5 7))
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (Hart.enc_sw (r5 5) (r5 7)) hag2 hpc2')
    (by rw [Hart.memA0, hb]; exact Loc.kaY)
    (fun tvs ls hp hR => Q0C_step hR hR.1 (pfx_cons hp) (ok_ins hp2 (fun l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨rfl, rfl⟩)))
    (fun tick tvs vf ts ls hst hls hR => Q0C_step hR (by
        rw [hlab1, hev2, hev1]
        have h1 := (stOk_lt hst).2.2.2
        rw [(fr_v ..).2.2.2.2.1] at h1
        dsimp only [R0, qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
        exact ⟨⟨tx, by have := hst1.2.2; omega, rfl⟩, ⟨ts, by omega, rfl⟩,
          by simp only [tsOf, Option.getD_some]; omega⟩)
      (pfx_cons (pfx_cons (pfx_cons (pfx_cons hls)))) (ok_ins hp2 (ok_st tick))))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ty %g3 %tr3 %ws3 %_ %hend3 %_ %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinPN (R := Q0C) hP hh (fun ev ls tick tvs ls' hR hp =>
    Q0C_step hR hR.1 hp (ok_ins (by decide) (ok_jal tick))))
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, Hart.endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **Hart 1**: control flow only, then a doom at the taken `bne`. -/
theorem mpc_h1 (M : List PMsg) (c : CPU) (hc : c.val = 1) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.mpCheck.img M 1 (ΨN Program.Lit.mpCheck.txt RC)
      (hartInit c (Program.Lit.mpCheck.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hP := Program.Lit.mpCheck_wf
  have hh : 1 < Program.Lit.mpCheck.harts.length := by decide
  have hprog : Program.Lit.mpCheck.prog 1 = [Program.Asm.lw 5 6, Program.Asm.fRRW, Program.Asm.lw 7 8,
      Program.Asm.beq 5 0 16, Program.Asm.bne 5 7 8, Program.Asm.j 8, .ILLEGAL 0] := rfl
  obtain ⟨hk0, w0, he0⟩ := ValueCopy.encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := ValueCopy.encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := ValueCopy.encK hP hprog 2 rfl
  have hk3 : (Program.Lit.mpCheck.code 1)[3]? = some (.BTYPE (8#12 ++ 0#1, .Regidx 0#5, .Regidx (r5 5), .BEQ)) := by
    rw [← ValueCopy.off16]; exact code_k hprog (k := 3) rfl
  have hk4 : (Program.Lit.mpCheck.code 1)[4]? = some (.BTYPE (4#12 ++ 0#1, .Regidx (r5 7), .Regidx (r5 5), .BNE)) := by
    rw [← ValueCopy.off8]; exact code_k hprog (k := 4) rfl
  have hk5 : (Program.Lit.mpCheck.code 1)[5]? = some (.JAL (4#20 ++ 0#1, .Regidx 0#5)) := by
    rw [← offJ8]; exact code_k hprog (k := 5) rfl
  obtain ⟨w3, he3⟩ := enc_k hP hk3
  obtain ⟨w4, he4⟩ := enc_k hP hk4
  obtain ⟨w5, he5⟩ := enc_k hP hk5
  have hx6 : uxaXget (Program.Lit.mpCheck.file c) (r5 6) = 0x80002000#64 := by rw [Program.file_gpr, hc]; decide
  have hx8 : uxaXget (Program.Lit.mpCheck.file c) (r5 8) = 0x80001000#64 := by rw [Program.file_gpr, hc]; decide
  have ha0 : paZ (uxaXget (Program.Lit.mpCheck.file c) (r5 6) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = yC := by
    rw [hx6]; rfl
  have hp0 : (paZ (Program.Lit.mpCheck.file c .PC) == badA) = false := by rw [Hart.pc0 hc]; decide
  -- `lw x5,0(x6)` (the flag)
  iapply (wp_lwN (R := RC) (ws := psInit) (τ := []) bndClean_none he0
    (kpreT hP hh hk0 he0 (Program.file_agree _ _) (Hart.pc0 hc))
    (by rw [Hart.se0, BitVec.add_zero, hx6]; exact Loc.kaY)
    (fun tvs ls hp hR => RC_q hR (pfx_cons hp) (ok_ins hp0 (fun l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨rfl, rfl⟩)))
    (fun tick tvs vf ltvs vi ls _ _ hp hR => RC_ld hR rfl (pfx_cons (pfx_cons (pfx_cons (pfx_cons hp))))
      (ok_ins hp0 (ok_lw (r5 5) tick))))
  iframe Hst
  inext
  iintro %tick0 %la0 %tvs0 %vf0 %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %_ %hend1 %_ %hn1 %_ Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0, Hart.pc0 hc] at hn1
  have hpc1' : g1 .PC = pcAt 1 1 := by rw [hpc1, Hart.pc0 hc, pcAt_succ]
  have hp1 : (paZ (g1 .PC) == badA) = false := by rw [hpc1']; decide
  have hx5a : uxaXget g1 (r5 5) = Instr.ldVal true 4 (la0 0) := by rw [uxaXget_frame hfr1]; rfl
  have hx8a : uxaXget g1 (r5 8) = 0x80001000#64 := by
    rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx8]
  -- `fence r,rw`
  iapply (wp_fenceN (R := RC) (pred := 2#4) (succ := 3#4) hcl1 he1 (by decide) (kpreT hP hh hk1 he1 hag1 hpc1')
    (fun tick tvs ls hp hR => RC_q hR (pfx_cons hp) (ok_ins hp1 (ok_fence _ _ tick))))
  iframe Hst
  inext
  iintro %tick1 %tvs1 %vf1 %g2 %tr2 %ws2 %hend2 %_ %hn2 %_ Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [hpc1'] at hn2
  have hpc2' : g2 .PC = pcAt 1 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hp2 : (paZ (g2 .PC) == badA) = false := by rw [hpc2']; decide
  have hx5b : uxaXget g2 (r5 5) = Instr.ldVal true 4 (la0 0) := by rw [uxaXget_frame hfr2, hx5a]
  have hx8b : uxaXget g2 (r5 8) = 0x80001000#64 := by rw [uxaXget_frame hfr2, hx8a]
  have ha1 : paZ (uxaXget g2 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = xC := by rw [hx8b]; rfl
  -- `lw x7,0(x8)` (the data)
  iapply (wp_lwN (R := RC) (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2')
    (by rw [Hart.se0, BitVec.add_zero, hx8b]; exact Loc.kaX)
    (fun tvs ls hp hR => RC_q hR (pfx_cons hp) (ok_ins hp2 (fun l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨rfl, rfl⟩)))
    (fun tick tvs vf ltvs vi ls _ _ hp hR => RC_ld hR rfl (pfx_cons (pfx_cons (pfx_cons (pfx_cons hp))))
      (ok_ins hp2 (ok_lw (r5 7) tick))))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g3 %tr3 %ws3 %hans2 %_ %hend3 %_ %hn3 %_ Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  rw [ldLab, ha1, hpc2'] at hn3
  have hpc3' : g3 .PC = pcAt 1 3 := by rw [hpc3, hpc2', pcAt_succ]
  have hp3 : (paZ (g3 .PC) == badA) = false := by rw [hpc3']; decide
  have hx5c : uxaXget g3 (r5 5) = Instr.ldVal true 4 (la0 0) := by
    rw [uxaXget_frame hfr3, uxaXget_wrX_ne _ _ (by decide), hx5b]
  have hx7c : uxaXget g3 (r5 7) = Instr.ldVal true 4 (la2 0) := by rw [uxaXget_frame hfr3]; rfl
  -- `beq x5,x0,done`
  iapply (wp_btypeN (R := RC) (off := 8#12) (rs2 := 0#5) (rs1 := r5 5) (op := .BEQ) hcl3 he3
    (kpreT hP hh hk3 he3 hag3 hpc3') (fun tick tvs ls hp hR => RC_q hR (pfx_cons hp) (ok_ins hp3 (ok_br _ _ _ tick))))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g4 %tr4 %ws4 %hend4 %_ %hn4 %_ Hst
  obtain ⟨hpc4, hag4, hfr4, hcl4⟩ := hend4
  rw [hpc3'] at hn4
  have hx5d : uxaXget g4 (r5 5) = Instr.ldVal true 4 (la0 0) := by rw [uxaXget_frame hfr4, hx5c]
  have hx7d : uxaXget g4 (r5 7) = Instr.ldVal true 4 (la2 0) := by rw [uxaXget_frame hfr4, hx7c]
  cases hb3 : Instr.bCond .BEQ (uxaXget g3 (r5 5)) (uxaXget g3 0#5)
  · -- not taken: `bne x5,x7,bad`
    rw [hb3] at hpc4 hn4
    have hpc4' : g4 .PC = pcAt 1 4 := by rw [hpc4, if_neg (by decide), hpc3', pcAt_succ]
    have hp4 : (paZ (g4 .PC) == badA) = false := by rw [hpc4']; decide
    iapply (wp_btypeN (R := RC) (off := 4#12) (rs2 := r5 7) (rs1 := r5 5) (op := .BNE) hcl4 he4
      (kpreT hP hh hk4 he4 hag4 hpc4') (fun tick tvs ls hp hR => RC_q hR (pfx_cons hp) (ok_ins hp4 (ok_br _ _ _ tick))))
    iframe Hst
    inext
    iintro %tick4 %tvs4 %vf4 %g5 %tr5 %ws5 %hend5 %_ %hn5 %_ Hst
    obtain ⟨hpc5, hag5, _, hcl5⟩ := hend5
    rw [hpc4'] at hn5
    cases hb4 : Instr.bCond .BNE (uxaXget g4 (r5 5)) (uxaXget g4 (r5 7))
    · -- not taken: `j done`, then the end idiom
      rw [hb4] at hpc5
      have hpc5' : g5 .PC = pcAt 1 5 := by rw [hpc5, if_neg (by decide), hpc4', pcAt_succ]
      have hp5 : (paZ (g5 .PC) == badA) = false := by rw [hpc5']; decide
      iapply (wp_jalN (R := RC) (off := 4#20) hcl5 he5 (kpreT hP hh hk5 he5 hag5 hpc5')
        (fun tick tvs ls hp hR => RC_q hR (pfx_cons hp) (ok_ins hp5 (ok_jal tick))))
      iframe Hst
      inext
      iintro %tick5 %tvs5 %vf5 %g6 %tr6 %ws6 %hend6 %_ %_ %_ Hst
      obtain ⟨hpc6, hag6, _, hcl6⟩ := hend6
      iapply (wp_spinPN (R := RC) hP hh (fun ev ls tick tvs ls' hR hp =>
        RC_q hR hp (ok_ins (by decide) (ok_jal tick))))
      · ipureintro
        exact ⟨hag6, by rw [hpc6, hpc5', ValueCopy.jTgt_at 1 5 2 _ (by decide), Hart.endPC_eq hprog]; rfl, hcl6⟩
      · iexact Hst
    · -- TAKEN: hart 1's check failed; it is doomed into the escape
      rw [hb4] at hn5
      iapply (wp_doom (Ψ := ΨN Program.Lit.mpCheck.txt RC) (D := fun τ => EC (memEvS τ) (nsl τ))
        (fun τ e hd => by rw [memEvS_append, Walk.nsl_append]; exact EC_append hd _ _)
        (fun τ hd _ => .inl hd))
      · ipureintro
        have hl0 : ltvs0.length = 4 := hans0.1
        have hl2 : ltvs2.length = 4 := hans2.1
        have hobs := ldVal4_obs hans0 hans2
        refine ⟨⟨tvs0, tvs1, tvs2, tvs3, tvs4, tick0, tick1, tick2, tick3, tick4, ltvs0, ltvs2⟩, [], ?_, hl0, hl2,
          ?_, ?_⟩
        · rw [hn5, hn4, hn3, hn2, hn1]
          simp only [badPfx, Walk.nsl, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
        · intro h0
          rw [← hobs.1, ← hx5c] at h0
          rw [Instr.bCond, h0] at hb3
          cases hb3
        · intro h01
          rw [← hobs.2, ← hx5d, ← hx7d] at h01
          rw [Instr.bCond, h01] at hb4
          simp at hb4
      · iexact Hst
  · -- taken: `done`, the end idiom
    rw [hb3] at hpc4
    iapply (wp_spinPN (R := RC) hP hh (fun ev ls tick tvs ls' hR hp =>
      RC_q hR hp (ok_ins (by decide) (ok_jal tick))))
    · ipureintro
      exact ⟨hag4, by rw [hpc4, if_pos rfl, hpc3', ValueCopy.bTgt_at 1 3 4 _ (by decide), Hart.endPC_eq hprog]; rfl,
        hcl4⟩
    · iexact Hst

end harts

/-! ## 4. The run level: the escape is refuted -/

/-- The labels of hart 1's failing prefix between its cut points: no write, no `LRegW 7`. -/
def segB : PLabel → Bool
  | LSilent | LInstr | LIFetch .. | LCtrl .. => true
  | LRegW r _ => r != 7
  | _ => false

theorem segB_nw {l : PLabel} (h : segB l = true) : labelWrite l = none := by
  cases l <;> first | rfl | cases h

theorem segB_ne7 {l : PLabel} (h : segB l = true) : ∀ s, l ≠ LRegW 7 s := by
  intro s e
  subst e
  simp [segB] at h

theorem segB_tick (k : Bool) : (tickL k).all segB = true := by
  cases k <;> rfl

/-- `nsl_at` behind a prefix `K` the cut does not look into (a tick's labels). -/
theorem nsl_atK {tr : Trace} {K L ls2 : List PLabel} {l : PLabel} (h : nsl tr = K ++ (L ++ l :: ls2)) :
    ∃ tr1 o tr2, tr = tr1 ++ (l, o) :: tr2 ∧ nsl tr1 = K ++ L ∧ nsl tr2 = ls2 :=
  nsl_at (by rw [h, List.append_assoc])

/-- `nsl_at` behind two such prefixes. -/
theorem nsl_atKK {tr : Trace} {K1 L1 K2 L2 ls2 : List PLabel} {l : PLabel}
    (h : nsl tr = K1 ++ (L1 ++ (K2 ++ (L2 ++ l :: ls2)))) :
    ∃ tr1 o tr2, tr = tr1 ++ (l, o) :: tr2 ∧ nsl tr1 = K1 ++ (L1 ++ (K2 ++ L2)) ∧ nsl tr2 = ls2 :=
  nsl_at (by rw [h]; simp only [List.append_assoc])

/-- Below `ts` when every timestamp of the answer is. -/
theorem tsMax_lt {t : List (Nat × BitVec 8)} {ts : Nat} (h : ∀ p ∈ t, p.1 < ts) (h0 : 0 < ts) : tsMax t < ts := by
  induction t with
  | nil => exact h0
  | cons q t ih =>
    simp only [tsMax, List.foldr_cons] at ih ⊢
    exact Nat.max_lt.2 ⟨h q (List.mem_cons_self ..), ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- A read's bytes, each at a timestamp at or below `B ≥ tsMax`. -/
theorem bytes_le {P : Int → Nat → BitVec 8 → Prop} {B : Nat} :
    ∀ {a : Int} {t : List (Nat × BitVec 8)}, bytesAll P a t → tsMax t ≤ B →
      bytesAll (fun b s v => P b s v ∧ s ≤ B) a t
  | _, [], _, _ => trivial
  | _, (s, v) :: r, ⟨h1, h2⟩, hB => by
    simp only [tsMax, List.foldr_cons] at hB
    exact ⟨⟨h1, by omega⟩, bytes_le h2 (by simp only [tsMax]; omega)⟩

section run

variable {Pr : BitVec 64 → Bool} {d0 : MachCSL.DevStates} {M : List PMsg}
  {run : PFRun Emit.HState MachCSL.DevStates}

/-- **HART 1 ON ITS FAILING PATH, AT THE MACHINE, over its cut trace**: (i) every data byte sees no write between its
source and the flag read's byte-0 source, unless it cites an invalidate at a timestamp `≤ vi`; (ii) every fulfil of
hart 1 is above every source of both reads, and above `vi`.  The fence orders the reads (`solo_fence_r`); RULE 11 at
the `bne`'s `LCtrl` reading `x7`, which took the data read's result (`solo_ctrl_ldv`), puts every later fulfil above
the data read's load-result view, which bounds both reads (`memStep_load_facts`); nothing before it fulfils
(`solo_nowrite`). -/
theorem mpc_reader_cut
    (hv : validRun (Emit.step Pr) Program.Lit.mpCheck.img d0 Program.Lit.mpCheck.start M run)
    {A B C D E G : Trace} {o0 o1 o2 o3 o4 : Option Nat} {t0 t1 : List (Nat × BitVec 8)} {sy sx : List Dsrc}
    (hcut : run.trace 1 = A ++ (LLoad false false yC t0 sy, o0) :: (B ++ (LFence true false true true, o1) ::
      (C ++ (LLoad false false xC t1 sx, o2) :: (D ++ (LRegW 7 [.DLdRes], o3) ::
        (E ++ (LCtrl [.DReg 5, .DReg 7], o4) :: G)))))
    (hw : ∀ e ∈ A ++ B ++ C ++ D ++ E, labelWrite e.1 = none)
    (hD : ∀ e ∈ D, e.1 ≠ LInstr) (hE : ∀ e ∈ E, ∀ s, e.1 ≠ LRegW 7 s)
    (hl0 : t0.length = 4) (hl1 : t1.length = 4) :
    ∃ vi : Nat,
      (∀ u v r, t0 = (u, v) :: r → bytesAll (fun b t _ => ¬ writesIn M b t u ∨
          ∃ ti, ti ≤ vi ∧ t < ti ∧ cmoAt M isInvalK ti b) xC t1) ∧
      ∀ ts ∈ run.fulfils 1, (∀ p ∈ t0, p.1 < ts) ∧ (∀ p ∈ t1, p.1 < ts) ∧ vi < ts := by
  have hne0 : t0 ≠ [] := fun e => by rw [e] at hl0; cases hl0
  have hne1 : t1 ≠ [] := fun e => by rw [e] at hl1; cases hl1
  -- hart 1's solo run
  cases hp : Program.Lit.mpCheck.start[1]? with
  | none =>
    have h0 : run.trace 1 = [] := validRun_traceNone hv.1 hp
    rw [hcut] at h0; simp at h0
  | some p =>
  obtain ⟨_, _, P0, _, hs⟩ := validRun_soloD hv.1 1 p hp
  rw [hv.2] at hs
  change soloSteps _ _ M 1 _ (run.trace 1) _ at hs
  rw [hcut] at hs
  -- (1) nothing before the `bne`'s `LCtrl` fulfils
  have hwA : ∀ e ∈ A, labelWrite e.1 = none := fun e he => hw e (by simp [he])
  have hwB : ∀ e ∈ B, labelWrite e.1 = none := fun e he => hw e (by simp [he])
  have hwC : ∀ e ∈ C, labelWrite e.1 = none := fun e he => hw e (by simp [he])
  have hwD : ∀ e ∈ D, labelWrite e.1 = none := fun e he => hw e (by simp [he])
  have hwE : ∀ e ∈ E, labelWrite e.1 = none := fun e he => hw e (by simp [he])
  have hsplit : A ++ (LLoad false false yC t0 sy, o0) :: (B ++ (LFence true false true true, o1) ::
      (C ++ (LLoad false false xC t1 sx, o2) :: (D ++ (LRegW 7 [.DLdRes], o3) ::
        (E ++ (LCtrl [.DReg 5, .DReg 7], o4) :: G)))) =
      (A ++ (LLoad false false yC t0 sy, o0) :: (B ++ (LFence true false true true, o1) ::
      (C ++ (LLoad false false xC t1 sx, o2) :: (D ++ (LRegW 7 [.DLdRes], o3) ::
        (E ++ [(LCtrl [.DReg 5, .DReg 7], o4)]))))) ++ G := by simp
  obtain ⟨zP, hP, -⟩ := Walk.solo_split (hsplit ▸ hs)
  have hnone := (Walk.solo_nowrite hP (fun e he => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | h | rfl | h | rfl | h | rfl | h | rfl
    · exact hwA e h
    · rfl
    · exact hwB e h
    · rfl
    · exact hwC e h
    · rfl
    · exact hwD e h
    · rfl
    · exact hwE e h
    · rfl)).1
  -- (2) the flag read: from an empty forward bank; its bytes are below the read view after it
  obtain ⟨z0, hA, hs1⟩ := Walk.solo_split hs
  have hf0 : z0.2.1.wFwd = ∅ := (Walk.solo_nowrite hA hwA).2
  cases hs1 with
  | step _ _ _ p1 ws1 prom1 _ _ _ hm0 hs2 =>
  obtain ⟨-, -, -, -, hby, -, -⟩ := Walk.memStep_load_facts hf0 hne0 hm0
  have hf1 : ws1.wFwd = ∅ := (Walk.memStep_nowrite rfl hm0).2.trans hf0
  -- (3) the fence: the load floor before the data read is above the read view after the flag read
  rw [show B ++ (LFence true false true true, o1) :: (C ++ (LLoad false false xC t1 sx, o2) ::
      (D ++ (LRegW 7 [.DLdRes], o3) :: (E ++ (LCtrl [.DReg 5, .DReg 7], o4) :: G))) =
      (B ++ (LFence true false true true, o1) :: C) ++ (LLoad false false xC t1 sx, o2) ::
      (D ++ (LRegW 7 [.DLdRes], o3) :: (E ++ (LCtrl [.DReg 5, .DReg 7], o4) :: G)) by simp] at hs2
  obtain ⟨z2, hBC, hs3⟩ := Walk.solo_split hs2
  have hfence := Walk.solo_fence_r hBC
  have hf2 : z2.2.1.wFwd = ∅ := (Walk.solo_nowrite hBC (fun e he => by
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with h | rfl | h
    · exact hwB e h
    · rfl
    · exact hwC e h)).2.trans hf1
  -- (4) the data read: admissible at its pre-view, its cited view `vi`; all below its load-result view
  cases hs3 with
  | step _ _ _ p3 ws3 prom3 _ _ _ hm2 hs4 =>
  obtain ⟨-, vi, -, hcite, hbx, hvi, hpre⟩ := Walk.memStep_load_facts hf2 hne1 hm2
  have hpre2 := (ldPre_ge z2.2.1 false false (srcsView z2.2.1 sx)).2.1
  -- (5) RULE 11 at the `bne`'s `LCtrl`, through `x7`
  rw [show D ++ (LRegW 7 [.DLdRes], o3) :: (E ++ (LCtrl [.DReg 5, .DReg 7], o4) :: G) =
      D ++ (LRegW 7 [.DLdRes], o3) :: E ++ (LCtrl [.DReg 5, .DReg 7], o4) :: G by simp] at hs4
  have hctrl := Walk.solo_ctrl_ldv hs4 hD hE (by simp)
  -- the flag bytes are below the data read's pre-view
  have hy : ∀ q ∈ t0, q.1 ≤ ldPre z2.2.1 false false (srcsView z2.2.1 sx) := fun q hq =>
    Nat.le_trans (hby q hq).2 (Nat.le_trans hfence hpre2)
  refine ⟨vi, fun u v r ht0 => ?_, fun ts hts => ?_⟩
  · -- (i) the window, from the cited invalidates
    have hu : u ≤ ldPre z2.2.1 false false (srcsView z2.2.1 sx) :=
      hy (u, v) (by rw [ht0]; exact List.mem_cons_self ..)
    refine PromiseMach.bytesAll_mono (fun b t _ h => ?_) _ _ hcite.1
    rcases h with h | ⟨ti, hti, hr⟩
    · refine .inl fun hw' => h (writesIn_mono hw' ?_)
      have : ldPre z2.2.1 false false (srcsView z2.2.1 sx) ≤ (if fwdHit z2.2.1 b t then
          ldPre z2.2.1 false false (srcsView z2.2.1 sx) else
          max (ldPre z2.2.1 false false (srcsView z2.2.1 sx)) (nonFwdMax z2.2.1 xC t1)) := by
        split <;> omega
      omega
    · exact .inr ⟨ti, hti, hr.2.1, hr.1⟩
  · -- (ii) every fulfil of hart 1 is after the `bne`'s `LCtrl`, so above the load-result view
    unfold PFRun.fulfils fulfilsOf at hts
    obtain ⟨e, he, het⟩ := List.mem_filterMap.1 hts
    change e ∈ run.trace 1 at he
    rw [hcut, hsplit] at he
    rcases List.mem_append.1 he with he | he
    · rw [hnone e he] at het; cases het
    · have hlt : ws3.wLdv < ts := hctrl e he ts het
      refine ⟨fun q hq => ?_, fun q hq => ?_, by omega⟩
      · have := hy q hq; omega
      · have := (hbx q hq).1; omega

/-- **HART 1 ON ITS FAILING PATH, AT THE MACHINE**: `mpc_reader_cut` at the five cuts of hart 1's trace that its
labels `badPfx a ++ rest` determine (`nsl_at`): the flag read, the fence, the data read, its `LRegW 7`, the taken
`bne`'s first `LCtrl`. -/
theorem mpc_reader (hv : validRun (Emit.step Pr) Program.Lit.mpCheck.img d0 Program.Lit.mpCheck.start M run)
    {a : BadAns} {rest : List PLabel} (hn : nsl (run.trace 1) = badPfx a ++ rest)
    (hl0 : a.t0.length = 4) (hl1 : a.t1.length = 4) :
    ∃ vi : Nat,
      (∀ u v r, a.t0 = (u, v) :: r → bytesAll (fun b t _ => ¬ writesIn M b t u ∨
          ∃ ti, ti ≤ vi ∧ t < ti ∧ cmoAt M isInvalK ti b) xC a.t1) ∧
      ∀ ts ∈ run.fulfils 1, (∀ p ∈ a.t0, p.1 < ts) ∧ (∀ p ∈ a.t1, p.1 < ts) ∧ vi < ts := by
  have e5 : ldW (r5 5) = [LRegW 5 [.DLdRes]] := rfl
  have e7 : ldW (r5 7) = [LRegW 7 [.DLdRes]] := rfl
  have ef : Instr.fenceLs 2#4 3#4 = [LFence true false true true] := by decide
  have eb0 : brL (r5 5) (r5 0) false = [LCtrl [.DReg 5]] := rfl
  have eb1 : brL (r5 5) (r5 7) true = [LCtrl [.DReg 5, .DReg 7], LCtrl [.DReg 5, .DReg 7]] := rfl
  rw [badPfx, e5, e7, ef, eb0, eb1] at hn
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hn
  obtain ⟨A, o0, T1, hT, hA, h1⟩ :=
    nsl_at (ls1 := [LInstr, LIFetch (paZ (Instr.LineCov.pcAt 1 0)) a.f0, LCtrl []]) hn
  obtain ⟨B, o1, T2, rfl, hB, h2⟩ := nsl_atK (K := LRegW 5 [.DLdRes] :: tickL a.k0)
    (L := [LInstr, LIFetch (paZ (Instr.LineCov.pcAt 1 1)) a.f1, LCtrl []]) h1
  obtain ⟨C, o2, T3, rfl, hC, h3⟩ := nsl_atK (K := tickL a.k1)
    (L := [LInstr, LIFetch (paZ (Instr.LineCov.pcAt 1 2)) a.f2, LCtrl []]) h2
  obtain ⟨D, o3, T4, rfl, hD, h4⟩ := nsl_at (ls1 := []) h3
  obtain ⟨E, o4, G, rfl, hE, -⟩ := nsl_atKK (K1 := tickL a.k2)
    (L1 := [LInstr, LIFetch (paZ (Instr.LineCov.pcAt 1 3)) a.f3, LCtrl [.DReg 5]]) (K2 := tickL a.k3)
    (L2 := [LInstr, LIFetch (paZ (Instr.LineCov.pcAt 1 4)) a.f4]) h4
  -- every entry of a segment is one of its non-silent labels or silent
  have hseg : ∀ {X : Trace} {L : List PLabel}, nsl X = L → L.all segB = true → ∀ e ∈ X, segB e.1 = true :=
    fun hX hL => Walk.nsl_all (p := fun l => segB l = true) rfl (fun l hl => List.all_eq_true.1 hL l (hX ▸ hl))
  have sA := hseg hA (by simp [segB])
  have sB := hseg hB (by simp [segB, segB_tick])
  have sC := hseg hC (by simp [segB, segB_tick])
  have sD := hseg hD rfl
  have sE := hseg hE (by simp [segB, segB_tick])
  refine mpc_reader_cut hv hT (fun e he => ?_)
    (fun e he => ?_) (fun e he => segB_ne7 (sE e he)) hl0 hl1
  · simp only [List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact segB_nw (sA e he)
    · exact segB_nw (sB e he)
    · exact segB_nw (sC e he)
    · exact segB_nw (sD e he)
    · exact segB_nw (sE e he)
  · have : e.1 = LSilent := by
      have := Walk.nsl_mem he
      cases hs : Walk.isSil e.1
      · rw [hD] at this; exact absurd (this hs) (by simp)
      · revert hs; cases e.1 <;> simp [Walk.isSil]
    rw [this]; exact nofun

/-- Below the bound every message is hart 0's (the partition; harts ≥ 2 have no trace). -/
theorem mpc_authors (hv : validRun (Emit.step Pr) Program.Lit.mpCheck.img d0 Program.Lit.mpCheck.start M run)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    {B : Nat} (hab : ∀ ts ∈ run.fulfils 1, B < ts) : ∀ t m, t < B → M[t]? = some m → m.tid = some 0 := by
  intro t m htB hm
  have hlt : t < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨hh, ⟨hful, htid⟩, -⟩ := hpart (t + 1) (by omega) (by omega)
  have e : tidAt M (t + 1) = m.tid := by simp [tidAt, msgAt, hm]
  rw [e] at htid
  match hh, hful, htid with
  | 0, _, htid => exact htid
  | 1, hful, _ => exact absurd (hab _ hful) (by omega)
  | n + 2, hful, _ =>
    exfalso
    have hn : Program.Lit.mpCheck.start[n + 2]? = none := by
      cases hs : Program.Lit.mpCheck.start[n + 2]? with
      | none => rfl
      | some s => exact absurd (Program.start_get hs).1 (by show ¬ n + 2 < 2; omega)
    have h0 : run.fulfils (n + 2) = [] := by
      unfold PFRun.fulfils fulfilsOf; rw [validRun_traceNone hv.1 hn]; rfl
    rw [h0] at hful; cases hful

/-- **HART 0 BELOW THE BOUND**: `x := 1`, or `y := 1` above an `x := 1` (`frozen_below` at hart 0, `qWW_writer`,
`validRun_store_msg`). -/
theorem mpc_hart0 (hv : validRun (Emit.step Pr) Program.Lit.mpCheck.img d0 Program.Lit.mpCheck.start M run)
    (hii0 : ∀ k, ΨR Program.Lit.mpCheck.txt R0 ((run.trace 0).take k)) {B : Nat}
    (hauth : ∀ t m, t < B → M[t]? = some m → m.tid = some 0) :
    ∀ t m, t < B → M[t]? = some m → m = msgX ∨ (m = msgY ∧ ∃ tx, tx < t ∧ M[tx]? = some msgX) := by
  have hfz := frozen_below hv Program.Lit.mpCheck.text (h0 := 0) (Q0 := fun τ => R0 (memEvS τ))
    (fun τ hq => R0_off τ hq) hii0 hauth
  intro t m htB hm
  obtain ⟨-, A, l, rest, htr, hQ⟩ := hfz t m htB hm
  have he : (l, some (t + 1)) ∈ run.trace 0 := by rw [htr]; simp
  have hmem : isMemL l = true := by
    have hw := (validRun_traceWf hv 0 _ he).2
    simp only at hw
    cases hlw : labelWrite l with
    | none => rw [hlw] at hw; exact hw.elim
    | some bd => exact isMemL_wr (by rw [hlw]; rfl)
  have hin : (l, some (t + 1)) ∈ memEvS (A ++ [(l, some (t + 1))]) :=
    List.mem_filter.2 ⟨by simp, by simpa using hmem⟩
  have hsub : ∀ e, e ∈ memEvS (A ++ [(l, some (t + 1))]) → e ∈ run.trace 0 := fun e h => by
    rw [htr]
    have := (List.mem_filter.1 h).1
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with h | rfl
    · exact List.mem_append_left _ h
    · simp
  rcases qWW_writer hQ hin rfl with e | ⟨e, t0, h0, hx, hlt⟩
  · left
    rw [e] at he
    have := Walk.validRun_store_msg hv he
    rw [Nat.add_sub_cancel, hm] at this
    exact Option.some.inj this
  · right
    rw [e] at he
    have := Walk.validRun_store_msg hv he
    rw [Nat.add_sub_cancel, hm] at this
    refine ⟨Option.some.inj this, t0 - 1, by omega, ?_⟩
    exact Walk.validRun_store_msg hv (hsub _ hx)

/-- A byte read at or below the bound, outside the text: the image's `0` at timestamp `0`, or a byte of `msgX`, or
of `msgY` (then with an `x := 1` below it). -/
theorem byte_src {B u : Nat} {a : Int} {v : BitVec 8}
    (HB : ∀ t m, t < B → M[t]? = some m → m = msgX ∨ (m = msgY ∧ ∃ tx, tx < t ∧ M[tx]? = some msgX))
    (ha : a < (Program.codeBase 0 : Int)) (hb : memByte Program.Lit.mpCheck.img M u a = some v) (hu : u ≤ B) :
    (u = 0 ∧ v = 0) ∨ ∃ k, u = k + 1 ∧
      (msgX.byteAt a = some v ∨ (msgY.byteAt a = some v ∧ ∃ tx, tx < k ∧ M[tx]? = some msgX)) := by
  cases u with
  | zero =>
    left
    simp only [memByte] at hb
    rw [Program.img_mem _ (Program.text_data _ ha)] at hb
    exact ⟨rfl, (Option.some.inj hb).symm⟩
  | succ k =>
    right
    obtain ⟨m, hm, hba⟩ := memByte_succ hb
    refine ⟨k, rfl, ?_⟩
    rcases HB k m (by omega) hm with rfl | ⟨rfl, htx⟩
    · exact .inl hba
    · exact .inr ⟨hba, htx⟩

/-- **THE CORE, BYTE-WISE, WITHOUT A GLOBAL `noCmo`**: below the bound every message is `x := 1`, or `y := 1` above
an `x := 1`; a set flag read from `y := 1` at `u`, and a data read with no write to its bytes in `(source, u]`, read
`x := 1`. -/
theorem mpc_core {B : Nat} {t0 t1 : List (Nat × BitVec 8)}
    (HB : ∀ t m, t < B → M[t]? = some m → m = msgX ∨ (m = msgY ∧ ∃ tx, tx < t ∧ M[tx]? = some msgX))
    (hl0 : t0.length = 4) (hl1 : t1.length = 4)
    (hr0 : bytesAll (fun b t v => memByte Program.Lit.mpCheck.img M t b = some v ∧ t ≤ B) yC t0)
    (hr1 : bytesAll (fun b t v => memByte Program.Lit.mpCheck.img M t b = some v ∧ t ≤ B) xC t1)
    (hwin : ∀ u v r, t0 = (u, v) :: r → bytesAll (fun b t _ => ¬ writesIn M b t u) xC t1) :
    obsOf t0 ≠ 0 → obsOf t0 = obsOf t1 := by
  intro hne
  obtain ⟨⟨u0, v0⟩, ⟨u1, v1⟩, ⟨u2, v2⟩, ⟨u3, v3⟩, rfl⟩ :
      ∃ p0 p1 p2 p3, t0 = [p0, p1, p2, p3] := by
    match t0, hl0 with | [p0, p1, p2, p3], _ => exact ⟨p0, p1, p2, p3, rfl⟩
  obtain ⟨⟨s0, w0⟩, ⟨s1, w1⟩, ⟨s2, w2⟩, ⟨s3, w3⟩, rfl⟩ :
      ∃ p0 p1 p2 p3, t1 = [p0, p1, p2, p3] := by
    match t1, hl1 with | [p0, p1, p2, p3], _ => exact ⟨p0, p1, p2, p3, rfl⟩
  obtain ⟨⟨hy0, hu0⟩, ⟨hy1, hu1⟩, ⟨hy2, hu2⟩, ⟨hy3, hu3⟩, -⟩ := hr0
  obtain ⟨⟨hx0, hs0⟩, ⟨hx1, hs1⟩, ⟨hx2, hs2⟩, ⟨hx3, hs3⟩, -⟩ := hr1
  obtain ⟨hw0, hw1, hw2, hw3, -⟩ := hwin u0 v0 _ rfl
  -- the flag's upper bytes are `0`
  have yhi : ∀ {a : Int} {u : Nat} {v : BitVec 8}, a < (Program.codeBase 0 : Int) → msgX.byteAt a = none →
      msgY.byteAt a = some 0 → memByte Program.Lit.mpCheck.img M u a = some v → u ≤ B → v = 0 := by
    intro a u v ha hX hY hb hu
    rcases byte_src HB ha hb hu with ⟨-, rfl⟩ | ⟨k, -, h | ⟨h, -⟩⟩
    · rfl
    · rw [hX] at h; cases h
    · rw [hY] at h; exact (Option.some.inj h).symm
  have e1 := yhi (by decide) (by decide) (by decide) hy1 hu1
  have e2 := yhi (by decide) (by decide) (by decide) hy2 hu2
  have e3 := yhi (by decide) (by decide) (by decide) hy3 hu3
  subst e1 e2 e3
  have hobs0 : obsOf [(u0, v0), (u1, 0), (u2, 0), (u3, 0)] = v0.toNat := by
    simp [obsOf, leVal]
  rw [hobs0] at hne ⊢
  -- the flag's byte 0 is `y := 1`'s, above an `x := 1` at `tx + 1 ≤ u0`
  obtain ⟨k, rfl, rfl, tx, htx, hmx⟩ : ∃ k, u0 = k + 1 ∧ v0 = 1 ∧ ∃ tx, tx < k ∧ M[tx]? = some msgX := by
    rcases byte_src HB (by decide) hy0 hu0 with ⟨-, rfl⟩ | ⟨k, rfl, h | ⟨h, htx⟩⟩
    · exact absurd rfl hne
    · rw [show msgX.byteAt yC = none by decide] at h; cases h
    · rw [show msgY.byteAt yC = some 1 by decide] at h
      exact ⟨k, rfl, (Option.some.inj h).symm, htx⟩
  -- every data byte is `x := 1`'s: an older source would see the write of `x := 1` at `tx + 1`
  have xv : ∀ {a : Int} {s : Nat} {w : BitVec 8}, a < (Program.codeBase 0 : Int) → msgY.byteAt a = none →
      (msgX.byteAt a).isSome = true → memByte Program.Lit.mpCheck.img M s a = some w → s ≤ B →
      ¬ writesIn M a s (k + 1) → msgX.byteAt a = some w := by
    intro a s w ha hY hX hb hs hwr
    rcases byte_src HB ha hb hs with ⟨rfl, -⟩ | ⟨j, -, h | ⟨h, -⟩⟩
    · exact absurd (writesIn_of hmx hX (by omega) (by omega)) hwr
    · exact h
    · rw [hY] at h; cases h
  have f0 := xv (by decide) (by decide) (by decide) hx0 hs0 hw0
  have f1 := xv (by decide) (by decide) (by decide) hx1 hs1 hw1
  have f2 := xv (by decide) (by decide) (by decide) hx2 hs2 hw2
  have f3 := xv (by decide) (by decide) (by decide) hx3 hs3 hw3
  rw [show msgX.byteAt xC = some 1 by decide] at f0
  rw [show msgX.byteAt (xC + 1) = some 0 by decide] at f1
  rw [show msgX.byteAt (xC + 1 + 1) = some 0 by decide] at f2
  rw [show msgX.byteAt (xC + 1 + 1 + 1) = some 0 by decide] at f3
  rw [← Option.some.inj f0, ← Option.some.inj f1, ← Option.some.inj f2, ← Option.some.inj f3]
  simp [obsOf, leVal]

/-- **THE ESCAPE IS REFUTED.** -/
theorem mpc_noEsc (hv : validRun (Emit.step Pr) Program.Lit.mpCheck.img d0 Program.Lit.mpCheck.start M run)
    (hii0 : ∀ k, ΨR Program.Lit.mpCheck.txt R0 ((run.trace 0).take k))
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    (hwf : run.traceWf M) : ¬ EC (memEvS (run.trace 1)) (nsl (run.trace 1)) := by
  rintro ⟨a, rest, hn, hl0, hl1, hne0, hne01⟩
  obtain ⟨vi, hwin, hab⟩ := mpc_reader hv hn hl0 hl1
  have hB : ∀ ts ∈ run.fulfils 1, bnd a vi < ts := fun ts h => by
    obtain ⟨h0, h1, h2⟩ := hab ts h
    exact Nat.max_lt.2 ⟨tsMax_lt h0 (by omega), Nat.max_lt.2 ⟨tsMax_lt h1 (by omega), h2⟩⟩
  have HB := mpc_hart0 hv hii0 (mpc_authors hv hpart hB)
  -- the reads (`traceWf`); the image is the program's
  have hld : ∀ {b : Int} {t : List (Nat × BitVec 8)} {s : List Dsrc},
      LLoad false false b t s ∈ nsl (run.trace 1) →
      bytesAll (fun a t v => memByte Program.Lit.mpCheck.img M t a = some v) b t := by
    intro b t s hl
    obtain ⟨o, he⟩ := Walk.mem_nsl hl
    have := kit_read hwf he rfl
    rwa [validRun_img hv.1] at this
  have hr0 := bytes_le (hld (s := dsrcOfNum ((r5 6).toNat : Int)) (b := yC) (t := a.t0) (by rw [hn]; simp [badPfx]))
    (show tsMax a.t0 ≤ bnd a vi from Nat.le_max_left _ _)
  have hr1 := bytes_le (hld (s := dsrcOfNum ((r5 8).toNat : Int)) (b := xC) (t := a.t1) (by rw [hn]; simp [badPfx]))
    (show tsMax a.t1 ≤ bnd a vi from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  -- a cited invalidate is at a timestamp `≤ vi ≤ bnd`: there every message is a plain store
  have hwin' : ∀ u v r, a.t0 = (u, v) :: r → bytesAll (fun b t _ => ¬ writesIn M b t u) xC a.t1 := by
    intro u v r ht
    refine PromiseMach.bytesAll_mono (fun b t _ h => ?_) _ _ (hwin u v r ht)
    rcases h with h | ⟨ti, hti, hlt, m, kd, len, hm, hcls, -⟩
    · exact h
    · exfalso
      have hvi : vi ≤ bnd a vi := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      rcases HB (ti - 1) m (by omega) hm with rfl | ⟨rfl, -⟩ <;> cases hcls
  exact hne01 (mpc_core HB hl0 hl1 hr0 hr1 hwin' hne0)

end run

end Weak.Litmus.MpCheck
