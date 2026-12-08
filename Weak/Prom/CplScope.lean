/-
Weak/Prom: **THE COMPLETENESS SCOPE OF A PROGRAM'S EXECUTIONS** (plan of record rev 2, series U, §1.4 `InScope`,
§1.5 `refForbidden_of`'s `hin`, §2 "Lane C4": `inScope` discharged from a program cover).  Since item 1 the scope
cover `covS` (§3) is the one `SailK.Cover` instance of the tree (SailKCover.lean `Cover`/`ProgCover`), plus F16's
phased `CoverO`/`covO` (§5) for addrpo's outcome-pinned scope; `cover_auxO`/`cover_labelsO` repeat
`SailK.cover_aux`/`cover_labels` with a phase, a duplication left for plan item 4 (notes/progress/I1.md §6.3).

`Ref.InScope img Ls g` (RefSail.lean) asks three things of the streams of an execution: every label `cmpOk`, the
execution single-size (NA-6, `Cmp.singleSize`), and no AMO write whose address depends on its own read (`amoSrcOk`).
This file discharges it for EVERY RVWMO execution of a program from ONE kernel check of the program's code (§1–§4),
and for every execution in which one hart's first load-like answer is fixed from one outcome-pinned check (§5):
* §1 `LabScope A S l` — a per-label sufficient condition: `cmpOk`; a memory access `(base, size)` in the access set
  `A`; a GPR write to no register of `S`; an AMO write's address sources registers of `S`.  **`inScope_of_lab`**: if
  `A` is consistent (overlapping accesses are equal) and every label of hart `h` is in scope for `(A, S h)`, the
  execution is in scope (the builder keeps every event's `(pa, sz)` in `A` or empty, and the taint of `S` empty).
* §2 the PIN ANALYSIS: per instruction index, a list of GPRs whose values are known (`Pins`), the abstract value of
  a written GPR (`valA`, with `x ^ x = x - x = 0`), the pins after an instruction (`postP`), its access (`accOf`) and
  side condition (`sideB`), the line check `lineS`, the program check **`scopeB`** (decidable, `decide +kernel`); the
  GPR read-back after a write (`uxaXget_wrX_self`, `uxaXget_wrX`, `uxaXget_fCI`, the uniform step's frame facts).
* §3 THE SCOPE COVER `covS`: a program cover (SailKCover.lean `Cover`) at every reservation predicate whose walks'
  templates are all in scope (`covS_step`, from the uniform step `kstepU`, CplStep.lean).
* §4 **`inScopeP_of_scope`**: `scopeB Pg Gs = true` gives `InScope` of every RVWMO execution of `Pg` at every
  reservation predicate (`RvwmoExecP Pr`), through `cover_labels`. `pinsOf` is the default pin table: the initial value
  of every GPR no instruction of the hart writes.
* §5 THE OUTCOME-PINNED SCOPE (follow-up 16): **`inScopeOP_of_scope`**: `scopeO Pg Gs h1 k1 r v = true` gives `InScope`
  of every RVWMO execution (`RvwmoExecP Pr`, every `Pr`) in which hart `h1`'s FIRST load-like label answered `v` (a
  loaded pointer, pinned from index `k1` on), through a cover in two phases (`CoverO`, `cover_labelsO`: closed only
  along the walks that keep the first answer `v`).  Its one client is addrpo (`addrpo_inScope_O`, CplRows).
Scope: the Sail-level statements here are about M-mode programs (the boot pins); no FENCE.I, no devices/CMOs, NA-6
and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every `ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplStep
import Weak.Prom.SailKCoverL
import Weak.Prom.RefSail

namespace Weak.Prom.Cor

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.SailK
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ Dsrc dsrcOfNum dsrcsOfNums)
open Weak.Prom.Prog (SProg enc codeBase)
open Weak.Prom.Ref
open Weak.Prom.SailK.LineCov (pinV pinV_mem kaddrB kaddr_of pcAt pcAt_succ atIdx atIdx_of)
open PLabel

/-! ## 1. Labels in scope -/

/-- The memory access of a label: its base and size (the builder's event `pa`, `sz`). -/
def memAcc : PLabel → Option (Nat × Nat)
  | LLoad _ _ x tvs _ => some (x.toNat, tvs.length)
  | LStore _ _ x d _ _ => some (x.toNat, d.length)
  | LExLoad _ _ x tvs _ => some (x.toNat, tvs.length)
  | LExStore _ _ x d _ _ => some (x.toNat, d.length)
  | LAmoLd _ x tvs _ => some (x.toNat, tvs.length)
  | _ => none

/-- The register a label writes (`LRegW`). -/
def regW : PLabel → Option Nat
  | LRegW rd _ => some rd
  | _ => none

/-- The address sources of an AMO write. -/
def amoSrc : PLabel → List Dsrc
  | LAmoSt _ _ _ a _ => a
  | _ => []

/-- **A LABEL IN SCOPE** for the access set `A` and the AMO-base registers `S`. -/
structure LabScope (A : List (Nat × Nat)) (S : List Nat) (l : PLabel) : Prop where
  cmp : l.cmpOk = true
  acc : ∀ p, memAcc l = some p → p ∈ A
  reg : ∀ rd, regW l = some rd → rd ∉ S
  amo : ∀ d ∈ amoSrc l, ∃ r ∈ S, d = .DReg r

/-- A label with no access, no register write and no AMO write is in scope. -/
theorem LabScope.quiet {A : List (Nat × Nat)} {S : List Nat} {l : PLabel} (hc : l.cmpOk = true)
    (ha : memAcc l = none) (hr : regW l = none) (hs : amoSrc l = []) : LabScope A S l :=
  ⟨hc, (fun p h => by rw [ha] at h; cases h), (fun rd h => by rw [hr] at h; cases h),
    (fun d h => by rw [hs] at h; cases h)⟩

/-- **Overlapping accesses are equal.** -/
def Consistent (A : List (Nat × Nat)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p.1 < q.1 + q.2 → q.1 < p.1 + p.2 → p = q

/-- `Consistent`, decided. -/
def consistentB (A : List (Nat × Nat)) : Bool :=
  A.all fun p => A.all fun q => !(decide (p.1 < q.1 + q.2) && decide (q.1 < p.1 + p.2)) || decide (p = q)

theorem consistent_of {A : List (Nat × Nat)} (h : consistentB A = true) : Consistent A := by
  intro p hp q hq h1 h2
  have := List.all_eq_true.1 (List.all_eq_true.1 h p hp) q hq
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact absurd h1 h
  · exact absurd h2 h
  · exact h

/-- An event whose access is in `A`, or empty at `0`. -/
def EvOk (A : List (Nat × Nat)) (e : Ev) : Prop := (e.pa, e.sk.sz) ∈ A ∨ (e.pa = 0 ∧ e.sk.sz = 0)

private theorem bStep_evOk {A : List (Nat × Nat)} {S : List Nat} {b : BSt} (hb : ∀ e ∈ b.evs, EvOk A e)
    {l : PLabel} (hl : LabScope A S l) : ∀ e ∈ (bStep b l).evs, EvOk A e := by
  have push : ∀ e0 : Ev, EvOk A e0 → ∀ e ∈ (b.push e0).evs, EvOk A e := by
    intro e0 h0 e he
    simp only [BSt.push, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hb e he
    · exact h0
  cases l with
  | LLoad aq rl x tvs asrc => exact push _ (.inl (hl.acc _ rfl))
  | LStore aq rl x d asrc vsrc => exact push _ (.inl (hl.acc _ rfl))
  | LExLoad aq rl x tvs asrc => exact push _ (.inl (hl.acc _ rfl))
  | LExStore aq rl x d asrc vsrc => exact push _ (.inl (hl.acc _ rfl))
  | LExFail =>
    cases hs : b.scSeen
    · simp only [bStep, hs, Bool.false_eq_true, ↓reduceIte]; exact push _ (.inr ⟨rfl, rfl⟩)
    · simp only [bStep, hs, ↓reduceIte]; exact hb
  | LAmoLd aq x tvs asrc => exact push _ (.inl (hl.acc _ rfl))
  | LAmoSt rl x d asrc vsrc =>
    cases ha : b.amo with
    | none => simp only [bStep, ha]; exact hb
    | some i =>
      simp only [bStep, ha]
      intro e he
      rw [List.mem_iff_getElem?] at he
      obtain ⟨j, hj⟩ := he
      cases hb' : b.evs[j]? with
      | none => rw [List.getElem?_modify, hb'] at hj; cases hj
      | some e0 =>
        rw [List.getElem?_modify, hb'] at hj
        obtain rfl := Option.some.inj hj
        dsimp only
        split
        · exact hb e0 (List.mem_of_getElem? hb')
        · exact hb e0 (List.mem_of_getElem? hb')
  | LFence pr pw sr sw => exact push _ (.inr ⟨rfl, rfl⟩)
  | _ => exact hb

private theorem bStep_taint {A : List (Nat × Nat)} {S : List Nat} {b : BSt} (hb : ∀ r ∈ S, b.taint r = [])
    {l : PLabel} (hl : LabScope A S l) : ∀ r ∈ S, (bStep b l).taint r = [] := by
  cases l with
  | LExFail =>
    cases hs : b.scSeen
    · simp only [bStep, hs, Bool.false_eq_true, ↓reduceIte]; exact hb
    · simp only [bStep, hs, ↓reduceIte]; exact hb
  | LAmoSt rl x d asrc vsrc =>
    cases ha : b.amo with
    | none => simp only [bStep, ha]; exact hb
    | some i => simp only [bStep, ha]; exact hb
  | LRegW rd srcs =>
    intro r hr
    have hrd : rd ∉ S := hl.reg rd rfl
    simp only [bStep]
    rw [if_neg (by rintro rfl; exact hrd hr)]
    exact hb r hr
  | _ => exact hb

private theorem amoSrcAt_ok {A : List (Nat × Nat)} {S : List Nat} {b : BSt} (hb : ∀ r ∈ S, b.taint r = [])
    {l : PLabel} (hl : LabScope A S l) : amoSrcAt b l = true := by
  cases l with
  | LAmoSt rl x d asrc vsrc =>
    have h0 : b.srcs asrc = [] := by
      unfold BSt.srcs
      rw [List.flatMap_eq_nil_iff]
      intro dd hd
      obtain ⟨r, hr, rfl⟩ := hl.amo dd hd
      exact hb r hr
    simp only [amoSrcAt, h0, List.all_nil]
  | _ => rfl

/-- The builder over a stream in scope: every event's access in `A` or empty, the taint of `S` empty, the AMO
address check passes. -/
private theorem fold_scope {A : List (Nat × Nat)} {S : List Nat} :
    ∀ (L : List PLabel) (b : BSt), (∀ l ∈ L, LabScope A S l) → (∀ e ∈ b.evs, EvOk A e) → (∀ r ∈ S, b.taint r = []) →
      (∀ e ∈ (L.foldl bStep b).evs, EvOk A e) ∧ amoSrcB b L = true
  | [], b, _, he, _ => ⟨he, rfl⟩
  | l :: L, b, hL, he, ht => by
    have hl := hL l (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := fold_scope L (bStep b l) (fun l' h' => hL l' (List.mem_cons_of_mem _ h'))
      (bStep_evOk he hl) (bStep_taint ht hl)
    refine ⟨h1, ?_⟩
    simp only [amoSrcB, Bool.and_eq_true]
    exact ⟨amoSrcAt_ok ht hl, h2⟩

/-- An identifier of the execution of streams names an event of one of its streams. -/
theorem ev_of_ids {img : Image} {Ls : List (List PLabel)} {g : List EvId} {a : EvId}
    (ha : a ∈ (execOf img Ls g).ids) : ∃ L, Ls[a.1]? = some L ∧ (execOf img Ls g).ev a ∈ evsOf L := by
  obtain ⟨h, i⟩ := a
  simp only [Exec.ids, idsOf, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at ha
  obtain ⟨h', hh, i', hi, rfl, rfl⟩ := ha
  simp only [execOf, List.length_map] at hh
  have hL : Ls[h']? = some Ls[h'] := List.getElem?_eq_getElem hh
  refine ⟨Ls[h'], hL, ?_⟩
  simp only [execOf, List.getElem?_map, hL, Option.map_some, Option.getD_some] at hi
  unfold Exec.ev
  simp only [execOf, List.getElem?_map, hL, Option.map_some, Option.bind_some]
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- **THE COMPLETENESS SCOPE FROM LABELS**: a consistent access set `A`, and every label of hart `h`'s stream in
scope for `(A, S h)`. -/
theorem inScope_of_lab {img : Image} {Ls : List (List PLabel)} {g : List EvId} {A : List (Nat × Nat)}
    {S : Nat → List Nat} (hA : Consistent A) (hL : ∀ h L, Ls[h]? = some L → ∀ l ∈ L, LabScope A (S h) l) :
    InScope img Ls g := by
  have hLs : ∀ h L, Ls[h]? = some L → (∀ e ∈ evsOf L, EvOk A e) ∧ amoSrcOk L := fun h L hh => by
    obtain ⟨h1, h2⟩ := fold_scope L {} (hL h L hh) (by simp) (fun _ _ => rfl)
    exact ⟨h1, h2⟩
  refine ⟨fun L hL' l hl => ?_, fun a ha b hb _ _ hov => ?_, fun L hL' => ?_⟩
  · obtain ⟨h, hh⟩ := List.mem_iff_getElem?.1 hL'
    exact (hL h L hh l hl).cmp
  · obtain ⟨La, hLa, hea⟩ := ev_of_ids ha
    obtain ⟨Lb, hLb, heb⟩ := ev_of_ids hb
    have oa := (hLs _ _ hLa).1 _ hea
    have ob := (hLs _ _ hLb).1 _ heb
    simp only [overlapB, decide_eq_true_eq] at hov
    obtain ⟨hov1, hov2⟩ := hov
    rcases oa with oa | ⟨oa1, oa2⟩
    · rcases ob with ob | ⟨ob1, ob2⟩
      · have := hA _ oa _ ob hov1 hov2
        simp only [Prod.mk.injEq] at this
        exact this
      · rw [ob1, ob2] at hov1; omega
    · rw [oa1, oa2] at hov2; omega
  · obtain ⟨h, hh⟩ := List.mem_iff_getElem?.1 hL'
    exact (hLs h L hh).2

/-! ## 2. The pin analysis -/

/-- Known GPR values. -/
abbrev Pins := List (BitVec 5 × BitVec 64)

/-- The known value of GPR `r` (`x0` is `0`). -/
def pv (G : Pins) (r : BitVec 5) : Option (BitVec 64) := if r = 0 then some 0 else pinV G r

theorem pv_sound {G : Pins} {f : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2) {r : BitVec 5} {v : BitVec 64}
    (h : pv G r = some v) : uxaXget f r = v := by
  unfold pv at h
  split at h
  · next h0 => subst h0; cases h; rfl
  · exact hG _ (pinV_mem h)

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

/-- The destination GPR of an instruction (its `wrI`'s). -/
def rdOf : instruction → Option (BitVec 5)
  | .LOAD (_, .Regidx _, .Regidx rd, _, _) => some rd
  | .ITYPE (_, .Regidx _, .Regidx rd, _) => some rd
  | .SHIFTIOP (_, .Regidx _, .Regidx rd, _) => some rd
  | .RTYPE (.Regidx _, .Regidx _, .Regidx rd, _) => some rd
  | .UTYPE (_, .Regidx rd, _) => some rd
  | .ADDIW (_, .Regidx _, .Regidx rd) => some rd
  | .AMO (_, _, _, .Regidx _, .Regidx _, _, .Regidx rd) => some rd
  | .LOADRES (_, _, .Regidx _, _, .Regidx rd) => some rd
  | .STORECON (_, _, .Regidx _, .Regidx _, _, .Regidx rd) => some rd
  | _ => none

theorem wrI_rd (Pr : BitVec 64 → Bool) (x : BitVec 5 → BitVec 64) (la : LAns) (sc : Bool) (i : instruction) :
    (wrI Pr x la sc i).map Prod.fst = rdOf i := by
  cases i with
  | LOAD x => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | ITYPE x => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | SHIFTIOP x => obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | RTYPE x => obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | UTYPE x => obtain ⟨imm, ⟨rd⟩, op⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | ADDIW x => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | AMO x => obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | LOADRES x => obtain ⟨aq, rl, ⟨rs1⟩, n, ⟨rd⟩⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | STORECON x => obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x; simp only [wrI, rdOf, Option.map_some]
  | _ => rfl

/-- `rop.XOR` / `rop.SUB`: `x op x = 0`. -/
def selfZero : rop → Bool
  | .XOR | .SUB => true
  | _ => false

theorem rVal_self {op : rop} (h : selfZero op = true) (x : BitVec 64) : rVal op x x = 0 := by
  cases op <;> simp_all [selfZero, rVal]

/-- **THE ABSTRACT VALUE** an instruction writes (when its operands are known; `x ^ x = x - x = 0`). -/
def valA (G : Pins) : instruction → Option (BitVec 64)
  | .ITYPE (imm, .Regidx rs1, .Regidx _, op) => (pv G rs1).map (iVal op · imm)
  | .SHIFTIOP (sh, .Regidx rs1, .Regidx _, op) => (pv G rs1).map (sVal op · sh)
  | .RTYPE (.Regidx rs2, .Regidx rs1, .Regidx _, op) =>
      if selfZero op && rs1 == rs2 then some 0
      else match pv G rs1, pv G rs2 with
        | some a, some b => some (rVal op a b)
        | _, _ => none
  | .UTYPE (imm, .Regidx _, _) => some (sign_extend (m := 64) (imm ++ 0x000#12))
  | .ADDIW (imm, .Regidx rs1, .Regidx _) =>
      (pv G rs1).map fun a => sign_extend (m := 64) (Sail.BitVec.extractLsb (a + sign_extend (m := 64) imm) 31 0)
  | _ => none

theorem valA_sound {G : Pins} {f : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2) (Pr : BitVec 64 → Bool)
    (la : LAns) (sc : Bool) {i : instruction} {rd : BitVec 5} {v v' : BitVec 64}
    (hw : wrI Pr (uxaXget f) la sc i = some (rd, v)) (ha : valA G i = some v') : v = v' := by
  cases i with
  | ITYPE x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd'⟩, op⟩ := x
    simp only [wrI, Option.some.injEq, Prod.mk.injEq] at hw
    simp only [valA, Option.map_eq_some_iff] at ha
    obtain ⟨a, h1, rfl⟩ := ha
    rw [← hw.2, pv_sound hG h1]
  | SHIFTIOP x =>
    obtain ⟨sh, ⟨rs1⟩, ⟨rd'⟩, op⟩ := x
    simp only [wrI, Option.some.injEq, Prod.mk.injEq] at hw
    simp only [valA, Option.map_eq_some_iff] at ha
    obtain ⟨a, h1, rfl⟩ := ha
    rw [← hw.2, pv_sound hG h1]
  | RTYPE x =>
    obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd'⟩, op⟩ := x
    simp only [wrI, Option.some.injEq, Prod.mk.injEq] at hw
    rw [← hw.2]
    simp only [valA] at ha
    split at ha
    · next hz =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      obtain ⟨hz, rfl⟩ := hz
      cases ha
      exact rVal_self hz _
    · split at ha
      · next a b h1 h2 => cases ha; rw [pv_sound hG h1, pv_sound hG h2]
      · cases ha
  | UTYPE x =>
    obtain ⟨imm, ⟨rd'⟩, op⟩ := x
    simp only [wrI, Option.some.injEq, Prod.mk.injEq] at hw
    simp only [valA, Option.some.injEq] at ha
    rw [← hw.2, ha]
  | ADDIW x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd'⟩⟩ := x
    simp only [wrI, Option.some.injEq, Prod.mk.injEq] at hw
    simp only [valA, Option.map_eq_some_iff] at ha
    obtain ⟨a, h1, rfl⟩ := ha
    rw [← hw.2, pv_sound hG h1]
  | _ => simp [valA] at ha

/-- **THE PINS AFTER AN INSTRUCTION**: a written GPR loses its pin, and gains its abstract value when known. -/
def postP (G : Pins) (i : instruction) : Pins :=
  match rdOf i with
  | none => G
  | some rd => G.filter (fun p => p.1 != rd) ++
      (match valA G i with
       | some v => if rd = 0 then [] else [(rd, v)]
       | none => [])

theorem postP_sound {G : Pins} {f : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2) (Pr : BitVec 64 → Bool)
    (la : LAns) (sc : Bool) (i : instruction) :
    ∀ p ∈ postP G i, uxaXget (fCI f (wrI Pr (uxaXget f) la sc i)) p.1 = p.2 := by
  intro p hp
  have hrd := wrI_rd Pr (uxaXget f) la sc i
  unfold postP at hp
  cases hw : wrI Pr (uxaXget f) la sc i with
  | none =>
    rw [hw] at hrd
    rw [← hrd] at hp
    exact hG p hp
  | some q =>
    obtain ⟨rd, v⟩ := q
    rw [hw] at hrd
    rw [← hrd] at hp
    simp only [Option.map_some] at hp
    show uxaXget (wrX f rd v) p.1 = p.2
    rw [uxaXget_wrX]
    simp only [List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hp
    rcases hp with ⟨hp, hne⟩ | hp
    · rw [if_neg (fun h => hne h.1)]
      exact hG p hp
    · split at hp
      · next v' hv =>
        split at hp
        · cases hp
        · next h0 =>
          rw [List.mem_singleton] at hp
          subst hp
          rw [if_pos ⟨rfl, h0⟩]
          exact valA_sound hG Pr la sc hw hv
      · cases hp

/-- The access of an instruction: its address when the base is known, and its size. -/
def addrI (G : Pins) : instruction → Option (Option (BitVec 64) × Nat)
  | .STORE (imm, .Regidx _, .Regidx rs1, n) => some ((pv G rs1).map (· + BitVec.signExtend 64 imm), n.toNat)
  | .LOAD (imm, .Regidx rs1, .Regidx _, _, n) => some ((pv G rs1).map (· + BitVec.signExtend 64 imm), n.toNat)
  | .AMO (_, _, _, .Regidx _, .Regidx rs1, n, .Regidx _) => some (pv G rs1, n.toNat)
  | .LOADRES (_, _, .Regidx rs1, n, .Regidx _) => some (pv G rs1, n.toNat)
  | .STORECON (_, _, .Regidx _, .Regidx rs1, n, .Regidx _) => some (pv G rs1, n.toNat)
  | _ => none

/-- The access `(base, size)` (none for an instruction with no access or an unknown base). -/
def accOf (G : Pins) (i : instruction) : Option (Nat × Nat) :=
  match addrI G i with
  | some (some a, n) => some (a.toNat, n)
  | _ => none

/-- The access is aligned in RAM (and known). -/
def accOk (G : Pins) (i : instruction) : Bool :=
  match addrI G i with
  | some (some a, n) => kaddrB a n
  | some (none, _) => false
  | none => true

/-- `uop.LUI`, decided. -/
def isLui : uop → Bool
  | .LUI => true
  | _ => false

/-- **THE SIDE CONDITION, DECIDED** (`KSideU` but for the access, which `accOk` checks). -/
def sideB : instruction → Bool
  | .STORE (_, .Regidx _, .Regidx _, n) => decide (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
  | .LOAD (_, .Regidx _, .Regidx _, u, n) => decide (n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 8 ∧ u = false))
  | .ITYPE _ | .SHIFTIOP _ | .RTYPE _ | .ADDIW _ => true
  | .BTYPE (imm, _, _, _) => !(imm.getLsbD 0)
  | .JAL (imm, .Regidx rd) => rd == 0 && !(imm.getLsbD 0)
  | .UTYPE (_, _, op) => isLui op
  | .FENCE (fm, pred, succ, .Regidx rs1, .Regidx rd) =>
      fm == 0 && rs1 == 0 && rd == 0 && (pred != 1#4 || succ != 0#4)
  | .AMO (op, _, _, .Regidx _, .Regidx _, n, .Regidx _) => !(isCas op) && decide (n = 4 ∨ n = 8)
  | .LOADRES (_, _, .Regidx _, n, .Regidx _) => decide (n = 4 ∨ n = 8)
  | .STORECON (_, rl, .Regidx _, .Regidx _, n, .Regidx _) => !rl && decide (n = 4 ∨ n = 8)
  | .FENCE_TSO _ => true
  | _ => false

theorem kside_of {G : Pins} {f : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2) {i : instruction}
    (hs : sideB i = true) (ha : accOk G i = true) : KSideU f i := by
  cases i with
  | STORE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
    simp only [sideB, decide_eq_true_eq] at hs
    simp only [accOk, addrI] at ha
    refine ⟨hs, ?_⟩
    cases h1 : pv G rs1 with
    | none => rw [h1] at ha; cases ha
    | some v => rw [h1] at ha; unfold memA; rw [pv_sound hG h1]; exact kaddr_of ha
  | LOAD x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
    simp only [sideB, decide_eq_true_eq] at hs
    simp only [accOk, addrI] at ha
    refine ⟨hs, ?_⟩
    cases h1 : pv G rs1 with
    | none => rw [h1] at ha; cases ha
    | some v => rw [h1] at ha; rw [pv_sound hG h1]; exact kaddr_of ha
  | ITYPE x => trivial
  | SHIFTIOP x => trivial
  | RTYPE x => trivial
  | ADDIW x => trivial
  | BTYPE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
    simp only [sideB, Bool.not_eq_true'] at hs
    exact hs
  | JAL x =>
    obtain ⟨imm, ⟨rd⟩⟩ := x
    simp only [sideB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    exact hs
  | UTYPE x =>
    obtain ⟨imm, ⟨rd⟩, op⟩ := x
    cases op
    · rfl
    · cases hs
  | FENCE x =>
    obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
    simp only [sideB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
    exact ⟨h1, h2, h3, h4⟩
  | FENCE_TSO _ => trivial
  | AMO x =>
    obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    simp only [sideB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
    simp only [accOk, addrI] at ha
    refine ⟨hs.1, hs.2, ?_⟩
    cases h1 : pv G rs1 with
    | none => rw [h1] at ha; cases ha
    | some v => rw [h1] at ha; rw [pv_sound hG h1]; exact kaddr_of ha
  | LOADRES x =>
    obtain ⟨aq, rl, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    simp only [sideB, decide_eq_true_eq] at hs
    simp only [accOk, addrI] at ha
    refine ⟨hs, ?_⟩
    cases h1 : pv G rs1 with
    | none => rw [h1] at ha; cases ha
    | some v => rw [h1] at ha; rw [pv_sound hG h1]; exact kaddr_of ha
  | STORECON x =>
    obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    simp only [sideB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
    simp only [accOk, addrI] at ha
    refine ⟨hs.1, hs.2, ?_⟩
    cases h1 : pv G rs1 with
    | none => rw [h1] at ha; cases ha
    | some v => rw [h1] at ha; rw [pv_sound hG h1]; exact kaddr_of ha
  | _ => cases hs

/-- The index of the instruction at PC `t` of hart `h`. -/
def idxOf (h : Nat) (t : BitVec 64) : Nat := (t.toNat - codeBase h) / 4

theorem idx_of {h n : Nat} {t : BitVec 64} (ht : atIdx h n t = true) : idxOf h t < n ∧ t = pcAt h (idxOf h t) := by
  simp only [atIdx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  refine ⟨h3, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_ofNat]
  have := t.isLt
  unfold idxOf
  omega

/-- The successor indices of instruction `i` at index `k` of hart `h` (`none`: a target off the code). -/
def succs (h n k : Nat) : instruction → Option (List Nat)
  | .BTYPE (imm, _, _, _) =>
      let t := bTgt (pcAt h k) (imm.extractLsb' 1 12)
      if atIdx h n t then some [k + 1, idxOf h t] else none
  | .JAL (imm, _) =>
      let t := jTgt (pcAt h k) (imm.extractLsb' 1 20)
      if atIdx h n t then some [idxOf h t] else none
  | _ => some [k + 1]

theorem pcI_succ {h n k : Nat} {i : instruction} {ks : List Nat} (hs : succs h n k i = some ks)
    (x : BitVec 5 → BitVec 64) : ∃ k' ∈ ks, pcI (pcAt h k) x i = pcAt h k' := by
  cases i with
  | BTYPE y =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := y
    simp only [succs] at hs
    split at hs
    · next ht =>
      cases hs
      obtain ⟨-, he⟩ := idx_of ht
      simp only [pcI]
      split
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), he⟩
      · exact ⟨k + 1, List.mem_cons_self .., pcAt_succ h k⟩
    · cases hs
  | JAL y =>
    obtain ⟨imm, ⟨rd⟩⟩ := y
    simp only [succs] at hs
    split at hs
    · next ht => cases hs; exact ⟨_, List.mem_singleton_self _, (idx_of ht).2⟩
    · cases hs
  | _ => cases hs; exact ⟨k + 1, List.mem_singleton_self _, pcAt_succ h k⟩

/-- The AMO base register of an instruction. -/
def amoBase : instruction → Option (BitVec 5)
  | .AMO (_, _, _, .Regidx _, .Regidx rs1, _, .Regidx _) => some rs1
  | _ => none

/-- **THE LINE CHECK** of instruction `i` at index `k < n` of hart `h` against the pin table `Gs`, the access set `A`
and the AMO bases `S`: the side condition, a known aligned access in `A`, a written GPR outside `S`, every
successor an index whose pins follow from the pins after `i`. -/
def lineS (A : List (Nat × Nat)) (S : List Nat) (Gs : Nat → Pins) (h n k : Nat) (i : instruction) : Bool :=
  sideB i && accOk (Gs k) i &&
  (match accOf (Gs k) i with | some p => A.contains p | none => true) &&
  (match rdOf i with | some rd => rd == 0 || !(S.contains rd.toNat) | none => true) &&
  (match succs h n k i with
   | some ks => ks.all fun k' => decide (k' < n) && (Gs k').all fun p => (postP (Gs k) i).contains p
   | none => false)

/-- The accesses of hart `h`. -/
def accsH (Pg : SProg) (Gs : Nat → Nat → Pins) (h : Nat) : List (Nat × Nat) :=
  (List.range (Pg.code h).length).filterMap fun k => ((Pg.code h)[k]?).bind (accOf (Gs h k))

/-- The accesses of the program. -/
def accsAll (Pg : SProg) (Gs : Nat → Nat → Pins) : List (Nat × Nat) :=
  (List.range Pg.harts.length).flatMap (accsH Pg Gs)

/-- The AMO base registers of hart `h`. -/
def basesOf (Pg : SProg) (h : Nat) : List Nat := ((Pg.code h).filterMap amoBase).map BitVec.toNat

/-- **THE PROGRAM CHECK** (decided by the kernel): a consistent access set; per hart, the start pins, the AMO bases
GPRs, and the line check of every instruction. -/
def scopeB (Pg : SProg) (Gs : Nat → Nat → Pins) : Bool :=
  consistentB (accsAll Pg Gs) &&
  (List.range Pg.harts.length).all fun h =>
    (Gs h 0).all (fun p => Pg.gpr h p.1 == p.2) && (basesOf Pg h).all (· < 32) &&
    (List.range (Pg.code h).length).all fun k =>
      match (Pg.code h)[k]? with
      | some i => lineS (accsAll Pg Gs) (basesOf Pg h) (Gs h) h (Pg.code h).length k i
      | none => false

/-- The default pin table: the initial value of every GPR no instruction of the hart writes. -/
def pinsOf (Pg : SProg) (h : Nat) (_ : Nat) : Pins :=
  ((Pg.regs[h]?).getD []).filter fun p => !(((Pg.code h).filterMap rdOf).contains p.1)

/-- The straight-line pin table: the initial GPRs, then each instruction's `postP` along the code (for programs
whose only jumps keep their pins, e.g. a final `j .`). -/
def flowPins (Pg : SProg) (h : Nat) (k : Nat) : Pins :=
  ((Pg.code h).take k).foldl postP ((Pg.regs[h]?).getD [])

/-! ## 3. The scope cover -/

/-- **THE SCOPE COVER** of hart `h`: its boundaries at an index `k` of its code (a clean boundary or an SC's end),
the PC there, the pins, the pins of `Gs k` holding. -/
def covS (Pg : SProg) (h : Nat) (Gs : Nat → Pins) (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = h ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndOk ix ∧ k < (Pg.code h).length ∧ f .PC = pcAt h k ∧ agree (mPin mt) f ∧ ∀ p ∈ Gs k, uxaXget f p.1 = p.2

/-- A template whose every instance is in scope. -/
def TmGood (A : List (Nat × Nat)) (S : List Nat) (T : Tm) : Prop := ∀ l, T.ok l → LabScope A S l

theorem tg_lab {A : List (Nat × Nat)} {S : List Nat} {l : PLabel} (h : LabScope A S l) : TmGood A S (.lab l) := by
  intro l' e; simp only [Tm.ok] at e; subst e; exact h

theorem tg_fetch {A : List (Nat × Nat)} {S : List Nat} (pc : Int) (w : BitVec 32) : TmGood A S (fetchTm pc w) := by
  intro l ⟨tvs, _, e⟩; subst e; exact .quiet rfl rfl rfl rfl

theorem tg_ctrl {A : List (Nat × Nat)} {S : List Nat} (s : List Dsrc) : TmGood A S (.lab (LCtrl s)) :=
  tg_lab (.quiet rfl rfl rfl rfl)

theorem tg_regw {A : List (Nat × Nat)} {S : List Nat} {rd : Nat} (h : rd ∉ S) (s : List Dsrc) :
    TmGood A S (.lab (LRegW rd s)) :=
  tg_lab ⟨rfl, (fun p e => by cases e), (fun r e => by cases e; exact h), (fun d hd => by cases hd)⟩

theorem tg_tick {A : List (Nat × Nat)} {S : List Nat} (hS : ∀ r ∈ S, r < 32) (tick : Bool) :
    ∀ T ∈ tickTm tick, TmGood A S T := by
  intro T hT
  unfold tickTm at hT
  split at hT
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact tg_regw (fun h => by have := hS _ h; omega) _
    · exact tg_regw (fun h => by have := hS _ h; omega) _
  · cases hT

theorem paZ_toNat (a : BitVec 64) : (paZ a).toNat = a.toNat := by simp [paZ]

/-- The registers of `dsrcOfNum n`. -/
theorem mem_dsrcOfNum {n : Nat} {d : Dsrc} (h : d ∈ dsrcOfNum (n : Int)) : n ≠ 0 ∧ d = .DReg n := by
  unfold dsrcOfNum Weak.wregOfNum at h
  split at h
  · next r hr =>
    split at hr
    · cases hr
    · next h0 =>
      cases hr
      rw [List.mem_singleton] at h
      exact ⟨by omega, by rw [h]; simp⟩
  · cases h

theorem tg_mem {A : List (Nat × Nat)} {S : List Nat} {l : PLabel} (hc : l.cmpOk = true) {p : Nat × Nat}
    (ha : memAcc l = some p) (hp : p ∈ A) (hr : regW l = none) (hs : amoSrc l = []) : LabScope A S l :=
  ⟨hc, (fun q e => by rw [ha] at e; cases e; exact hp), (fun rd e => by rw [hr] at e; cases e),
    (fun d e => by rw [hs] at e; cases e)⟩

/-- The optional destination write of an instruction's templates. -/
theorem tg_rdw {A : List (Nat × Nat)} {S : List Nat} {rd : BitVec 5} (h : (rd == 0 || !(S.contains rd.toNat)) = true)
    (srcs : List Dsrc) : ∀ T ∈ (if rd = 0 then [] else [Tm.lab (LRegW rd.toNat srcs)]), TmGood A S T := by
  intro T hT
  split at hT
  · cases hT
  · next h0 =>
    rw [List.mem_singleton] at hT
    subst hT
    refine tg_regw (fun hm => ?_) _
    simp at h
    rcases h with h | h
    · exact h0 h
    · exact h hm

/-- **EVERY TEMPLATE OF AN INSTRUCTION'S STEP IS IN SCOPE** (then the tick's): from the pins, the line check's access,
destination and AMO-base facts. -/
theorem tmI_good {A : List (Nat × Nat)} {S : List Nat} {G : Pins} {f : RegFile}
    (hG : ∀ p ∈ G, uxaXget f p.1 = p.2) (hS : ∀ r ∈ S, r < 32) (Pr : BitVec 64 → Bool) (pc : BitVec 64)
    (w : BitVec 32) (la : LAns) (sc tick : Bool) {i : instruction}
    (hok : accOk G i = true) (hacc : (match accOf G i with | some p => A.contains p | none => true) = true)
    (hrd : (match rdOf i with | some rd => rd == 0 || !(S.contains rd.toNat) | none => true) = true)
    (hbase : ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ S) :
    ∀ T ∈ tmI Pr pc (uxaXget f) w la sc i ++ tickTm tick, TmGood A S T := by
  intro T hT
  refine (List.mem_append.1 hT).elim (fun hT => ?_) (fun hT => tg_tick hS tick T hT)
  -- the access of a memory instruction, from the pins
  have acc : ∀ {o : Option (BitVec 64)} {a : BitVec 64} {n : Nat}, addrI G i = some (o, n) → o = some a →
      (a.toNat, n) ∈ A := by
    intro o a n h1 h2
    subst h2
    simp only [accOf, h1, List.contains_iff_mem] at hacc
    exact hacc
  cases i with
  | STORE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
    simp only [tmI, stTm, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · cases h1 : pv G rs1 with
      | none => simp [accOk, addrI, h1] at hok
      | some v =>
        have ha := acc (o := (pv G rs1).map (· + BitVec.signExtend 64 imm)) rfl (by rw [h1]; rfl)
        rw [← pv_sound hG h1] at ha
        exact tg_lab (tg_mem rfl rfl (by rw [paZ_toNat, stBytes, Weak.wbytesLength]; exact ha) rfl rfl)
  | LOAD x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
    simp only [tmI, ldTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · cases h1 : pv G rs1 with
      | none => simp [accOk, addrI, h1] at hok
      | some v =>
        have ha := acc (o := (pv G rs1).map (· + BitVec.signExtend 64 imm)) rfl (by rw [h1]; rfl)
        rw [← pv_sound hG h1] at ha
        intro l ⟨tvs, hans, e⟩
        subst e
        exact tg_mem rfl rfl (by rw [paZ_toNat, hans.1]; exact ha) rfl rfl
    · exact tg_rdw hrd _ T hT
  | ITYPE x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    simp only [tmI, aluTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · exact tg_rdw hrd _ T hT
  | SHIFTIOP x =>
    obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    simp only [tmI, aluTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · exact tg_rdw hrd _ T hT
  | RTYPE x =>
    obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
    simp only [tmI, aluTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · exact tg_rdw hrd _ T hT
  | UTYPE x =>
    obtain ⟨imm, ⟨rd⟩, op⟩ := x
    simp only [tmI, aluTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · exact tg_rdw hrd _ T hT
  | ADDIW x =>
    obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := x
    simp only [tmI, aluTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · exact tg_rdw hrd _ T hT
  | BTYPE x =>
    obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
    simp only [tmI, brTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with (rfl | rfl) | hT
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · split at hT
      · rw [List.mem_singleton] at hT; subst hT; exact tg_ctrl _
      · cases hT
  | JAL x =>
    obtain ⟨imm, ⟨rd⟩⟩ := x
    simp only [tmI, jalTm, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · exact tg_ctrl _
  | FENCE x =>
    obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
    simp only [tmI, fenceTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hT
    rcases hT with (rfl | rfl) | ⟨l, hl, rfl⟩
    · exact tg_fetch _ _
    · exact tg_ctrl _
    · obtain ⟨pr, pw, sr, sw, rfl⟩ := fenceLs_fence l hl
      exact tg_lab (.quiet rfl rfl rfl rfl)
  | FENCE_TSO u =>
    simp only [tmI, fenceTsoTm, tsoLs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact tg_fetch _ _
    · exact tg_ctrl _
    all_goals exact tg_lab (.quiet rfl rfl rfl rfl)
  | AMO x =>
    obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    simp only [tmI, amoTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    cases h1 : pv G rs1 with
    | none => simp [accOk, addrI, h1] at hok
    | some v =>
      have ha := acc (o := pv G rs1) rfl h1
      rw [← pv_sound hG h1] at ha
      rcases hT with (rfl | rfl | rfl | rfl) | hT
      · exact tg_fetch _ _
      · exact tg_ctrl _
      · intro l ⟨tvs, hans, e⟩
        subst e
        exact tg_mem rfl rfl (by rw [paZ_toNat, hans.1]; exact ha) rfl rfl
      · refine tg_lab ⟨rfl, (fun p e => by cases e), (fun r e => by cases e), fun d hd => ?_⟩
        obtain ⟨-, rfl⟩ := mem_dsrcOfNum hd
        exact ⟨_, hbase rs1 rfl, rfl⟩
      · exact tg_rdw hrd _ T hT
  | LOADRES x =>
    obtain ⟨aq, rl, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    simp only [tmI, lrTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    cases h1 : pv G rs1 with
    | none => simp [accOk, addrI, h1] at hok
    | some v =>
      have ha := acc (o := pv G rs1) rfl h1
      rw [← pv_sound hG h1] at ha
      rcases hT with (rfl | rfl | rfl) | hT
      · exact tg_fetch _ _
      · exact tg_ctrl _
      · intro l ⟨tvs, hans, e⟩
        subst e
        exact tg_mem rfl rfl (by rw [paZ_toNat, hans.1]; exact ha) rfl rfl
      · exact tg_rdw hrd _ T hT
  | STORECON x =>
    obtain ⟨aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
    simp only [tmI, scTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
    cases h1 : pv G rs1 with
    | none => simp [accOk, addrI, h1] at hok
    | some v =>
      have ha := acc (o := pv G rs1) rfl h1
      rw [← pv_sound hG h1] at ha
      rcases hT with ((rfl | rfl) | hT) | hT
      · exact tg_fetch _ _
      · exact tg_ctrl _
      · unfold scEx at hT
        split at hT
        · rw [List.mem_singleton] at hT
          subst hT
          unfold scLab
          split
          · exact tg_lab (tg_mem rfl rfl (by rw [paZ_toNat, stBytes, Weak.wbytesLength]; exact ha) rfl rfl)
          · exact tg_lab (.quiet rfl rfl rfl rfl)
        · cases hT
      · exact tg_rdw hrd _ T hT
  | _ => simp [tmI] at hT

/-- A fetch faithful to the image is faithful to its text. -/
theorem fetchOk_txt {Pg : SProg} {l : PLabel} (h : fetchOk Pg.img l) : fetchOk Pg.txt l := by
  cases l with
  | LIFetch b tvs =>
    intro j hj hs
    have e : Pg.txt (b + j) = Pg.img (b + j) := by
      unfold SProg.txt SailL.textOf at hs ⊢
      split at hs
      · next ht => rw [if_pos ht]
      · cases hs
    rw [e] at hs ⊢
    exact h j hj hs
  | _ => trivial

/-- **ONE STEP OF THE SCOPE COVER**: from a covered state, the next cycle walks into the cover, and every template of
every walk is in scope. -/
theorem covS_step {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    {Gs : Nat → Pins} {A : List (Nat × Nat)} {S : List Nat} (hS : ∀ r ∈ S, r < 32)
    (hbase : ∀ i ∈ Pg.code h, ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ S)
    (hline : ∀ k i, (Pg.code h)[k]? = some i → lineS A S Gs h (Pg.code h).length k i = true)
    {s : HState} (hs : covS Pg h Gs s) :
    WalkC Pr Pg.txt (covS Pg h Gs) s.cpu s.rs ∧
      ∀ tick sc la res, wkX Pg.txt la sc s.rs ixNone [] (riscvStepP Pr tick) = some res →
        ∀ T ∈ res.2.1, TmGood A S T := by
  obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hG⟩ := hs
  have hki : (Pg.code h)[k]? = some (Pg.code h)[k] := List.getElem?_eq_getElem hk
  obtain ⟨w, he⟩ := Option.isSome_iff_exists.1 (hP.enc h _ (List.getElem_mem hk))
  have hp := SailL.kpreT hP hh hki he hag hpc
  have hl := hline k _ hki
  have hb := hbase _ (List.getElem_mem hk)
  generalize (Pg.code h)[k] = i at he hp hl hb
  simp only [lineS, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨hsd, hok⟩, hacc⟩, hrd⟩, hsu⟩ := hl
  have hside := kside_of hG hsd hok
  have K := fun tick la sc => kstepU Pr Pg.txt mt tick la sc f he hp hside
  refine ⟨fun tick => ⟨fun sc la => ?_, fun sc la res e => ?_⟩, fun tick sc la res e => ?_⟩
  · obtain ⟨⟨g, W, wd, la', e, -⟩, -⟩ := K tick la sc
    exact ⟨_, e⟩
  · obtain ⟨⟨g, W, wd, la', e', hpc', hag', hfr⟩, hbnd⟩ := K tick la sc
    rw [e'] at e
    cases e
    cases hks : succs h (Pg.code h).length k i with
    | none => rw [hks] at hsu; cases hsu
    | some ks =>
      rw [hks] at hsu
      rw [hpc] at hpc'
      obtain ⟨k', hk', hpck⟩ := pcI_succ hks (uxaXget f)
      have hall := List.all_eq_true.1 hsu k' hk'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      refine ⟨c, k', g, _, mt || tick, hc, rfl, hbnd.bndOk, hall.1, by rw [hpc', hpck], hag', fun p hp' => ?_⟩
      have hpost := List.contains_iff_mem.1 (List.all_eq_true.1 hall.2 p hp')
      rw [SailL.uxaXget_frame hfr]
      exact postP_sound hG Pr la sc i p hpost
  · obtain ⟨⟨g, W, wd, la', e', -⟩, -⟩ := K tick la sc
    rw [e'] at e
    cases e
    exact tmI_good hG hS Pr _ w la sc tick hok hacc hrd hb

/-- **THE SCOPE COVER IS A PROGRAM COVER** of hart `h`, at every reservation predicate. -/
theorem covS_cover {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    {Gs : Nat → Pins} {A : List (Nat × Nat)} {S : List Nat} (hS : ∀ r ∈ S, r < 32)
    (hbase : ∀ i ∈ Pg.code h, ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ S)
    (hline : ∀ k i, (Pg.code h)[k]? = some i → lineS A S Gs h (Pg.code h).length k i = true)
    (h0 : (Gs 0).all (fun p => Pg.gpr h p.1 == p.2) = true) :
    ProgCover Pr Pg h (covS Pg h Gs) := by
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => (covS_step hP hh hS hbase hline hs).1⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := Prog.start_get hs
    refine ⟨c, 0, _, _, false, hc, rfl, .inl bndClean_none, by simp [SProg.code], by rw [Prog.file_pc, hc]; rfl,
      Prog.file_agree _ _, fun p hp => ?_⟩
    rw [Prog.file_gpr, hc]
    simpa using List.all_eq_true.1 h0 p hp
  · obtain ⟨c, k, f, ix, mt, -, rfl, hb, -⟩ := hs
    exact ⟨rfl, rfl, hb⟩

/-- A label of a stream is silent or a non-silent label of it. -/
theorem mem_nsL {l : PLabel} {L : List PLabel} (h : l ∈ L) : isSil l = true ∨ l ∈ nsL L := by
  cases hs : isSil l
  · refine .inr (List.mem_flatMap.2 ⟨l, h, ?_⟩)
    simp [labL, hs]
  · exact .inl rfl

/-! ## 4. Every RVWMO execution of a checked program is in scope -/

/-- **THE COMPLETENESS SCOPE OF A PROGRAM'S EXECUTIONS** at a reservation predicate `Pr`: if the program passes the
check `scopeB` for the pin table `Gs`, every RVWMO execution of it is in scope. -/
theorem inScopeP_of_scope {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) (Gs : Nat → Nat → Pins)
    (hok : scopeB Pg Gs = true) {Ls : List (List PLabel)} {g : List EvId}
    (hE : RvwmoExecP Pr Pg.img Pg.start Ls g) : InScope Pg.img Ls g := by
  simp only [scopeB, Bool.and_eq_true] at hok
  obtain ⟨hA, hH⟩ := hok
  refine inScope_of_lab (A := accsAll Pg Gs) (S := basesOf Pg) (consistent_of hA) fun h L hL l hl => ?_
  have hlt : h < Pg.start.length := hE.1 ▸ (List.getElem?_eq_some_iff.1 hL).1
  have hs : Pg.start[h]? = some Pg.start[h] := List.getElem?_eq_getElem hlt
  have hh := (Prog.start_get hs).1
  have hc := List.all_eq_true.1 hH h (List.mem_range.2 hh)
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨h0, hS⟩, hlines⟩ := hc
  have hS' : ∀ r ∈ basesOf Pg h, r < 32 := fun r hr => by simpa using List.all_eq_true.1 hS r hr
  have hbase : ∀ i ∈ Pg.code h, ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ basesOf Pg h := by
    intro i hi rs1 hb
    exact List.mem_map.2 ⟨rs1, List.mem_filterMap.2 ⟨i, hi, hb⟩, rfl⟩
  have hline : ∀ k i, (Pg.code h)[k]? = some i →
      lineS (accsAll Pg Gs) (basesOf Pg h) (Gs h) h (Pg.code h).length k i = true := by
    intro k i hki
    have hk := (List.getElem?_eq_some_iff.1 hki).1
    have := List.all_eq_true.1 hlines k (List.mem_range.2 hk)
    rw [hki] at this
    exact this
  have hC := covS_cover (Pr := Pr) hP hh hS' hbase hline h0
  obtain ⟨⟨q, hr⟩, hf⟩ := hE.2.1 h _ L hs hL
  have hf' : ∀ l ∈ L, fetchOk Pg.txt l := fun l hl => fetchOk_txt (hf l hl)
  rcases mem_nsL hl with hsil | hns
  · cases l <;> first | exact .quiet rfl rfl rfl rfl | cases hsil
  rcases cover_labels hC.cover (hC.start _ hs) hr hf' l hns with rfl | rfl | ⟨s', hs', tick, sc, la, res, e, T, hT, hTl⟩
  · exact .quiet rfl rfl rfl rfl
  · exact .quiet rfl rfl rfl rfl
  · exact (covS_step hP hh hS' hbase hline hs').2 tick sc la res e T hT l hTl

/-! ## 5. The outcome-pinned scope (follow-up 16)

`inScopeP_of_scope` asks every pin to hold on EVERY run of the program half, so a pointer a hart loads from memory is
never pinned there.  Where an outcome fixes a hart's FIRST load-like answer, the pins after that load may hold the
answer too:
* `CoverO` — a cover in two phases (`false`: no load-like label yet; `true`: one was made), closed under the next
  cycle's walk along the walks that keep the first load-like answer `Good`; **`cover_labelsO`** is `cover_labels` with
  the phase threaded through the run (`cover_auxO`).
* `covO` — `covS`'s boundaries in the phase of the side of `k1` their index lies on; `covO_step`/`covO_cover` from the
  line check `lineO` of hart `h1`: before index `k1 - 1` no load-like instruction (`ldFree`) and no successor at or
  past `k1`; at `k1 - 1` a zero-extending `LOAD` into `r ≠ x0` (`ldU`), whose answer `v` gives the pin `(r, v)`; from
  `k1` on the line check at the pins with `(r, v)` (`pinsO`) and no successor before `k1`.
* **`inScopeOP_of_scope`**: the program check `scopeO` (`scopeB` at the pin table `pinAt`, but `lineO` for hart `h1`'s
  lines) gives `InScope` of every RVWMO execution in which hart `h1`'s first load-like label answered `v`. -/

/-- The first load-like answer of a stream, past a label that is not load-like. -/
theorem obsL_cons0 {l : PLabel} (h : PF.loadLikeTvs l = none) (L : List PLabel) :
    Prog.obsL (l :: L) 0 = Prog.obsL L 0 := by
  simp only [Prog.obsL, List.filterMap_cons, h]

theorem obsL_append_none {A B : List PLabel} (h : Prog.obsL A 0 = none) : Prog.obsL (A ++ B) 0 = Prog.obsL B 0 := by
  unfold Prog.obsL at h ⊢
  rw [List.filterMap_append]
  cases hA : A.filterMap PF.loadLikeTvs with
  | nil => rw [List.nil_append]
  | cons a t => rw [hA] at h; simp at h

theorem obsL_append_some {A B : List PLabel} {x : Nat} (h : Prog.obsL A 0 = some x) :
    Prog.obsL (A ++ B) 0 = some x := by
  unfold Prog.obsL at h ⊢
  rw [List.filterMap_append]
  cases hA : A.filterMap PF.loadLikeTvs with
  | nil => rw [hA] at h; simp at h
  | cons a t => rw [hA] at h; simpa using h

private theorem filterMap_nsL0 : ∀ L : List PLabel, (nsL L).filterMap PF.loadLikeTvs = L.filterMap PF.loadLikeTvs
  | [] => rfl
  | l :: L => by
    rw [nsL_cons, List.filterMap_append, filterMap_nsL0 L, List.filterMap_cons]
    unfold labL
    cases hs : isSil l
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
      cases PF.loadLikeTvs l <;> rfl
    · cases l <;> first | rfl | cases hs

/-- The first load-like answer does not see silent labels. -/
theorem obsL0_nsL (L : List PLabel) : Prog.obsL (nsL L) 0 = Prog.obsL L 0 := by
  unfold Prog.obsL
  rw [filterMap_nsL0]

/-- **A COVER ALONG THE FIRST LOAD** at platform `P` over the image `F`, for the first load-like answers `Good`:
boundary states in two phases (`false`: no load-like label yet; `true`: one was made); from each, the next cycle walks
for every SC outcome and stream, and the walk's end is covered in the next phase along every walk that keeps the first
load-like answer `Good` (from phase `true`: along every walk). -/
structure CoverO (P : BitVec 64 → Bool) (F : Image) (Good : Nat → Prop) (Cov : Bool → HState → Prop) : Prop where
  bnd : ∀ b s, Cov b s → s.m = .pure () ∧ s.fn = none ∧ bndOk s.ix
  walk : ∀ b s, Cov b s → ∀ tick, (∀ sc la, ∃ res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res) ∧
    ∀ sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res → ∀ Lw, okL res.2.1 Lw →
      (b = false → ∀ x, Prog.obsL Lw 0 = some x → Good x) →
      Cov (b || (Prog.obsL Lw 0).isSome) ⟨s.cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩

/-- The runs from a covered boundary whose first load-like answer is `Good` (if the phase is `false`): every non-silent
label is `LInstr`, `LExFail` or an instance of a template of a covered walk (`SailK.cover_aux` with the phase). -/
theorem cover_auxO {P : BitVec 64 → Bool} {F : Image} {Good : Nat → Prop} {Cov : Bool → HState → Prop}
    (hC : CoverO P F Good Cov) :
    ∀ (n : Nat) (L : List PLabel) (b : Bool) (cpu : CPU) (f : RegFile) (ix : Ix) (q : HState), L.length ≤ n →
    (∃ ix0, Cov b ⟨cpu, .pure (), f, none, ix0⟩) → bndOk ix →
    progRun (PF.anyFab (pstepV2P P)) () ⟨cpu, .pure (), f, none, ix⟩ L q → (∀ l ∈ L, fetchOk F l) →
    (b = false → ∀ x, Prog.obsL L 0 = some x → Good x) →
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ b' s, Cov b' s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l
  | _, [], _, _, _, _, _, _, _, _, _, _, _ => fun l hl => by simp at hl
  | 0, l :: L, _, _, _, _, _, hn, _, _, _, _, _ => absurd hn (by simp)
  | n + 1, l :: L, b, cpu, f, ix, q, hn, hC0, hb, hr, hf, hg => by
    obtain ⟨ix0, hs0⟩ := hC0
    have hW := hC.walk _ _ hs0
    obtain ⟨s1, ⟨d, d', hs⟩, hr1⟩ := progRun.cons_iff.1 hr
    have hf1 : ∀ l' ∈ L, fetchOk F l' := fun l' h' => hf l' (List.mem_cons_of_mem _ h')
    have hlen : L.length ≤ n := by simp at hn; omega
    rcases hb with hcl | ⟨hsc, htr, hse, hcl⟩
    · -- a clean boundary: `LInstr`, then the next cycle's walk
      obtain ⟨rfl, tick, rfl⟩ := pstepV2P_bndClean hcl hs
      have hg1 : b = false → ∀ x, Prog.obsL L 0 = some x → Good x := fun hb0 x hx =>
        hg hb0 x ((obsL_cons0 (l := LInstr) rfl L).trans hx)
      obtain ⟨hw0, hcov⟩ := hW tick
      obtain ⟨sc, la, res, e, hc⟩ := progRun_walk L _ f ixNone [] q hw0 hr1 hf1
      rcases hc with ⟨hp, -⟩ | ⟨L1, L2, rfl, hok, hr2⟩
      · intro l' hl'
        simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := pfxL_mem hp hl'
          exact .inr (.inr ⟨b, _, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
      · have hgw : b = false → ∀ x, Prog.obsL (nsL L1) 0 = some x → Good x := fun hb0 x hx =>
          hg1 hb0 x (obsL_append_some ((obsL0_nsL L1).symm.trans hx))
        have hcov' := hcov sc la res e (nsL L1) hok hgw
        obtain ⟨hm, hfn, hb'⟩ := hC.bnd _ _ hcov'
        have hl2 : L2.length ≤ n := by simp at hlen; omega
        have hg2 : (b || (Prog.obsL (nsL L1) 0).isSome) = false → ∀ x, Prog.obsL L2 0 = some x → Good x := by
          intro h0 x hx
          have ⟨hb0, hn0⟩ : b = false ∧ Prog.obsL (nsL L1) 0 = none := by
            revert h0; cases b <;> cases Prog.obsL (nsL L1) 0 <;> simp
          rw [obsL0_nsL] at hn0
          exact hg1 hb0 x ((obsL_append_none hn0).trans hx)
        have hlab := cover_auxO hC n L2 _ cpu _ _ q hl2 ⟨_, hcov'⟩ hb' hr2
          (fun l' h' => hf1 l' (List.mem_append_right _ h')) hg2
        intro l' hl'
        simp only [nsL_cons, nsL_append, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons, List.mem_append] at hl'
        rcases hl' with rfl | hl' | hl'
        · exact .inl rfl
        · obtain ⟨T, hT, hTl⟩ := okL_mem hok hl'
          exact .inr (.inr ⟨b, _, hs0, tick, sc, la, res, e, T, hT, hTl⟩)
        · exact hlab l' hl'
    · -- an SC's end: `LExFail`, then a clean boundary
      obtain ⟨rfl, rfl⟩ := pstepV2P_bndSC hsc htr hse hcl hs
      have hlab := cover_auxO hC n L b cpu f _ q hlen ⟨ix0, hs0⟩ (Or.inl hcl) hr1 hf1
        (fun hb0 x hx => hg hb0 x ((obsL_cons0 (l := LExFail) rfl L).trans hx))
      intro l' hl'
      simp only [nsL_cons, labL, isSil, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact .inr (.inl rfl)
      · exact hlab l' hl'

/-- **`cover_labelsO`**: every non-silent label of a program-half run from a covered state with faithful fetches,
whose first load-like answer is `Good` (if the phase is `false`), is the boundary's (`LInstr`, an SC's `LExFail`) or an
instance of a template of a covered walk. -/
theorem cover_labelsO {P : BitVec 64 → Bool} {F : Image} {Good : Nat → Prop} {Cov : Bool → HState → Prop}
    (hC : CoverO P F Good Cov) {b : Bool} {s q : HState} {L : List PLabel} (hs : Cov b s)
    (hr : progRun (PF.anyFab (pstepV2P P)) () s L q) (hf : ∀ l ∈ L, fetchOk F l)
    (hg : b = false → ∀ x, Prog.obsL L 0 = some x → Good x) :
    ∀ l ∈ nsL L, l = LInstr ∨ l = LExFail ∨
      ∃ b' s, Cov b' s ∧ ∃ tick sc la res, wkX F la sc s.rs ixNone [] (riscvStepP P tick) = some res ∧
        ∃ T ∈ res.2.1, T.ok l := by
  obtain ⟨cpu, m, f, fn, ix⟩ := s
  obtain ⟨hm, hfn, hb⟩ := hC.bnd _ _ hs
  simp only at hm hfn hb
  subst hm hfn
  exact cover_auxO hC L.length L b cpu f ix q (Nat.le_refl _) ⟨ix, hs⟩ hb hr hf hg

/-- An instruction whose step makes no load-like label (`tmI`'s arms but `LOAD`, `AMO`, `LOADRES`, `STORECON`). -/
def ldFree : instruction → Bool
  | .STORE _ | .ITYPE _ | .SHIFTIOP _ | .RTYPE _ | .UTYPE _ | .ADDIW _ | .BTYPE _ | .JAL _ | .FENCE _ | .FENCE_TSO _ =>
      true
  | _ => false

/-- A zero-extending `LOAD` into `r ≠ x0`. -/
def ldU (r : BitVec 5) : instruction → Bool
  | .LOAD (_, .Regidx _, .Regidx rd, u, _) => rd == r && u && r != 0
  | _ => false

/-- A template none of whose instances is load-like. -/
def TmNL (T : Tm) : Prop := ∀ l, T.ok l → PF.loadLikeTvs l = none

theorem tnl_fetch (pc : Int) (w : BitVec 32) : TmNL (fetchTm pc w) := by
  intro l ⟨tvs, _, e⟩; subst e; rfl

theorem tnl_lab {l : PLabel} (h : PF.loadLikeTvs l = none) : TmNL (.lab l) := by
  intro l' e; simp only [Tm.ok] at e; subst e; exact h

theorem tnl_rdw {rd : BitVec 5} {srcs : List Dsrc} :
    ∀ T ∈ (if rd = 0 then [] else [Tm.lab (LRegW rd.toNat srcs)]), TmNL T := by
  intro T hT
  split at hT
  · cases hT
  · rw [List.mem_singleton] at hT; subst hT; exact tnl_lab rfl

theorem tnl_alu {pc : BitVec 64} {w : BitVec 32} {rd : BitVec 5} {srcs : List Dsrc} :
    ∀ T ∈ aluTm pc w rd srcs, TmNL T := by
  intro T hT
  simp only [aluTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with (rfl | rfl) | hT
  · exact tnl_fetch _ _
  · exact tnl_lab rfl
  · exact tnl_rdw T hT

/-- **NO LOAD-LIKE LABEL** in the step of an `ldFree` instruction (then the tick's). -/
theorem tmI_ldFree (Pr : BitVec 64 → Bool) (pc : BitVec 64) (x : BitVec 5 → BitVec 64) (w : BitVec 32) (la : LAns)
    (sc tick : Bool) {i : instruction} (hi : ldFree i = true) :
    ∀ T ∈ tmI Pr pc x w la sc i ++ tickTm tick, TmNL T := by
  intro T hT
  rcases List.mem_append.1 hT with hT | hT
  · cases i with
    | STORE y =>
      obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := y
      simp only [tmI, stTm, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact tnl_fetch _ _
      · exact tnl_lab rfl
      · exact tnl_lab rfl
    | ITYPE y => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := y; exact tnl_alu T hT
    | SHIFTIOP y => obtain ⟨sh, ⟨rs1⟩, ⟨rd⟩, op⟩ := y; exact tnl_alu T hT
    | RTYPE y => obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := y; exact tnl_alu T hT
    | UTYPE y => obtain ⟨imm, ⟨rd⟩, op⟩ := y; exact tnl_alu T hT
    | ADDIW y => obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩⟩ := y; exact tnl_alu T hT
    | BTYPE y =>
      obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := y
      simp only [tmI, brTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with (rfl | rfl) | hT
      · exact tnl_fetch _ _
      · exact tnl_lab rfl
      · split at hT
        · rw [List.mem_singleton] at hT; subst hT; exact tnl_lab rfl
        · cases hT
    | JAL y =>
      obtain ⟨imm, ⟨rd⟩⟩ := y
      simp only [tmI, jalTm, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact tnl_fetch _ _
      · exact tnl_lab rfl
      · exact tnl_lab rfl
    | FENCE y =>
      obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := y
      simp only [tmI, fenceTm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hT
      rcases hT with (rfl | rfl) | ⟨l, hl, rfl⟩
      · exact tnl_fetch _ _
      · exact tnl_lab rfl
      · obtain ⟨pr, pw, sr, sw, rfl⟩ := fenceLs_fence l hl
        exact tnl_lab rfl
    | FENCE_TSO y =>
      simp only [tmI, fenceTsoTm, tsoLs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact tnl_fetch _ _
      all_goals exact tnl_lab rfl
    | _ => cases hi
  · unfold tickTm at hT
    split at hT
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> exact tnl_lab rfl
    · cases hT

/-- A walk none of whose templates is load-like makes no load-like label. -/
theorem obsL_none_of {ts : List Tm} {Lw : List PLabel} (h : okL ts Lw) (hn : ∀ T ∈ ts, TmNL T) :
    Prog.obsL Lw 0 = none := by
  have e : Lw.filterMap PF.loadLikeTvs = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro l hl
    obtain ⟨T, hT, hTl⟩ := okL_mem h hl
    exact hn T hT l hTl
  simp only [Prog.obsL, e, List.getElem?_nil, Option.map_none]

/-- **THE FIRST LOAD-LIKE ANSWER OF A LOAD'S STEP** is the word of its stream's first answer. -/
theorem obsL_ldTm {pc a : BitVec 64} {w : BitVec 32} {n : Nat} {rs1 rd : BitVec 5} {la : LAns} {ts : List Tm}
    {Lw : List PLabel} (h : okL (ldTm pc a w n rs1 rd la ++ ts) Lw) :
    Prog.obsL Lw 0 = some (wordOf (la 0) n).toNat := by
  simp only [ldTm, List.cons_append, List.nil_append] at h
  rcases Lw with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, L⟩⟩⟩
  · exact (h : False).elim
  · obtain ⟨-, h⟩ := h; exact (h : False).elim
  · obtain ⟨-, -, h⟩ := h; exact (h : False).elim
  · obtain ⟨⟨tvs0, -, e0⟩, e1, ⟨tvs, ha, e2⟩, -⟩ := h
    simp only [Tm.ok] at e1
    subst e0 e1 e2
    rw [obsL_cons0 (l := LIFetch _ _) rfl, obsL_cons0 (l := LCtrl []) rfl]
    have e3 : Prog.obsL (LLoad false false (paZ a) tvs (dsrcOfNum rs1.toNat) :: L) 0 = some (PF.obsOf tvs) := rfl
    exact e3.trans (congrArg some (SailL.obsOf_answers ha))

/-- A zero-extending load whose word is `v` loads `v`. -/
theorem ldVal_u {n : Nat} {b : Nat → BitVec 8} {v : BitVec 64} (h : (wordOf b n).toNat = v.toNat) :
    ldVal false n b = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [ldVal, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, h]
  exact Nat.mod_eq_of_lt v.isLt

/-- The successors of `i` at index `k` all satisfy `p` (none off the code). -/
def succsAll (h n k : Nat) (i : instruction) (p : Nat → Bool) : Bool :=
  match succs h n k i with
  | some ks => ks.all p
  | none => false

/-- The pins of hart `h1` around its first load: from index `k1` on, `(r, v)` too. -/
def pinsO (G : Nat → Pins) (k1 : Nat) (r : BitVec 5) (v : BitVec 64) (k : Nat) : Pins :=
  if k1 ≤ k then (r, v) :: G k else G k

/-- The pin table with hart `h1`'s pins extended, from code index `k1` on, by `(r, v)` (`pinsO`). -/
def pinAt (Gs : Nat → Nat → Pins) (h1 k1 : Nat) (r : BitVec 5) (v : BitVec 64) (h k : Nat) : Pins :=
  if h = h1 then pinsO (Gs h) k1 r v k else Gs h k

/-- **THE LINE CHECK AROUND THE FIRST LOAD** of instruction `i` at index `k < n` of hart `h`, for the first load at
`k1 - 1` into `r` answering `v`: before it, the line check (`G`), no load-like instruction, every successor before
`k1`; the load itself, the line check (`G`: its successor's pins but `(r, v)`) and a zero-extending `LOAD` into
`r ≠ x0`; from `k1` on, the line check at the pins with `(r, v)` (`pinsO`), every successor from `k1` on. -/
def lineO (A : List (Nat × Nat)) (S : List Nat) (G : Nat → Pins) (h n k1 : Nat) (r : BitVec 5) (v : BitVec 64)
    (k : Nat) (i : instruction) : Bool :=
  if k + 1 < k1 then lineS A S G h n k i && ldFree i && succsAll h n k i (· < k1)
  else if k + 1 = k1 then lineS A S G h n k i && ldU r i
  else lineS A S (pinsO G k1 r v) h n k i && succsAll h n k i (k1 ≤ ·)

/-- **THE OUTCOME-PINNED PROGRAM CHECK** (decided by the kernel): `scopeB` at the pin table `pinAt Gs h1 k1 r v`, but
hart `h1`'s lines by `lineO`. -/
def scopeO (Pg : SProg) (Gs : Nat → Nat → Pins) (h1 k1 : Nat) (r : BitVec 5) (v : BitVec 64) : Bool :=
  consistentB (accsAll Pg (pinAt Gs h1 k1 r v)) &&
  (List.range Pg.harts.length).all fun h =>
    (pinAt Gs h1 k1 r v h 0).all (fun p => Pg.gpr h p.1 == p.2) && (basesOf Pg h).all (· < 32) &&
    (List.range (Pg.code h).length).all fun k =>
      match (Pg.code h)[k]? with
      | some i =>
        if h = h1 then
          lineO (accsAll Pg (pinAt Gs h1 k1 r v)) (basesOf Pg h) (Gs h) h (Pg.code h).length k1 r v k i
        else lineS (accsAll Pg (pinAt Gs h1 k1 r v)) (basesOf Pg h) (Gs h) h (Pg.code h).length k i
      | none => false

/-- **THE OUTCOME-PINNED SCOPE COVER** of hart `h`: `covS`'s boundaries at the pins `G k`, in the phase of the side of
`k1` the index `k` lies on. -/
def covO (Pg : SProg) (h : Nat) (G : Nat → Pins) (k1 : Nat) (b : Bool) (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = h ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndOk ix ∧ k < (Pg.code h).length ∧ f .PC = pcAt h k ∧ agree (mPin mt) f ∧ (∀ p ∈ G k, uxaXget f p.1 = p.2) ∧
    b = decide (k1 ≤ k)

/-- **ONE STEP OF THE OUTCOME-PINNED COVER**: from a covered state, the next cycle walks; along a walk that keeps the
first load-like answer `v` (in phase `false`), it walks into the cover in the next phase; every template of every
walk is in scope. -/
theorem covO_step {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    {G : Nat → Pins} {k1 : Nat} {r : BitVec 5} {v : BitVec 64} {A : List (Nat × Nat)} {S : List Nat}
    (hS : ∀ r ∈ S, r < 32) (hbase : ∀ i ∈ Pg.code h, ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ S)
    (hline : ∀ k i, (Pg.code h)[k]? = some i → lineO A S G h (Pg.code h).length k1 r v k i = true)
    {b : Bool} {s : HState} (hs : covO Pg h (pinsO G k1 r v) k1 b s) :
    (∀ tick, (∀ sc la, ∃ res, wkX Pg.txt la sc s.rs ixNone [] (riscvStepP Pr tick) = some res) ∧
      ∀ sc la res, wkX Pg.txt la sc s.rs ixNone [] (riscvStepP Pr tick) = some res → ∀ Lw, okL res.2.1 Lw →
        (b = false → ∀ x, Prog.obsL Lw 0 = some x → x = v.toNat) →
        covO Pg h (pinsO G k1 r v) k1 (b || (Prog.obsL Lw 0).isSome)
          ⟨s.cpu, .pure (), res.2.2.1, none, res.2.2.2.1⟩) ∧
    ∀ tick sc la res, wkX Pg.txt la sc s.rs ixNone [] (riscvStepP Pr tick) = some res →
      ∀ T ∈ res.2.1, TmGood A S T := by
  obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hG, rfl⟩ := hs
  have hki : (Pg.code h)[k]? = some (Pg.code h)[k] := List.getElem?_eq_getElem hk
  obtain ⟨w, he⟩ := Option.isSome_iff_exists.1 (hP.enc h _ (List.getElem_mem hk))
  have hp := SailL.kpreT hP hh hki he hag hpc
  have hl := hline k _ hki
  have hb := hbase _ (List.getElem_mem hk)
  generalize (Pg.code h)[k] = i at he hp hl hb
  -- the line check at the pins of the side of `k1` that `k` lies on
  obtain ⟨Gx, hGx, hlx, hGk⟩ : ∃ Gx : Nat → Pins, Gx k = pinsO G k1 r v k ∧
      lineS A S Gx h (Pg.code h).length k i = true ∧ (Gx = G ∧ k < k1 ∨ Gx = pinsO G k1 r v ∧ k1 ≤ k) := by
    unfold lineO at hl
    split at hl
    · simp only [Bool.and_eq_true] at hl
      exact ⟨G, by rw [pinsO, if_neg (by omega)], hl.1.1, .inl ⟨rfl, by omega⟩⟩
    · split at hl
      · simp only [Bool.and_eq_true] at hl
        exact ⟨G, by rw [pinsO, if_neg (by omega)], hl.1, .inl ⟨rfl, by omega⟩⟩
      · simp only [Bool.and_eq_true] at hl
        exact ⟨pinsO G k1 r v, rfl, hl.1, .inr ⟨rfl, by omega⟩⟩
  simp only [lineS, Bool.and_eq_true] at hlx
  obtain ⟨⟨⟨⟨hsd, hok⟩, hacc⟩, hrd⟩, hsu⟩ := hlx
  rw [hGx] at hok hacc
  have hside := kside_of hG hsd hok
  have K := fun tick la sc => kstepU Pr Pg.txt mt tick la sc f he hp hside
  refine ⟨fun tick => ⟨fun sc la => ?_, fun sc la res e Lw hLw hgood => ?_⟩, fun tick sc la res e => ?_⟩
  · obtain ⟨⟨g, W, wd, la', e, -⟩, -⟩ := K tick la sc
    exact ⟨_, e⟩
  · obtain ⟨⟨g, W, wd, la', e', hpc', hag', hfr⟩, hbnd⟩ := K tick la sc
    rw [e'] at e
    cases e
    cases hks : succs h (Pg.code h).length k i with
    | none => rw [hks] at hsu; cases hsu
    | some ks =>
      rw [hks] at hsu
      rw [hpc] at hpc'
      obtain ⟨k', hk', hpck⟩ := pcI_succ hks (uxaXget f)
      have hall := List.all_eq_true.1 hsu k' hk'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      have hpins : ∀ p ∈ Gx k', uxaXget g p.1 = p.2 := fun p hp' => by
        have hpost := List.contains_iff_mem.1 (List.all_eq_true.1 hall.2 p hp')
        rw [hGx] at hpost
        rw [SailL.uxaXget_frame hfr]
        exact postP_sound hG Pr la sc i p hpost
      refine ⟨c, k', g, _, mt || tick, hc, rfl, hbnd.bndOk, hall.1, by rw [hpc', hpck], hag', ?_⟩
      unfold lineO at hl
      split at hl
      · -- before the first load: no load-like label, a successor before `k1`
        simp only [Bool.and_eq_true] at hl
        obtain ⟨rfl, -⟩ | ⟨-, hk1⟩ := hGk
        · have hk'1 : k' < k1 := by
            have hsa := hl.2
            unfold succsAll at hsa
            rw [hks] at hsa
            exact of_decide_eq_true (List.all_eq_true.1 hsa k' hk')
          have hn : Prog.obsL Lw 0 = none := obsL_none_of hLw (tmI_ldFree Pr _ _ w la sc tick hl.1.2)
          refine ⟨fun p hp' => hpins p (by rw [pinsO, if_neg (by omega)] at hp'; exact hp'), ?_⟩
          rw [hn, decide_eq_false (by omega : ¬ k1 ≤ k), decide_eq_false (by omega : ¬ k1 ≤ k')]
          rfl
        · omega
      · split at hl
        · -- the first load: its answer is `v`, so `(r, v)` holds from `k1` on
          simp only [Bool.and_eq_true] at hl
          obtain ⟨rfl, -⟩ | ⟨-, hk1⟩ := hGk
          · obtain ⟨-, hu⟩ := hl
            cases i with
            | LOAD y =>
              have hs1 : succs h (Pg.code h).length k (.LOAD y) = some [k + 1] := rfl
              rw [hs1] at hks
              cases hks
              obtain rfl := List.mem_singleton.1 hk'
              obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := y
              simp only [ldU, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hu
              obtain ⟨⟨rfl, rfl⟩, hr0⟩ := hu
              have hx := obsL_ldTm hLw
              have hvx := hgood (decide_eq_false (by omega)) _ hx
              refine ⟨fun p hp' => ?_, ?_⟩
              · rw [pinsO, if_pos (by omega)] at hp'
                rcases List.mem_cons.1 hp' with rfl | hp'
                · rw [SailL.uxaXget_frame hfr]
                  simp only [fCI, wrI, Bool.not_true]
                  rw [uxaXget_wrX_self _ _ _ hr0]
                  exact ldVal_u hvx
                · exact hpins p hp'
              · rw [hx, decide_eq_false (by omega : ¬ k1 ≤ k), decide_eq_true (by omega : k1 ≤ k + 1)]
                rfl
            | _ => cases hu
          · omega
        · -- after the first load: a successor from `k1` on
          simp only [Bool.and_eq_true] at hl
          obtain ⟨-, hk1'⟩ | ⟨rfl, hk1⟩ := hGk
          · omega
          · have hk'1 : k1 ≤ k' := by
              have hsa := hl.2
              unfold succsAll at hsa
              rw [hks] at hsa
              exact of_decide_eq_true (List.all_eq_true.1 hsa k' hk')
            refine ⟨hpins, ?_⟩
            rw [decide_eq_true hk1, decide_eq_true hk'1]
  · obtain ⟨⟨g, W, wd, la', e', -⟩, -⟩ := K tick la sc
    rw [e'] at e
    cases e
    exact tmI_good hG hS Pr _ w la sc tick hok hacc hrd hb

/-- **THE OUTCOME-PINNED COVER IS A COVER ALONG THE FIRST LOAD** of hart `h` (first answer `v`), at every reservation
predicate. -/
theorem covO_cover {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    {G : Nat → Pins} {k1 : Nat} {r : BitVec 5} {v : BitVec 64} {A : List (Nat × Nat)} {S : List Nat}
    (hS : ∀ r ∈ S, r < 32) (hbase : ∀ i ∈ Pg.code h, ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ S)
    (hline : ∀ k i, (Pg.code h)[k]? = some i → lineO A S G h (Pg.code h).length k1 r v k i = true) :
    CoverO Pr Pg.txt (· = v.toNat) (covO Pg h (pinsO G k1 r v) k1) :=
  ⟨fun b s hs => by obtain ⟨c, k, f, ix, mt, -, rfl, hb, -⟩ := hs; exact ⟨rfl, rfl, hb⟩,
    fun b s hs => (covO_step hP hh hS hbase hline hs).1⟩

/-- Hart `h`'s start state is covered, in the phase of index `0`. -/
theorem covO_start {Pg : SProg} {h : Nat} {G : Nat → Pins} {k1 : Nat}
    (h0 : (G 0).all (fun p => Pg.gpr h p.1 == p.2) = true) {s : HState} (hs : Pg.start[h]? = some s) :
    covO Pg h G k1 (decide (k1 ≤ 0)) s := by
  obtain ⟨-, c, hc, rfl⟩ := Prog.start_get hs
  refine ⟨c, 0, _, _, false, hc, rfl, .inl bndClean_none, by simp [SProg.code], by rw [Prog.file_pc, hc]; rfl,
    Prog.file_agree _ _, fun p hp => ?_, rfl⟩
  rw [Prog.file_gpr, hc]
  simpa using List.all_eq_true.1 h0 p hp

/-- **THE OUTCOME-PINNED SCOPE** (follow-up 16) at a reservation predicate `Pr`: if the program passes `scopeO` for the
pin table `Gs`, every RVWMO execution of it in which hart `h1`'s first load-like label answered `v` is in scope. -/
theorem inScopeOP_of_scope {Pr : BitVec 64 → Bool} {Pg : SProg} (hP : Pg.wf) (Gs : Nat → Nat → Pins)
    {h1 k1 : Nat} {r : BitVec 5} {v : BitVec 64} (hok : scopeO Pg Gs h1 k1 r v = true) {Ls : List (List PLabel)}
    {g : List EvId} (hE : RvwmoExecP Pr Pg.img Pg.start Ls g) (hv : Prog.obsL (Ls.getD h1 []) 0 = some v.toNat) :
    InScope Pg.img Ls g := by
  simp only [scopeO, Bool.and_eq_true] at hok
  obtain ⟨hA, hH⟩ := hok
  refine inScope_of_lab (A := accsAll Pg (pinAt Gs h1 k1 r v)) (S := basesOf Pg) (consistent_of hA)
    fun h L hL l hl => ?_
  have hlt : h < Pg.start.length := hE.1 ▸ (List.getElem?_eq_some_iff.1 hL).1
  have hs : Pg.start[h]? = some Pg.start[h] := List.getElem?_eq_getElem hlt
  have hh := (Prog.start_get hs).1
  have hc := List.all_eq_true.1 hH h (List.mem_range.2 hh)
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨h0, hS⟩, hlines⟩ := hc
  have hS' : ∀ r ∈ basesOf Pg h, r < 32 := fun r hr => by simpa using List.all_eq_true.1 hS r hr
  have hbase : ∀ i ∈ Pg.code h, ∀ rs1, amoBase i = some rs1 → rs1.toNat ∈ basesOf Pg h := by
    intro i hi rs1 hb
    exact List.mem_map.2 ⟨rs1, List.mem_filterMap.2 ⟨i, hi, hb⟩, rfl⟩
  obtain ⟨⟨q, hr⟩, hf⟩ := hE.2.1 h _ L hs hL
  have hf' : ∀ l ∈ L, fetchOk Pg.txt l := fun l hl => fetchOk_txt (hf l hl)
  rcases mem_nsL hl with hsil | hns
  · cases l <;> first | exact .quiet rfl rfl rfl rfl | cases hsil
  by_cases e : h = h1
  · -- hart `h1`: the outcome-pinned cover
    have hline : ∀ k i, (Pg.code h)[k]? = some i →
        lineO (accsAll Pg (pinAt Gs h1 k1 r v)) (basesOf Pg h) (Gs h) h (Pg.code h).length k1 r v k i = true := by
      intro k i hki
      have hk := (List.getElem?_eq_some_iff.1 hki).1
      have hk' := List.all_eq_true.1 hlines k (List.mem_range.2 hk)
      rw [hki] at hk'
      dsimp only at hk'
      rw [if_pos e] at hk'
      exact hk'
    rw [pinAt, if_pos e] at h0
    have hL' : Ls.getD h [] = L := by rw [List.getD_eq_getElem?_getD, hL, Option.getD_some]
    rw [← e, hL'] at hv
    rcases cover_labelsO (covO_cover (Pr := Pr) hP hh hS' hbase hline) (covO_start h0 hs) hr hf'
      (fun _ x hx => Option.some.inj (hx.symm.trans hv)) l hns with
      rfl | rfl | ⟨b', s', hs', tick, sc, la, res, ew, T, hT, hTl⟩
    · exact .quiet rfl rfl rfl rfl
    · exact .quiet rfl rfl rfl rfl
    · exact (covO_step hP hh hS' hbase hline hs').2 tick sc la res ew T hT l hTl
  · -- another hart: the scope cover
    have hline : ∀ k i, (Pg.code h)[k]? = some i →
        lineS (accsAll Pg (pinAt Gs h1 k1 r v)) (basesOf Pg h) (Gs h) h (Pg.code h).length k i = true := by
      intro k i hki
      have hk := (List.getElem?_eq_some_iff.1 hki).1
      have hk' := List.all_eq_true.1 hlines k (List.mem_range.2 hk)
      rw [hki] at hk'
      dsimp only at hk'
      rw [if_neg e] at hk'
      exact hk'
    rw [pinAt, if_neg e] at h0
    have hC := covS_cover (Pr := Pr) hP hh hS' hbase hline h0
    rcases cover_labels hC.cover (hC.start _ hs) hr hf' l hns with
      rfl | rfl | ⟨s', hs', tick, sc, la, res, ew, T, hT, hTl⟩
    · exact .quiet rfl rfl rfl rfl
    · exact .quiet rfl rfl rfl rfl
    · exact (covS_step hP hh hS' hbase hline hs').2 tick sc la res ew T hT l hTl

end Weak.Prom.Cor
