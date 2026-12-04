/-
Weak/Prom: **THE ROW KIT** (plan of record rev 2, series U, §2 lane D0a "SailLRowKit.lean", §1.7; part 1: no leaves).

What a row's verdict reads off `sail_adequacy_g`'s exports, over ANY run type (`PFRun P D`) and the memory entries
`SailL.memEvS` — ported from the deleted CoreKitQ/CoreKitV/CoreLitH/CoreLitBase/CoreLitMP (U-base `uvsxwtovlovs`),
names kept where the declaration existed:
* §1 prefix patterns `q0`, `q1`, `q3`, `q4` (`q2` is TraceKit's) with `_cases` and `_full` (a "done" pattern is
  complete);
* §2 entry shapes `isLr`, `isSc`, `isAmoLd`, `isAmoSt`, `isExFail` (`isLd`, `isSt` are TraceKit's);
* §3 two-entry patterns `qLW` (load, then a store above its source), `qWR` (store, then a load with no write to its
  byte in between), `qLD` (load, then a store of any data above every byte's source: the LB hart), `qS`, with their
  writer and uniqueness lemmas, `lw_st`/`lw_sc`/`lw_amoSt`, `byteAt_dat`/`byteAt_off`;
* §4 the final memory `PF.lastByte` read back: `lastByte_cases`, `lastByte_eq_of`, `last_order`,
  `lastByte_of_written`;
* §5 VALUE DOMAINS, for the FULL coherence conditions of plan §1.7 (coWR0, coRW1, coRW2, coRR: "the load returned
  0 or 1, and not 0, so 1"): `ByteDom`, `LocDom` (a location of small values), `obsOf_dom`, `stBytes_small`,
  `locDom_of` (a location's domain from its writers);
* §6 read-back from the exports over `memEvS`: `kit_readj`, `src_writer` (any byte of any load-like entry),
  `writer_cases`, `st_msg`, `qLW_out`, `qWR_out`, `obsLoad_dom`;
* §7 the final value of a location (`Prog.memVal` over `PF.lastByte`): `memVal_dom`, `memVal_last`;
* §8 the cores: `lb_core` (LB, ANY non-zero loaded values: lbdd's 1, oota42's 42; the hart side is the byte-`j` view
  fact `ld_ldvj`, SailLView) and `mp_glue` (MP, re-typed from `PFRun LP Unit`/`memEv`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SRow
import Weak.Prom.SailLView

namespace Weak.Prom.PF

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Mach
open PLabel

/-! ## 1. Prefix patterns -/

/-- No memory entry (a hart outside the domain). -/
def q0 : Trace → Prop := fun ev => ev = []

/-- At most one memory entry, with `P0`. -/
def q1 (P0 : PEv → Prop) : Trace → Prop
  | [] => True
  | [e0] => P0 e0
  | _ => False

/-- At most three memory entries. -/
def q3 (P0 : PEv → Prop) (P1 : PEv → PEv → Prop) (P2 : PEv → PEv → PEv → Prop) : Trace → Prop
  | [] => True
  | [e0] => P0 e0
  | [e0, e1] => P0 e0 ∧ P1 e0 e1
  | [e0, e1, e2] => P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2
  | _ => False

/-- At most four memory entries. -/
def q4 (P0 : PEv → Prop) (P1 : PEv → PEv → Prop) (P2 : PEv → PEv → PEv → Prop)
    (P3 : PEv → PEv → PEv → PEv → Prop) : Trace → Prop
  | [] => True
  | [e0] => P0 e0
  | [e0, e1] => P0 e0 ∧ P1 e0 e1
  | [e0, e1, e2] => P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2
  | [e0, e1, e2, e3] => P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2 ∧ P3 e0 e1 e2 e3
  | _ => False

section pat

variable {P0 : PEv → Prop} {P1 : PEv → PEv → Prop} {P2 : PEv → PEv → PEv → Prop}
  {P3 : PEv → PEv → PEv → PEv → Prop} {ev : Trace}

theorem q1_cases (h : q1 P0 ev) : ev = [] ∨ ∃ e0, ev = [e0] ∧ P0 e0 := by
  match ev, h with
  | [], _ => exact .inl rfl
  | [e0], h => exact .inr ⟨e0, rfl, h⟩

theorem q3_cases (h : q3 P0 P1 P2 ev) :
    ev = [] ∨ (∃ e0, ev = [e0] ∧ P0 e0) ∨ (∃ e0 e1, ev = [e0, e1] ∧ P0 e0 ∧ P1 e0 e1) ∨
      ∃ e0 e1 e2, ev = [e0, e1, e2] ∧ P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2 := by
  match ev, h with
  | [], _ => exact .inl rfl
  | [e0], h => exact .inr (.inl ⟨e0, rfl, h⟩)
  | [e0, e1], h => exact .inr (.inr (.inl ⟨e0, e1, rfl, h⟩))
  | [e0, e1, e2], h => exact .inr (.inr (.inr ⟨e0, e1, e2, rfl, h⟩))

theorem q4_cases (h : q4 P0 P1 P2 P3 ev) :
    ev = [] ∨ (∃ e0, ev = [e0] ∧ P0 e0) ∨ (∃ e0 e1, ev = [e0, e1] ∧ P0 e0 ∧ P1 e0 e1) ∨
      (∃ e0 e1 e2, ev = [e0, e1, e2] ∧ P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2) ∨
      ∃ e0 e1 e2 e3, ev = [e0, e1, e2, e3] ∧ P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2 ∧ P3 e0 e1 e2 e3 := by
  match ev, h with
  | [], _ => exact .inl rfl
  | [e0], h => exact .inr (.inl ⟨e0, rfl, h⟩)
  | [e0, e1], h => exact .inr (.inr (.inl ⟨e0, e1, rfl, h⟩))
  | [e0, e1, e2], h => exact .inr (.inr (.inr (.inl ⟨e0, e1, e2, rfl, h⟩)))
  | [e0, e1, e2, e3], h => exact .inr (.inr (.inr (.inr ⟨e0, e1, e2, e3, rfl, h⟩)))

/-! "Done" (`Prog.doneL`, `Prog.doneL_trace`): a pattern with its full count of entries is complete. -/

theorem q1_full (h : q1 P0 ev) (hl : 1 ≤ ev.length) : ∃ e0, ev = [e0] ∧ P0 e0 := by
  rcases q1_cases h with rfl | h
  · simp at hl
  · exact h

theorem q2_full (h : q2 P0 P1 ev) (hl : 2 ≤ ev.length) : ∃ e0 e1, ev = [e0, e1] ∧ P0 e0 ∧ P1 e0 e1 := by
  rcases q2_cases h with rfl | ⟨_, rfl, _⟩ | h
  · simp at hl
  · simp at hl
  · exact h

theorem q3_full (h : q3 P0 P1 P2 ev) (hl : 3 ≤ ev.length) :
    ∃ e0 e1 e2, ev = [e0, e1, e2] ∧ P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2 := by
  rcases q3_cases h with rfl | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | h
  · simp at hl
  · simp at hl
  · simp at hl
  · exact h

theorem q4_full (h : q4 P0 P1 P2 P3 ev) (hl : 4 ≤ ev.length) :
    ∃ e0 e1 e2 e3, ev = [e0, e1, e2, e3] ∧ P0 e0 ∧ P1 e0 e1 ∧ P2 e0 e1 e2 ∧ P3 e0 e1 e2 e3 := by
  rcases q4_cases h with rfl | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | h
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · exact h

/-- A hart with the empty memory trace fulfils nothing. -/
theorem q0_writer {e : PEv} (hQ : q0 ev) (he : e ∈ ev) : False := by
  rw [show ev = [] from hQ] at he; cases he

end pat

/-! ## 2. Entry shapes -/

/-- An `n`-byte LR at `a` (`aq`, `rl` its annotations) with address sources `asrc`. -/
def isLr (aq rl : Bool) (a : Int) (n : Nat) (asrc : List Dsrc) (e : PEv) : Prop :=
  ∃ tvs, e = (LExLoad aq rl a tvs asrc, none) ∧ tvs.length = n

/-- A successful SC of `d` at `a`. -/
def isSc (aq rl : Bool) (a : Int) (d : List (BitVec 8)) (asrc vsrc : List Dsrc) (e : PEv) : Prop :=
  ∃ t, 0 < t ∧ e = (LExStore aq rl a d asrc vsrc, some t)

/-- The read half of an `n`-byte AMO at `a`. -/
def isAmoLd (aq : Bool) (a : Int) (n : Nat) (asrc : List Dsrc) (e : PEv) : Prop :=
  ∃ tvs, e = (LAmoLd aq a tvs asrc, none) ∧ tvs.length = n

/-- The write half of an AMO, writing `d` at `a`. -/
def isAmoSt (rl : Bool) (a : Int) (d : List (BitVec 8)) (asrc vsrc : List Dsrc) (e : PEv) : Prop :=
  ∃ t, 0 < t ∧ e = (LAmoSt rl a d asrc vsrc, some t)

/-- A failed (or ended) SC: the memory entry `LExFail` (a memory label once `SailL.isMemL` has it, plan §1.6). -/
def isExFail (e : PEv) : Prop := e = (LExFail, none)

theorem isLr_cons {aq rl : Bool} {a : Int} {n : Nat} {asrc : List Dsrc} {e : PEv} (h : isLr aq rl a n asrc e)
    (hn : 0 < n) : ∃ t v r, e = (LExLoad aq rl a ((t, v) :: r) asrc, none) ∧ r.length + 1 = n := by
  obtain ⟨tvs, rfl, hl⟩ := h
  obtain ⟨t, v, r, rfl⟩ := tvs_cons hl hn
  exact ⟨t, v, r, rfl, by simpa using hl⟩

theorem isAmoLd_cons {aq : Bool} {a : Int} {n : Nat} {asrc : List Dsrc} {e : PEv} (h : isAmoLd aq a n asrc e)
    (hn : 0 < n) : ∃ t v r, e = (LAmoLd aq a ((t, v) :: r) asrc, none) ∧ r.length + 1 = n := by
  obtain ⟨tvs, rfl, hl⟩ := h
  obtain ⟨t, v, r, rfl⟩ := tvs_cons hl hn
  exact ⟨t, v, r, rfl, by simpa using hl⟩

/-- A store label's write. -/
theorem lw_st {aq rl : Bool} {a : Int} {d : List (BitVec 8)} {as0 vs0 : List Dsrc} {pa : Int}
    {data : List (BitVec 8)} (h : labelWrite (LStore aq rl a d as0 vs0) = some (pa, data)) : pa = a ∧ data = d := by
  simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- A successful SC's write. -/
theorem lw_sc {aq rl : Bool} {a : Int} {d : List (BitVec 8)} {as0 vs0 : List Dsrc} {pa : Int}
    {data : List (BitVec 8)} (h : labelWrite (LExStore aq rl a d as0 vs0) = some (pa, data)) : pa = a ∧ data = d := by
  simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- An AMO write half's write. -/
theorem lw_amoSt {rl : Bool} {a : Int} {d : List (BitVec 8)} {as0 vs0 : List Dsrc} {pa : Int}
    {data : List (BitVec 8)} (h : labelWrite (LAmoSt rl a d as0 vs0) = some (pa, data)) : pa = a ∧ data = d := by
  simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- The byte a message writes at an offset from its base. -/
theorem byteAt_dat {m : PMsg} {a : Int} (hpa : m.pa = a) (k : Nat) : m.byteAt (a + k) = m.data[k]? := by
  rw [byteAt_eq, hpa, if_pos (show a ≤ a + (k : Int) by omega)]
  congr 1; omega

/-- A message writes nothing outside `[base, base + |data|)`. -/
theorem byteAt_off {m : PMsg} {a x : Int} (hpa : m.pa = a) (h : x < a ∨ a + m.data.length ≤ x) :
    m.byteAt x = none := by
  rw [byteAt_eq, hpa]
  split
  · exact List.getElem?_eq_none (by omega)
  · rfl

/-! ## 3. Two-entry patterns (CoreLitH, over the Sail logic's guard `noCmo M →` on the load facts) -/

/-- A load, then a store above the load's byte-0 source (no CMO ⇒). -/
def qLW (M : List PMsg) (a0 a1 : Int) (n : Nat) (d1 : List (BitVec 8)) (as0 as1 vs1 : List Dsrc) : Trace → Prop :=
  q2 (isLd a0 n as0) (fun e0 e1 => isSt a1 d1 as1 vs1 e1 ∧ (noCmo M → src0 e0 < tsOf e1))

/-- A load, then a store of ANY `n` bytes above EVERY byte's source of the load (no CMO ⇒): the LB hart (the
byte-`j` view fact `SailL.ld_ldvj` puts every source below the load-result view the store's data depends on). -/
def qLD (M : List PMsg) (a0 a1 : Int) (n : Nat) (as0 as1 vs1 : List Dsrc) : Trace → Prop :=
  q2 (isLd a0 n as0) (fun e0 e1 => ∃ d, d.length = n ∧ isSt a1 d as1 vs1 e1 ∧
    (noCmo M → ∀ p ∈ tvsOf e0, p.1 < tsOf e1))

/-- A store, then a load with no write to its byte between its byte-0 source and the store (no CMO ⇒). -/
def qWR (M : List PMsg) (a0 a1 : Int) (n : Nat) (d0 : List (BitVec 8)) (as0 vs0 as1 : List Dsrc) : Trace → Prop :=
  q2 (isSt a0 d0 as0 vs0) (fun e0 e1 => isLd a1 n as1 e1 ∧ (noCmo M → ¬ writesIn M a1 (src0 e1) (tsOf e0)))

/-- One plain store. -/
def qS (a0 : Int) (d0 : List (BitVec 8)) (as0 vs0 : List Dsrc) : Trace → Prop := q1 (isSt a0 d0 as0 vs0)

section writers

variable {M : List PMsg} {a0 a1 : Int} {n : Nat} {d0 d1 : List (BitVec 8)} {as0 vs0 as1 vs1 : List Dsrc}
  {ev : Trace} {e : PEv} {t : Nat}

/-- A load-then-store hart's timestamped entry is its store, above its load's byte-0 source (no CMO ⇒). -/
theorem qLW_writer (hQ : qLW M a0 a1 n d1 as0 as1 vs1 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    e = (LStore false false a1 d1 as1 vs1, some t) ∧ ∃ e0 ∈ ev, isLd a0 n as0 e0 ∧ (noCmo M → src0 e0 < t) := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, hP0, ⟨⟨t1, _, rfl⟩, hlt⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨_, rfl, _⟩ := hP0; cases ht
    · cases ht; exact ⟨rfl, e0, by simp, hP0, hlt⟩

/-- An LB hart's timestamped entry is its store (of `n` bytes). -/
theorem qLD_writer (hQ : qLD M a0 a1 n as0 as1 vs1 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    ∃ d, d.length = n ∧ e = (LStore false false a1 d as1 vs1, some t) := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨d, hd, ⟨t1, _, rfl⟩, _⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases ht
    · cases ht; exact ⟨d, hd, rfl⟩

/-- A store-then-load hart's timestamped entry is its store. -/
theorem qWR_writer (hQ : qWR M a0 a1 n d0 as0 vs0 as1 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    e = (LStore false false a0 d0 as0 vs0, some t) := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨t0, _, rfl⟩⟩ | ⟨e0, e1, rfl, ⟨t0, _, rfl⟩, ⟨_, rfl, _⟩, _⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases ht; rfl
    · cases ht

/-- A one-store hart's timestamped entry is its store. -/
theorem qS_writer (hQ : qS a0 d0 as0 vs0 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    e = (LStore false false a0 d0 as0 vs0, some t) := by
  rcases q1_cases hQ with rfl | ⟨e0, rfl, ⟨t0, _, rfl⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht; rfl

/-- Two stores to different addresses: the first store's entry is unique. -/
theorem qWW_first (hQ : qWW a0 a1 d0 d1 as0 vs0 as1 vs1 ev) (hne : a0 ≠ a1) {ta tb : Nat}
    (h1 : (LStore false false a0 d0 as0 vs0, some ta) ∈ ev) (h2 : (LStore false false a0 d0 as0 vs0, some tb) ∈ ev) :
    ta = tb := by
  have hlab : ∀ t1 t2 : Nat,
      ((LStore false false a0 d0 as0 vs0, some t1) : PEv) ≠ (LStore false false a1 d1 as1 vs1, some t2) := by
    intro t1 t2 he
    have := congrArg (fun e : PEv => labelWrite e.1) he
    simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at this
    exact hne this.1
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨t0, _, rfl⟩⟩ | ⟨e0, e1, rfl, ⟨t0, _, rfl⟩, ⟨⟨t1, _, rfl⟩, _⟩⟩
  · cases h1
  · rw [List.mem_singleton] at h1 h2; cases h1; cases h2; rfl
  · rcases List.mem_cons.1 h1 with h1 | h1
    · rcases List.mem_cons.1 h2 with h2 | h2
      · cases h1; cases h2; rfl
      · rw [List.mem_singleton] at h2; exact absurd h2 (hlab _ _)
    · rw [List.mem_singleton] at h1; exact absurd h1 (hlab _ _)

/-- Two stores with different labels: every timestamped entry is at or below the second store's. -/
theorem qWW_ts_le (hQ : qWW a0 a1 d0 d1 as0 vs0 as1 vs1 ev)
    (hne : LStore false false a0 d0 as0 vs0 ≠ LStore false false a1 d1 as1 vs1) {t1 : Nat}
    (h1 : (LStore false false a1 d1 as1 vs1, some t1) ∈ ev) (he : e ∈ ev) (ht : e.2 = some t) : t ≤ t1 := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨t0, _, rfl⟩⟩ | ⟨e0, e1, rfl, ⟨t0, _, rfl⟩, ⟨⟨t2, _, rfl⟩, hlt⟩⟩
  · cases h1
  · rw [List.mem_singleton] at h1; cases h1; exact absurd rfl hne
  · rcases List.mem_cons.1 h1 with h1 | h1
    · cases h1; exact absurd rfl hne
    · rw [List.mem_singleton] at h1; cases h1
      simp only [tsOf, Option.getD_some] at hlt
      rcases List.mem_cons.1 he with rfl | he
      · cases ht; omega
      · rw [List.mem_singleton] at he; subst he; cases ht; omega

/-- A store-then-load hart has one store: its timestamp is unique. -/
theorem qWR_st_uniq (hQ : qWR M a0 a1 n d0 as0 vs0 as1 ev) (he : e ∈ ev) (ht : e.2 = some t) {e' : PEv}
    {t' : Nat} (he' : e' ∈ ev) (ht' : e'.2 = some t') : t = t' := by
  rw [qWR_writer hQ he ht] at he
  rw [qWR_writer hQ he' ht'] at he'
  rcases q2_cases hQ with rfl | ⟨e0, rfl, _⟩ | ⟨e0, e1, rfl, _, ⟨_, rfl, _⟩, _⟩
  · cases he
  · rw [List.mem_singleton] at he he'; rw [← he] at he'; cases he'; rfl
  · rcases List.mem_cons.1 he with he | he
    · rcases List.mem_cons.1 he' with he' | he'
      · rw [← he] at he'; cases he'; rfl
      · rw [List.mem_singleton] at he'; cases he'
    · rw [List.mem_singleton] at he; cases he

/-- A one-store hart: its timestamp is unique. -/
theorem qS_uniq (hQ : qS a0 d0 as0 vs0 ev) (he : e ∈ ev) (ht : e.2 = some t) {e' : PEv} {t' : Nat}
    (he' : e' ∈ ev) (ht' : e'.2 = some t') : t = t' := by
  rcases q1_cases hQ with rfl | ⟨e0, rfl, _⟩
  · cases he
  · rw [List.mem_singleton] at he he'; subst he he'; rw [ht] at ht'; cases ht'; rfl

end writers

/-! ## 4. The final memory: `PF.lastByte` read back (CoreKitV §6) -/

theorem lastByte_lt (img : Image) (M : List PMsg) (a : Int) : lastByte img M a < 256 := by
  unfold lastByte
  split
  · next m _ =>
    cases hb : m.byteAt a with
    | none => simp
    | some b => simp only [Option.map_some, Option.getD_some]; exact b.isLt
  · cases hi : img a with
    | none => simp
    | some b => simp only [Option.map_some, Option.getD_some]; exact b.isLt

theorem getLast?_filter_spec {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), (l.filter p).getLast? = some x →
    ∃ k : Nat, l[k]? = some x ∧ p x = true ∧ ∀ (k' : Nat) (y : α), k < k' → l[k']? = some y → p y = false
  | [], x, h => by simp at h
  | a :: l, x, h => by
    by_cases hf : (l.filter p).getLast? = none
    · have hno : ∀ (k' : Nat) (y : α), l[k']? = some y → p y = false := by
        intro k' y hy
        rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hf
        have := hf y (List.mem_of_getElem? hy); simpa using this
      rw [List.filter_cons] at h
      split at h
      · next hpa =>
        rw [List.getLast?_cons, hf] at h
        simp only [Option.getD_none, Option.some.injEq] at h
        subst h
        refine ⟨0, rfl, hpa, fun k' y hk hy => ?_⟩
        obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        exact hno k'' y (by simpa using hy)
      · rw [hf] at h; cases h
    · obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hf
      have hx : x' = x := by
        rw [List.filter_cons] at h
        split at h
        · rw [List.getLast?_cons, hx'] at h; simpa using h
        · rw [hx'] at h; simpa using h
      subst hx
      obtain ⟨k, hk, hp, hlast⟩ := getLast?_filter_spec p l x' hx'
      exact ⟨k + 1, by simpa using hk, hp, fun k' y hk' hy => by
        obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        exact hlast k'' y (by omega) (by simpa using hy)⟩

/-- **The final byte is the last writer's**, or the image's when no message writes the byte. -/
theorem lastByte_cases (img : Image) (M : List PMsg) (a : Int) :
    (∃ (k : Nat) (m : PMsg), M[k]? = some m ∧ (m.byteAt a).isSome = true ∧
      lastByte img M a = ((m.byteAt a).map BitVec.toNat).getD 0 ∧
      ∀ (k' : Nat) (m' : PMsg), k < k' → M[k']? = some m' → (m'.byteAt a).isSome = false) ∨
    ((∀ (k : Nat) (m : PMsg), M[k]? = some m → (m.byteAt a).isSome = false) ∧
      lastByte img M a = ((img a).map BitVec.toNat).getD 0) := by
  cases hl : (M.filter (fun m => (m.byteAt a).isSome)).getLast? with
  | some m =>
    obtain ⟨k, hk, hp, hlast⟩ := getLast?_filter_spec _ M m hl
    refine .inl ⟨k, m, hk, hp, ?_, hlast⟩
    unfold lastByte; rw [hl]
  | none =>
    refine .inr ⟨fun k m hm => ?_, by unfold lastByte; rw [hl]⟩
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hl
    simpa using hl m (List.mem_of_getElem? hm)

/-- The final byte is that of the last message writing it. -/
theorem lastByte_eq_of {img : Image} {M : List PMsg} {a : Int} {j : Nat} {m : PMsg} (hm : M[j]? = some m)
    (hb : (m.byteAt a).isSome = true)
    (hlast : ∀ (k : Nat) (m' : PMsg), j < k → M[k]? = some m' → (m'.byteAt a).isSome = false) :
    lastByte img M a = ((m.byteAt a).map BitVec.toNat).getD 0 := by
  rcases lastByte_cases img M a with ⟨k, m', hk, hs, hlb, hl'⟩ | ⟨hno, _⟩
  · rcases Nat.lt_trichotomy k j with h | h | h
    · have := hl' j m h hm; rw [this] at hb; cases hb
    · subst h; rw [hm] at hk; cases hk; exact hlb
    · have := hlast k m' h hk; rw [this] at hs; cases hs
  · have := hno j m hm; rw [this] at hb; cases hb

/-- A byte some message writes: its final value is some message's byte there. -/
theorem lastByte_of_written {img : Image} {M : List PMsg} {a : Int} {j : Nat} {m : PMsg} (hm : M[j]? = some m)
    (hb : (m.byteAt a).isSome = true) :
    ∃ (k : Nat) (m' : PMsg) (b : BitVec 8), M[k]? = some m' ∧ m'.byteAt a = some b ∧ lastByte img M a = b.toNat := by
  rcases lastByte_cases img M a with ⟨k, m', hk, hs, hlb, _⟩ | ⟨hno, _⟩
  · obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨k, m', b, hk, hb', by rw [hlb, hb']; rfl⟩
  · have := hno j m hm; rw [this] at hb; cases hb

/-- **THE LAST WRITER OUTRUNS THE OTHERS**: if the final byte at `a` is `v` (not the image's), and `j` is the only
message holding `v` there, every other message writing `a` is below `j`. -/
theorem last_order {img : Image} {M : List PMsg} {a : Int} {v : Nat} (hl : lastByte img M a = v)
    (hv : ((img a).map BitVec.toNat).getD 0 ≠ v) {i j : Nat} {mi : PMsg} (hmi : M[i]? = some mi)
    (hci : (mi.byteAt a).isSome = true) (hvi : ((mi.byteAt a).map BitVec.toNat).getD 0 ≠ v)
    (huniq : ∀ (k : Nat) (m : PMsg), M[k]? = some m → (m.byteAt a).isSome = true →
      ((m.byteAt a).map BitVec.toNat).getD 0 = v → k = j) : i < j := by
  rcases lastByte_cases img M a with ⟨k, m, hk, hs, hlb, hlast⟩ | ⟨_, hlb⟩
  · have hkj := huniq k m hk hs (by rw [← hlb, hl])
    subst hkj
    rcases Nat.lt_trichotomy i k with h | h | h
    · exact h
    · subst h; rw [hmi] at hk; cases hk; exact absurd (by rw [← hlb, hl]) hvi
    · have := hlast i mi h hmi; rw [this] at hci; cases hci
  · exact absurd (by rw [← hlb, hl]) hv

/-! ## 5. Value domains -/

/-- **A BYTE DOMAIN**: `S` holds of every byte the memory can answer at `x` — the image's and every message's. -/
def ByteDom (img : Image) (M : List PMsg) (x : Int) (S : BitVec 8 → Prop) : Prop :=
  (∀ b, img x = some b → S b) ∧ ∀ (k : Nat) (m : PMsg) (b : BitVec 8), M[k]? = some m → m.byteAt x = some b → S b

/-- **A SMALL-VALUE LOCATION**: at the `n` bytes from `a`, every byte the memory can answer is byte 0 of a value of
`V` (at `a`) or 0 (above `a`): every value read or left there is a value of `V`, below 256. -/
def LocDom (img : Image) (M : List PMsg) (a : Int) (n : Nat) (V : Nat → Prop) : Prop :=
  ByteDom img M a (fun b => V b.toNat) ∧ ∀ j : Nat, 0 < j → j < n → ByteDom img M (a + j) (· = 0)

theorem memByte_dom {img : Image} {M : List PMsg} {x : Int} {S : BitVec 8 → Prop} {t : Nat} {v : BitVec 8}
    (hD : ByteDom img M x S) (h : memByte img M t x = some v) : S v := by
  cases t with
  | zero => exact hD.1 v h
  | succ k => obtain ⟨m, hm, hb⟩ := memByte_succ h; exact hD.2 k m v hm hb

theorem lastByte_dom {img : Image} {M : List PMsg} {x : Int} {S : BitVec 8 → Prop} (hD : ByteDom img M x S)
    (himg : (img x).isSome = true) : ∃ b, S b ∧ lastByte img M x = b.toNat := by
  rcases lastByte_cases img M x with ⟨k, m, hk, hs, hlb, _⟩ | ⟨_, hlb⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨b, hD.2 k m b hk hb, by rw [hlb, hb]; rfl⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 himg
    exact ⟨b, hD.1 b hb, by rw [hlb, hb]; rfl⟩

/-- A value whose bytes above byte 0 are 0 is its byte 0. -/
theorem obsOf_low {tv : Nat × BitVec 8} {r : List (Nat × BitVec 8)} (h : ∀ x ∈ r, x.2 = 0) :
    obsOf (tv :: r) = tv.2.toNat := by
  simp only [obsOf, List.map_cons, leVal_cons]
  rw [leVal_eq_zero _ (fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; simp [h x hx])]
  omega

/-- **A load of a small-value location returns a value of `V`.** -/
theorem obsOf_dom {img : Image} {M : List PMsg} {a : Int} {n : Nat} {V : Nat → Prop} {tvs : List (Nat × BitVec 8)}
    (hD : LocDom img M a n V) (hrd : bytesAll (fun x t v => memByte img M t x = some v) a tvs)
    (hl : tvs.length = n) (hn : 0 < n) : V (obsOf tvs) := by
  obtain ⟨t0, b0, r, rfl⟩ := tvs_cons hl hn
  rw [obsOf_low (fun x hx => ?_)]
  · exact memByte_dom hD.1 hrd.1
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have := SailS0.bytesAll_get hrd (j + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    exact memByte_dom (S := (· = 0)) (hD.2 (j + 1) (by omega) (by simp at hl; omega)) this

/-- The low bytes of a store of a value below 256: byte 0 is the value, the others 0. -/
theorem stBytes_small {v : Nat} (hv : v < 256) {n j : Nat} (hj : j < n) :
    (SailK.stBytes n (BitVec.ofNat 64 v))[j]? = some (if j = 0 then BitVec.ofNat 8 v else 0) := by
  simp only [SailK.stBytes, Weak.WeakInterpProj.wbytes, List.getElem?_map, List.getElem?_range' hj,
    Option.map_some, Nat.zero_add, Nat.one_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]
  split
  · subst_vars; simp [Nat.mod_eq_of_lt hv]
  · have h2 : 2 ^ 8 ≤ 2 ^ (8 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]; rfl

/-- **A small-value location from its writers**: the image holds the small value `v0 ∈ V` there, and every message
writing a byte of it is a store at its base of the `n` low bytes of a small value of `V` (as the row's patterns pin
them, `writer_cases`). -/
theorem toNat_ofNat8 {v : Nat} (hv : v < 256) : (BitVec.ofNat 8 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; omega

theorem locDom_of {img : Image} {M : List PMsg} {a : Int} {n : Nat} {V : Nat → Prop} {v0 : Nat}
    (himg : ∀ j : Nat, j < n → img (a + j) = some (if j = 0 then BitVec.ofNat 8 v0 else 0)) (hv0 : V v0)
    (hv0' : v0 < 256)
    (hM : ∀ (k : Nat) (m : PMsg) (j : Nat), M[k]? = some m → j < n → (m.byteAt (a + j)).isSome = true →
      m.pa = a ∧ ∃ v, V v ∧ v < 256 ∧ m.data = SailK.stBytes n (BitVec.ofNat 64 v)) (hn : 0 < n) :
    LocDom img M a n V := by
  have key : ∀ j : Nat, j < n → ByteDom img M (a + j) (fun b => ∃ v, V v ∧ v < 256 ∧
      b = if j = 0 then BitVec.ofNat 8 v else 0) := by
    intro j hj
    refine ⟨fun b hb => ⟨v0, hv0, hv0', by rw [himg j hj] at hb; exact (Option.some.inj hb).symm⟩,
      fun k m b hm hb => ?_⟩
    obtain ⟨hpa, v, hv, hv', hd⟩ := hM k m j hm hj (by rw [hb]; rfl)
    rw [byteAt_dat hpa, hd, stBytes_small hv' hj] at hb
    exact ⟨v, hv, hv', (Option.some.inj hb).symm⟩
  refine ⟨?_, fun j hj0 hjn => ?_⟩
  · obtain ⟨k1, k2⟩ := key 0 hn
    rw [show a + ((0 : Nat) : Int) = a by omega] at k1 k2
    have fin : ∀ b, (∃ v, V v ∧ v < 256 ∧ b = if 0 = 0 then BitVec.ofNat 8 v else 0) → V b.toNat := by
      rintro b ⟨v, hv, hv', hbv⟩
      rw [if_pos rfl] at hbv; subst hbv
      rwa [toNat_ofNat8 hv']
    exact ⟨fun b hb => fin b (k1 b hb), fun k m b hm hb => fin b (k2 k m b hm hb)⟩
  · obtain ⟨k1, k2⟩ := key j hjn
    have hj : j ≠ 0 := by omega
    have fin : ∀ b, (∃ v, V v ∧ v < 256 ∧ b = if j = 0 then BitVec.ofNat 8 v else 0) → b = 0 := by
      rintro b ⟨_, _, _, hbv⟩
      rwa [if_neg hj] at hbv
    exact ⟨fun b hb => fin b (k1 b hb), fun k m b hm hb => fin b (k2 k m b hm hb)⟩

end Weak.Prom.PF

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom
open Weak.Prom.PF (Trace PEv PFRun PFRun.trace PFRun.traceWf PFRun.obsLoad PFRun.fulfils exU tidAt noCmo loadsOf
  obsOf loadLikeTvs kit_read kit_read0 src_of_val src0 tsOf isLd isSt isLd_cons obsOf_b0 q2_cases qWW qRR qLW qLD
  qWR qWW_writer qRR_nots qLD_writer mp_core write_msg byteAt_dat lastByte lastByte_eq_of LocDom ByteDom
  lastByte_dom obsOf_dom)
open Weak.Prom.Prog (memVal memVal_low memVal_of_bytes)
open PLabel

/-! ## 6. Read-back from the exports, over `memEvS` -/

section readback

variable {P D : Type} {run : PFRun P D} {M : List PMsg}

/-- Byte `j` of a load-like (or fetch) entry is the memory's (A0 (v)). -/
theorem kit_readj (hwf : run.traceWf M) {h : Nat} {e : PEv} (he : e ∈ run.trace h) {a : Int}
    {tvs : List (Nat × BitVec 8)} (hr : labelReads e.1 = some (a, tvs)) (j : Nat) (hj : j < tvs.length) :
    memByte run.cfg.pcImg M (tvs[j]).1 (a + j) = some (tvs[j]).2 :=
  SailS0.bytesAll_get (kit_read hwf he hr) j hj

/-- **THE WRITER OF A READ BYTE** (any byte `j` of any load-like entry): a byte that differs from the image's was
written by some hart's memory entry, fulfilled at the byte's source timestamp. -/
theorem src_writer (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) {h : Nat} {e : PEv} (he : e ∈ memEvS (run.trace h)) {a : Int}
    {tvs : List (Nat × BitVec 8)} (hr : labelReads e.1 = some (a, tvs)) {j : Nat} (hj : j < tvs.length)
    {b : BitVec 8} (hi : run.cfg.pcImg (a + j) = some b) (hne : (tvs[j]).2 ≠ b) :
    ∃ h', ∃ e' ∈ memEvS (run.trace h'), ∃ m : PMsg, e'.2 = some (tvs[j]).1 ∧
      labelWrite e'.1 = some (m.pa, m.data) ∧ m.byteAt (a + j) = some (tvs[j]).2 := by
  obtain ⟨k, m, hk, hm, hbm⟩ := src_of_val (kit_readj hwf (mem_of_memEvS he) hr j hj) hi hne
  obtain ⟨h', e', he', het, hlw⟩ := writerS hpart hwf hm
  exact ⟨h', e', he', m, by rw [het, hk], hlw, hbm⟩

/-- **THE WRITER OF A MESSAGE** among the harts `< n` (the others have no memory entry). -/
theorem writer_cases (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) (n : Nat) (hout : ∀ h, n ≤ h → memEvS (run.trace h) = []) {k : Nat} {m : PMsg}
    (hm : M[k]? = some m) :
    ∃ h, h < n ∧ ∃ e ∈ memEvS (run.trace h), e.2 = some (k + 1) ∧ labelWrite e.1 = some (m.pa, m.data) := by
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  by_cases hh : h < n
  · exact ⟨h, hh, e, he, het, hlw⟩
  · rw [hout h (by omega)] at he; cases he

/-- The message a store entry wrote (A0 (v)). -/
theorem st_msg (hwf : run.traceWf M) {h : Nat} {a : Int} {d : List (BitVec 8)} {as0 vs0 : List Dsrc} {t : Nat}
    (he : (LStore false false a d as0 vs0, some t) ∈ memEvS (run.trace h)) :
    ∃ m, M[t - 1]? = some m ∧ m.pa = a ∧ m.data = d := write_msg hwf (mem_of_memEvS he) rfl rfl

/-- A load-then-store hart's load answer (byte 0), and its store above the load's source (no CMO ⇒). -/
theorem qLW_out (hwf : run.traceWf M) {h : Nat} {a0 a1 : Int} {n : Nat} {d1 : List (BitVec 8)}
    {as0 as1 vs1 : List Dsrc} {v0 : Nat} (hn : 0 < n) (hQ : qLW M a0 a1 n d1 as0 as1 vs1 (memEvS (run.trace h)))
    (ho0 : run.obsLoad h 0 = some v0) :
    ∃ s0 b0, memByte run.cfg.pcImg M s0 a0 = some b0 ∧ b0.toNat = v0 % 256 ∧
      ∀ t, (LStore false false a1 d1 as1 vs1, some t) ∈ memEvS (run.trace h) → noCmo M → s0 < t := by
  rw [obsLoad_memEvS] at ho0
  rcases q2_cases hQ with hev | ⟨e0, hev, hP0⟩ | ⟨e0, e1, hev, hP0, ⟨⟨t1, _, rfl⟩, hord⟩⟩
  · rw [hev] at ho0; simp [loadsOf] at ho0
  · obtain ⟨t0, b0, r0, rfl, _⟩ := isLd_cons hP0 hn
    have hm0 := mem_of_memEvS (τ := run.trace h)
      (e := (LLoad false false a0 ((t0, b0) :: r0) as0, (none : Option Nat))) (by rw [hev]; simp)
    rw [hev] at ho0
    simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq] at ho0
    refine ⟨t0, b0, kit_read0 hwf hm0 rfl, obsOf_b0 ho0, fun t ht => ?_⟩
    rw [hev, List.mem_singleton] at ht; cases ht
  · obtain ⟨t0, b0, r0, rfl, _⟩ := isLd_cons hP0 hn
    have hm0 := mem_of_memEvS (τ := run.trace h)
      (e := (LLoad false false a0 ((t0, b0) :: r0) as0, (none : Option Nat))) (by rw [hev]; simp)
    rw [hev] at ho0
    simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq] at ho0
    refine ⟨t0, b0, kit_read0 hwf hm0 rfl, obsOf_b0 ho0, fun t ht hnc => ?_⟩
    rw [hev] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · cases h2; exact hord hnc

/-- A store-then-load hart's load answer (byte 0), with its store and the no-write window (no CMO ⇒). -/
theorem qWR_out (hwf : run.traceWf M) {h : Nat} {a0 a1 : Int} {n : Nat} {d0 : List (BitVec 8)}
    {as0 vs0 as1 : List Dsrc} {v1 : Nat} (hn : 0 < n) (hQ : qWR M a0 a1 n d0 as0 vs0 as1 (memEvS (run.trace h)))
    (ho : run.obsLoad h 0 = some v1) :
    ∃ s1 b1 t0, memByte run.cfg.pcImg M s1 a1 = some b1 ∧ b1.toNat = v1 % 256 ∧ 0 < t0 ∧
      (LStore false false a0 d0 as0 vs0, some t0) ∈ memEvS (run.trace h) ∧
      (noCmo M → ¬ writesIn M a1 s1 t0) := by
  rw [obsLoad_memEvS] at ho
  rcases q2_cases hQ with hev | ⟨e0, hev, ⟨t0, _, rfl⟩⟩ | ⟨e0, e1, hev, ⟨t0, ht0, rfl⟩, hP1, hord⟩
  · rw [hev] at ho; simp [loadsOf] at ho
  · rw [hev] at ho; simp [loadsOf, loadLikeTvs] at ho
  · obtain ⟨t1, b1, r1, rfl, _⟩ := isLd_cons hP1 hn
    have hm1 := mem_of_memEvS (τ := run.trace h)
      (e := (LLoad false false a1 ((t1, b1) :: r1) as1, (none : Option Nat))) (by rw [hev]; simp)
    rw [hev] at ho
    simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq] at ho
    exact ⟨t1, b1, t0, kit_read0 hwf hm1 rfl, obsOf_b0 ho, ht0, by rw [hev]; simp, hord⟩

/-- A load-like label's answers are its read's. -/
theorem labelReads_of_loadLike {l : PLabel} {tvs : List (Nat × BitVec 8)} (h : loadLikeTvs l = some tvs) :
    ∃ a, labelReads l = some (a, tvs) := by
  cases l <;> simp only [loadLikeTvs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact ⟨_, rfl⟩

/-- **A loaded value in its domain**: if every load-like memory entry of hart `h` reads a small-value location of
the domain `V`, every value hart `h` loads is in `V`. -/
theorem obsLoad_dom (hwf : run.traceWf M) {h k v : Nat} (ho : run.obsLoad h k = some v) {V : Nat → Prop}
    (hall : ∀ e ∈ memEvS (run.trace h), ∀ tvs, loadLikeTvs e.1 = some tvs →
      ∃ a n, labelReads e.1 = some (a, tvs) ∧ tvs.length = n ∧ 0 < n ∧ LocDom run.cfg.pcImg M a n V) : V v := by
  rw [obsLoad_memEvS] at ho
  obtain ⟨tvs, htvs, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨e, he, hel⟩ := List.mem_filterMap.1 (List.mem_of_getElem? htvs)
  obtain ⟨a, n, hr, hl, hn, hD⟩ := hall e he tvs hel
  exact obsOf_dom hD (kit_read hwf (mem_of_memEvS he) hr) hl hn

end readback

/-! ## 7. The final value of a location (`Prog.memVal` over `PF.lastByte`) -/

section final

variable {img : Image} {M : List PMsg}

/-- **The final value of a small-value location is in its domain.** -/
theorem memVal_dom {a n : Nat} {V : Nat → Prop} (hD : LocDom img M (a : Int) n V) (himg : ∀ x, (img x).isSome = true)
    (hn : 0 < n) : V (memVal (fun x => lastByte img M x) a n) := by
  rw [memVal_low hn (fun k hk0 hkn => ?_)]
  · obtain ⟨b, hb, he⟩ := lastByte_dom hD.1 (himg _)
    simpa [he] using hb
  · obtain ⟨b, hb, he⟩ := lastByte_dom (hD.2 k hk0 hkn) (himg _)
    have hb' : b = 0 := hb
    show lastByte img M ((a + k : Nat) : Int) = 0
    rw [show ((a + k : Nat) : Int) = (a : Int) + (k : Int) by omega, he, hb']; rfl

/-- **The final value is the last writer's**: a message at `a` none of whose bytes any later message writes. -/
theorem memVal_last {a : Nat} {j : Nat} {m : PMsg} (hm : M[j]? = some m) (hpa : m.pa = (a : Int))
    (hlast : ∀ (k : Nat) (m' : PMsg), j < k → M[k]? = some m' → ∀ i, i < m.data.length →
      (m'.byteAt ((a : Int) + i)).isSome = false) :
    memVal (fun x => lastByte img M x) a m.data.length = leVal (m.data.map BitVec.toNat) := by
  have := memVal_of_bytes (B := fun x => lastByte img M x) (a := a) (bs := m.data.map BitVec.toNat)
    (fun k hk => ?_)
  · rwa [List.length_map] at this
  · simp only [List.length_map] at hk
    have hb : m.byteAt ((a : Int) + k) = some m.data[k] := by rw [byteAt_dat hpa, List.getElem?_eq_getElem hk]
    show lastByte img M ((a + k : Nat) : Int) = _
    rw [show ((a + k : Nat) : Int) = (a : Int) + (k : Int) by omega,
      lastByte_eq_of hm (by rw [hb]; rfl) (fun k' m' hk' hm' => hlast k' m' hk' hm' k hk), hb]
    simp

end final

/-! ## 8. The cores -/

section cores

variable {P D : Type} {run : PFRun P D} {M : List PMsg}

/-- A non-zero value has a non-zero byte. -/
theorem obsOf_ne0 {tvs : List (Nat × BitVec 8)} (h : obsOf tvs ≠ 0) : ∃ p ∈ tvs, p.2 ≠ 0 := by
  refine Classical.byContradiction fun hc => h (leVal_eq_zero _ fun b hb => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
  have : p.2 = 0 := Classical.byContradiction fun hne => hc ⟨p, hp, hne⟩
  simp [this]

/-- One side of the LB contradiction (U-base's SailLLb `lbS_side` and CoreLitBase `lb_side`, for ANY non-zero value): hart `a`
loads `x` (image 0) then stores `y`; its first load returned `v ≠ 0`, so some byte `j` is non-zero and its source
`s` is a message, written by hart `b`'s store to `x` (hart `a`'s own stores are to `y`, which holds no byte of `x`);
and every store of hart `a` is above `s`. -/
theorem lb_side (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) {a b : Nat} {x y : Int} {n : Nat} {as0 as1 vs1 bs0 bs1 ws1 : List Dsrc} {v : Nat}
    (hx0 : ∀ j : Nat, j < n → run.cfg.pcImg (x + j) = some 0)
    (hyx : ∀ m : PMsg, m.pa = y → m.data.length = n → ∀ j : Nat, j < n → m.byteAt (x + j) = none)
    (hQa : qLD M x y n as0 as1 vs1 (memEvS (run.trace a))) (hQb : qLD M y x n bs0 bs1 ws1 (memEvS (run.trace b)))
    (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = [])
    (hobs : run.obsLoad a 0 = some v) (hv : v ≠ 0) :
    ∃ s, (∀ d ts, (LStore false false y d as1 vs1, some ts) ∈ memEvS (run.trace a) → noCmo M → s < ts) ∧
      ∃ d, (LStore false false x d bs1 ws1, some s) ∈ memEvS (run.trace b) := by
  rw [obsLoad_memEvS] at hobs
  obtain ⟨tvs, rest, hev, hl, hord⟩ : ∃ tvs rest, memEvS (run.trace a) = (LLoad false false x tvs as0, none) :: rest ∧
      tvs.length = n ∧ ∀ d ts, (LStore false false y d as1 vs1, some ts) ∈ memEvS (run.trace a) → noCmo M →
        ∀ p ∈ tvs, p.1 < ts := by
    rcases q2_cases hQa with hev | ⟨e0, hev, ⟨tvs, rfl, hl⟩⟩ |
      ⟨e0, e1, hev, ⟨tvs, rfl, hl⟩, ⟨d1, _, ⟨t1, _, rfl⟩, hord⟩⟩
    · rw [hev] at hobs; simp [loadsOf] at hobs
    · exact ⟨tvs, [], hev, hl, fun d ts he => by rw [hev] at he; simp at he⟩
    · refine ⟨tvs, _, hev, hl, fun d ts he hnc => ?_⟩
      rw [hev] at he
      rcases List.mem_cons.1 he with h | h
      · cases h
      · rw [List.mem_singleton] at h; cases h; exact hord hnc
  rw [hev] at hobs
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq] at hobs
  obtain ⟨p, hp, hp0⟩ := obsOf_ne0 (by rw [hobs]; exact hv)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨h, e, he, m, het, hlw, hbm⟩ := src_writer hpart hwf (e := (LLoad false false x tvs as0, none))
    (by rw [hev]; exact List.mem_cons_self ..) rfl hj (hx0 j (hl ▸ hj)) hp0
  refine ⟨(tvs[j]).1, fun d ts hs hnc => hord d ts hs hnc _ hp, ?_⟩
  by_cases ha : h = a
  · subst ha
    obtain ⟨d, hd, rfl⟩ := qLD_writer hQa he het
    obtain ⟨hpa, hda⟩ := PF.lw_st hlw
    rw [hyx m hpa (by rw [hda, hd]) j (hl ▸ hj)] at hbm; cases hbm
  by_cases hb' : h = b
  · subst hb'
    obtain ⟨d, _, rfl⟩ := qLD_writer hQb he het
    exact ⟨d, he⟩
  · rw [hnot h ha hb'] at he; cases he

/-- **THE LB CORE** (plan §2 lane D0a: generalised to ANY non-zero loaded values, so lbdd's 1 and oota42's 42 are
instances): two harts `a ≠ b`, `a` loads `x` then stores `y`, `b` loads `y` then stores `x`, each store above every
byte's source of its hart's load (`qLD`); no other hart has a memory entry; the image holds 0 on `x`'s and `y`'s `n`
bytes, and neither store range holds a byte of the other location.  Then not both first loads return non-zero
values: a non-zero byte's source would be the other hart's store, `s_a = ts_b > s_b = ts_a > s_a`. -/
theorem lb_core (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) (hnc : noCmo M) {a b : Nat} {x y : Int} {n : Nat}
    {as0 as1 vs1 bs0 bs1 ws1 : List Dsrc} {va vb : Nat}
    (hx0 : ∀ j : Nat, j < n → run.cfg.pcImg (x + j) = some 0)
    (hy0 : ∀ j : Nat, j < n → run.cfg.pcImg (y + j) = some 0)
    (hyx : ∀ m : PMsg, m.pa = y → m.data.length = n → ∀ j : Nat, j < n → m.byteAt (x + j) = none)
    (hxy : ∀ m : PMsg, m.pa = x → m.data.length = n → ∀ j : Nat, j < n → m.byteAt (y + j) = none)
    (hQa : qLD M x y n as0 as1 vs1 (memEvS (run.trace a))) (hQb : qLD M y x n bs0 bs1 ws1 (memEvS (run.trace b)))
    (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = []) (hva : va ≠ 0) (hvb : vb ≠ 0) :
    ¬ (run.obsLoad a 0 = some va ∧ run.obsLoad b 0 = some vb) := by
  rintro ⟨ha, hb⟩
  obtain ⟨s0, hs0, d1, h1⟩ := lb_side hpart hwf hx0 hyx hQa hQb hnot ha hva
  obtain ⟨s1, hs1, d0, h0⟩ := lb_side hpart hwf hy0 hxy hQb hQa (fun h h1 h2 => hnot h h2 h1) hb hvb
  have := hs0 d0 s1 h0 hnc
  have := hs1 d1 s0 h1 hnc
  omega

/-- **THE MP GLUE** (CoreLitMP `mp_glue`, re-typed from `PFRun LP Unit`/`memEv` to any run over `memEvS`; any flag
value with a non-zero low byte): the writer `w` stores `dx` at `x` then `dy` at `y` (`qWW`), the reader `r` loads `y`
then `x` with no write to `x` between (`qRR`); no other hart has a memory entry; the image holds 0 at `x` and `y`;
`dx` writes a non-zero byte at `x`, and neither store holds a byte of the other location.  Then the reader cannot
see the flag and miss the data. -/
theorem mp_glue (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h))
    (hwf : run.traceWf M) (hnc : noCmo M) {w r : Nat} {x y : Int} {n : Nat} {dx dy : List (BitVec 8)}
    {asx vsx asy vsy as0 as1 : List Dsrc} {vf : Nat} (hn : 0 < n)
    (hx : run.cfg.pcImg x = some 0) (hy : run.cfg.pcImg y = some 0)
    (hxx : ∀ m : PMsg, m.pa = x → m.data = dx → ∃ b, m.byteAt x = some b ∧ b ≠ 0)
    (hxy : ∀ m : PMsg, m.pa = x → m.data = dx → m.byteAt y = none)
    (hyx : ∀ m : PMsg, m.pa = y → m.data = dy → m.byteAt x = none)
    (hQw : qWW x y dx dy asx vsx asy vsy (memEvS (run.trace w))) (hQr : qRR M y x n as0 as1 (memEvS (run.trace r)))
    (hnot : ∀ h, h ≠ w → h ≠ r → memEvS (run.trace h) = []) (hvf : vf % 256 ≠ 0) :
    ¬ (run.obsLoad r 0 = some vf ∧ run.obsLoad r 1 = some 0) := by
  rintro ⟨ho0, ho1⟩
  obtain ⟨s0, s1, b0, b1, hr0, hv0, hr1, hv1, hord⟩ := qRR_outS hwf hn hQr ho0 ho1
  have hW : ∀ (k : Nat) (m : PMsg), M[k]? = some m → ∃ e ∈ memEvS (run.trace w), e.2 = some (k + 1) ∧
      labelWrite e.1 = some (m.pa, m.data) := by
    intro k m hm
    obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
    by_cases hhw : h = w
    · subst hhw; exact ⟨e, he, het, hlw⟩
    by_cases hhr : h = r
    · subst hhr; rw [qRR_nots hQr he] at het; cases het
    · rw [hnot h hhw hhr] at he; cases he
  refine mp_core hnc hx hy hr0 (fun h => by rw [h] at hv0; simp at hv0; omega) hr1
    (BitVec.eq_of_toNat_eq (by rw [hv1]; rfl)) hord ?_ ?_
  · intro k m hm hb
    obtain ⟨e, he, het, hlw⟩ := hW k m hm
    rcases qWW_writer hQw he het with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
    · obtain ⟨hpa, hd⟩ := PF.lw_st hlw; rw [hxy m hpa hd] at hb; cases hb
    · obtain ⟨m', hm', hpa', hd'⟩ := st_msg hwf hin
      obtain ⟨b, hb', _⟩ := hxx m' hpa' hd'
      exact ⟨t0 - 1, m', hm', by rw [hb']; rfl, by omega⟩
  · intro k m hm hb
    obtain ⟨e, he, het, hlw⟩ := hW k m hm
    rcases qWW_writer hQw he het with rfl | ⟨rfl, _⟩
    · obtain ⟨hpa, hd⟩ := PF.lw_st hlw
      obtain ⟨b, hb', hne⟩ := hxx m hpa hd
      rw [hb'] at hb; exact hne (Option.some.inj hb)
    · obtain ⟨hpa, hd⟩ := PF.lw_st hlw; rw [hyx m hpa hd] at hb; cases hb

end cores

end Weak.Prom.SailL
