/-
Weak/Prom: **trace facts of valid runs: messages, entries, the two-entry patterns** (plan of record rev 2, series U,
§2 lane E).

Moved here (fully qualified names kept) so that the Sail line no longer imports the Core family:
* CoreKit.lean `notCmo`, `noCmo`, `noInval` (no cache-block operation in the memory);
* CoreKitV.lean `loadOk_b0nc`, and `kit_read` RESTATED over `e ∈ run.trace h` (the Core kit's memory-entry
  filter `memEv` is not moved);
* CoreKitQ.lean `q2`, `q2_cases`, `tvsOf`, `src0`, `tsOf`, `isLd`, `isSt`, `isLd_cons`, `obsOf_b0` (its proof
  unfolds the restated `obsOf`), `byteAt_pd`, `byteAt_none_of`, `byteAt_some_of`, `src_of_val`, `memByte_succ`, and
  `kit_read0` RESTATED over `e ∈ run.trace h`;
* CoreLitBase.lean `src_msg`, `fulfil_entry`, `write_msg`; CoreLitH.lean `qWW`, `qRR`, `tvs_cons`, `qWW_writer`,
  `qRR_nots`; CoreLitMP.lean `mp_core`; MachLitmus.lean `Mach.readsOf`.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.Run
import Weak.Prom.ViewKit

namespace Weak.Prom.Mach

open Weak.Prom

/-- The answers a read label carries. -/
def readsOf (l : PLabel) : List (Nat × BitVec 8) :=
  match labelReads l with
  | some (_, tvs) => tvs
  | none => []

end Weak.Prom.Mach

namespace Weak.Prom.PF

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Mach
open PLabel

/-! ## 1. No cache-block operation -/

/-- Not a cache-block-operation class. -/
def notCmo : PClass → Bool
  | .cmo _ _ => false
  | _ => true

/-- No message of `M` is a cache-block operation. -/
def noCmo (M : List PMsg) : Prop := ∀ (k : Nat) (m : PMsg), M[k]? = some m → notCmo m.cls = true

/-- Without cache-block operations the invalidate clause of the load-value axiom never applies. -/
theorem noInval {M : List PMsg} (hnc : noCmo M) {a : Int} {t fl : Nat} : ¬ invalRead M a t fl := by
  rintro ⟨ti, ⟨m, k, len, hm, hcls, _⟩, _⟩
  have := hnc (ti - 1) m hm
  rw [hcls] at this; cases this

/-- `loadOk_b0` without the invalidate clause (`noCmo`). -/
theorem loadOk_b0nc {img : Image} {log : List PMsg} {ws : PState} {vpre : Nat} {base : Int} {t : Nat}
    {v : BitVec 8} {r : List (Nat × BitVec 8)} (hnc : noCmo log) (h : loadOk img log ws vpre base ((t, v) :: r)) :
    memByte img log t base = some v ∧ ¬ writesIn log base t (max vpre (coh ws base)) := by
  obtain ⟨hm, hw⟩ := loadOk_b0 h
  exact ⟨hm, hw.resolve_right (noInval hnc)⟩

/-! ## 2. Messages -/

/-- The byte a message writes, from its base and data (for `decide` on concrete labels). -/
theorem byteAt_pd {m : PMsg} {b : Int} {d : List (BitVec 8)} (hpa : m.pa = b) (hd : m.data = d) (a : Int) :
    m.byteAt a = if b ≤ a then d[(a - b).toNat]? else none := by
  rw [byteAt_eq, hpa, hd]

/-- A message that does not write `a` (decided on its base and data). -/
theorem byteAt_none_of {m : PMsg} {b : Int} {d : List (BitVec 8)} {a : Int} (hpa : m.pa = b) (hd : m.data = d)
    (h : (if b ≤ a then d[(a - b).toNat]? else none) = none) : m.byteAt a = none := by
  rw [byteAt_pd hpa hd]; exact h

/-- A message that writes `v` at `a` (decided on its base and data). -/
theorem byteAt_some_of {m : PMsg} {b : Int} {d : List (BitVec 8)} {a : Int} {v : BitVec 8} (hpa : m.pa = b)
    (hd : m.data = d) (h : (if b ≤ a then d[(a - b).toNat]? else none) = some v) : m.byteAt a = some v := by
  rw [byteAt_pd hpa hd]; exact h

/-- The message at a timestamp `k + 1` holding byte `v` at `a`. -/
theorem memByte_succ {img : Image} {M : List PMsg} {k : Nat} {a : Int} {v : BitVec 8}
    (h : memByte img M (k + 1) a = some v) : ∃ m, M[k]? = some m ∧ m.byteAt a = some v := by
  simp only [memByte] at h
  exact Option.bind_eq_some_iff.1 h

/-- A byte the image does not hold is a message's byte: its source is a timestamp `k + 1` of `M`. -/
theorem src_msg {img : Image} {M : List PMsg} {t : Nat} {a : Int} {v b : BitVec 8} (hb : memByte img M t a = some v)
    (hi : img a = some b) (hne : v ≠ b) : ∃ k m, t = k + 1 ∧ M[k]? = some m ∧ m.byteAt a = some v := by
  cases t with
  | zero => simp only [memByte] at hb; rw [hi] at hb; exact absurd (Option.some.inj hb).symm hne
  | succ k =>
    simp only [memByte] at hb
    obtain ⟨m, hm, hmb⟩ := Option.bind_eq_some_iff.1 hb
    exact ⟨k, m, rfl, hm, hmb⟩

/-- A load answer byte whose value differs from the image's is a message's byte. -/
theorem src_of_val {img : Image} {M : List PMsg} {t : Nat} {a : Int} {v b : BitVec 8}
    (hb : memByte img M t a = some v) (hi : img a = some b) (hne : v ≠ b) :
    ∃ k m, t = k + 1 ∧ M[k]? = some m ∧ m.byteAt a = some v := src_msg hb hi hne

/-! ## 3. Entry shapes and accessors -/

/-- The answers of an entry. -/
def tvsOf (e : PEv) : List (Nat × BitVec 8) := readsOf e.1

/-- Byte 0's source timestamp. -/
def src0 (e : PEv) : Nat := ((tvsOf e).head?.map Prod.fst).getD 0

/-- The fulfil timestamp. -/
def tsOf (e : PEv) : Nat := e.2.getD 0

/-- A plain `n`-byte load at `a` with address sources `asrc`. -/
def isLd (a : Int) (n : Nat) (asrc : List Dsrc) (e : PEv) : Prop :=
  ∃ tvs, e = (LLoad false false a tvs asrc, none) ∧ tvs.length = n

/-- A plain store of `d` at `a`. -/
def isSt (a : Int) (d : List (BitVec 8)) (asrc vsrc : List Dsrc) (e : PEv) : Prop :=
  ∃ t, 0 < t ∧ e = (LStore false false a d asrc vsrc, some t)

/-- A load entry's answers, byte 0 first. -/
theorem isLd_cons {a : Int} {n : Nat} {asrc : List Dsrc} {e : PEv} (h : isLd a n asrc e) (hn : 0 < n) :
    ∃ t v r, e = (LLoad false false a ((t, v) :: r) asrc, none) ∧ r.length + 1 = n := by
  obtain ⟨tvs, rfl, hl⟩ := h
  cases tvs with
  | nil => simp at hl; omega
  | cons tv r => exact ⟨tv.1, tv.2, r, rfl, by simpa using hl⟩

theorem tvs_cons {tvs : List (Nat × BitVec 8)} {n : Nat} (hl : tvs.length = n) (hn : 0 < n) :
    ∃ t v r, tvs = (t, v) :: r := by
  cases tvs with
  | nil => simp at hl; omega
  | cons tv r => exact ⟨tv.1, tv.2, r, rfl⟩

/-! ## 4. Two-entry patterns -/

/-- At most two memory entries: `P0 e0`, then `P1 e0 e1`. -/
def q2 (P0 : PEv → Prop) (P1 : PEv → PEv → Prop) : Trace → Prop
  | [] => True
  | [e0] => P0 e0
  | [e0, e1] => P0 e0 ∧ P1 e0 e1
  | _ => False

theorem q2_cases {P0 : PEv → Prop} {P1 : PEv → PEv → Prop} {ev : Trace} (h : q2 P0 P1 ev) :
    ev = [] ∨ (∃ e0, ev = [e0] ∧ P0 e0) ∨ ∃ e0 e1, ev = [e0, e1] ∧ P0 e0 ∧ P1 e0 e1 := by
  match ev, h with
  | [], _ => exact .inl rfl
  | [e0], h => exact .inr (.inl ⟨e0, rfl, h⟩)
  | [e0, e1], h => exact .inr (.inr ⟨e0, e1, rfl, h⟩)

/-- Two plain stores, the first's timestamp below the second's. -/
def qWW (a0 a1 : Int) (d0 d1 : List (BitVec 8)) (as0 vs0 as1 vs1 : List Dsrc) : Trace → Prop :=
  q2 (isSt a0 d0 as0 vs0) (fun e0 e1 => isSt a1 d1 as1 vs1 e1 ∧ tsOf e0 < tsOf e1)

/-- Two plain loads; no write to the second's byte between its byte-0 source and the first's. -/
def qRR (M : List PMsg) (a0 a1 : Int) (n : Nat) (as0 as1 : List Dsrc) : Trace → Prop :=
  q2 (isLd a0 n as0) (fun e0 e1 => isLd a1 n as1 e1 ∧ (noCmo M → ¬ writesIn M a1 (src0 e1) (src0 e0)))

/-- Two plain stores: a timestamped entry is the first store, or the second with the first below it. -/
theorem qWW_writer {a0 a1 : Int} {d0 d1 : List (BitVec 8)} {as0 vs0 as1 vs1 : List Dsrc} {ev : Trace} {e : PEv}
    {t : Nat} (hQ : qWW a0 a1 d0 d1 as0 vs0 as1 vs1 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    e = (LStore false false a0 d0 as0 vs0, some t) ∨
      (e = (LStore false false a1 d1 as1 vs1, some t) ∧
        ∃ t0, 0 < t0 ∧ (LStore false false a0 d0 as0 vs0, some t0) ∈ ev ∧ t0 < t) := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨t0, _, rfl⟩⟩ | ⟨e0, e1, rfl, ⟨t0, h0, rfl⟩, ⟨t1, _, rfl⟩, hlt⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht; exact .inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases ht; exact .inl rfl
    · cases ht; exact .inr ⟨rfl, t0, h0, by simp, hlt⟩

/-- A reader's memory entries carry no timestamp. -/
theorem qRR_nots {M : List PMsg} {a0 a1 : Int} {n : Nat} {as0 as1 : List Dsrc} {ev : Trace} {e : PEv}
    (hQ : qRR M a0 a1 n as0 as1 ev) (he : e ∈ ev) : e.2 = none := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨_, rfl, _⟩, ⟨_, rfl, _⟩, _⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

/-! ## 5. Reading a valid run's exports -/

section contra

variable {P D : Type}

/-- The trace entry of the fulfil of `k + 1` (partition + `traceWf`'s write clause): some hart `h` has an entry with
timestamp `k + 1`; if it is a write label, the message is the label's. -/
theorem fulfil_entry {run : PFRun P D} {M : List PMsg} {k : Nat} {m : PMsg} (hm : M[k]? = some m)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → exU (fun h => t ∈ run.fulfils h ∧ tidAt M t = some h)) :
    ∃ h, ∃ e ∈ run.trace h, e.2 = some (k + 1) := by
  have hkl : k < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨h, ⟨hin, _⟩, _⟩ := hpart (k + 1) (by omega) (by omega)
  unfold PFRun.fulfils fulfilsOf at hin
  obtain ⟨e', he', het⟩ := List.mem_filterMap.1 hin
  exact ⟨h, e', he', het⟩

theorem write_msg {run : PFRun P D} {M : List PMsg} {h : Nat} {e : PEv} (hwf : run.traceWf M)
    (he : e ∈ run.trace h) {ts : Nat} (het : e.2 = some ts) {base : Int} {data : List (BitVec 8)}
    (hw : labelWrite e.1 = some (base, data)) :
    ∃ m, M[ts - 1]? = some m ∧ m.pa = base ∧ m.data = data := by
  have := (hwf h e he).2
  rw [hw, het] at this
  obtain ⟨m, h1, h2, h3, _⟩ := this
  exact ⟨m, h1, h2, h3⟩

end contra

/-- The bytes a load-like entry read are the memory's (A0 (v)).  (Restated over the trace itself: the
Core kit's `memEv` filter is not moved; a `memEv` entry is a trace entry by `mem_of_memEv`.) -/
theorem kit_read {P D : Type} {run : PFRun P D} {M : List PMsg} (hwf : run.traceWf M) {h : Nat} {e : PEv}
    (he : e ∈ run.trace h) {base : Int} {tvs : List (Nat × BitVec 8)} (hr : labelReads e.1 = some (base, tvs)) :
    bytesAll (fun a t v => memByte run.cfg.pcImg M t a = some v) base tvs :=
  (hwf h e he).1 base tvs hr

/-- A load entry's byte 0 is the memory's (A0 (v)). -/
theorem kit_read0 {P D : Type} {run : PFRun P D} {M : List PMsg} (hwf : run.traceWf M) {h : Nat} {e : PEv}
    (he : e ∈ run.trace h) {aq rl : Bool} {a : Int} {t : Nat} {v : BitVec 8} {r : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {o : Option Nat} (hl : e = (LLoad aq rl a ((t, v) :: r) asrc, o)) :
    memByte run.cfg.pcImg M t a = some v := by
  subst hl; exact (kit_read hwf he rfl).1

/-- The value of a load answer, byte 0. -/
theorem obsOf_b0 {tv : Nat × BitVec 8} {r : List (Nat × BitVec 8)} {n : Nat} (h : obsOf (tv :: r) = n) :
    tv.2.toNat = n % 256 := by
  simp only [obsOf, List.map_cons, leVal_cons] at h
  have := tv.2.isLt
  omega

/-! ## 6. The MP core -/

/-- **THE MP CORE** (plan §2 steps 1–6 for row 8): the reader's first answer is a message holding 1 at `y`, the
second holds 0 at `x` with no write to `x` in `(s1, s0]`; every message holding 1 at `y` has a write to `x`
strictly below it, and no message holds 0 at `x`; the image holds 0 at `x` and `y`. -/
theorem mp_core {img : Image} {M : List PMsg} {x y : Int} {s0 s1 : Nat} {b0 b1 : BitVec 8} (hnc : noCmo M)
    (hx : img x = some 0) (hy : img y = some 0)
    (hr0 : memByte img M s0 y = some b0) (hv0 : b0 ≠ 0) (hr1 : memByte img M s1 x = some b1) (hv1 : b1 = 0)
    (hord : noCmo M → ¬ writesIn M x s1 s0)
    (hW1 : ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.byteAt y = some b0 →
      ∃ (k' : Nat) (m' : PMsg), M[k']? = some m' ∧ (m'.byteAt x).isSome ∧ k' < k)
    (hW2 : ∀ (k : Nat) (m : PMsg), M[k]? = some m → m.byteAt x ≠ some 0) : False := by
  obtain ⟨k0, m0, rfl, hm0, hb0⟩ := src_of_val hr0 hy hv0
  obtain ⟨k', m', hm', hx', hk'⟩ := hW1 k0 m0 hm0 hb0
  cases s1 with
  | zero => exact hord hnc (writesIn_of hm' hx' (by omega) (by omega))
  | succ k1 =>
    obtain ⟨m1, hm1, hb1⟩ := memByte_succ hr1
    exact hW2 k1 m1 hm1 (by rw [hb1, hv1])

end Weak.Prom.PF
