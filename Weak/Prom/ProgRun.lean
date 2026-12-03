/-
Weak/Prom: **the stream vocabulary** (plan of record rev 2, series U, §1.4 `ProgRun.lean`; lane C0-pre, merge M0).

The words the spec over label streams (`RefStream`), the run vocabulary (`Run`) and the completeness theorem
(`CplMain`) share, over machine v2's `PLabel` alone: this file imports `Machine` and nothing from Sail.
* `PLabel.erase`: a label with its answer timestamps set to 0 (`LLoad`, `LExLoad`, `LAmoLd`, `LIFetch`);
* `TsBlind pstep`: the program half never reads answer timestamps;
* `progRun pstep d p L q`: a finite run of the program half ALONE at the fixed fabric `d` (a hart's label stream);
* `PLabel.cmpOk`: the completeness scope (decisions Q2: no devices, no CMOs, no FENCE.I; and `LRmw` until PURGE);
* `leVal`: THE little-endian byte decoder (machine side `PF.obsOf`, spec side `memVal`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.Machine

namespace Weak.Prom

/-! ## 1. Definitions -/

/-- The answers `tvs` with every timestamp set to 0 (the bytes kept). -/
def eraseTs (tvs : List (Nat × BitVec 8)) : List (Nat × BitVec 8) := tvs.map fun tv => (0, tv.2)

/-- `l.erase`: `l` with its answer timestamps set to 0 in the four labels that carry answers (`LLoad`, `LExLoad`,
`LAmoLd` read memory, `LIFetch` the image); every other label is unchanged.  The fused `LRmw` is left as it is: it
is outside the completeness scope (`cmpOk`) and PURGE removes it from machine v2. -/
def PLabel.erase : PLabel → PLabel
  | .LLoad aq rl b tvs a => .LLoad aq rl b (eraseTs tvs) a
  | .LExLoad aq rl b tvs a => .LExLoad aq rl b (eraseTs tvs) a
  | .LAmoLd aq b tvs a => .LAmoLd aq b (eraseTs tvs) a
  | .LIFetch b tvs => .LIFetch b (eraseTs tvs)
  | l => l

/-- `TsBlind pstep`: the program half never reads answer timestamps — a step with label `l` is a step with every
label `l'` equal to `l` up to `erase`, from and to the same states. -/
def TsBlind {P D : Type} (pstep : P → D → PLabel → P → D → Prop) : Prop :=
  ∀ p d l p' d' l', l'.erase = l.erase → pstep p d l p' d' → pstep p d l' p' d'

/-- `progRun pstep d p L q`: the program half ALONE runs from `p` to `q` emitting the label stream `L`, every step
at the fixed fabric `d` (left unchanged), with any answers (no memory half). -/
inductive progRun {P D : Type} (pstep : P → D → PLabel → P → D → Prop) (d : D) : P → List PLabel → P → Prop
  | nil (p : P) : progRun pstep d p [] p
  | cons (p : P) (l : PLabel) (p' : P) (L : List PLabel) (q : P) :
      pstep p d l p' d → progRun pstep d p' L q → progRun pstep d p (l :: L) q

/-- `l.cmpOk`: `l` is in the completeness scope.  Out: device events (`LDev`), cache-block operations (`LCmo`) and
FENCE.I (`LFenceI`: machine v2 is STRONGER than RVWMO + Zifencei there), and the fused `LRmw`, FOR NOW: PURGE removes
`LRmw` (and its arm below) from machine v2, after which the scope is the first three only. -/
def PLabel.cmpOk : PLabel → Bool
  | .LDev .. | .LCmo .. | .LFenceI => false
  | .LRmw .. => false   -- removed at PURGE, together with `PLabel.LRmw`
  | _ => true

/-- THE little-endian decoder: byte `k` of `bs` has weight `256 ^ k`. -/
def leVal (bs : List Nat) : Nat := bs.foldr (fun b acc => b + 256 * acc) 0

/-! ## 2. Erasing timestamps -/

@[simp] theorem eraseTs_nil : eraseTs [] = [] := rfl

@[simp] theorem eraseTs_cons (tv : Nat × BitVec 8) (tvs : List (Nat × BitVec 8)) :
    eraseTs (tv :: tvs) = (0, tv.2) :: eraseTs tvs := rfl

@[simp] theorem eraseTs_append (tvs tvs' : List (Nat × BitVec 8)) :
    eraseTs (tvs ++ tvs') = eraseTs tvs ++ eraseTs tvs' := List.map_append ..

@[simp] theorem length_eraseTs (tvs : List (Nat × BitVec 8)) : (eraseTs tvs).length = tvs.length :=
  List.length_map ..

@[simp] theorem map_snd_eraseTs (tvs : List (Nat × BitVec 8)) : (eraseTs tvs).map Prod.snd = tvs.map Prod.snd := by
  induction tvs <;> simp_all

@[simp] theorem eraseTs_eraseTs (tvs : List (Nat × BitVec 8)) : eraseTs (eraseTs tvs) = eraseTs tvs := by
  induction tvs <;> simp_all

/-- Two answer lists erase alike iff they answer the same bytes. -/
theorem eraseTs_eq_iff {tvs tvs' : List (Nat × BitVec 8)} :
    eraseTs tvs = eraseTs tvs' ↔ tvs.map Prod.snd = tvs'.map Prod.snd := by
  induction tvs generalizing tvs' with
  | nil => cases tvs' <;> simp
  | cons tv tvs ih => cases tvs' <;> simp [ih]

namespace PLabel

@[simp] theorem erase_LLoad (aq rl : Bool) (b : Int) (tvs : List (Nat × BitVec 8)) (a : List Weak.Dsrc) :
    (LLoad aq rl b tvs a).erase = LLoad aq rl b (eraseTs tvs) a := rfl

@[simp] theorem erase_LExLoad (aq rl : Bool) (b : Int) (tvs : List (Nat × BitVec 8)) (a : List Weak.Dsrc) :
    (LExLoad aq rl b tvs a).erase = LExLoad aq rl b (eraseTs tvs) a := rfl

@[simp] theorem erase_LAmoLd (aq : Bool) (b : Int) (tvs : List (Nat × BitVec 8)) (a : List Weak.Dsrc) :
    (LAmoLd aq b tvs a).erase = LAmoLd aq b (eraseTs tvs) a := rfl

@[simp] theorem erase_LIFetch (b : Int) (tvs : List (Nat × BitVec 8)) :
    (LIFetch b tvs).erase = LIFetch b (eraseTs tvs) := rfl

/-- `erase` is idempotent. -/
@[simp] theorem erase_erase (l : PLabel) : l.erase.erase = l.erase := by
  cases l <;> simp [erase]

@[simp] theorem map_erase_erase (L : List PLabel) : (L.map erase).map erase = L.map erase := by
  induction L <;> simp_all

/-- The scope does not see timestamps. -/
@[simp] theorem cmpOk_erase (l : PLabel) : l.erase.cmpOk = l.cmpOk := by
  cases l <;> rfl

/-- A label outside the scope carries no answers: `erase` leaves it unchanged. -/
theorem erase_of_cmpOk_false {l : PLabel} (h : l.cmpOk = false) : l.erase = l := by
  cases l <;> first | rfl | simp [cmpOk] at h

end PLabel

/-! ## 3. Timestamp-blind steps -/

section tsblind

variable {P D : Type} {pstep : P → D → PLabel → P → D → Prop}

theorem TsBlind.erase (hb : TsBlind pstep) {p p' : P} {d d' : D} {l : PLabel} (h : pstep p d l p' d') :
    pstep p d l.erase p' d' :=
  hb _ _ _ _ _ _ (PLabel.erase_erase l) h

theorem TsBlind.of_erase (hb : TsBlind pstep) {p p' : P} {d d' : D} {l : PLabel} (h : pstep p d l.erase p' d') :
    pstep p d l p' d' :=
  hb _ _ _ _ _ _ (PLabel.erase_erase l).symm h

end tsblind

/-! ## 4. Program runs -/

namespace progRun

variable {P D : Type} {pstep : P → D → PLabel → P → D → Prop} {d : D} {p q r : P} {l : PLabel}
  {L L' : List PLabel}

theorem single {p' : P} (h : pstep p d l p' d) : progRun pstep d p [l] p' :=
  .cons _ _ _ _ _ h (.nil _)

theorem nil_iff : progRun pstep d p [] q ↔ p = q :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil _⟩

theorem cons_iff : progRun pstep d p (l :: L) q ↔ ∃ p', pstep p d l p' d ∧ progRun pstep d p' L q :=
  ⟨fun h => by cases h with | cons _ _ p' _ _ hs hr => exact ⟨p', hs, hr⟩,
   fun ⟨_, hs, hr⟩ => .cons _ _ _ _ _ hs hr⟩

theorem append (h₁ : progRun pstep d p L q) (h₂ : progRun pstep d q L' r) : progRun pstep d p (L ++ L') r := by
  induction h₁ with
  | nil => exact h₂
  | cons _ _ _ _ _ hs _ ih => exact .cons _ _ _ _ _ hs (ih h₂)

theorem split (h : progRun pstep d p (L ++ L') r) : ∃ q, progRun pstep d p L q ∧ progRun pstep d q L' r := by
  induction L generalizing p with
  | nil => exact ⟨p, .nil _, h⟩
  | cons l L ih =>
    obtain ⟨p', hs, hr⟩ := cons_iff.1 h
    obtain ⟨q, h₁, h₂⟩ := ih hr
    exact ⟨q, .cons _ _ _ _ _ hs h₁, h₂⟩

theorem append_iff : progRun pstep d p (L ++ L') r ↔ ∃ q, progRun pstep d p L q ∧ progRun pstep d q L' r :=
  ⟨split, fun ⟨_, h₁, h₂⟩ => h₁.append h₂⟩

theorem snoc (h : progRun pstep d p L q) (hs : pstep q d l r d) : progRun pstep d p (L ++ [l]) r :=
  h.append (single hs)

/-- Every prefix of a program run is a program run. -/
theorem take (h : progRun pstep d p L q) (n : Nat) : ∃ q', progRun pstep d p (L.take n) q' := by
  rw [← List.take_append_drop n L] at h
  obtain ⟨q', h₁, _⟩ := split h
  exact ⟨q', h₁⟩

theorem mono {pstep' : P → D → PLabel → P → D → Prop} (hm : ∀ p l p', pstep p d l p' d → pstep' p d l p' d)
    (h : progRun pstep d p L q) : progRun pstep' d p L q := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ hs _ ih => exact .cons _ _ _ _ _ (hm _ _ _ hs) ih

/-- A timestamp-blind program half runs every stream equal to one of its streams up to `erase`. -/
theorem tsBlind (hb : TsBlind pstep) (h : progRun pstep d p L q) (hL : L'.map PLabel.erase = L.map PLabel.erase) :
    progRun pstep d p L' q := by
  induction h generalizing L' with
  | nil => cases L' with
    | nil => exact .nil _
    | cons => simp at hL
  | cons _ _ _ _ _ hs _ ih => cases L' with
    | nil => simp at hL
    | cons l' L' =>
      simp only [List.map_cons, List.cons.injEq] at hL
      exact .cons _ _ _ _ _ (hb _ _ _ _ _ _ hL.1 hs) (ih hL.2)

theorem map_erase (hb : TsBlind pstep) (h : progRun pstep d p L q) : progRun pstep d p (L.map PLabel.erase) q :=
  h.tsBlind hb (PLabel.map_erase_erase L)

end progRun

/-! ## 5. The little-endian decoder -/

@[simp] theorem leVal_nil : leVal [] = 0 := rfl

@[simp] theorem leVal_cons (b : Nat) (bs : List Nat) : leVal (b :: bs) = b + 256 * leVal bs := rfl

theorem leVal_append (bs bs' : List Nat) : leVal (bs ++ bs') = leVal bs + 256 ^ bs.length * leVal bs' := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have e : 256 ^ (bs.length + 1) * leVal bs' = 256 * (256 ^ bs.length * leVal bs') := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ bs.length) 256, Nat.mul_assoc]
    rw [List.cons_append, leVal_cons, ih, leVal_cons, List.length_cons, e]
    omega

/-- Byte 0 of a little-endian value. -/
theorem leVal_cons_mod {b : Nat} (hb : b < 256) (bs : List Nat) : leVal (b :: bs) % 256 = b := by
  rw [leVal_cons]; omega

/-- A list of bytes decodes below `2 ^ (8 * length)`. -/
theorem leVal_lt : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) → leVal bs < 2 ^ (8 * bs.length)
  | [], _ => by simp
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    have ih := leVal_lt bs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [leVal_cons, List.length_cons, show 8 * (bs.length + 1) = 8 * bs.length + 8 by omega, Nat.pow_add]
    have e : (2 : Nat) ^ 8 = 256 := rfl
    rw [e]
    have h₁ : 256 * leVal bs ≤ 256 * (2 ^ (8 * bs.length) - 1) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : 256 * (2 ^ (8 * bs.length) - 1) = 2 ^ (8 * bs.length) * 256 - 256 := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    omega

/-- All-zero bytes decode to 0. -/
theorem leVal_eq_zero : ∀ (bs : List Nat), (∀ b ∈ bs, b = 0) → leVal bs = 0
  | [], _ => rfl
  | b :: bs, h => by
    rw [leVal_cons, h b (List.mem_cons_self ..), leVal_eq_zero bs (fun x hx => h x (List.mem_cons_of_mem _ hx))]

end Weak.Prom
