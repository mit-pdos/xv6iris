/-
Weak/Prom: **the RVWMO spec over label streams** (plan of record rev 2, series U, §1.4 `RefStream.lean`; lane C0).

THE SPEC OF A RUN is the RVWMO reference `Ref.rvwmoRef` (Ref.lean, unchanged) over `execOf img Ls g`: the execution
built from the harts' machine-v2 label streams `Ls` (one `List PLabel` per hart) and a global memory order `g`.  This
file is that builder.  It has no ISA: it imports `Ref`, `Machine` and `ProgRun`, nothing from Sail.  It replaces the
small-ISA front end (`RefProg.stepI`/`symRun`/`conc`) for the Sail line.

## The builder (`bStep`, the §1.4 table)

One label at a time, the builder replays the stream's register dataflow (`LRegW`/`LCtrl` and the `Dsrc` sources) to
fill each event's syntactic dependencies (rvwmo.adoc:232–246).  This is the event-set form of machine v2's own view
calculus: `taint` ↔ `regv`, `ldres` ↔ `wLdv` (`DLdRes`), `ctl` ↔ `wVcap`.  `T(srcs)` is `BSt.srcs`: the union of
`taint r` over `DReg r` and of `ldres` over `DLdRes`.

| Label | Builder action |
|---|---|
| `LLoad aq rl b tvs asrc` | push `ld` {aqSc := aq, rlSc := rl, adep := T(asrc), cdep := ctl}; `ldres += [i]` |
| `LStore aq rl b d asrc vsrc` | push `st` {aqSc := aq, rlSc := rl, adep := T(asrc), ddep := T(vsrc), cdep := ctl} |
| `LExLoad aq rl …` | push `lr` {aqSc := aq, rlSc := rl, …}; `ldres += [i]` |
| `LExStore aq rl …` | push `sc` {aqSc := aq, rlSc := rl, …}; `ldres += [i]`; `scSeen := true` |
| `LExFail` | if `¬scSeen`, push `scFail`; in every case `scSeen := true` |
| `LAmoLd aq b tvs a` | close a pending AMO as `ld`; then `amo := some (aq, b, rdat, T(a))` |
| `LAmoSt rl b d a v` | push ONE `amo` {aqSc := pending aq, rlSc := rl, ddep := T(v)}; `ldres += [i]`; `amo := none` |
| `LFence pr pw sr sw` | push `fence ⟨pr, pw, false, false, sr, sw, false, false⟩` |
| `LRegW rd srcs` | `taint rd := T(srcs)` |
| `LCtrl srcs` | `ctl ++= T(srcs)` |
| `LInstr` | close a pending AMO as `ld`; `ii += 1`; `ldres := []`; `scSeen := false` |
| `LIFetch`, `LSilent` | nothing |
| `LFenceI`, `LDev`, `LCmo` (and the fused `LRmw` until PURGE) | nothing: outside the scope (`PLabel.cmpOk`) |

An `LAmoSt` with no pending read (out of shape) builds nothing.  An event's size is its byte count (`|tvs|` or
`|data|`; an `amo` takes its read's).  `bClose` closes a pending AMO read at the end of the stream as an `ld`.
`evsOf L` is a hart's event list; `execOf img Ls g` is the execution, with initial memory the image and no I/O
regions.

**Faithfulness notes (the builder is in the trusted base, plan §1.8).**
* Program order is per INSTRUCTION: `ii` counts `LInstr`, so the events one instruction emits (misaligned pieces,
  FENCE.TSO's two fences) share `ii` and are unordered, as `Ref.lean`'s header requires (rvwmo.adoc's components).
* Zalasr (decisions Q1, [OWN.P9]): `LLoad aq rl`/`LStore aq rl` map to RCsc `aqSc`/`rlSc` (unpriv_zalasr.adoc:68–69,
  :122–123).  On Sail streams `aq = rl = false` (Zalasr is not in the model); the mapping keeps the label level
  covered for the generic completeness theorem, which quantifies over all streams.
* LR/SC/AMO annotations arrive as Emit computes them (LR `(aq, aq && rl)`, SC `(aq && rl, rl)`, AMO aq on the read
  and rl on the write; `Emit.lean`, `akAcq`/`akStrong`/`akRel`), and are copied.
* A failed SC is ONE `scFail` per SC instruction: the end-of-SC `LExFail` after a success, or the boundary `LExFail`
  after a memory-level `.Err` failure, adds nothing (`scSeen`; `bStep_oneSc`).
* The FENCE i/o bits are false: Sail drops them at decode; lossless because `execOf` has no I/O regions.
* WEAKER (fewer dependencies, sound for forbidden verdicts): a failed `amocas` read (closed as `ld`) is not in
  `ldres` when its `rd` is written; a failed SC's `rd` gets Emit's `LRegW rd []`.
* Answer timestamps in `tvs` are ignored (`tvBytes`): `evsOf`, `execOf`, `shapeOk`, `StreamOk` are invariant under
  `PLabel.erase` (`evsOf_erase`, `execOf_erase`, `streamOk_erase`).

## Shape and scope (`shapeOk`, `StreamOk`)

`shapeOk L` (a left-to-right scanner, `shStep`): every `LAmoSt` follows a pending `LAmoLd` at the same base with
`|tvs| = |data|`, with only `LSilent`/`LRegW`/`LCtrl` in between (an `LInstr` ends a pending read: failed `amocas`);
in each instruction window an `LExStore` is the first exclusive write label; write data is nonempty; every memory
base is ≥ 0.  `StreamOk img L` adds the scope (`cmpOk`) and image fetches (`imgFetch`, the body of `fetchOk`).

SCOPE (decisions Q2): no FENCE.I, fetch-image-only, NA-6 single-size (a hypothesis of the completeness theorem, not
of this file), no devices, no CMOs.

## Contents

1. `BSt`, `bStep`, `bClose`, `evsOf`, `execOf`.
2. `shapeOk`, `imgFetch`, `StreamOk`.
3. Builder lemmas: `evsOf_prefix`, `evsOf_deps_fixed`, `bStep_ii_mono`, `bStep_deps_lt` (with `evsOf_wf`),
   `bStep_oneSc`, and the shape facts `shape_amo`, `shape_scFirst`.
4. `lins`/`respects`/`lins_complete` (moved from `RefCheck.lean`, names unchanged), `gmo_mem_lins`, and the stream
   candidate check `streamForbidB_sound`.
5. Sanity over hand-written streams: `rs_mpFF_forbidden`, `rs_mp_allowed` (`decide +kernel`).

No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.Ref
import Weak.Prom.Machine
import Weak.Prom.ProgRun

namespace Weak.Prom.Ref

/-! ## 1. The builder -/

/-- The builder's state along one hart's stream. -/
structure BSt where
  /-- The dynamic instruction index: the number of `LInstr` so far (program order, `poS`). -/
  ii : Nat := 0
  /-- The events so far, in creation order (an event's index is its position). -/
  evs : List Ev := []
  /-- Register key ↦ the memory events its value syntactically depends on. -/
  taint : Nat → List Nat := fun _ => []
  /-- This instruction's results (`DLdRes`): its `ld`/`lr`/`sc`/`amo` events. -/
  ldres : List Nat := []
  /-- The control-dependency sources so far (rule 11). -/
  ctl : List Nat := []
  /-- A pending AMO read (an `LAmoLd` whose `LAmoSt` has not come): aq, address, bytes read, address dependency. -/
  amo : Option (Bool × Nat × List Nat × List Nat) := none
  /-- This instruction has had an exclusive write label (`LExStore` or `LExFail`). -/
  scSeen : Bool := false

/-- `T(srcs)`: the events the sources depend on (`DReg r` ↦ `taint r`, `DLdRes` ↦ `ldres`). -/
def BSt.srcs (b : BSt) (ds : List Dsrc) : List Nat :=
  ds.flatMap fun
    | .DReg r => b.taint r
    | .DLdRes => b.ldres

/-- Append the event `e`; its index is `b.evs.length`. -/
def BSt.push (b : BSt) (e : Ev) : BSt := { b with evs := b.evs ++ [e] }

/-- The bytes of the answers (the timestamps dropped). -/
def tvBytes (tvs : List (Nat × BitVec 8)) : List Nat := tvs.map fun tv => tv.2.toNat

/-- The bytes written. -/
def wBytesOf (d : List (BitVec 8)) : List Nat := d.map BitVec.toNat

/-- A pending AMO read with no write becomes a plain `ld` with its acquire bit (a failed `amocas` that writes
nothing back; WEAKER than Zacas, which treats it as an AMO). -/
def BSt.closeAmo (b : BSt) : BSt :=
  match b.amo with
  | none => b
  | some (aq, pa, rd, ad) =>
    { b.push ⟨{ kind := .ld, ii := b.ii, sz := rd.length, aqSc := aq, adep := ad, cdep := b.ctl }, pa, rd, []⟩ with
      amo := none }

/-- **THE BUILDER STEP** (the table in the header). -/
def bStep (b : BSt) : PLabel → BSt
  | .LLoad aq rl x tvs asrc =>
    { b.push ⟨{ kind := .ld, ii := b.ii, sz := tvs.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
                cdep := b.ctl }, x.toNat, tvBytes tvs, []⟩ with
      ldres := b.ldres ++ [b.evs.length] }
  | .LStore aq rl x d asrc vsrc =>
    b.push ⟨{ kind := .st, ii := b.ii, sz := d.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
              ddep := b.srcs vsrc, cdep := b.ctl }, x.toNat, [], wBytesOf d⟩
  | .LExLoad aq rl x tvs asrc =>
    { b.push ⟨{ kind := .lr, ii := b.ii, sz := tvs.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
                cdep := b.ctl }, x.toNat, tvBytes tvs, []⟩ with
      ldres := b.ldres ++ [b.evs.length] }
  | .LExStore aq rl x d asrc vsrc =>
    { b.push ⟨{ kind := .sc, ii := b.ii, sz := d.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
                ddep := b.srcs vsrc, cdep := b.ctl }, x.toNat, [], wBytesOf d⟩ with
      ldres := b.ldres ++ [b.evs.length], scSeen := true }
  | .LExFail =>
    if b.scSeen then b else { b.push ⟨{ kind := .scFail, ii := b.ii, sz := 0 }, 0, [], []⟩ with scSeen := true }
  | .LAmoLd aq x tvs asrc =>
    { b.closeAmo with amo := some (aq, x.toNat, tvBytes tvs, b.srcs asrc) }
  | .LAmoSt rl _ d _ vsrc =>
    match b.amo with
    | some (aq, pa, rd, ad) =>
      { b.push ⟨{ kind := .amo, ii := b.ii, sz := rd.length, aqSc := aq, rlSc := rl, adep := ad,
                  ddep := b.srcs vsrc, cdep := b.ctl }, pa, rd, wBytesOf d⟩ with
        ldres := b.ldres ++ [b.evs.length], amo := none }
    | none => b
  | .LFence pr pw sr sw =>
    b.push ⟨{ kind := .fence ⟨pr, pw, false, false, sr, sw, false, false⟩, ii := b.ii, sz := 0 }, 0, [], []⟩
  | .LRegW rd srcs => { b with taint := fun r => if r = rd then b.srcs srcs else b.taint r }
  | .LCtrl srcs => { b with ctl := b.ctl ++ b.srcs srcs }
  | .LInstr => { b.closeAmo with ii := b.ii + 1, ldres := [], scSeen := false }
  | _ => b

/-- The end of the stream: a pending AMO read becomes an `ld`. -/
def bClose (b : BSt) : BSt := b.closeAmo

/-- A hart's events: the builder over its stream. -/
def evsOf (L : List PLabel) : List Ev := (bClose (L.foldl bStep {})).evs

/-- **THE EXECUTION OF THE STREAMS** `Ls` with global memory order `g`: the initial memory is the image (0 where it
has no byte), no I/O regions, hart `h`'s events `evsOf Ls[h]`. -/
def execOf (img : Image) (Ls : List (List PLabel)) (g : List EvId) : Exec :=
  ⟨fun x => ((img (x : Int)).map BitVec.toNat).getD 0, [], Ls.map evsOf, g⟩

/-! ## 2. Shape and scope -/

/-- The shape scanner's state: the pending AMO read (base, width), and whether this instruction window has had an
exclusive write label. -/
structure ShSt where
  amo : Option (Int × Nat) := none
  sc : Bool := false

/-- One label of the shape scan (`none`: the stream is out of shape).  An `LAmoSt` needs a pending read at its base
and width; while a read is pending only `LSilent`/`LRegW`/`LCtrl`/`LAmoSt`/`LInstr` may come; an `LExStore` must be
the first exclusive write label of its window; written data is nonempty; memory bases are ≥ 0. -/
def shStep (s : ShSt) (l : PLabel) : Option ShSt :=
  match l with
  | .LSilent | .LRegW .. | .LCtrl .. => some s
  | .LInstr => some {}
  | .LAmoSt _ x d _ _ => if s.amo = some (x, d.length) ∧ d ≠ [] then some { s with amo := none } else none
  | .LLoad _ _ x _ _ | .LExLoad _ _ x _ _ => if s.amo = none ∧ 0 ≤ x then some s else none
  | .LStore _ _ x d _ _ => if s.amo = none ∧ 0 ≤ x ∧ d ≠ [] then some s else none
  | .LExStore _ _ x d _ _ =>
    if s.amo = none ∧ 0 ≤ x ∧ d ≠ [] ∧ s.sc = false then some { s with sc := true } else none
  | .LExFail => if s.amo = none then some { s with sc := true } else none
  | .LAmoLd _ x tvs _ => if s.amo = none ∧ 0 ≤ x then some { s with amo := some (x, tvs.length) } else none
  | _ => if s.amo = none then some s else none

/-- The shape scan of a stream. -/
def shRun : ShSt → List PLabel → Option ShSt
  | s, [] => some s
  | s, l :: L => (shStep s l).bind (shRun · L)

/-- **The shape of a stream** (header): what the per-label simulation of the completeness proof needs of a stream
beyond its labels' scope. -/
def shapeOk (L : List PLabel) : Prop := (shRun {} L).isSome = true

/-- A fetch label returns the image's bytes wherever the image has one (the body of `SailS0.fetchOk`,
`SailS0Walk.lean:275`, stated here without Sail). -/
def imgFetch (img : Image) : PLabel → Prop
  | .LIFetch x tvs => ∀ j (hj : j < tvs.length), (img (x + j)).isSome = true → img (x + j) = some (tvs[j]).2
  | _ => True

/-- **A stream in the completeness scope**: every label in scope (no FENCE.I, devices, CMOs), every fetch from the
image, and the stream in shape. -/
def StreamOk (img : Image) (L : List PLabel) : Prop :=
  (∀ l ∈ L, l.cmpOk = true ∧ imgFetch img l) ∧ shapeOk L

/-! ## 3. Builder lemmas -/

section lists

variable {α : Type}

private theorem lt_of_getElem? {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · exact hi
  · rw [List.getElem?_eq_none hi] at h; cases h

private theorem getElem?_append_of {l l' : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    (l ++ l')[i]? = some a := by
  rw [List.getElem?_append_left (lt_of_getElem? h), h]

private theorem getElem?_snoc {l : List α} {a b : α} {i : Nat} (h : (l ++ [a])[i]? = some b) :
    (l[i]? = some b) ∨ (i = l.length ∧ a = b) := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · left; rwa [List.getElem?_append_left hi] at h
  · right
    rw [List.getElem?_append_right hi] at h
    cases hk : i - l.length with
    | zero => rw [hk] at h; simp at h; exact ⟨by omega, h⟩
    | succ k => rw [hk] at h; simp at h

end lists

/-! ### The basic shape of a step: events are only appended; `ii` counts `LInstr` -/

/-- The instruction boundary label. -/
def isInstrL : PLabel → Bool
  | .LInstr => true
  | _ => false

theorem closeAmo_prefix (b : BSt) : b.evs <+: b.closeAmo.evs := by
  unfold BSt.closeAmo; split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

@[simp] theorem closeAmo_ii (b : BSt) : b.closeAmo.ii = b.ii := by unfold BSt.closeAmo; split <;> rfl
@[simp] theorem closeAmo_taint (b : BSt) : b.closeAmo.taint = b.taint := by unfold BSt.closeAmo; split <;> rfl
@[simp] theorem closeAmo_ldres (b : BSt) : b.closeAmo.ldres = b.ldres := by unfold BSt.closeAmo; split <;> rfl
@[simp] theorem closeAmo_ctl (b : BSt) : b.closeAmo.ctl = b.ctl := by unfold BSt.closeAmo; split <;> rfl
@[simp] theorem closeAmo_scSeen (b : BSt) : b.closeAmo.scSeen = b.scSeen := by
  unfold BSt.closeAmo; split <;> rfl
@[simp] theorem closeAmo_amo (b : BSt) : b.closeAmo.amo = none := by
  unfold BSt.closeAmo; split <;> simp_all

theorem closeAmo_of_none {b : BSt} (h : b.amo = none) : b.closeAmo = b := by
  unfold BSt.closeAmo; rw [h]

/-- Events are only ever appended. -/
theorem bStep_prefix (b : BSt) (l : PLabel) : b.evs <+: (bStep b l).evs := by
  cases l <;> simp only [bStep] <;> (try split) <;>
    first | exact List.prefix_refl _ | exact List.prefix_append _ _ | exact closeAmo_prefix b

theorem foldl_prefix (b : BSt) (L : List PLabel) : b.evs <+: (L.foldl bStep b).evs := by
  induction L generalizing b with
  | nil => exact List.prefix_refl _
  | cons l L ih => exact (bStep_prefix b l).trans (ih _)

/-- `ii` counts the `LInstr` labels. -/
theorem bStep_ii (b : BSt) (l : PLabel) : (bStep b l).ii = b.ii + if isInstrL l then 1 else 0 := by
  cases l <;> simp only [isInstrL, Bool.false_eq_true, if_false, if_true, Nat.add_zero] <;>
    first | rfl | (simp only [bStep]; split <;> rfl) | simp [bStep]

/-- **`bStep_ii_mono`**: the instruction index never decreases. -/
theorem bStep_ii_mono (b : BSt) (l : PLabel) : b.ii ≤ (bStep b l).ii := by
  rw [bStep_ii]; omega

theorem foldl_ii_mono (b : BSt) (L : List PLabel) : b.ii ≤ (L.foldl bStep b).ii := by
  induction L generalizing b with
  | nil => exact Nat.le_refl _
  | cons l L ih => exact Nat.le_trans (bStep_ii_mono b l) (ih _)

/-- **`evsOf_prefix`**: the events built from a prefix of the stream are a prefix of the stream's events. -/
theorem evsOf_prefix (L : List PLabel) (k : Nat) : ((L.take k).foldl bStep {}).evs <+: evsOf L := by
  unfold evsOf bClose
  have h := foldl_prefix ((L.take k).foldl bStep {}) (L.drop k)
  rw [← List.foldl_append, List.take_append_drop] at h
  exact h.trans (closeAmo_prefix _)

/-- **`evsOf_deps_fixed`**: an event — its kind, address, bytes and dependency lists — is fixed when it is pushed:
the event at index `i` after a prefix of the stream is the stream's event `i`. -/
theorem evsOf_deps_fixed (L : List PLabel) (k i : Nat) (e : Ev)
    (h : ((L.take k).foldl bStep {}).evs[i]? = some e) : (evsOf L)[i]? = some e := by
  obtain ⟨t, ht⟩ := evsOf_prefix L k
  rw [← ht]; exact getElem?_append_of h

/-! ### Dependencies point to earlier memory events -/

/-- Every index in `ds` names a memory event of `evs`. -/
def depsIn (evs : List Ev) (ds : List Nat) : Prop :=
  ∀ j ∈ ds, ∃ e, evs[j]? = some e ∧ e.sk.kind.isMem = true

theorem depsIn_nil (evs : List Ev) : depsIn evs [] := fun _ hj => nomatch hj

theorem depsIn_append {evs : List Ev} {ds ds' : List Nat} (h : depsIn evs ds) (h' : depsIn evs ds') :
    depsIn evs (ds ++ ds') := by
  intro j hj
  rcases List.mem_append.1 hj with hj | hj
  · exact h j hj
  · exact h' j hj

theorem depsIn_mono {evs : List Ev} {ds : List Nat} (h : depsIn evs ds) (es : List Ev) : depsIn (evs ++ es) ds := by
  intro j hj
  obtain ⟨e, he, hm⟩ := h j hj
  exact ⟨e, getElem?_append_of he, hm⟩

theorem depsIn_self {evs : List Ev} {e : Ev} (hm : e.sk.kind.isMem = true) : depsIn (evs ++ [e]) [evs.length] := by
  intro j hj
  rw [List.mem_singleton] at hj
  subst hj
  exact ⟨e, List.getElem?_concat_length, hm⟩

/-- The events' facts the builder maintains: every dependency of an event is an EARLIER memory event of an
instruction no later than its own. -/
def EvsWf (evs : List Ev) : Prop :=
  ∀ (i : Nat) (e : Ev), evs[i]? = some e → ∀ j ∈ e.sk.adep ++ e.sk.ddep ++ e.sk.cdep,
    j < i ∧ ∃ e', evs[j]? = some e' ∧ e'.sk.kind.isMem = true ∧ e'.sk.ii ≤ e.sk.ii

theorem EvsWf.snoc {evs : List Ev} {e : Ev} (hw : EvsWf evs) (hii : ∀ e' ∈ evs, e'.sk.ii ≤ e.sk.ii)
    (hd : depsIn evs (e.sk.adep ++ e.sk.ddep ++ e.sk.cdep)) : EvsWf (evs ++ [e]) := by
  intro i e' he' j hj
  rcases getElem?_snoc he' with he | ⟨rfl, rfl⟩
  · obtain ⟨hji, e'', h'', hm, hle⟩ := hw i e' he j hj
    exact ⟨hji, e'', getElem?_append_of h'', hm, hle⟩
  · obtain ⟨e'', h'', hm⟩ := hd j hj
    exact ⟨lt_of_getElem? h'', e'', getElem?_append_of h'', hm, hii e'' (List.mem_of_getElem? h'')⟩

/-- **The builder's invariant** (`bStep_deps_lt`): `taint`, `ldres`, `ctl` and the pending AMO's address dependency
only ever hold memory events already built; every event depends only on earlier memory events; instruction indices
are sorted and at most the current one. -/
structure BSt.Wf (b : BSt) : Prop where
  taint : ∀ r, depsIn b.evs (b.taint r)
  ldres : depsIn b.evs b.ldres
  ctl : depsIn b.evs b.ctl
  amo : ∀ p, b.amo = some p → depsIn b.evs p.2.2.2
  evs : EvsWf b.evs
  ii : ∀ e ∈ b.evs, e.sk.ii ≤ b.ii
  sorted : b.evs.Pairwise fun e e' => e.sk.ii ≤ e'.sk.ii

theorem BSt.srcs_depsIn {b : BSt} (hb : b.Wf) (ds : List Dsrc) : depsIn b.evs (b.srcs ds) := by
  intro j hj
  simp only [BSt.srcs, List.mem_flatMap] at hj
  obtain ⟨d, -, hd⟩ := hj
  cases d with
  | DReg r => exact hb.taint r j hd
  | DLdRes => exact hb.ldres j hd

theorem empty_wf : ({} : BSt).Wf :=
  ⟨fun _ => depsIn_nil _, depsIn_nil _, depsIn_nil _, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
    (fun _ h => nomatch h), List.Pairwise.nil⟩

/-- Pushing an event of the current instruction whose dependencies are built memory events. -/
theorem BSt.Wf.push {b : BSt} (hb : b.Wf) {e : Ev} (hii : e.sk.ii = b.ii)
    (hd : depsIn b.evs (e.sk.adep ++ e.sk.ddep ++ e.sk.cdep)) : (b.push e).Wf where
  taint r := depsIn_mono (hb.taint r) _
  ldres := depsIn_mono hb.ldres _
  ctl := depsIn_mono hb.ctl _
  amo p h := depsIn_mono (hb.amo p h) _
  evs := hb.evs.snoc (fun e' he' => hii ▸ hb.ii e' he') hd
  ii e' he' := by
    rcases List.mem_append.1 he' with h | h
    · exact hb.ii e' h
    · rw [List.mem_singleton] at h; subst h; exact Nat.le_of_eq hii
  sorted := by
    refine List.pairwise_append.2 ⟨hb.sorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc; subst hc
    exact hii ▸ hb.ii a ha

/-- Pushing a memory event that is one of this instruction's results. -/
theorem BSt.Wf.pushRes {b : BSt} (hb : b.Wf) {e : Ev} (hii : e.sk.ii = b.ii) (hm : e.sk.kind.isMem = true)
    (hd : depsIn b.evs (e.sk.adep ++ e.sk.ddep ++ e.sk.cdep)) (sc : Bool)
    (am : Option (Bool × Nat × List Nat × List Nat))
    (ham : am = none ∨ am = b.amo) :
    { b.push e with ldres := b.ldres ++ [b.evs.length], scSeen := sc, amo := am }.Wf := by
  have hp := hb.push hii hd
  refine ⟨hp.taint, depsIn_append hp.ldres (depsIn_self hm), hp.ctl, ?_, hp.evs, hp.ii, hp.sorted⟩
  intro p h
  rcases ham with rfl | rfl
  · cases h
  · exact hp.amo p h

theorem BSt.Wf.closeAmo {b : BSt} (hb : b.Wf) : b.closeAmo.Wf := by
  unfold BSt.closeAmo
  split
  · exact hb
  · rename_i aq pa rd ad hamo
    have hd : depsIn b.evs ad := hb.amo _ hamo
    have hp := hb.push (e := ⟨{ kind := .ld, ii := b.ii, sz := rd.length, aqSc := aq, adep := ad, cdep := b.ctl },
      pa, rd, []⟩) rfl (depsIn_append (depsIn_append hd (depsIn_nil _)) hb.ctl)
    exact ⟨hp.taint, hp.ldres, hp.ctl, (fun _ h => nomatch h), hp.evs, hp.ii, hp.sorted⟩

/-- **`bStep_deps_lt`**: the builder's invariant is kept by every label — `taint`, `ldres` and `ctl` only ever hold
earlier memory events, so every dependency of an event is an earlier memory event. -/
theorem bStep_deps_lt {b : BSt} (hb : b.Wf) (l : PLabel) : (bStep b l).Wf := by
  have hs := BSt.srcs_depsIn hb
  cases l
  case LLoad aq rl x tvs asrc =>
    exact hb.pushRes rfl rfl (depsIn_append (depsIn_append (hs _) (depsIn_nil _)) hb.ctl) b.scSeen b.amo (.inr rfl)
  case LExLoad aq rl x tvs asrc =>
    exact hb.pushRes rfl rfl (depsIn_append (depsIn_append (hs _) (depsIn_nil _)) hb.ctl) b.scSeen b.amo (.inr rfl)
  case LExStore aq rl x d asrc vsrc =>
    exact hb.pushRes rfl rfl (depsIn_append (depsIn_append (hs _) (hs _)) hb.ctl) true b.amo (.inr rfl)
  case LStore aq rl x d asrc vsrc =>
    exact hb.push rfl (depsIn_append (depsIn_append (hs _) (hs _)) hb.ctl)
  case LFence pr pw sr sw => exact hb.push rfl (depsIn_nil _)
  case LExFail =>
    simp only [bStep]
    split
    · exact hb
    · have hp := hb.push (e := ⟨{ kind := .scFail, ii := b.ii, sz := 0 }, 0, [], []⟩) rfl (depsIn_nil _)
      exact ⟨hp.taint, hp.ldres, hp.ctl, hp.amo, hp.evs, hp.ii, hp.sorted⟩
  case LAmoLd aq x tvs asrc =>
    have hc := hb.closeAmo
    obtain ⟨t, ht⟩ := closeAmo_prefix b
    have hd : depsIn b.closeAmo.evs (b.srcs asrc) := ht ▸ depsIn_mono (hs asrc) t
    refine ⟨hc.taint, hc.ldres, hc.ctl, ?_, hc.evs, hc.ii, hc.sorted⟩
    intro p hp
    cases hp
    exact hd
  case LAmoSt rl x d asrc vsrc =>
    simp only [bStep]
    split
    · rename_i aq pa rd ad hamo
      exact hb.pushRes rfl rfl (depsIn_append (depsIn_append (hb.amo _ hamo) (hs _)) hb.ctl) b.scSeen none (.inl rfl)
    · exact hb
  case LRegW rd srcs =>
    refine ⟨fun r => ?_, hb.ldres, hb.ctl, hb.amo, hb.evs, hb.ii, hb.sorted⟩
    show depsIn b.evs (if r = rd then b.srcs srcs else b.taint r)
    split
    · exact hs srcs
    · exact hb.taint r
  case LCtrl srcs => exact ⟨hb.taint, hb.ldres, depsIn_append hb.ctl (hs srcs), hb.amo, hb.evs, hb.ii, hb.sorted⟩
  case LInstr =>
    have hc := hb.closeAmo
    refine ⟨hc.taint, depsIn_nil _, hc.ctl, hc.amo, hc.evs, fun e he => ?_, hc.sorted⟩
    have := hc.ii e he
    simp only [closeAmo_ii] at this
    show e.sk.ii ≤ b.ii + 1
    omega
  all_goals exact hb

theorem foldl_wf {b : BSt} (hb : b.Wf) (L : List PLabel) : (L.foldl bStep b).Wf := by
  induction L generalizing b with
  | nil => exact hb
  | cons l L ih => exact ih (bStep_deps_lt hb l)

/-- The builder's invariant on a whole stream (`bStep_deps_lt` along it): every dependency of event `i` of `evsOf L`
is an earlier memory event `j < i`, of an instruction no later than event `i`'s. -/
theorem evsOf_wf (L : List PLabel) : EvsWf (evsOf L) := (foldl_wf empty_wf L).closeAmo.evs

/-- The events' instruction indices are sorted. -/
theorem evsOf_sorted (L : List PLabel) : (evsOf L).Pairwise fun e e' => e.sk.ii ≤ e'.sk.ii :=
  (foldl_wf empty_wf L).closeAmo.sorted

/-! ### One `sc` or `scFail` per SC instruction -/

/-- The SC instruction kinds. -/
def Kind.isScI : Kind → Bool
  | .sc | .scFail => true
  | _ => false

/-- The exclusive write labels (an SC instruction's). -/
def isScLab : PLabel → Bool
  | .LExStore .. | .LExFail => true
  | _ => false

/-- The number of `sc`/`scFail` events of instruction `n`. -/
def scCnt (evs : List Ev) (n : Nat) : Nat := (evs.filter fun e => e.sk.ii == n && e.sk.kind.isScI).length

theorem scCnt_snoc (evs : List Ev) (e : Ev) (n : Nat) :
    scCnt (evs ++ [e]) n = scCnt evs n + if e.sk.ii = n ∧ e.sk.kind.isScI = true then 1 else 0 := by
  unfold scCnt
  rw [List.filter_append, List.length_append]
  congr 1
  by_cases h : e.sk.ii = n ∧ e.sk.kind.isScI = true
  · rw [if_pos h, List.filter_cons_of_pos (by simp [h.1, h.2])]; rfl
  · rw [if_neg h, List.filter_cons_of_neg (by simpa using h)]; rfl

theorem scCnt_prefix {evs evs' : List Ev} (h : evs <+: evs') (n : Nat) : scCnt evs n ≤ scCnt evs' n := by
  obtain ⟨t, rfl⟩ := h
  unfold scCnt
  rw [List.filter_append, List.length_append]
  omega

theorem scCnt_closeAmo (b : BSt) (n : Nat) : scCnt b.closeAmo.evs n = scCnt b.evs n := by
  unfold BSt.closeAmo; split
  · rfl
  · simp [BSt.push, scCnt_snoc, Kind.isScI]

/-- The shape scanner and the builder agree (`shInv_step`): the exclusive-write flag; the pending AMO read's address
and width; the `sc`/`scFail` count of each instruction (at most one; exactly `scSeen` for the current one). -/
structure ShInv (s : ShSt) (b : BSt) : Prop where
  sc : s.sc = b.scSeen
  amo : s.amo.map (fun p => (p.1.toNat, p.2)) = b.amo.map (fun a => (a.2.1, a.2.2.1.length))
  base : ∀ x n, s.amo = some (x, n) → 0 ≤ x
  old : ∀ n, n < b.ii → scCnt b.evs n ≤ 1
  cur : scCnt b.evs b.ii = if b.scSeen then 1 else 0
  new : ∀ n, b.ii < n → scCnt b.evs n = 0

theorem shInv_init : ShInv {} {} :=
  ⟨rfl, rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), rfl, fun _ _ => rfl⟩

theorem ShInv.amo_none {s : ShSt} {b : BSt} (h : ShInv s b) (hs : s.amo = none) : b.amo = none := by
  have := h.amo
  rw [hs, Option.map_none] at this
  exact Option.map_eq_none_iff.1 this.symm

/-- A step that changes neither the flag, the AMO slot nor `ii`, and pushes no `sc`/`scFail`. -/
theorem ShInv.same {s : ShSt} {b b' : BSt} (h : ShInv s b) (hsc : b'.scSeen = b.scSeen) (hamo : b'.amo = b.amo)
    (hii : b'.ii = b.ii) (hcnt : ∀ n, scCnt b'.evs n = scCnt b.evs n) : ShInv s b' :=
  ⟨hsc ▸ h.sc, hamo ▸ h.amo, h.base, fun n hn => hcnt n ▸ h.old n (hii ▸ hn),
    by rw [hcnt, hii, hsc]; exact h.cur, fun n hn => hcnt n ▸ h.new n (hii ▸ hn)⟩

/-- Pushing an `sc`/`scFail` event of the current instruction when it has none yet. -/
theorem ShInv.pushSc {s : ShSt} {b : BSt} (h : ShInv s b) (hsc : b.scSeen = false) {e : Ev} (hii : e.sk.ii = b.ii)
    (hk : e.sk.kind.isScI = true) {b' : BSt} (hevs : b'.evs = b.evs ++ [e]) (hsc' : b'.scSeen = true)
    (hamo : b'.amo = b.amo) (hii' : b'.ii = b.ii) : ShInv { s with sc := true } b' := by
  have hc : ∀ n, scCnt b'.evs n = scCnt b.evs n + if n = b.ii then 1 else 0 := by
    intro n; rw [hevs, scCnt_snoc, hii]
    by_cases hn : n = b.ii
    · subst hn; simp [hk]
    · rw [if_neg (fun h' => hn h'.1.symm), if_neg hn]
  refine ⟨hsc'.symm, hamo ▸ h.amo, h.base, fun n hn => ?_, ?_, fun n hn => ?_⟩
  · rw [hc, if_neg (by omega)]; exact h.old n (hii' ▸ hn)
  · rw [hii', hc, if_pos rfl, h.cur, hsc, hsc']; rfl
  · rw [hc, if_neg (by omega)]; exact h.new n (hii' ▸ hn)

theorem shInv_step {s s' : ShSt} {b : BSt} (h : ShInv s b) {l : PLabel} (hs : shStep s l = some s') :
    ShInv s' (bStep b l) := by
  have noSc : ∀ (e : Ev), e.sk.kind.isScI = false → ∀ n, scCnt (b.evs ++ [e]) n = scCnt b.evs n := by
    intro e he n; rw [scCnt_snoc]; simp [he]
  cases l
  case LSilent => cases hs; exact h
  case LRegW rd srcs => cases hs; exact h.same rfl rfl rfl (fun _ => rfl)
  case LCtrl srcs => cases hs; exact h.same rfl rfl rfl (fun _ => rfl)
  case LInstr =>
    cases hs
    refine ⟨rfl, ?_, (fun _ _ h' => nomatch h'), fun n hn => ?_, ?_, fun n hn => ?_⟩
    · show none = (b.closeAmo.amo).map _
      rw [closeAmo_amo]; rfl
    · have hn' : n < b.ii + 1 := hn
      show scCnt b.closeAmo.evs n ≤ 1
      rw [scCnt_closeAmo]
      rcases Nat.lt_or_ge n b.ii with h1 | h1
      · exact h.old n h1
      · have : n = b.ii := by omega
        subst this; rw [h.cur]; split <;> omega
    · show scCnt b.closeAmo.evs (b.ii + 1) = 0
      rw [scCnt_closeAmo]; exact h.new _ (by omega)
    · have hn' : b.ii + 1 < n := hn
      show scCnt b.closeAmo.evs n = 0
      rw [scCnt_closeAmo]; exact h.new n (by omega)
  case LAmoSt rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      have hm := h.amo
      rw [hc.1] at hm
      obtain ⟨⟨aq, pa, rd, ad⟩, hb, hp⟩ := Option.map_eq_some_iff.1 hm.symm
      simp only [bStep, hb]
      refine ⟨h.sc, rfl, (fun _ _ h' => nomatch h'), fun n hn => ?_, ?_, fun n hn => ?_⟩
      · show scCnt (b.evs ++ [_]) n ≤ 1
        rw [noSc _ rfl]; exact h.old n hn
      · show scCnt (b.evs ++ [_]) b.ii = if b.scSeen then 1 else 0
        rw [noSc _ rfl]; exact h.cur
      · show scCnt (b.evs ++ [_]) n = 0
        rw [noSc _ rfl]; exact h.new n hn
    · cases hs
  case LAmoLd aq x tvs asrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      have hb := h.amo_none hc.1
      simp only [bStep, closeAmo_of_none hb]
      refine ⟨h.sc, ?_, ?_, h.old, h.cur, h.new⟩
      · simp [tvBytes]
      · intro x' n h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; exact hc.2
    · cases hs
  case LExStore aq rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      exact h.pushSc (h.sc ▸ hc.2.2.2) rfl rfl rfl rfl rfl rfl
    · cases hs
  case LExFail =>
    simp only [shStep] at hs
    split at hs
    · cases hs
      simp only [bStep]
      split
      · rename_i hseen
        exact ⟨hseen.symm, h.amo, h.base, h.old, h.cur, h.new⟩
      · rename_i hseen
        exact h.pushSc (by simpa using hseen) rfl rfl rfl rfl rfl rfl
    · cases hs
  case LLoad aq rl x tvs asrc =>
    simp only [shStep] at hs
    split at hs
    · cases hs; exact h.same rfl rfl rfl (noSc _ rfl)
    · cases hs
  case LExLoad aq rl x tvs asrc =>
    simp only [shStep] at hs
    split at hs
    · cases hs; exact h.same rfl rfl rfl (noSc _ rfl)
    · cases hs
  case LStore aq rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · cases hs; exact h.same rfl rfl rfl (noSc _ rfl)
    · cases hs
  case LFence pr pw sr sw =>
    simp only [shStep] at hs
    split at hs
    · cases hs; exact h.same rfl rfl rfl (noSc _ rfl)
    · cases hs
  all_goals
    simp only [shStep] at hs
    split at hs
    · cases hs; exact h
    · cases hs

theorem shInv_run {s s' : ShSt} {b : BSt} (h : ShInv s b) {L : List PLabel} (hs : shRun s L = some s') :
    ShInv s' (L.foldl bStep b) := by
  induction L generalizing s b with
  | nil => cases hs; exact h
  | cons l L ih =>
    simp only [shRun, Option.bind_eq_some_iff] at hs
    obtain ⟨s1, h1, h2⟩ := hs
    exact ih (shInv_step h h1) h2

theorem shRun_append (s : ShSt) (L L' : List PLabel) : shRun s (L ++ L') = (shRun s L).bind (shRun · L') := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [List.cons_append, shRun]
    cases shStep s l <;> simp [ih]

/-- A stream in shape has its scanner and builder in agreement before each label, and the label scans. -/
theorem shapeOk_at {L : List PLabel} (hL : shapeOk L) {k : Nat} {l : PLabel} (hk : L[k]? = some l) :
    ∃ s s', shRun {} (L.take k) = some s ∧ shStep s l = some s' ∧ ShInv s ((L.take k).foldl bStep {}) := by
  have hlen := lt_of_getElem? hk
  have hdrop : L.drop k = l :: L.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    rw [List.getElem?_eq_getElem hlen] at hk
    cases hk; rfl
  have h := hL
  unfold shapeOk at h
  rw [← List.take_append_drop k L, hdrop, shRun_append] at h
  cases h1 : shRun {} (L.take k) with
  | none => rw [h1] at h; simp at h
  | some s =>
    rw [h1] at h
    simp only [Option.bind_some, shRun] at h
    cases h2 : shStep s l with
    | none => rw [h2] at h; simp at h
    | some s' => exact ⟨s, s', rfl, h2, shInv_run shInv_init h1⟩

/-- **The AMO pairing** of a stream in shape: at each `LAmoSt` the builder holds a pending read at its base and
width. -/
theorem shape_amo {L : List PLabel} (hL : shapeOk L) {k : Nat} {rl : Bool} {x : Int} {d : List (BitVec 8)}
    {a v : List Dsrc} (hk : L[k]? = some (.LAmoSt rl x d a v)) :
    ∃ aq rd ad, ((L.take k).foldl bStep {}).amo = some (aq, x.toNat, rd, ad) ∧ rd.length = d.length ∧
      d ≠ [] ∧ 0 ≤ x := by
  obtain ⟨s, s', -, hs, hi⟩ := shapeOk_at hL hk
  simp only [shStep] at hs
  split at hs
  · rename_i hc
    have hm := hi.amo
    rw [hc.1] at hm
    obtain ⟨⟨aq, pa, rd, ad⟩, hb, hp⟩ := Option.map_eq_some_iff.1 hm.symm
    simp only [Prod.mk.injEq] at hp
    exact ⟨aq, rd, ad, by rw [hb, hp.1], hp.2, hc.2, hi.base _ _ hc.1⟩
  · cases hs

/-- In a stream in shape, an `LExStore` is the first exclusive write label of its instruction. -/
theorem shape_scFirst {L : List PLabel} (hL : shapeOk L) {k : Nat} {aq rl : Bool} {x : Int} {d : List (BitVec 8)}
    {a v : List Dsrc} (hk : L[k]? = some (.LExStore aq rl x d a v)) :
    ((L.take k).foldl bStep {}).scSeen = false := by
  obtain ⟨s, s', -, hs, hi⟩ := shapeOk_at hL hk
  simp only [shStep] at hs
  split at hs
  · rename_i hc; rw [← hi.sc]; exact hc.2.2.2
  · cases hs

/-- **`bStep_oneSc`**: in a stream in shape, the instruction of every exclusive write label (`LExStore`/`LExFail`)
has exactly one `sc` or `scFail` event. -/
theorem bStep_oneSc {L : List PLabel} (hL : shapeOk L) {k : Nat} {l : PLabel} (hk : L[k]? = some l)
    (hl : isScLab l = true) : scCnt (evsOf L) ((L.take k).foldl bStep {}).ii = 1 := by
  obtain ⟨s, s', -, h2, hi⟩ := shapeOk_at hL hk
  generalize hb : (L.take k).foldl bStep {} = b at hi ⊢
  have hi' := shInv_step hi h2
  -- after the label, `scSeen`: its instruction has one
  have hseen : (bStep b l).scSeen = true := by
    cases l <;> simp [isScLab] at hl
    · rfl
    · simp only [bStep]
      split
      · assumption
      · rfl
  have hii : (bStep b l).ii = b.ii := by
    rw [bStep_ii]; cases l <;> simp_all [isScLab, isInstrL]
  have hone : scCnt (bStep b l).evs b.ii = 1 := by rw [← hii, hi'.cur, hseen]; rfl
  -- the rest of the stream keeps it
  have htake : L.take (k + 1) = L.take k ++ [l] := by rw [List.take_add_one, hk]; rfl
  have hpre : (bStep b l).evs <+: evsOf L := by
    have := evsOf_prefix L (k + 1)
    rwa [htake, List.foldl_append, hb, List.foldl_cons, List.foldl_nil] at this
  have hge := scCnt_prefix hpre b.ii
  -- and adds none: the scanner and the builder agree on the whole stream
  obtain ⟨sL, hsL⟩ := Option.isSome_iff_exists.1 hL
  have hall := shInv_run shInv_init hsL
  have hle : scCnt (evsOf L) b.ii ≤ 1 := by
    unfold evsOf bClose
    rw [scCnt_closeAmo]
    have hmono : b.ii ≤ (L.foldl bStep {}).ii := by
      have := foldl_ii_mono ((L.take k).foldl bStep {}) (L.drop k)
      rwa [← List.foldl_append, List.take_append_drop, hb] at this
    rcases Nat.lt_or_ge b.ii (L.foldl bStep {}).ii with h3 | h3
    · exact hall.old _ h3
    · have : b.ii = (L.foldl bStep {}).ii := by omega
      rw [this, hall.cur]; split <;> omega
  omega

/-! ### The execution of the streams -/

@[simp] theorem execOf_evs (img : Image) (Ls : List (List PLabel)) (g : List EvId) :
    (execOf img Ls g).evs = Ls.map evsOf := rfl

@[simp] theorem execOf_gmo (img : Image) (Ls : List (List PLabel)) (g : List EvId) : (execOf img Ls g).gmo = g := rfl

@[simp] theorem execOf_io (img : Image) (Ls : List (List PLabel)) (g : List EvId) : (execOf img Ls g).io = [] := rfl

@[simp] theorem isIo_execOf (img : Image) (Ls : List (List PLabel)) (g : List EvId) (e : EvId) :
    isIo (execOf img Ls g) e = false := isIo_nil _ rfl e

/-- Hart `h`'s event `i` of the execution is event `i` of `evsOf Ls[h]`. -/
theorem execOf_ev (img : Image) (Ls : List (List PLabel)) (g : List EvId) (h i : Nat) (L : List PLabel)
    (hL : Ls[h]? = some L) : (execOf img Ls g).ev (h, i) = ((evsOf L)[i]?).getD default := by
  simp [Exec.ev, hL]

/-! ### Answer timestamps do not matter (`PLabel.erase`) -/

@[simp] theorem tvBytes_eraseTs (tvs : List (Nat × BitVec 8)) : tvBytes (eraseTs tvs) = tvBytes tvs := by
  simp [tvBytes, eraseTs]

theorem bStep_erase (b : BSt) (l : PLabel) : bStep b l.erase = bStep b l := by
  cases l <;> first | rfl | simp only [PLabel.erase_LLoad, PLabel.erase_LExLoad, PLabel.erase_LAmoLd, bStep,
    tvBytes_eraseTs, length_eraseTs]

theorem foldl_erase (b : BSt) (L : List PLabel) : (L.map PLabel.erase).foldl bStep b = L.foldl bStep b := by
  induction L generalizing b with
  | nil => rfl
  | cons l L ih => simp only [List.map_cons, List.foldl_cons, bStep_erase, ih]

/-- The events of a stream do not depend on its answer timestamps. -/
theorem evsOf_erase (L : List PLabel) : evsOf (L.map PLabel.erase) = evsOf L := by
  unfold evsOf; rw [foldl_erase]

/-- Streams equal up to answer timestamps have the same execution. -/
theorem execOf_erase {img : Image} {Ls Ls' : List (List PLabel)}
    (h : Ls.map (·.map PLabel.erase) = Ls'.map (·.map PLabel.erase)) (g : List EvId) :
    execOf img Ls g = execOf img Ls' g := by
  have e : ∀ Ls : List (List PLabel), Ls.map evsOf = (Ls.map (·.map PLabel.erase)).map evsOf := by
    intro Ls; rw [List.map_map]; congr 1; funext L; exact (evsOf_erase L).symm
  unfold execOf; rw [e Ls, e Ls', h]

theorem shStep_erase (s : ShSt) (l : PLabel) : shStep s l.erase = shStep s l := by
  cases l <;> first | rfl | simp only [PLabel.erase_LAmoLd, shStep, length_eraseTs]

theorem shapeOk_erase (L : List PLabel) : shapeOk (L.map PLabel.erase) ↔ shapeOk L := by
  have : ∀ s, shRun s (L.map PLabel.erase) = shRun s L := by
    induction L with
    | nil => intro s; rfl
    | cons l L ih => intro s; simp only [List.map_cons, shRun, shStep_erase, ih]
  unfold shapeOk; rw [this]

theorem imgFetch_erase (img : Image) (l : PLabel) : imgFetch img l.erase ↔ imgFetch img l := by
  cases l <;> try exact Iff.rfl
  simp [imgFetch, eraseTs]

/-- The scope of a stream does not depend on its answer timestamps. -/
theorem streamOk_erase (img : Image) (L : List PLabel) : StreamOk img (L.map PLabel.erase) ↔ StreamOk img L := by
  unfold StreamOk
  rw [shapeOk_erase]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, PLabel.cmpOk_erase,
    imgFetch_erase]

/-! ## 4. gmo candidates (`lins`, moved from `RefCheck.lean` with its completeness; names unchanged) -/

/-- Every ordering of `rest` in which no element comes after one it must precede under `rel`. -/
def lins (rel : EvId → EvId → Bool) : Nat → List EvId → List (List EvId)
  | 0, rest => if rest = [] then [[]] else []
  | n + 1, rest =>
      if rest = [] then [[]] else
      (rest.filter (fun e => rest.all (fun a => !rel a e))).flatMap
        (fun e => (lins rel n (rest.filter (fun x => x != e))).map (e :: ·))

/-- A list RESPECTS `rel`: an element it must precede is listed later. -/
def respects (rel : EvId → EvId → Bool) (g : List EvId) : Prop :=
  ∀ a b, rel a b = true → a ∈ g → b ∈ g → pos g a < pos g b

theorem lins_complete (rel : EvId → EvId → Bool) :
    ∀ (g rest : List EvId) (N : Nat), g.Nodup → (∀ x, x ∈ g ↔ x ∈ rest) → respects rel g →
      g.length ≤ N → g ∈ lins rel N rest
  | [], rest, N, _, hm, _, _ => by
    have : rest = [] := List.eq_nil_iff_forall_not_mem.2 (fun x hx => by simpa using (hm x).2 hx)
    subst this
    cases N <;> simp [lins]
  | e :: g', rest, N, hn, hm, hr, hl => by
    cases N with
    | zero => simp at hl
    | succ N =>
      have her : e ∈ rest := (hm e).1 (List.mem_cons_self ..)
      have hne : rest ≠ [] := List.ne_nil_of_mem her
      have hnd := List.nodup_cons.1 hn
      unfold lins
      rw [if_neg hne]
      apply List.mem_flatMap.2
      refine ⟨e, List.mem_filter.2 ⟨her, ?_⟩, List.mem_map.2 ⟨g', ?_, rfl⟩⟩
      · apply List.all_eq_true.2
        intro a ha
        cases hra : rel a e
        · rfl
        · exfalso
          have := hr a e hra ((hm a).2 ha) (List.mem_cons_self ..)
          rw [pos_cons_self] at this
          omega
      · apply lins_complete rel g' _ N hnd.2
        · intro x
          simp only [List.mem_filter, bne_iff_ne, ne_eq]
          constructor
          · intro hx
            exact ⟨(hm x).1 (List.mem_cons_of_mem _ hx), fun h => hnd.1 (h ▸ hx)⟩
          · rintro ⟨hx, hxe⟩
            rcases List.mem_cons.1 ((hm x).2 hx) with h | h
            · exact absurd h hxe
            · exact h
        · intro a b hab ha hb
          have hae : e ≠ a := fun h => hnd.1 (h ▸ ha)
          have hbe : e ≠ b := fun h => hnd.1 (h ▸ hb)
          have := hr a b hab (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
          rw [pos_cons_ne _ _ _ hae, pos_cons_ne _ _ _ hbe] at this
          omega
        · simp at hl; omega

/-- The memory operations of an execution, in identifier order. -/
def memOps (X : Exec) : List EvId := X.ids.filter fun e => (X.sk e).kind.isMem

/-- The gmo of a consistent execution is a linearisation of its memory operations respecting the value-independent
part of ppo. -/
theorem gmo_mem_lins (X : Exec) (h : refCore X) :
    X.gmo ∈ lins (staticOrd X.ids X.sk (isIo X)) (memOps X).length (memOps X) := by
  obtain ⟨hwf, -, hppo, -⟩ := h
  have hmem : ∀ x, x ∈ X.gmo ↔ x ∈ memOps X := by
    intro x
    simp only [memOps, List.mem_filter]
    exact ⟨fun hx => hwf.2.1 x hx, fun hx => hwf.2.2 x hx.1 hx.2⟩
  refine lins_complete _ _ _ _ hwf.1 hmem ?_ (nodup_length_le _ _ hwf.1 (fun x hx => (hmem x).1 hx))
  intro a b hab ha hb
  exact (gB_mem _ _ _ (hppo a (hwf.2.1 a ha).1 b (hwf.2.1 b hb).1
    (ppo_ordered _ _ _ (staticOrd_ppo _ _ _ hab)))).2.2

/-- The gmo candidates of the streams `Ls` (they do not depend on the gmo). -/
def streamCands (img : Image) (Ls : List (List PLabel)) : List (List EvId) :=
  let X := execOf img Ls []
  lins (staticOrd X.ids X.sk (isIo X)) (memOps X).length (memOps X)

theorem execOf_cands {img : Image} {Ls : List (List PLabel)} {g : List EvId} (h : rvwmoRef (execOf img Ls g)) :
    g ∈ streamCands img Ls :=
  gmo_mem_lins (execOf img Ls g) h.1

/-- No gmo makes the streams' execution consistent (a `Bool` for the kernel). -/
def streamForbidB (img : Image) (Ls : List (List PLabel)) : Bool :=
  (streamCands img Ls).all fun g => !refCoreB (execOf img Ls g)

theorem streamForbidB_sound {img : Image} {Ls : List (List PLabel)} (h : streamForbidB img Ls = true)
    (g : List EvId) : ¬ rvwmoRef (execOf img Ls g) := by
  intro hX
  have := List.all_eq_true.1 h g (execOf_cands hX)
  rw [refCoreB_complete _ hX] at this
  cases this

/-- A fetch-free stream of in-scope labels, checked as a `Bool`. -/
def noFetchB (L : List PLabel) : Bool := L.all fun l => l.cmpOk && !(l matches .LIFetch ..)

theorem streamsOk_of {img : Image} {Ls : List (List PLabel)}
    (h : (Ls.all fun L => noFetchB L && (shRun {} L).isSome) = true) : ∀ L ∈ Ls, StreamOk img L := by
  intro L hL
  have hL' := List.all_eq_true.1 h L hL
  simp only [Bool.and_eq_true] at hL'
  refine ⟨fun l hl => ?_, hL'.2⟩
  have hl' := List.all_eq_true.1 hL'.1 l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl'
  refine ⟨hl'.1, ?_⟩
  cases l <;> first | trivial | simp at hl'

/-! ## 5. Sanity: hand-written streams (the shape of Sail's per-instruction emission, no fetch labels) -/

/-- Data locations (the plan's `locX`, `locY`). -/
def rsX : Int := 0x80001000
def rsY : Int := 0x80002000

/-- All-zero initial memory. -/
def rsImg : Image := fun _ => some 0

/-- `sw x5, 0(xa)` with `x5 = 1`: the store, the PC write, the boundary. -/
def rsSw (a : Nat) (x : Int) : List PLabel :=
  [.LStore false false x [1, 0, 0, 0] [.DReg a] [.DReg 5], .LCtrl [], .LInstr]

/-- `lw xd, 0(xa)` answered `v` (4 bytes, little-endian; timestamps 0). -/
def rsLw (d a : Nat) (x : Int) (v : BitVec 8) : List PLabel :=
  [.LLoad false false x [(0, v), (0, 0), (0, 0), (0, 0)] [.DReg a], .LRegW d [.DLdRes], .LCtrl [], .LInstr]

/-- `fence pred, succ`. -/
def rsFence (pr pw sr sw : Bool) : List PLabel := [.LFence pr pw sr sw, .LCtrl [], .LInstr]

/-- MP+fence.w.w+fence.r.rw (`RefTests.lean` `mpFF`), hart 1 reading `y = 1` then `x = 0`. -/
def rsMpFF : List (List PLabel) :=
  [rsSw 6 rsX ++ rsFence false true false true ++ rsSw 7 rsY,
   rsLw 5 6 rsY 1 ++ rsFence true false true true ++ rsLw 7 8 rsX 0]

/-- MP without fences, the same answers. -/
def rsMp : List (List PLabel) :=
  [rsSw 6 rsX ++ rsSw 7 rsY, rsLw 5 6 rsY 1 ++ rsLw 7 8 rsX 0]

/-- **Sanity, forbidden**: MP with fences cannot read `y = 1` then `x = 0` (the streams are in scope). -/
theorem rs_mpFF_forbidden : (∀ L ∈ rsMpFF, StreamOk rsImg L) ∧ ∀ g, ¬ rvwmoRef (execOf rsImg rsMpFF g) :=
  ⟨streamsOk_of (by decide +kernel), streamForbidB_sound (by decide +kernel)⟩

/-- **Sanity, allowed**: without fences it can (gmo: hart 1's `x` load, both stores, hart 1's `y` load). -/
theorem rs_mp_allowed : (∀ L ∈ rsMp, StreamOk rsImg L) ∧ ∃ g, rvwmoRef (execOf rsImg rsMp g) :=
  ⟨streamsOk_of (by decide +kernel), ⟨[(1, 1), (0, 0), (0, 1), (1, 0)], refCoreB_sound _ (by decide +kernel)⟩⟩

end Weak.Prom.Ref
