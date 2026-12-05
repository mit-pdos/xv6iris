/-
Weak/Prom: **the RVWMO spec over label streams** (plan of record rev 2, series U, §1.4 `RefStream.lean`; lane C0,
revised by lane C0′ for decisions Rev 3 deltas 4, 5 and 7).

THE SPEC OF A RUN is the RVWMO reference `Ref.rvwmoRef` (Ref.lean, unchanged) over `execOf img Ls g`: the execution
built from the harts' machine-v2 label streams `Ls` (one `List PLabel` per hart) and a global memory order `g`.  This
file is that builder.  It has no ISA: it imports `Ref`, `Machine`, `ProgRun` and `Run` (for `SailS0.fetchOk`, which
is Sail-free), and no `LeanRV64D`/`Sail` module is in its import closure.  It replaces U-base's small-ISA front end
(`RefProg.stepI`/`symRun`/`conc`, deleted at PURGE).

## The builder (`bStep`)

One label at a time, the builder replays the stream's register dataflow (`LRegW`/`LCtrl` and the `Dsrc` sources) to
fill each event's syntactic dependencies (rvwmo.adoc:232–246).  This is the event-set form of machine v2's own view
calculus: `taint` ↔ `regv`, `ldres` ↔ `wLdv` (`DLdRes`), `ctl` ↔ `wVcap`.  `T(srcs)` is `BSt.srcs`: the union of
`taint r` over `DReg r` and of `ldres` over `DLdRes`.  `i` is the index of the next event, `b.ii`, the number of
events pushed so far; every pushed event gets `ii := i`.

| Label | Builder action |
|---|---|
| `LLoad aq rl b tvs asrc` | push `ld` {aqSc := aq, rlSc := rl, adep := T(asrc), cdep := ctl}; `ldres += [i]` |
| `LStore aq rl b d asrc vsrc` | push `st` {aqSc := aq, rlSc := rl, adep := T(asrc), ddep := T(vsrc), cdep := ctl} |
| `LExLoad aq rl …` | push `lr` {aqSc := aq, rlSc := rl, …}; `ldres += [i]` |
| `LExStore aq rl …` | push `sc` {aqSc := aq, rlSc := rl, …}; `ldres += [i]`; `scSeen := true` |
| `LExFail` | if `¬scSeen`, push `scFail`; in every case `scSeen := true` |
| `LAmoLd aq b tvs a` | push the read as `ld` {aqSc := aq, adep := T(a), cdep := ctl}; `ldres += [i]`; `amo := some i` |
| `LAmoSt rl b d a v` | if `amo = some j`: upgrade event `j` IN PLACE to the ONE `amo` event (`amoUp`: rlSc := rl, adep ++= T(a), ddep := T(v), cdep := ctl, the written bytes; dependencies on events before `j` only); `amo := none` |
| `LFence pr pw sr sw` | push `fence ⟨pr, pw, false, false, sr, sw, false, false⟩` |
| `LRegW rd srcs` | `taint rd := T(srcs)` |
| `LCtrl srcs` | `ctl ++= T(srcs)` |
| `LInstr` | `ldres := []`; `scSeen := false`; `amo := none` |
| `LIFetch`, `LSilent` | nothing |
| `LFenceI`, `LDev`, `LCmo` (any other label) | nothing: outside the scope (`PLabel.cmpOk`) |

An `LAmoSt` with no mark (out of shape) builds nothing.  An event's size is its byte count (`|tvs|` or `|data|`; an
`amo` keeps its read's).  `bClose` (the stream end) only clears the AMO mark: a pending read is already an `ld`.
`evsOf L` is a hart's event list; `execOf img Ls g` is the execution, with initial memory the image and no I/O
regions.

## Fidelity note (the builder is in the trusted base, plan §1.8)

**Program order is the label order (decisions Rev 3 delta 4).**  `Ref.lean` orders events by `Skel.ii`, the
manual's instruction order (rvwmo.adoc:60–63); here `ii` is the EVENT index (`evsOf_ii`, `execOf_po`), so one
instruction's events are po-ordered as emitted.  Claim: on Sail streams of in-scope instructions this gives the same
`rvwmoRef` as per-instruction numbering.  Argument.  An instruction's labels lie between two `LInstr`, so per-event
po refines per-instruction po; the only new pairs `a <po b` are two events of ONE instruction.  On those streams an
instruction's events are (i) one event: an aligned load or store, an LR, an SC (one `sc` or `scFail`,
`bStep_oneSc`), an AMO (one event, below); (ii) FENCE.TSO's two fences (no memory event); or (iii) the pieces of a
misaligned PLAIN load or store that Sail splits (`plat_misaligned_access.load_store = none`, `split_misaligned`;
Emit's `splittable`; a misaligned AMO/LR/SC traps): byte-disjoint, unannotated (no Zalasr), with the same register
sources (`depsAddr`/`depsVsrc` name registers, never `DLdRes`) and no `LRegW` between them (`rd` is written after
the last piece), so no piece depends on another.  `Ref` uses po in three places; none tells such a pair apart:
* the guard `a <po b` of ppo (rules 1–13): fences are not memory operations; for two pieces, rules 1–2 need a common
  byte, 3 an AMO or SC, 4 a FENCE between them, 5–7 an annotation, 8 an LR and an SC, 9–11 a dependency of one
  piece on the other, 12–13 a memory operation between them depending on the first: none holds;
* "between" (`a <po m <po b`: rules 2, 4, 8 and the atomicity axiom's pairing, 12, 13), where a new `m` shares an
  instruction with `a` or `b`: rule 2's `m` is a store between loads, 4's a fence between memory operations, 8's an
  LR/SC instruction (one event), 12's a store depending on `a` before a load `b`, so `m` shares neither's
  instruction; rule 13's `m` may be an earlier piece of the store `b`, but then `b` has `m`'s address sources, so
  `b` already depends on `a` (rule 9);
* the load value axiom's "stores that precede i in program order" (`rfSrc`): a store and a load of one instruction
  are one AMO event.
(`execOf` has no I/O region, so no I/O rule arises.)  For an arbitrary stream the per-event order is the order
machine v2 enforces label by label: it makes the generic completeness theorem true, and C2's "past ⇒ po-earlier"
free (`execOf_po_past`).  `rs_mpWin_forbidden` is lane C0's counterexample to per-instruction po, now forbidden.

**The AMO is ONE event, built in place (decisions Rev 3 delta 5, U0.4 F-2).**  The read is pushed at `LAmoLd` and is
in `ldres` at once, so an `LRegW rd [DLdRes]` between the halves taints `rd` with the AMO, as the machine's `amoLd`
raises `wLdv`.  `LAmoSt` upgrades it (`amoUp`).  The upgrade keeps the read's address dependencies and adds the
write's (equal on Sail streams), and takes all control sources so far (a superset of the read's: `ctl` only grows).
It keeps only dependencies on EARLIER events (`depsBelow`): a dependency of an event on itself or on a later event is
never used by a rule (each needs `a <po b`), so dropping it changes nothing.  A failed `amocas` that writes nothing
back stays an `ld` (WEAKER than Zacas, which treats it as an AMO).

**Other annotations.**
* Zalasr (decisions Q1, [OWN.P9]): `LLoad aq rl`/`LStore aq rl` map to RCsc `aqSc`/`rlSc` (unpriv_zalasr.adoc:68–69,
  :122–123).  On Sail streams `aq = rl = false` (Zalasr is not in the model); the mapping keeps the label level
  covered for the generic completeness theorem, which quantifies over all streams.
* LR/SC/AMO annotations arrive as Emit computes them (LR `(aq, aq && rl)`, SC `(aq && rl, rl)`, AMO aq on the read
  and rl on the write; `Emit.lean`, `akAcq`/`akStrong`/`akRel`), and are copied.
* A failed SC is ONE `scFail` per SC instruction: the end-of-SC `LExFail` after a success, or the boundary `LExFail`
  after a memory-level `.Err` failure, adds nothing (`scSeen`; `bStep_oneSc`).
* The FENCE i/o bits are false: Sail drops them at decode; lossless because `execOf` has no I/O regions.
* No event has an RCpc bit (`execOf_pc`); a write event's bytes are its label's (`evsOf_wdat`, `wBytesOf_ofNat`).
* WEAKER (fewer dependencies, sound for forbidden verdicts): a failed SC's `rd` gets Emit's `LRegW rd []`.
* Answer timestamps in `tvs` are ignored (`tvBytes`): `evsOf`, `execOf`, `shapeOk`, `StreamOk` are invariant under
  `PLabel.erase` (`evsOf_erase`, `execOf_erase`, `streamOk_erase`).

## Shape and scope (`shapeOk`, `StreamOk`)

`shapeOk L` is the EMISSION SHAPE `shapeE L` and the AMO address condition `amoSrcOk L`.
* `shapeE L` is a decidable Bool automaton (`shStep`, `shRun`, `shapeB`) with a Prop wrapper: every `LAmoSt` follows
  a pending `LAmoLd` at the same base with `|tvs| = |data|`, with only `LSilent`/`LRegW`/`LCtrl` in between (strict
  adjacency; an `LInstr` ends a pending read: failed `amocas`); in each instruction window an `LExStore` is the first
  exclusive write label; written data is nonempty; every memory base is ≥ 0; (lane C3) an `LExLoad`/`LExStore` is
  ALIGNED to its width, and an `LExLoad` comes before any exclusive write label of its window.  Emit's guards A-AMO,
  A-AMO-adj, A-SC, A-EXAL make every `pstepV2P P` stream from a boundary in emission shape (`pstepV2P_shape`,
  decisions Rev 3 delta 6).
* `amoSrcOk L` (lane C3): every AMO write's ADDRESS sources, as the builder resolves them, name only events before
  the AMO's own (no address dependency of the write on its own read).  Not an emission fact: Emit lets `LRegW`
  through between the halves, and on Sail a failed `amocas` with `rd = rs1` writes `rd` before the optional
  write-back, whose label carries `[DReg rs1]`; so it is part of the completeness SCOPE (RefSail.lean `InScope`).
  Machine v2 is STRONGER than RVWMO on a stream that violates it (CplInv.lean header, `simAmoSt`'s `hsa`).
`StreamOk img L` adds the scope (`cmpOk`) and image fetches (`SailS0.fetchOk`, THE fetch predicate, decisions Rev 3
delta 7).  Each clause beyond the original shape is exactly a hypothesis one C2 simulation needs (CplInv.lean header:
`simAmoSt`'s `hsa`, `simExStore`'s and `simExLoad`'s `hal`, `simExLoad`'s `hsc`; `shape_amoSrc`, `shape_scAl`,
`shape_lr` hand them over), and each has a counterexample stream on which machine v2 is STRONGER than `rvwmoRef`.

SCOPE (decisions Q2): no FENCE.I, fetch-image-only, NA-6 single-size (a hypothesis of the completeness theorem, not
of this file), no devices, no CMOs.

Contents: §1 the builder; §2 shape and scope; §3 builder lemmas (step cases, events fixed once pushed, the invariant
`bStep_deps_lt`, per-event po, shape facts, `bStep_oneSc`, erasure); §4 `lins`/`respects`/`lins_complete` (moved
from `RefCheck.lean`, names unchanged) and `streamForbidB_sound`; §5 sanity streams (`decide +kernel`).  No `sorry`,
no axiom, no `native_decide`.
-/
import Weak.Prom.Ref
import Weak.Prom.Machine
import Weak.Prom.ProgRun
import Weak.Prom.Run

namespace Weak.Prom.Ref

/-! ## 1. The builder -/

/-- The builder's state along one hart's stream. -/
structure BSt where
  /-- The events so far, in creation order: an event's index is its position AND its program-order index. -/
  evs : List Ev := []
  /-- Register key ↦ the memory events its value syntactically depends on. -/
  taint : Nat → List Nat := fun _ => []
  /-- This instruction's results (`DLdRes`): its `ld`/`lr`/`sc` events and its AMO's read. -/
  ldres : List Nat := []
  /-- The control-dependency sources so far (rule 11). -/
  ctl : List Nat := []
  /-- The pending AMO read (F-2): the index of the `ld` an `LAmoLd` pushed, until its `LAmoSt` upgrades it. -/
  amo : Option Nat := none
  /-- This instruction has had an exclusive write label (`LExStore` or `LExFail`). -/
  scSeen : Bool := false

/-- The index of the NEXT event, which is also its program-order index `Skel.ii` (decision 4): the number of events
pushed so far. -/
abbrev BSt.ii (b : BSt) : Nat := b.evs.length

/-- `T(srcs)`: the events the sources depend on (`DReg r` ↦ `taint r`, `DLdRes` ↦ `ldres`). -/
def BSt.srcs (b : BSt) (ds : List Dsrc) : List Nat :=
  ds.flatMap fun
    | .DReg r => b.taint r
    | .DLdRes => b.ldres

/-- Append the event `e`; its index is `b.ii`. -/
def BSt.push (b : BSt) (e : Ev) : BSt := { b with evs := b.evs ++ [e] }

/-- The bytes of the answers (the timestamps dropped). -/
def tvBytes (tvs : List (Nat × BitVec 8)) : List Nat := tvs.map fun tv => tv.2.toNat

/-- The bytes written. -/
def wBytesOf (d : List (BitVec 8)) : List Nat := d.map BitVec.toNat

/-- The dependencies among `ds` on events before `i` (the only ones a rule can use: each needs po). -/
def depsBelow (i : Nat) (ds : List Nat) : List Nat := ds.filter fun j => decide (j < i)

/-- The AMO write upgrades its read event `e` IN PLACE to the one `amo` event (F-2): the write's release bit, the
write's address dependencies added to the read's, its data and control dependencies, its bytes. -/
def amoUp (rl : Bool) (ad dd cd : List Nat) (d : List (BitVec 8)) (e : Ev) : Ev :=
  { e with sk := { e.sk with kind := .amo, rlSc := rl, adep := e.sk.adep ++ ad, ddep := dd, cdep := cd },
           wdat := wBytesOf d }

/-- **THE BUILDER STEP** (the table in the header). -/
def bStep (b : BSt) : PLabel → BSt
  | .LLoad aq rl x tvs asrc =>
    { b.push ⟨{ kind := .ld, ii := b.ii, sz := tvs.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
                cdep := b.ctl }, x.toNat, tvBytes tvs, []⟩ with
      ldres := b.ldres ++ [b.ii] }
  | .LStore aq rl x d asrc vsrc =>
    b.push ⟨{ kind := .st, ii := b.ii, sz := d.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
              ddep := b.srcs vsrc, cdep := b.ctl }, x.toNat, [], wBytesOf d⟩
  | .LExLoad aq rl x tvs asrc =>
    { b.push ⟨{ kind := .lr, ii := b.ii, sz := tvs.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
                cdep := b.ctl }, x.toNat, tvBytes tvs, []⟩ with
      ldres := b.ldres ++ [b.ii] }
  | .LExStore aq rl x d asrc vsrc =>
    { b.push ⟨{ kind := .sc, ii := b.ii, sz := d.length, aqSc := aq, rlSc := rl, adep := b.srcs asrc,
                ddep := b.srcs vsrc, cdep := b.ctl }, x.toNat, [], wBytesOf d⟩ with
      ldres := b.ldres ++ [b.ii], scSeen := true }
  | .LExFail =>
    if b.scSeen then b else { b.push ⟨{ kind := .scFail, ii := b.ii, sz := 0 }, 0, [], []⟩ with scSeen := true }
  | .LAmoLd aq x tvs asrc =>
    { b.push ⟨{ kind := .ld, ii := b.ii, sz := tvs.length, aqSc := aq, adep := b.srcs asrc, cdep := b.ctl },
              x.toNat, tvBytes tvs, []⟩ with
      ldres := b.ldres ++ [b.ii], amo := some b.ii }
  | .LAmoSt rl _ d asrc vsrc =>
    match b.amo with
    | some i =>
      { b with evs := b.evs.modify i (amoUp rl (depsBelow i (b.srcs asrc)) (depsBelow i (b.srcs vsrc))
                                       (depsBelow i b.ctl) d),
               amo := none }
    | none => b
  | .LFence pr pw sr sw =>
    b.push ⟨{ kind := .fence ⟨pr, pw, false, false, sr, sw, false, false⟩, ii := b.ii, sz := 0 }, 0, [], []⟩
  | .LRegW rd srcs => { b with taint := fun r => if r = rd then b.srcs srcs else b.taint r }
  | .LCtrl srcs => { b with ctl := b.ctl ++ b.srcs srcs }
  | .LInstr => { b with ldres := [], scSeen := false, amo := none }
  | _ => b

/-- The end of the stream: a pending AMO read is already an `ld` event (F-2), so only the mark is cleared. -/
def bClose (b : BSt) : BSt := { b with amo := none }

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
the first exclusive write label of its window; written data is nonempty; memory bases are ≥ 0.  Lane C3 (the inner
`if`s, so the outer conditions keep their shape): an `LExLoad`/`LExStore` is aligned to its width (C2's `hal`), and
an `LExLoad` finds no exclusive write label yet in its window (C2's `hsc`). -/
def shStep (s : ShSt) (l : PLabel) : Option ShSt :=
  match l with
  | .LSilent | .LRegW .. | .LCtrl .. => some s
  | .LInstr => some {}
  | .LAmoSt _ x d _ _ => if s.amo = some (x, d.length) ∧ d ≠ [] then some { s with amo := none } else none
  | .LLoad _ _ x _ _ => if s.amo = none ∧ 0 ≤ x then some s else none
  | .LExLoad _ _ x tvs _ =>
    if s.amo = none ∧ 0 ≤ x then (if x.toNat % tvs.length = 0 ∧ s.sc = false then some s else none) else none
  | .LStore _ _ x d _ _ => if s.amo = none ∧ 0 ≤ x ∧ d ≠ [] then some s else none
  | .LExStore _ _ x d _ _ =>
    if s.amo = none ∧ 0 ≤ x ∧ d ≠ [] ∧ s.sc = false then
      (if x.toNat % d.length = 0 then some { s with sc := true } else none)
    else none
  | .LExFail => if s.amo = none then some { s with sc := true } else none
  | .LAmoLd _ x tvs _ => if s.amo = none ∧ 0 ≤ x then some { s with amo := some (x, tvs.length) } else none
  | _ => if s.amo = none then some s else none

/-- The shape scan of a stream. -/
def shRun : ShSt → List PLabel → Option ShSt
  | s, [] => some s
  | s, l :: L => (shStep s l).bind (shRun · L)

/-- The shape check as a Bool: the scanner accepts the whole stream. -/
def shapeB (L : List PLabel) : Bool := (shRun {} L).isSome

/-- **The emission shape of a stream** (header): the scanner accepts it.  What emission v2 guarantees from a boundary
(RefSail.lean `pstepV2P_shape`). -/
def shapeE (L : List PLabel) : Prop := shapeB L = true

instance (L : List PLabel) : Decidable (shapeE L) := inferInstanceAs (Decidable (_ = true))

/-- The AMO address check at one label, against the builder before it: an `LAmoSt`'s address sources name only events
before the latest one (in shape, the AMO's own event is the latest, `shape_amo`). -/
def amoSrcAt (b : BSt) : PLabel → Bool
  | .LAmoSt _ _ _ asrc _ => (b.srcs asrc).all fun j => decide (j + 1 < b.ii)
  | _ => true

/-- The AMO address check along a stream, from the builder state `b`. -/
def amoSrcB : BSt → List PLabel → Bool
  | _, [] => true
  | b, l :: L => amoSrcAt b l && amoSrcB (bStep b l) L

/-- **No AMO write's address depends on its own read** (header; lane C3, CplInv.lean's `simAmoSt` `hsa`). -/
def amoSrcOk (L : List PLabel) : Prop := amoSrcB {} L = true

instance (L : List PLabel) : Decidable (amoSrcOk L) := inferInstanceAs (Decidable (_ = true))

/-- **The shape of a stream** (header): what the per-label simulation of the completeness proof needs of a stream
beyond its labels' scope — the emission shape and the AMO address condition. -/
def shapeOk (L : List PLabel) : Prop := shapeE L ∧ amoSrcOk L

instance (L : List PLabel) : Decidable (shapeOk L) := inferInstanceAs (Decidable (shapeE L ∧ amoSrcOk L))

/-- **A stream in the completeness scope**: every label in scope (no FENCE.I, devices, CMOs), every fetch from the
image (`SailS0.fetchOk`, the one fetch predicate), and the stream in shape. -/
def StreamOk (img : Image) (L : List PLabel) : Prop :=
  (∀ l ∈ L, l.cmpOk = true ∧ SailS0.fetchOk img l) ∧ shapeOk L

/-! ## 3. Builder lemmas -/

private theorem lt_of_getElem? {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

private theorem getElem?_append_of {α : Type} {l l' : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    (l ++ l')[i]? = some a := by
  rw [List.getElem?_append_left (lt_of_getElem? h), h]

private theorem getElem?_snoc {α : Type} {l : List α} {a b : α} {i : Nat} (h : (l ++ [a])[i]? = some b) :
    (l[i]? = some b) ∨ (i = l.length ∧ a = b) := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · left; rwa [List.getElem?_append_left hi] at h
  · right
    rw [List.getElem?_append_right hi] at h
    cases hk : i - l.length with
    | zero => rw [hk] at h; simp at h; exact ⟨by omega, h⟩
    | succ k => rw [hk] at h; simp at h

private theorem getElem?_modify_self {α : Type} {l : List α} {i : Nat} {f : α → α} {a : α} (h : l[i]? = some a) :
    (l.modify i f)[i]? = some (f a) := by
  rw [List.getElem?_modify_eq, h]; rfl

/-! ### The two kinds of step -/

/-- The instruction boundary label. -/
def isInstrL : PLabel → Bool
  | .LInstr => true
  | _ => false

/-- The label pushes an event (its index is `b.ii`). -/
def pushesB (b : BSt) : PLabel → Bool
  | .LLoad .. | .LStore .. | .LExLoad .. | .LExStore .. | .LAmoLd .. | .LFence .. => true
  | .LExFail => !b.scSeen
  | _ => false

theorem evsOf_eq (L : List PLabel) : evsOf L = (L.foldl bStep {}).evs := rfl

theorem foldl_take_drop (L : List PLabel) (k : Nat) :
    (L.drop k).foldl bStep ((L.take k).foldl bStep {}) = L.foldl bStep {} := by
  rw [← List.foldl_append, List.take_append_drop]

/-- **The two kinds of step**: a step appends the event it pushes (if any), keeping or clearing the AMO mark or
setting it on that event; or (`LAmoSt` under a mark `i`) it upgrades event `i` in place and clears the mark. -/
theorem bStep_cases (b : BSt) (l : PLabel) :
    (∃ es : List Ev, es.length = (if pushesB b l then 1 else 0) ∧ (bStep b l).evs = b.evs ++ es ∧
      ((bStep b l).amo = b.amo ∨ (bStep b l).amo = none ∨ (bStep b l).amo = some b.ii)) ∨
    (∃ i rl ad dd cd d, b.amo = some i ∧ pushesB b l = false ∧
      (bStep b l).evs = b.evs.modify i (amoUp rl ad dd cd d) ∧ (bStep b l).amo = none) := by
  cases l
  case LAmoSt rl x d asrc vsrc =>
    cases hm : b.amo with
    | none => exact .inl ⟨[], rfl, by simp [bStep, hm], .inl (by simp [bStep, hm])⟩
    | some i =>
      exact .inr ⟨i, rl, depsBelow i (b.srcs asrc), depsBelow i (b.srcs vsrc), depsBelow i b.ctl, d, rfl, rfl,
        by simp [bStep, hm], by simp [bStep, hm]⟩
  case LExFail =>
    cases hs : b.scSeen
    · exact .inl ⟨[⟨{ kind := .scFail, ii := b.ii, sz := 0 }, 0, [], []⟩], by simp [pushesB, hs],
        by simp [bStep, hs, BSt.push], .inl (by simp [bStep, hs, BSt.push])⟩
    · exact .inl ⟨[], by simp [pushesB, hs], by simp [bStep, hs], .inl (by simp [bStep, hs])⟩
  case LAmoLd aq x tvs asrc => exact .inl ⟨[_], rfl, rfl, .inr (.inr rfl)⟩
  case LInstr => exact .inl ⟨[], rfl, (List.append_nil _).symm, .inr (.inl rfl)⟩
  all_goals first
    | exact .inl ⟨[_], rfl, rfl, .inl rfl⟩
    | exact .inl ⟨[], rfl, (List.append_nil _).symm, .inl rfl⟩

/-- `ii`, the event count, advances by one exactly when the label pushes an event. -/
theorem bStep_ii (b : BSt) (l : PLabel) : (bStep b l).ii = b.ii + if pushesB b l then 1 else 0 := by
  rcases bStep_cases b l with ⟨es, hl, he, -⟩ | ⟨i, rl, ad, dd, cd, d, -, hp, he, -⟩
  · simp only [BSt.ii, he, List.length_append, hl]
  · simp [BSt.ii, he, hp]

/-- **`bStep_ii_mono`**: the event count never decreases. -/
theorem bStep_ii_mono (b : BSt) (l : PLabel) : b.ii ≤ (bStep b l).ii := by
  rw [bStep_ii]; omega

theorem foldl_ii_mono (b : BSt) (L : List PLabel) : b.ii ≤ (L.foldl bStep b).ii := by
  induction L generalizing b with
  | nil => exact Nat.le_refl _
  | cons l L ih => exact Nat.le_trans (bStep_ii_mono b l) (ih _)

/-- A step changes no built event except the marked one. -/
theorem bStep_get_ne (b : BSt) (l : PLabel) {n : Nat} (hn : n < b.ii) (hm : b.amo ≠ some n) :
    (bStep b l).evs[n]? = b.evs[n]? := by
  rcases bStep_cases b l with ⟨es, -, he, -⟩ | ⟨i, rl, ad, dd, cd, d, hi, -, he, -⟩
  · rw [he, List.getElem?_append_left hn]
  · rw [he, List.getElem?_modify_ne _ _ (fun h : i = n => hm (h ▸ hi))]

/-- A step keeps the mark where it was, or sets it on the event it pushes. -/
theorem bStep_amo (b : BSt) (l : PLabel) {n : Nat} (h : (bStep b l).amo = some n) : b.amo = some n ∨ n = b.ii := by
  rcases bStep_cases b l with ⟨es, -, -, ha | ha | ha⟩ | ⟨-, -, -, -, -, -, -, -, -, ha⟩
  · rw [← ha]; exact .inl h
  · rw [ha] at h; cases h
  · rw [ha] at h; exact .inr (Option.some.inj h).symm
  · rw [ha] at h; cases h

/-- **An event is fixed once pushed**, unless it is the pending AMO read (marked). -/
theorem foldl_get_fixed (b : BSt) (L : List PLabel) {n : Nat} (hn : n < b.ii) (hm : b.amo ≠ some n) :
    (L.foldl bStep b).evs[n]? = b.evs[n]? := by
  induction L generalizing b with
  | nil => rfl
  | cons l L ih =>
    have hm' : (bStep b l).amo ≠ some n := by
      intro h
      rcases bStep_amo b l h with h' | h'
      · exact hm h'
      · omega
    rw [List.foldl_cons, ih (bStep b l) (Nat.lt_of_lt_of_le hn (bStep_ii_mono b l)) hm', bStep_get_ne b l hn hm]

/-- What becomes of the pending AMO read: itself, or its in-place upgrade. -/
def EvUp (e e' : Ev) : Prop := e' = e ∨ ∃ rl ad dd cd d, e' = amoUp rl ad dd cd d e

/-- The pending AMO read ends up as itself or as its upgrade. -/
theorem foldl_get_marked (b : BSt) (L : List PLabel) {n : Nat} {e : Ev} (he : b.evs[n]? = some e)
    (hm : b.amo = some n) : ∃ e', (L.foldl bStep b).evs[n]? = some e' ∧ EvUp e e' := by
  induction L generalizing b with
  | nil => exact ⟨e, he, .inl rfl⟩
  | cons l L ih =>
    rw [List.foldl_cons]
    have hn : n < b.ii := lt_of_getElem? he
    rcases bStep_cases b l with ⟨es, -, hev, ha | ha | ha⟩ | ⟨i, rl, ad, dd, cd, d, hi, -, hev, ha⟩
    · exact ih (bStep b l) (by rw [hev, List.getElem?_append_left hn, he]) (ha.trans hm)
    · have he' : (bStep b l).evs[n]? = some e := by rw [hev, List.getElem?_append_left hn, he]
      exact ⟨e, by rw [foldl_get_fixed _ _ (lt_of_getElem? he') (by rw [ha]; simp), he'], .inl rfl⟩
    · have he' : (bStep b l).evs[n]? = some e := by rw [hev, List.getElem?_append_left hn, he]
      refine ⟨e, ?_, .inl rfl⟩
      rw [foldl_get_fixed _ _ (lt_of_getElem? he') ?_, he']
      rw [ha]; intro h; have := Option.some.inj h; omega
    · have hin : i = n := Option.some.inj (hi.symm.trans hm)
      subst hin
      have he' : (bStep b l).evs[i]? = some (amoUp rl ad dd cd d e) := by rw [hev]; exact getElem?_modify_self he
      exact ⟨_, by rw [foldl_get_fixed _ _ (lt_of_getElem? he') (by rw [ha]; simp), he'],
        .inr ⟨rl, ad, dd, cd, d, rfl⟩⟩

/-- **`evsOf_prefix`**: the stream has at least the events of each of its prefixes (and they are those events,
`evsOf_deps_fixed`, except the pending AMO read, `evsOf_marked`). -/
theorem evsOf_prefix (L : List PLabel) (k : Nat) : ((L.take k).foldl bStep {}).ii ≤ (evsOf L).length := by
  rw [evsOf_eq, ← foldl_take_drop L k]; exact foldl_ii_mono _ _

/-- **`evsOf_deps_fixed`**: an event — kind, address, bytes and dependency lists — is fixed when it is pushed: the
event at index `i` after a prefix of the stream is the stream's event `i`, unless it is the pending AMO read. -/
theorem evsOf_deps_fixed (L : List PLabel) (k i : Nat) (e : Ev)
    (h : ((L.take k).foldl bStep {}).evs[i]? = some e) (hm : ((L.take k).foldl bStep {}).amo ≠ some i) :
    (evsOf L)[i]? = some e := by
  rw [evsOf_eq, ← foldl_take_drop L k, foldl_get_fixed _ _ (lt_of_getElem? h) hm, h]

/-- The pending AMO read after a prefix is, in the stream's events, itself or its upgrade. -/
theorem evsOf_marked (L : List PLabel) (k i : Nat) (e : Ev) (h : ((L.take k).foldl bStep {}).evs[i]? = some e)
    (hm : ((L.take k).foldl bStep {}).amo = some i) : ∃ e', (evsOf L)[i]? = some e' ∧ EvUp e e' := by
  rw [evsOf_eq, ← foldl_take_drop L k]; exact foldl_get_marked _ _ h hm

/-! ### Dependencies point to earlier memory events; event index = program-order index -/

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

theorem mem_depsBelow {i j : Nat} {ds : List Nat} : j ∈ depsBelow i ds ↔ j ∈ ds ∧ j < i := by
  simp [depsBelow]

theorem depsIn_below {evs : List Ev} {ds : List Nat} (h : depsIn evs ds) (i : Nat) : depsIn evs (depsBelow i ds) :=
  fun j hj => h j (mem_depsBelow.1 hj).1

/-- The upgrade keeps every event a memory event where it was one. -/
theorem depsIn_modify {evs : List Ev} {ds : List Nat} (h : depsIn evs ds) (i : Nat) (rl : Bool)
    (ad dd cd : List Nat) (d : List (BitVec 8)) : depsIn (evs.modify i (amoUp rl ad dd cd d)) ds := by
  intro j hj
  obtain ⟨e, he, hm⟩ := h j hj
  by_cases hij : i = j
  · subst hij; exact ⟨_, getElem?_modify_self he, rfl⟩
  · exact ⟨e, by rw [List.getElem?_modify_ne _ _ hij, he], hm⟩

/-- The events' facts the builder maintains: event `i` has program-order index `i`, no RCpc bit, and each of its
dependencies is an EARLIER memory event. -/
def EvsWf (evs : List Ev) : Prop :=
  ∀ (i : Nat) (e : Ev), evs[i]? = some e → (e.sk.ii = i ∧ (e.sk.aqPc || e.sk.rlPc) = false) ∧
    ∀ j ∈ e.sk.adep ++ e.sk.ddep ++ e.sk.cdep, j < i ∧ ∃ e', evs[j]? = some e' ∧ e'.sk.kind.isMem = true

theorem EvsWf.snoc {evs : List Ev} {e : Ev} (hw : EvsWf evs)
    (hii : e.sk.ii = evs.length ∧ (e.sk.aqPc || e.sk.rlPc) = false)
    (hd : depsIn evs (e.sk.adep ++ e.sk.ddep ++ e.sk.cdep)) : EvsWf (evs ++ [e]) := by
  intro i e' he'
  rcases getElem?_snoc he' with he | ⟨rfl, rfl⟩
  · obtain ⟨hi, hd'⟩ := hw i e' he
    refine ⟨hi, fun j hj => ?_⟩
    obtain ⟨hji, e'', h'', hm⟩ := hd' j hj
    exact ⟨hji, e'', getElem?_append_of h'', hm⟩
  · refine ⟨hii, fun j hj => ?_⟩
    obtain ⟨e'', h'', hm⟩ := hd j hj
    exact ⟨lt_of_getElem? h'', e'', getElem?_append_of h'', hm⟩

theorem EvsWf.modify {evs : List Ev} (hw : EvsWf evs) {i : Nat} {rl : Bool} {ad dd cd : List Nat}
    {d : List (BitVec 8)} (hd : depsIn evs (ad ++ dd ++ cd)) (hlt : ∀ j ∈ ad ++ dd ++ cd, j < i) :
    EvsWf (evs.modify i (amoUp rl ad dd cd d)) := by
  have keep : ∀ (j : Nat) (e'' : Ev), evs[j]? = some e'' → e''.sk.kind.isMem = true →
      ∃ f, (evs.modify i (amoUp rl ad dd cd d))[j]? = some f ∧ f.sk.kind.isMem = true := fun j e'' h1 h2 =>
    depsIn_modify (ds := [j]) (by simp only [depsIn, List.mem_singleton, forall_eq]; exact ⟨e'', h1, h2⟩) i rl ad
      dd cd d j (List.mem_singleton_self j)
  intro n e' he'
  by_cases hin : i = n
  · subst hin
    simp only [List.getElem?_modify_eq, Option.map_eq_map, Option.map_eq_some_iff] at he'
    obtain ⟨e, he, rfl⟩ := he'
    obtain ⟨hii, hd0⟩ := hw i e he
    refine ⟨hii, fun j hj => ?_⟩
    simp only [amoUp, List.mem_append] at hj
    rcases hj with ((hj | hj) | hj) | hj
    · obtain ⟨hji, e'', h1, h2⟩ := hd0 j (List.mem_append_left _ (List.mem_append_left _ hj))
      exact ⟨hji, keep j e'' h1 h2⟩
    all_goals
      have hj' : j ∈ ad ++ dd ++ cd := by simp [hj]
      obtain ⟨e'', h1, h2⟩ := hd j hj'
      exact ⟨hlt j hj', keep j e'' h1 h2⟩
  · rw [List.getElem?_modify_ne _ _ hin] at he'
    obtain ⟨hii, hd0⟩ := hw n e' he'
    refine ⟨hii, fun j hj => ?_⟩
    obtain ⟨hji, e'', h1, h2⟩ := hd0 j hj
    exact ⟨hji, keep j e'' h1 h2⟩

/-- **The builder's invariant** (`bStep_deps_lt`): `taint`, `ldres` and `ctl` only ever hold memory events already
built; the mark names an `ld`; every event's index is its `ii` and it depends only on earlier memory events. -/
structure BSt.Wf (b : BSt) : Prop where
  taint : ∀ r, depsIn b.evs (b.taint r)
  ldres : depsIn b.evs b.ldres
  ctl : depsIn b.evs b.ctl
  amo : ∀ i, b.amo = some i → ∃ e, b.evs[i]? = some e ∧ e.sk.kind = .ld
  evs : EvsWf b.evs

theorem BSt.srcs_depsIn {b : BSt} (hb : b.Wf) (ds : List Dsrc) : depsIn b.evs (b.srcs ds) := by
  intro j hj
  simp only [BSt.srcs, List.mem_flatMap] at hj
  obtain ⟨d, -, hd⟩ := hj
  cases d with
  | DReg r => exact hb.taint r j hd
  | DLdRes => exact hb.ldres j hd

theorem empty_wf : ({} : BSt).Wf :=
  ⟨fun _ => depsIn_nil _, depsIn_nil _, depsIn_nil _, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩

/-- Pushing an event (index `b.ii`) whose dependencies are built memory events. -/
theorem BSt.Wf.push {b : BSt} (hb : b.Wf) {e : Ev} (hii : e.sk.ii = b.ii ∧ (e.sk.aqPc || e.sk.rlPc) = false)
    (hd : depsIn b.evs (e.sk.adep ++ e.sk.ddep ++ e.sk.cdep)) : (b.push e).Wf where
  taint r := depsIn_mono (hb.taint r) _
  ldres := depsIn_mono hb.ldres _
  ctl := depsIn_mono hb.ctl _
  amo i h := let ⟨e', he', hk⟩ := hb.amo i h; ⟨e', getElem?_append_of he', hk⟩
  evs := hb.evs.snoc hii hd

/-- Pushing a memory event that is one of this instruction's results (and possibly the new AMO mark). -/
theorem BSt.Wf.pushRes {b : BSt} (hb : b.Wf) {e : Ev} (hii : e.sk.ii = b.ii ∧ (e.sk.aqPc || e.sk.rlPc) = false)
    (hm : e.sk.kind.isMem = true) (hd : depsIn b.evs (e.sk.adep ++ e.sk.ddep ++ e.sk.cdep)) (sc : Bool)
    (am : Option Nat)
    (ham : am = b.amo ∨ (am = some b.ii ∧ e.sk.kind = .ld)) :
    { b.push e with ldres := b.ldres ++ [b.ii], scSeen := sc, amo := am }.Wf := by
  have hp := hb.push hii hd
  refine ⟨hp.taint, depsIn_append hp.ldres (depsIn_self hm), hp.ctl, ?_, hp.evs⟩
  intro i h
  rcases ham with rfl | ⟨rfl, hk⟩
  · exact hp.amo i h
  · cases h; exact ⟨e, List.getElem?_concat_length, hk⟩

/-- **`bStep_deps_lt`**: the builder's invariant is kept by every label — `taint`, `ldres` and `ctl` only ever hold
earlier memory events, so every dependency of an event is an earlier memory event. -/
theorem bStep_deps_lt {b : BSt} (hb : b.Wf) (l : PLabel) : (bStep b l).Wf := by
  have hs := BSt.srcs_depsIn hb
  have h1 a := depsIn_append (depsIn_append (hs a) (depsIn_nil _)) hb.ctl
  have h2 a v := depsIn_append (depsIn_append (hs a) (hs v)) hb.ctl
  cases l
  case LLoad aq rl x tvs asrc | LExLoad aq rl x tvs asrc =>
    exact hb.pushRes ⟨rfl, rfl⟩ rfl (h1 asrc) b.scSeen b.amo (.inl rfl)
  case LExStore aq rl x d asrc vsrc => exact hb.pushRes ⟨rfl, rfl⟩ rfl (h2 asrc vsrc) true b.amo (.inl rfl)
  case LAmoLd aq x tvs asrc => exact hb.pushRes ⟨rfl, rfl⟩ rfl (h1 asrc) b.scSeen (some b.ii) (.inr ⟨rfl, rfl⟩)
  case LStore aq rl x d asrc vsrc => exact hb.push ⟨rfl, rfl⟩ (h2 asrc vsrc)
  case LFence pr pw sr sw => exact hb.push ⟨rfl, rfl⟩ (depsIn_nil _)
  case LExFail =>
    simp only [bStep]; split
    · exact hb
    · have hp := hb.push (e := ⟨{ kind := .scFail, ii := b.ii, sz := 0 }, 0, [], []⟩) ⟨rfl, rfl⟩ (depsIn_nil _)
      exact ⟨hp.taint, hp.ldres, hp.ctl, hp.amo, hp.evs⟩
  case LAmoSt rl x d asrc vsrc =>
    simp only [bStep]; split
    · rename_i i _
      refine ⟨fun r => depsIn_modify (hb.taint r) _ _ _ _ _ _, depsIn_modify hb.ldres _ _ _ _ _ _,
        depsIn_modify hb.ctl _ _ _ _ _ _, (fun _ h => nomatch h), hb.evs.modify ?_ ?_⟩
      · exact depsIn_append (depsIn_append (depsIn_below (hs asrc) i) (depsIn_below (hs vsrc) i))
          (depsIn_below hb.ctl i)
      · intro j hj
        simp only [List.mem_append, mem_depsBelow] at hj
        rcases hj with (h | h) | h <;> exact h.2
    · exact hb
  case LRegW rd srcs =>
    refine ⟨fun r => ?_, hb.ldres, hb.ctl, hb.amo, hb.evs⟩
    show depsIn b.evs (if r = rd then b.srcs srcs else b.taint r)
    split <;> first | exact hs srcs | exact hb.taint r
  case LCtrl srcs => exact ⟨hb.taint, hb.ldres, depsIn_append hb.ctl (hs srcs), hb.amo, hb.evs⟩
  case LInstr => exact ⟨hb.taint, depsIn_nil _, hb.ctl, (fun _ h => nomatch h), hb.evs⟩
  all_goals exact hb

theorem foldl_wf {b : BSt} (hb : b.Wf) (L : List PLabel) : (L.foldl bStep b).Wf := by
  induction L generalizing b with
  | nil => exact hb
  | cons l L ih => exact ih (bStep_deps_lt hb l)

/-- The builder's invariant on a whole stream (`bStep_deps_lt` along it). -/
theorem evsOf_wf (L : List PLabel) : EvsWf (evsOf L) := (foldl_wf empty_wf L).evs

/-- **Event index = program-order index** (decision 4): event `i` of a stream has `ii = i`. -/
theorem evsOf_ii {L : List PLabel} {i : Nat} {e : Ev} (h : (evsOf L)[i]? = some e) : e.sk.ii = i :=
  (evsOf_wf L i e h).1.1

/-- **Dependencies point to earlier events**: every dependency `j` of event `i` is a memory event with `j < i`. -/
theorem evsOf_deps_lt {L : List PLabel} {i : Nat} {e : Ev} (h : (evsOf L)[i]? = some e) {j : Nat}
    (hj : j ∈ e.sk.adep ++ e.sk.ddep ++ e.sk.cdep) :
    j < i ∧ ∃ e', (evsOf L)[j]? = some e' ∧ e'.sk.kind.isMem = true :=
  (evsOf_wf L i e h).2 j hj

/-! ### The execution of the streams; program order is the push order -/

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

theorem mem_execOf_ids {img : Image} {Ls : List (List PLabel)} {g : List EvId} {e : EvId} :
    e ∈ (execOf img Ls g).ids ↔ ∃ L, Ls[e.1]? = some L ∧ e.2 < (evsOf L).length := by
  rw [Exec.ids, execOf_evs, mem_idsOf, List.getElem?_map]
  constructor
  · rintro ⟨l, hl, hi⟩
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hl
    exact ⟨L, hL, hi⟩
  · rintro ⟨L, hL, hi⟩
    exact ⟨evsOf L, by rw [hL]; rfl, hi⟩

/-- Hart `h`'s event `i` (when it exists) has program-order index `i`. -/
theorem execOf_sk_ii {img : Image} {Ls : List (List PLabel)} {g : List EvId} {h i : Nat} {L : List PLabel}
    (hL : Ls[h]? = some L) (hi : i < (evsOf L).length) : ((execOf img Ls g).sk (h, i)).ii = i := by
  rw [Exec.sk, execOf_ev img Ls g h i L hL, List.getElem?_eq_getElem hi]
  exact evsOf_ii (List.getElem?_eq_getElem hi)

/-- **PROGRAM ORDER IS THE PUSH ORDER** (decision 4): two events are po-ordered iff they are of one hart and the
first was pushed first. -/
theorem execOf_po {img : Image} {Ls : List (List PLabel)} {g : List EvId} {a b : EvId}
    (ha : a ∈ (execOf img Ls g).ids) (hb : b ∈ (execOf img Ls g).ids) :
    poX (execOf img Ls g) a b = true ↔ a.1 = b.1 ∧ a.2 < b.2 := by
  obtain ⟨La, hLa, hia⟩ := mem_execOf_ids.1 ha
  obtain ⟨Lb, hLb, hib⟩ := mem_execOf_ids.1 hb
  have e1 := execOf_sk_ii (g := g) (img := img) hLa hia
  have e2 := execOf_sk_ii (g := g) (img := img) hLb hib
  simp only [poX, poS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [e1, e2]

/-- **Past ⇒ po-earlier** (C2's `past_po`): an event built before label `k` of hart `h`'s stream is po-before every
event built at or after it. -/
theorem execOf_po_past {img : Image} {Ls : List (List PLabel)} {g : List EvId} {h : Nat} {L : List PLabel}
    (hL : Ls[h]? = some L) {k i j : Nat} (hi : i < ((L.take k).foldl bStep {}).ii)
    (hj : ((L.take k).foldl bStep {}).ii ≤ j) (hj' : j < (evsOf L).length) :
    poX (execOf img Ls g) (h, i) (h, j) = true := by
  have := evsOf_prefix L k
  rw [execOf_po (mem_execOf_ids.2 ⟨L, hL, by omega⟩) (mem_execOf_ids.2 ⟨L, hL, hj'⟩)]
  exact ⟨rfl, by omega⟩

/-- **Dependencies are po-earlier memory events of the same hart.** -/
theorem execOf_dep_po {img : Image} {Ls : List (List PLabel)} {g : List EvId} {a : EvId}
    (ha : a ∈ (execOf img Ls g).ids) {j : Nat}
    (hj : j ∈ ((execOf img Ls g).sk a).adep ++ ((execOf img Ls g).sk a).ddep ++ ((execOf img Ls g).sk a).cdep) :
    (a.1, j) ∈ (execOf img Ls g).ids ∧ poX (execOf img Ls g) (a.1, j) a = true ∧
      ((execOf img Ls g).sk (a.1, j)).kind.isMem = true := by
  rcases a with ⟨h, i⟩
  obtain ⟨L, hL, hi⟩ := mem_execOf_ids.1 ha
  have he : (evsOf L)[i]? = some ((evsOf L)[i]) := List.getElem?_eq_getElem hi
  have hsk : (execOf img Ls g).sk (h, i) = ((evsOf L)[i]).sk := by
    rw [Exec.sk, execOf_ev img Ls g h i L hL, he]; rfl
  rw [hsk] at hj
  obtain ⟨hji, e', he', hm⟩ := evsOf_deps_lt he hj
  have hjm : (h, j) ∈ (execOf img Ls g).ids := mem_execOf_ids.2 ⟨L, hL, lt_of_getElem? he'⟩
  refine ⟨hjm, (execOf_po hjm ha).2 ⟨rfl, hji⟩, ?_⟩
  rw [Exec.sk, execOf_ev img Ls g h j L hL, he']
  exact hm

/-- **No RCpc bit** (C1's `msgOf_stClass`): the builder sets only `aqSc`/`rlSc`, so no event has `aqPc`/`rlPc`. -/
theorem execOf_pc (img : Image) (Ls : List (List PLabel)) (g : List EvId) (e : EvId) :
    ((execOf img Ls g).sk e).aqPc = false ∧ ((execOf img Ls g).sk e).rlPc = false := by
  suffices h : (((execOf img Ls g).sk e).aqPc || ((execOf img Ls g).sk e).rlPc) = false by simpa using h
  have key : ∀ o : Option Ev, (∀ ev, o = some ev → (ev.sk.aqPc || ev.sk.rlPc) = false) →
      ((o.getD default).sk.aqPc || (o.getD default).sk.rlPc) = false := by
    rintro (_ | ev) h <;> first | rfl | exact h ev rfl
  refine key _ fun ev h => ?_
  obtain ⟨evs, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  rw [execOf_evs, List.getElem?_map] at h1
  obtain ⟨L, -, rfl⟩ := Option.map_eq_some_iff.1 h1
  exact (evsOf_wf L _ _ h2).1.2

/-! ### The shape scanner and the builder -/

/-- The shape scanner and the builder agree (`shInv_step`): the exclusive-write flag; with no pending read in the
scanner the builder has no mark; while the scanner holds a pending AMO read (base `x`, width `n`), the mark names
the LATEST event, an `ld` at `x` of `n` bytes. -/
structure ShInv (s : ShSt) (b : BSt) : Prop where
  sc : s.sc = b.scSeen
  amoNone : s.amo = none → b.amo = none
  amoSome : ∀ x n, s.amo = some (x, n) → 0 ≤ x ∧ ∃ i e, b.amo = some i ∧ i + 1 = b.ii ∧ b.evs[i]? = some e ∧
    e.sk.kind = .ld ∧ e.pa = x.toNat ∧ e.sk.sz = n ∧ e.rdat.length = n

theorem shInv_init : ShInv {} {} := ⟨rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

theorem ShInv.keep {s : ShSt} {b b' : BSt} (h : ShInv s b) (hs : s.amo = none) (hsc : b'.scSeen = b.scSeen)
    (ham : b'.amo = b.amo) : ShInv s b' :=
  ⟨by rw [hsc]; exact h.sc, fun _ => by rw [ham]; exact h.amoNone hs, fun _ _ h' => by rw [hs] at h'; cases h'⟩

/-- The exclusive write labels (an SC instruction's). -/
def isScLab : PLabel → Bool
  | .LExStore .. | .LExFail => true
  | _ => false

/-- The exclusive-write flag after a label. -/
theorem bStep_scSeen (b : BSt) (l : PLabel) : (bStep b l).scSeen = (!isInstrL l && (b.scSeen || isScLab l)) := by
  cases l
  case LExFail => simp only [bStep]; split <;> simp_all [isInstrL, isScLab]
  case LAmoSt => simp only [bStep]; split <;> simp [isInstrL, isScLab]
  all_goals simp [bStep, isInstrL, isScLab, BSt.push]

theorem shInv_step {s s' : ShSt} {b : BSt} (h : ShInv s b) {l : PLabel} (hs : shStep s l = some s') :
    ShInv s' (bStep b l) := by
  cases l
  case LSilent => cases hs; exact h
  case LRegW rd srcs => cases hs; exact ⟨h.sc, h.amoNone, h.amoSome⟩
  case LCtrl srcs => cases hs; exact ⟨h.sc, h.amoNone, h.amoSome⟩
  case LInstr => cases hs; exact ⟨rfl, fun _ => rfl, fun _ _ h' => nomatch h'⟩
  case LAmoSt rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      obtain ⟨-, i, e, hb, -⟩ := h.amoSome x d.length hc.1
      simp only [bStep, hb]
      exact ⟨h.sc, fun _ => rfl, fun _ _ h' => by simp at h'⟩
    · cases hs
  case LAmoLd aq x tvs asrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      refine ⟨h.sc, fun h' => by simp at h', fun x' n h' => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine ⟨hc.2, b.ii, _, rfl, by simp [bStep, BSt.push, BSt.ii], List.getElem?_concat_length, rfl, rfl, rfl, ?_⟩
      simp [tvBytes]
    · cases hs
  case LExStore aq rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      split at hs
      · cases hs
        exact ⟨rfl, fun _ => h.amoNone hc.1, fun _ _ h' => by simp [hc.1] at h'⟩
      · cases hs
    · cases hs
  case LExLoad aq rl x tvs asrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      split at hs
      · cases hs; exact h.keep hc.1 rfl rfl
      · cases hs
    · cases hs
  case LExFail =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      have hsc : (bStep b .LExFail).scSeen = true := by rw [bStep_scSeen]; simp [isInstrL, isScLab]
      have ham : (bStep b .LExFail).amo = b.amo := by simp only [bStep]; split <;> rfl
      exact ⟨hsc.symm, fun _ => ham.trans (h.amoNone hc), fun _ _ h' => by simp [hc] at h'⟩
    · cases hs
  all_goals
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      cases hs
      first | exact h.keep hc rfl rfl | exact h.keep hc.1 rfl rfl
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

theorem shRun_append_some {s s'' : ShSt} {L L' : List PLabel} (h : shRun s (L ++ L') = some s'') :
    ∃ s', shRun s L = some s' ∧ shRun s' L' = some s'' := by
  rw [shRun_append] at h
  cases h1 : shRun s L with
  | none => rw [h1] at h; cases h
  | some s' => rw [h1] at h; exact ⟨s', rfl, h⟩

/-- A stream in shape has its scanner and builder in agreement before each label, and the label scans. -/
theorem shapeOk_at {L : List PLabel} (hL : shapeOk L) {k : Nat} {l : PLabel} (hk : L[k]? = some l) :
    ∃ s s', shRun {} (L.take k) = some s ∧ shStep s l = some s' ∧ ShInv s ((L.take k).foldl bStep {}) := by
  have hlen := lt_of_getElem? hk
  have hdrop : L.drop k = l :: L.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    rw [List.getElem?_eq_getElem hlen] at hk
    cases hk; rfl
  obtain ⟨sL, hsL⟩ := Option.isSome_iff_exists.1 hL.1
  rw [← List.take_append_drop k L, hdrop] at hsL
  obtain ⟨s, h1, h2⟩ := shRun_append_some hsL
  simp only [shRun, Option.bind_eq_some_iff] at h2
  obtain ⟨s', h3, -⟩ := h2
  exact ⟨s, s', h1, h3, shInv_run shInv_init h1⟩

/-- **The AMO pairing** of a stream in shape: at each `LAmoSt` the builder's mark names its LATEST event, an `ld` at
the write's base and width (strict adjacency: nothing was pushed in between). -/
theorem shape_amo {L : List PLabel} (hL : shapeOk L) {k : Nat} {rl : Bool} {x : Int} {d : List (BitVec 8)}
    {a v : List Dsrc} (hk : L[k]? = some (.LAmoSt rl x d a v)) :
    ∃ i e, ((L.take k).foldl bStep {}).amo = some i ∧ i + 1 = ((L.take k).foldl bStep {}).ii ∧
      ((L.take k).foldl bStep {}).evs[i]? = some e ∧ e.sk.kind = .ld ∧ e.pa = x.toNat ∧ e.sk.sz = d.length ∧
      e.rdat.length = d.length ∧ d ≠ [] ∧ 0 ≤ x := by
  obtain ⟨s, s', -, hs, hi⟩ := shapeOk_at hL hk
  simp only [shStep] at hs
  split at hs
  · rename_i hc
    obtain ⟨hx, i, e, h1, h2, h3, h4, h5, h6, h7⟩ := hi.amoSome x d.length hc.1
    exact ⟨i, e, h1, h2, h3, h4, h5, h6, h7, hc.2, hx⟩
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

/-- **An SC in shape is aligned** (lane C3; `simExStore`'s `hal`). -/
theorem shape_scAl {L : List PLabel} (hL : shapeOk L) {k : Nat} {aq rl : Bool} {x : Int} {d : List (BitVec 8)}
    {a v : List Dsrc} (hk : L[k]? = some (.LExStore aq rl x d a v)) : x.toNat % d.length = 0 := by
  obtain ⟨s, s', -, hs, -⟩ := shapeOk_at hL hk
  simp only [shStep] at hs
  split at hs
  · split at hs
    · rename_i hc; exact hc
    · cases hs
  · cases hs

/-- **An LR in shape is aligned and finds no exclusive write in its window** (lane C3; `simExLoad`'s `hal`, `hsc`). -/
theorem shape_lr {L : List PLabel} (hL : shapeOk L) {k : Nat} {aq rl : Bool} {x : Int}
    {tvs : List (Nat × BitVec 8)} {a : List Dsrc} (hk : L[k]? = some (.LExLoad aq rl x tvs a)) :
    x.toNat % tvs.length = 0 ∧ ((L.take k).foldl bStep {}).scSeen = false := by
  obtain ⟨s, s', -, hs, hi⟩ := shapeOk_at hL hk
  simp only [shStep] at hs
  split at hs
  · split at hs
    · rename_i hc; exact ⟨hc.1, by rw [← hi.sc]; exact hc.2⟩
    · cases hs
  · cases hs

/-- The AMO address check at label `k` of a stream that passes it from `b`. -/
theorem amoSrcB_at {b : BSt} {L : List PLabel} (h : amoSrcB b L = true) {k : Nat} {l : PLabel}
    (hk : L[k]? = some l) : amoSrcAt ((L.take k).foldl bStep b) l = true := by
  induction L generalizing b k with
  | nil => simp at hk
  | cons l0 L ih =>
    simp only [amoSrcB, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simpa using h.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      rw [List.take_succ_cons, List.foldl_cons]; exact ih h.2 hk

/-- **No AMO write's address depends on its own read** (lane C3; `simAmoSt`'s `hsa`). -/
theorem shape_amoSrc {L : List PLabel} (hL : shapeOk L) {k : Nat} {rl : Bool} {x : Int} {d : List (BitVec 8)}
    {a v : List Dsrc} (hk : L[k]? = some (.LAmoSt rl x d a v)) :
    ∀ j ∈ ((L.take k).foldl bStep {}).srcs a, j + 1 < ((L.take k).foldl bStep {}).ii := by
  have := amoSrcB_at hL.2 hk
  simp only [amoSrcAt, List.all_eq_true, decide_eq_true_eq] at this
  exact this

/-- A stream with no AMO write passes the AMO address check (for the row discharges of `InScope`). -/
theorem amoSrcB_of_noAmoSt (b : BSt) {L : List PLabel} (h : ∀ l ∈ L, ∀ rl x d a v, l ≠ .LAmoSt rl x d a v) :
    amoSrcB b L = true := by
  induction L generalizing b with
  | nil => rfl
  | cons l L ih =>
    simp only [amoSrcB, Bool.and_eq_true]
    refine ⟨?_, ih _ (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))⟩
    cases l <;> first | rfl | exact absurd rfl (h _ (List.mem_cons_self ..) _ _ _ _ _)

/-- The builder after label `k` is one step past the builder before it. -/
theorem foldl_take_succ {L : List PLabel} {k : Nat} {l : PLabel} (hk : L[k]? = some l) :
    (L.take (k + 1)).foldl bStep {} = bStep ((L.take k).foldl bStep {}) l := by
  simp only [List.take_add_one, hk, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The location and bytes of a write label. -/
def wLab : PLabel → Option (Int × List (BitVec 8))
  | .LStore _ _ x d _ _ | .LExStore _ _ x d _ _ | .LAmoSt _ x d _ _ => some (x, d)
  | _ => none

/-- `msgOf` writes `BitVec.ofNat 8` of the recorded `b.toNat`, which is `b`. -/
@[simp] theorem wBytesOf_ofNat (d : List (BitVec 8)) : (wBytesOf d).map (BitVec.ofNat 8) = d := by
  simp [wBytesOf, Function.comp_def]

/-- **The event of a write label** (C1's `msgOf`): in a stream in shape, after a write label the LATEST event (the
`st`/`sc` it pushed, or the `amo` its `LAmoSt` upgraded, `shape_amo`) is a store event of the stream, at the
label's location, whose `msgOf` bytes are the label's data. -/
theorem evsOf_wdat {L : List PLabel} (hL : shapeOk L) {k : Nat} {l : PLabel} (hk : L[k]? = some l) {x : Int}
    {d : List (BitVec 8)} (hw : wLab l = some (x, d)) :
    ∃ i e, i + 1 = ((L.take (k + 1)).foldl bStep {}).ii ∧ (evsOf L)[i]? = some e ∧ e.sk.kind.isStore = true ∧
      e.pa = x.toNat ∧ e.wdat.map (BitVec.ofNat 8) = d := by
  have hfix := evsOf_deps_fixed L (k + 1)
  rw [foldl_take_succ hk] at hfix ⊢
  have hlt : ((L.take k).foldl bStep {}).amo ≠ some ((L.take k).foldl bStep {}).ii := fun h =>
    let ⟨_, he, _⟩ := (foldl_wf empty_wf (L.take k)).amo _ h; Nat.lt_irrefl _ (lt_of_getElem? he)
  cases l
  case LAmoSt rl x' d' a v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    obtain ⟨i, e, hm, hi, he, -, hpa, -⟩ := shape_amo hL hk
    simp only [bStep, hm] at hfix ⊢
    exact ⟨i, _, by simpa [BSt.ii] using hi, hfix _ _ (getElem?_modify_self he) (by simp), rfl, hpa,
      wBytesOf_ofNat _⟩
  all_goals simp only [wLab, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hw
  all_goals obtain ⟨rfl, rfl⟩ := hw
  all_goals exact ⟨_, _, by simp [bStep, BSt.push, BSt.ii], hfix _ _ List.getElem?_concat_length hlt, rfl, rfl,
    wBytesOf_ofNat _⟩

/-- One label in shape keeps "every store event writes a byte" (its write labels carry nonempty data). -/
private theorem wdat_step {s s' : ShSt} {b : BSt} (h : ShInv s b) {l : PLabel} (hs : shStep s l = some s')
    (hP : ∀ (j : Nat) (e : Ev), b.evs[j]? = some e → e.sk.kind.isStore = true → e.wdat ≠ []) :
    ∀ (j : Nat) (e : Ev), (bStep b l).evs[j]? = some e → e.sk.kind.isStore = true → e.wdat ≠ [] := by
  intro j e hj hst
  have push : ∀ ev : Ev, (ev.sk.kind.isStore = true → ev.wdat ≠ []) → (b.evs ++ [ev])[j]? = some e →
      e.wdat ≠ [] := by
    intro ev hev hj'
    rcases getElem?_snoc hj' with h1 | ⟨-, rfl⟩
    · exact hP j e h1 hst
    · exact hev hst
  cases l
  case LAmoSt rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      obtain ⟨-, i, e0, hb, -⟩ := h.amoSome x d.length hc.1
      simp only [bStep, hb] at hj
      by_cases hij : i = j
      · subst hij
        simp only [List.getElem?_modify_eq, Option.map_eq_map, Option.map_eq_some_iff] at hj
        obtain ⟨e1, -, rfl⟩ := hj
        simp [amoUp, wBytesOf, hc.2]
      · rw [List.getElem?_modify_ne _ _ hij] at hj; exact hP j e hj hst
    · cases hs
  case LStore aq rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      simp only [bStep, BSt.push] at hj
      exact push _ (fun _ => by simp [wBytesOf, hc.2.2]) hj
    · cases hs
  case LExStore aq rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      simp only [bStep, BSt.push] at hj
      exact push _ (fun _ => by simp [wBytesOf, hc.2.2.1]) hj
    · cases hs
  case LExFail =>
    simp only [bStep] at hj
    split at hj
    · exact hP j e hj hst
    · simp only [BSt.push] at hj; exact push _ (fun h => by simp [Kind.isStore] at h) hj
  case LLoad | LExLoad | LAmoLd | LFence =>
    simp only [bStep, BSt.push] at hj; exact push _ (fun h => by simp [Kind.isStore] at h) hj
  all_goals exact hP j e hj hst

/-- **Every store event of a stream in shape writes at least one byte** (each comes from a write label with nonempty
data; lane C3: every message of the final memory is promisable). -/
theorem evsOf_wdat_ne {L : List PLabel} (hL : shapeOk L) {i : Nat} {e : Ev} (he : (evsOf L)[i]? = some e)
    (hs : e.sk.kind.isStore = true) : e.wdat ≠ [] := by
  suffices key : ∀ (L : List PLabel) (s s' : ShSt) (b : BSt), ShInv s b → shRun s L = some s' →
      (∀ (j : Nat) (e : Ev), b.evs[j]? = some e → e.sk.kind.isStore = true → e.wdat ≠ []) →
      ∀ (j : Nat) (e : Ev), (L.foldl bStep b).evs[j]? = some e → e.sk.kind.isStore = true → e.wdat ≠ [] by
    obtain ⟨sL, hsL⟩ := Option.isSome_iff_exists.1 hL.1
    exact key L {} sL {} shInv_init hsL (fun _ _ h => by simp at h) i e (by rw [← evsOf_eq]; exact he) hs
  intro L
  induction L with
  | nil => intro s s' b _ _ hP; exact hP
  | cons l L ih =>
    intro s s' b h hs hP
    simp only [shRun, Option.bind_eq_some_iff] at hs
    obtain ⟨s1, h1, h2⟩ := hs
    exact ih s1 s' (bStep b l) (shInv_step h h1) h2 (wdat_step h h1 hP)

/-! ### One `sc` or `scFail` per SC instruction -/

/-- The SC instruction kinds. -/
def Kind.isScI : Kind → Bool
  | .sc | .scFail => true
  | _ => false

/-- The `sc`/`scFail` marks of an event list. -/
def scBits (evs : List Ev) : List Bool := evs.map fun e => e.sk.kind.isScI

/-- The number of `sc`/`scFail` events. -/
def scCnt (evs : List Ev) : Nat := (scBits evs).count true

theorem scBits_modify {evs : List Ev} {i : Nat} (h : ∀ e, evs[i]? = some e → e.sk.kind.isScI = false) (rl : Bool)
    (ad dd cd : List Nat) (d : List (BitVec 8)) : scBits (evs.modify i (amoUp rl ad dd cd d)) = scBits evs := by
  apply List.ext_getElem?
  intro j
  simp only [scBits, List.getElem?_map]
  by_cases hij : i = j
  · subst hij
    cases he : evs[i]? with
    | none => rw [List.getElem?_modify_eq, he]; rfl
    | some e => rw [getElem?_modify_self he]; exact congrArg some (h e he).symm
  · rw [List.getElem?_modify_ne _ _ hij]

/-- The `sc`/`scFail` marks of the built events only grow (the upgrade turns an `ld` into an `amo`). -/
theorem bStep_scBits_prefix {b : BSt} (hb : b.Wf) (l : PLabel) : scBits b.evs <+: scBits (bStep b l).evs := by
  rcases bStep_cases b l with ⟨es, -, he, -⟩ | ⟨i, rl, ad, dd, cd, d, hi, -, he, -⟩
  · rw [he]; exact ⟨scBits es, by simp [scBits]⟩
  · rw [he, scBits_modify _ rl ad dd cd d]
    · exact List.prefix_refl _
    · intro e he'
      obtain ⟨e', h1, h2⟩ := hb.amo i hi
      rw [h1] at he'; cases he'; rw [h2]; rfl

theorem foldl_scBits_prefix {b : BSt} (hb : b.Wf) (L : List PLabel) : scBits b.evs <+: scBits (L.foldl bStep b).evs := by
  induction L generalizing b with
  | nil => exact List.prefix_refl _
  | cons l L ih => exact (bStep_scBits_prefix hb l).trans (ih (bStep_deps_lt hb l))

/-- One label in shape pushes an `sc`/`scFail` exactly when it raises the exclusive-write flag. -/
theorem bStep_scWin {s s' : ShSt} {b : BSt} (h : ShInv s b) (hb : b.Wf) {l : PLabel} (hs : shStep s l = some s') :
    ∃ bs, scBits (bStep b l).evs = scBits b.evs ++ bs ∧
      bs.count true = if ((bStep b l).scSeen && !b.scSeen) = true then 1 else 0 := by
  cases l
  case LExStore aq rl x d asrc vsrc =>
    simp only [shStep] at hs
    split at hs
    · rename_i hc
      have h0 : b.scSeen = false := h.sc ▸ hc.2.2.2
      exact ⟨[true], by simp [bStep, BSt.push, scBits, Kind.isScI], by simp [bStep, h0]⟩
    · cases hs
  case LExFail =>
    cases h0 : b.scSeen
    · exact ⟨[true], by simp [bStep, h0, BSt.push, scBits, Kind.isScI], by simp [bStep, h0]⟩
    · exact ⟨[], by simp [bStep, h0], by simp [bStep, h0]⟩
  case LAmoSt rl x d asrc vsrc =>
    cases hm : b.amo with
    | none => exact ⟨[], by simp [bStep, hm], by simp [bStep, hm]⟩
    | some i =>
      refine ⟨[], ?_, by simp [bStep, hm]⟩
      simp only [bStep, hm, List.append_nil]
      apply scBits_modify
      intro e he
      obtain ⟨e', h1, h2⟩ := hb.amo i hm
      rw [h1] at he; cases he; rw [h2]; rfl
  all_goals first
    | (refine ⟨[], ?_, ?_⟩ <;> simp [bStep] <;> done)
    | (refine ⟨[false], ?_, ?_⟩ <;> simp [bStep, BSt.push, scBits, Kind.isScI] <;> done)

/-- Along a window (no `LInstr`) the exclusive-write flag records whether an exclusive write label came. -/
theorem foldl_scSeen (b : BSt) (W : List PLabel) (hW : ∀ l ∈ W, isInstrL l = false) :
    (W.foldl bStep b).scSeen = (b.scSeen || W.any isScLab) := by
  induction W generalizing b with
  | nil => simp
  | cons l W ih =>
    rw [List.foldl_cons, ih _ (fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')), bStep_scSeen,
      hW l (List.mem_cons_self ..)]
    simp [List.any_cons, Bool.or_assoc]

theorem foldl_scWin {s s' : ShSt} {b : BSt} (h : ShInv s b) (hb : b.Wf) {W : List PLabel}
    (hs : shRun s W = some s') (hW : ∀ l ∈ W, isInstrL l = false) :
    ∃ bs, scBits (W.foldl bStep b).evs = scBits b.evs ++ bs ∧
      bs.count true = if ((W.foldl bStep b).scSeen && !b.scSeen) = true then 1 else 0 := by
  induction W generalizing s b with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons l W ih =>
    simp only [shRun, Option.bind_eq_some_iff] at hs
    obtain ⟨s1, h1, h2⟩ := hs
    have hW' : ∀ l' ∈ W, isInstrL l' = false := fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')
    obtain ⟨bs1, e1, c1⟩ := bStep_scWin h hb h1
    obtain ⟨bs2, e2, c2⟩ := ih (shInv_step h h1) (bStep_deps_lt hb l) h2 hW'
    refine ⟨bs1 ++ bs2, by rw [List.foldl_cons, e2, e1, List.append_assoc], ?_⟩
    rw [List.count_append, c1, c2, List.foldl_cons, foldl_scSeen _ W hW', bStep_scSeen,
      hW l (List.mem_cons_self ..)]
    cases b.scSeen <;> cases isScLab l <;> cases W.any isScLab <;> rfl

theorem scSeen_after (A : List PLabel) (hA : ∀ l ∈ A.getLast?, l = .LInstr) : (A.foldl bStep {}).scSeen = false := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A, l, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hA ⊢
    obtain rfl : l = .LInstr := hA l (by simp)
    rw [List.foldl_append]; rfl

/-- **`bStep_oneSc`** (one SC event per SC instruction): in a stream in shape, the events pushed by an instruction
window `W` (no `LInstr` in it, after an `LInstr` or the stream start) contain exactly one `sc`/`scFail` event if
`W` has an exclusive write label (`LExStore`/`LExFail`), and none otherwise. -/
theorem bStep_oneSc {A W B : List PLabel} (hL : shapeOk (A ++ W ++ B)) (hA : ∀ l ∈ A.getLast?, l = .LInstr)
    (hW : ∀ l ∈ W, isInstrL l = false) :
    scCnt (((evsOf (A ++ W ++ B)).take ((A ++ W).foldl bStep {}).ii).drop (A.foldl bStep {}).ii) =
      if W.any isScLab then 1 else 0 := by
  obtain ⟨sL, hsL⟩ := Option.isSome_iff_exists.1 hL.1
  obtain ⟨sAW, hAW, -⟩ := shRun_append_some hsL
  obtain ⟨sA, hA', hW'⟩ := shRun_append_some hAW
  obtain ⟨bs, hbits, hcnt⟩ :=
    foldl_scWin (shInv_run shInv_init hA') (foldl_wf empty_wf A) hW' hW
  rw [foldl_scSeen _ W hW, scSeen_after A hA] at hcnt
  have hfold : (A ++ W).foldl bStep {} = W.foldl bStep (A.foldl bStep {}) := List.foldl_append ..
  have hpref : scBits ((A ++ W).foldl bStep {}).evs <+: scBits (evsOf (A ++ W ++ B)) := by
    rw [evsOf_eq, List.foldl_append (l := A ++ W)]
    exact foldl_scBits_prefix (foldl_wf empty_wf _) B
  have htake := List.prefix_iff_eq_take.1 hpref
  have hlen : (scBits ((A ++ W).foldl bStep {}).evs).length = ((A ++ W).foldl bStep {}).ii := by simp [scBits]
  have hlenA : (scBits (A.foldl bStep {}).evs).length = (A.foldl bStep {}).ii := by simp [scBits]
  unfold scCnt
  rw [scBits, List.map_drop, List.map_take, ← scBits, ← hlen, ← htake, hfold, hbits, ← hlenA, List.drop_left,
    hcnt]
  cases W.any isScLab <;> rfl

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
  cases l <;> first | rfl | simp only [PLabel.erase_LAmoLd, PLabel.erase_LExLoad, shStep, length_eraseTs]

theorem amoSrcB_erase (b : BSt) (L : List PLabel) : amoSrcB b (L.map PLabel.erase) = amoSrcB b L := by
  induction L generalizing b with
  | nil => rfl
  | cons l L ih =>
    have : amoSrcAt b l.erase = amoSrcAt b l := by cases l <;> rfl
    simp only [List.map_cons, amoSrcB, this, bStep_erase, ih]

theorem shapeOk_erase (L : List PLabel) : shapeOk (L.map PLabel.erase) ↔ shapeOk L := by
  have : ∀ s, shRun s (L.map PLabel.erase) = shRun s L := by
    induction L with
    | nil => intro s; rfl
    | cons l L ih => intro s; simp only [List.map_cons, shRun, shStep_erase, ih]
  unfold shapeOk shapeE shapeB amoSrcOk; rw [this, amoSrcB_erase]

theorem fetchOk_erase (img : Image) (l : PLabel) : SailS0.fetchOk img l.erase ↔ SailS0.fetchOk img l := by
  cases l <;> try exact Iff.rfl
  simp [SailS0.fetchOk, eraseTs]

/-- The scope of a stream does not depend on its answer timestamps. -/
theorem streamOk_erase (img : Image) (L : List PLabel) : StreamOk img (L.map PLabel.erase) ↔ StreamOk img L := by
  unfold StreamOk
  rw [shapeOk_erase]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, PLabel.cmpOk_erase,
    fetchOk_erase]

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
    (h : (Ls.all fun L => noFetchB L && shapeB L && amoSrcB {} L) = true) : ∀ L ∈ Ls, StreamOk img L := by
  intro L hL
  have hL' := List.all_eq_true.1 h L hL
  simp only [Bool.and_eq_true] at hL'
  refine ⟨fun l hl => ?_, hL'.1.2, hL'.2⟩
  have hl' := List.all_eq_true.1 hL'.1.1 l hl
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

/-- Lane C0's counterexample to per-instruction po: hart 0 emits `store x; fence w,w; store y` in ONE instruction
window (a stream `StreamOk` admits), hart 1 is the MP+fence reader. -/
def rsMpWin : List (List PLabel) :=
  [[.LStore false false rsX [1, 0, 0, 0] [.DReg 6] [.DReg 5], .LFence false true false true,
    .LStore false false rsY [1, 0, 0, 0] [.DReg 7] [.DReg 5], .LInstr],
   rsLw 5 6 rsY 1 ++ rsFence true false true true ++ rsLw 7 8 rsX 0]

/-- **Sanity, per-event po** (decision 4): the one-window writer's fence orders its stores, so `y = 1, x = 0` is
FORBIDDEN, as on the machine (with per-instruction po it was allowed). -/
theorem rs_mpWin_forbidden : (∀ L ∈ rsMpWin, StreamOk rsImg L) ∧ ∀ g, ¬ rvwmoRef (execOf rsImg rsMpWin g) :=
  ⟨streamsOk_of (by decide +kernel), streamForbidB_sound (by decide +kernel)⟩

/-- `amoswap.w x10, x5, (x6)` with `rd` written BETWEEN the halves (a stream `shapeOk` admits), then
`sw x5, 0(x10)`. -/
def rsAmoMid : List PLabel :=
  [.LAmoLd false rsX [(0, 0), (0, 0), (0, 0), (0, 0)] [.DReg 6], .LRegW 10 [.DLdRes],
   .LAmoSt false rsX [1, 0, 0, 0] [.DReg 6] [.DReg 5], .LCtrl [], .LInstr] ++ rsSw 10 rsY

/-- **Sanity, F-2**: the AMO is ONE event (index 0, upgraded in place) and the store's address depends on it. -/
theorem rs_amoMid_evs : shapeOk rsAmoMid ∧ evsOf rsAmoMid =
    [⟨{ kind := .amo, ii := 0, sz := 4 }, 0x80001000, [0, 0, 0, 0], [1, 0, 0, 0]⟩,
     ⟨{ kind := .st, ii := 1, sz := 4, adep := [0] }, 0x80002000, [], [1, 0, 0, 0]⟩] := by
  decide +kernel

end Weak.Prom.Ref
