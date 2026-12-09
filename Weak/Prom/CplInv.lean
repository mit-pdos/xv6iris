/-
Weak/Prom: **the generic completeness proof, the simulation invariant** (plan of record rev 2, series U, §1.5, §2
"Lane C2b, then C2a"; decisions Rev 3 deltas 4–5).  FROZEN at C2b slice 1: later lanes add simulations in their own
files and never change `GCtx`/`GInv`/`GStep` (a change is integrator-reviewed, plan §2).

## The setting

The completeness proof (`Ref.rvwmo_complete`, lane C3) is generic over any timestamp-blind program half: it never
looks at a program, only at the harts' LABEL STREAMS `Ls` and the RVWMO execution `X := execOf img Ls g` built from
them (`RefStream.lean`).  It runs the promises-first normal form: every hart promises its own messages of the final
memory `memOf X` (its stores in gmo order, `CplBase.lean`), then each hart runs SOLO against that fixed log, label by
label along its stream `L`.  This file is the per-label step of that solo run:
* `GCtx img Ls g h L` — the hart context: `L` is hart `h`'s stream, `X` is RVWMO-consistent and single-size (NA-6),
  the image is total and `L` is in scope (`StreamOk`);
* `GInv X h L k ws prom` — THE SIMULATION INVARIANT after the first `k` labels of `L`, relating the machine's agent
  state `ws` and promise set `prom` to `X` through the builder state `bAt L k` (`RefStream.bStep`);
* `GStep … k ws prom l` — ONE LABEL SIMULATED: a `memStep` against `memOf X` with a label equal to `l` up to its
  answer timestamps (`PLabel.erase`; the program half is timestamp-blind, so it takes the same step), after which
  `GInv` holds at `k + 1`;
* `ginv_init`, and the simulations of this slice: `simAmoLd`, `simAmoSt` (the AMO, SPLIT: the fused `memStep.rmw`
  is gone, decisions Q4/delta 8) and `simExStore` (a successful SC).

## The invariant (`GInv`), conjunct by conjunct

Notation: `b := bAt L k` (the builder after `k` labels), `n := b.ii` (events pushed so far = the program-order index
of the next event, decision 4), `nF := (evsOf L).length`, `V j := vo X (h, j)` (the gmo view of hart `h`'s event `j`:
the number of stores up to it, Pulte's `view_of_eid`), `S j := X.sk (h, j)`.

THE PENDING AMO (decision 5).  Between an `LAmoLd` and its `LAmoSt` the builder marks the AMO's event `i`
(`b.amo = some i`, `i = n - 1`): its READ is done, its WRITE is not.  So two boundaries:
* `n` — reads done: events `j < n` have performed their read; "future loads" are `j ≥ n`;
* `nWr b` (= `i` while an AMO is pending, else `n`) — writes done: "past stores" are `j < nWr b`, "future stores"
  `j ≥ nWr b` (they include the pending AMO, whose message is still promised).
Every view the pending read produced is strictly below the AMO's write timestamp `V i` when the final event `i` is
an AMO (a store); the dominating view `dv X h b.amo j` is `V j`, except `V i - 1` for that pending AMO.  When no AMO
is pending (every label but `LSilent`/`LRegW`/`LCtrl`/`LAmoSt`/`LInstr`, by shape), `dv … = V` (`dv_none`) and
`nWr b = n` (`nWr_none`).

PAST forms (`domF f P v`: `v = 0` or `v ≤ f j` for some `j` with `P j`, Pulte's `sim_view`) — what produced the view:
* `regv` — register `r`'s view is dominated by the events its taint names (`b.taint r`: `regv` ↔ `taint`);
* `ldv` — the current instruction's load-result view `wLdv` by its results `b.ldres` (`DLdRes`);
* `vcap` — the capture view by the control sources `b.ctl` (rule 11) and by the address sources of every past memory
  operation (rule 13's `a`, with `m` the operation);
* `vrOld` — by the past loads (reads done: `j < n`);
* `vwOld` — by the past stores (writes done: `j < nWr b`; `V`, never pending).
FUTURE forms — what the view must stay below:
* `vrNew` — at most every future load's view (rules 4, 5), strictly when that load is an AMO (its single op is at its
  write timestamp, M0);
* `vwNew` — strictly below every future store's view (rules 4, 5), the pending AMO included;
* `coh1` — the coherence floor of byte `x` strictly below every future store to `x` (rule 1);
* `coh2` — every store at or below the floor of `x` is at or below the store each future load of `x` reads (rules 1,
  2 and the load value axiom: CoRR, CoWR);
* `fwd` — the forward bank holds, for byte `x`, the hart's po-latest past store to `x` with its timestamp, and a
  forward view at most every future load that reads that store, strictly for an AMO (rules 3, 12; `fwdG`);
* `prom` — the promise set is EXACTLY the views of the future stores (AtoP's `PROMISES`).
FIXED fields:
* `ifv`, `ifl` — the fetch view and the FENCE.I floor are `0` (fetches read the image: `StreamOk`'s `fetchOk`; no
  FENCE.I in scope), so every `LIFetch` is admissible at fetch view `0`;
* `extra` — `ExtraInv` (CplRef.lean): the release view `wVRel` dominated by past release-RCsc operations (rule 7), and
  THE RESERVATION CONJUNCT `resOk`: `wRes = some R` iff `R` is the latest LR with no LR/SC event after it (its base,
  its per-byte answer timestamps `kts (rfSrc …)`, a post-view `≤ V jr`), else `none` and every LR is followed by an
  LR/SC event (per-event pairing, rvwmo.adoc:114–116);
* `lrAl` — every past LR is aligned (the atomicity axiom quantifies over ALIGNED pairs only, rvwmo.adoc:331);
* `scRes` — after an exclusive-write label in this instruction window (`b.scSeen`) there is no reservation (so an
  end-of-SC `LExFail`, which builds nothing, keeps `resOk`);
* `amo` — THE AMO-SLOT CONJUNCT (`rmwG`): `wRmw = none` iff `b.amo = none`; while an AMO `i` is pending,
  `i + 1 = n` and `wRmw` is `i`'s base, its per-byte answer timestamps (one under NA-6) and its acquire bit.

## Hypotheses outside `StreamOk` at C2b (discharged by lane C3)

Three stream facts the machine needs and C0′'s `shapeOk` did not guarantee; each is a hypothesis of the simulation
that needs it, and each is a real gap: without it machine v2 is STRONGER than `rvwmoRef` on some in-shape stream.
Lane C3 discharges all three in CplMain's dispatcher `simLab`: `hsa` from `shape_amoSrc` (`amoSrcOk`, now a clause of
`shapeOk` and of the completeness scope `Ref.InScope`: a failed AMOCAS with `rd = rs1` violates it on real Sail
streams, so it is a SCOPE condition, not an Emit fact), `hal` from `shape_scAl` and `hsc` from `shape_lr` (the Emit
guard A-EXAL).
* `simAmoSt`: the AMO write's ADDRESS sources do not depend on the AMO's own read (`j + 1 < n` for every builder
  source).  Counterexample otherwise: `LAmoLd X [DReg 6], LRegW 7 [DLdRes], LAmoSt X [DReg 7] …` then a store to `Y`;
  `memStep.amoSt` captures `wVcap ⊔= srcsView asrc` = the read's post-view, ordering the later store after the AMO's
  source store, which RVWMO does not (the builder drops the self-dependency, `depsBelow`).  Sail: `depsAddr` names
  registers only and nothing but `LSilent` lies between the halves of an in-scope AMO (spike U0.5).
* `simExStore`: the SC is ALIGNED (`x.toNat % |d| = 0`); C2a's `simExLoad` must likewise establish `lrAl` for its
  LR.  Otherwise the machine's `∀ t ∈ rvTs, t < ts` (FIX S0P2-F2) orders an LR's forwarding source before a
  mismatched SC, which RVWMO requires only of aligned pairs.  Sail: a misaligned LR/SC traps.
* C2a's `simExLoad` needs `b.scSeen = false` (no LR after an exclusive write in one window) to keep `scRes`:
  otherwise `LExStore, LExLoad, LExFail` in one window leaves an open LR in `X` that a later SC pairs with, while
  the machine's `LExFail` cleared the reservation.  Sail: an SC instruction emits no `LExLoad`.

## The remaining labels (lanes C2a, C2b rest), against this frozen interface

Every simulation is stated `(c : GCtx …) (hinv : GInv … k ws prom) (hk : L[k]? = some l) : GStep … k ws prom l`;
`bAt_succ hk` gives the builder after the label.  Kit: `GCtx.amo_none` (no AMO pending at a memory label, fence or
fetch), `GInv.of_bAt` (labels that build nothing), `srcsView_domF` (a source list's view against its builder
sources), `domF_fn`/`domF_dv_vo`/`domF_vo_dv`/`dv_none`/`dv_of_ne` (moving between dominating functions).
* `LSilent`, `LIFetch` (fetch view `0`: `ifv`, `ifl`, `himg`, `fetchOk`), an end-of-SC `LExFail`: `GInv.of_bAt`.
* `LRegW`, `LCtrl` (also between an AMO's halves): `srcsView_domF` into `regv`/`vcap` (`taint`/`ctl` grow alike).
* `LInstr`: `wLdv := 0`, `wRmw := none`; a pending AMO stays an `ld` (`GCtx.pending_instr`), so `dv`, `nWr`, `fwd`,
  `prom` agree on both sides.
* `LLoad` (Zalasr `aq`/`rl`), `LExLoad`: `ldPre_le`, `fwdView_le`, `loadOk_ref`, `loadBytes_uniG`, `read_coh2`,
  `GCtx.kts_lt_store`, as `simAmoLd` does; rule 5 for `aq`; a release raises `wVRel` to `readView ≤ V n`; an LR sets
  `resOk`'s `some` case with `jr = n` (and needs its alignment for `lrAl`, and `scSeen = false` for `scRes`).
* `LStore` (Zalasr `aq`/`rl`): `wPre` (with rule 7 for `aq`'s `wVRel`, as `simExStore`) and `writePost` with forward
  view `va ⊔ vd` (rule 12 for `hfv`) and `wVrOld`/`wLdv`/`wRes`/`wRmw` unchanged.
* `LExFail`: an `scFail` event (`¬ scSeen`) closes every open LR for `resOk none`; otherwise `scRes` says the
  reservation is already gone.
* `LFence`: rule 4 bounds the raised `vrNew`/`vwNew` by every future load/store.
For C3: `ginv_init` (after the promise phase) and `ginv_done` (the solo run ends with no promise).

No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplRun
import Weak.Prom.RefStream

namespace Weak.Prom.Cpl

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.Ref Weak.Prom.Cmp
open PLabel

/-! ## 1. The hart context -/

/-- The builder after the first `k` labels of the stream. -/
abbrev bAt (L : List PLabel) (k : Nat) : BSt := (L.take k).foldl bStep {}

/-- The WRITES-DONE boundary: the pending AMO's index while its write is outstanding, else the event count. -/
def nWr (b : BSt) : Nat := b.amo.getD b.ii

/-- THE HART CONTEXT of the per-label simulation of hart `h`: its stream `L` among the streams `Ls`, whose execution
with gmo `g` is RVWMO-consistent and single-size (NA-6); the image is total (every initial byte is a value) and the
stream is in scope and in shape. -/
structure GCtx (img : Image) (Ls : List (List PLabel)) (g : List EvId) (h : Nat) (L : List PLabel) : Prop where
  hL : Ls[h]? = some L
  himg : ∀ a, (img a).isSome = true
  ref : rvwmoRef (execOf img Ls g)
  ss : singleSize (execOf img Ls g)
  ok : StreamOk img L

/-! ## 2. The invariant -/

/-- THE DOMINATING VIEW of hart `h`'s event `j` while the AMO mark is `am`: its gmo view, except one less for the
PENDING AMO whose final event is a store (its read is done, every view the read produced is strictly below the
write's timestamp, M0). -/
def dv (X : Exec) (h : Nat) (am : Option Nat) (j : Nat) : Nat :=
  if am = some j ∧ (X.sk (h, j)).kind.isStore = true then vo X (h, j) - 1 else vo X (h, j)

/-- THE FORWARD BANK'S ENTRY for byte `x` (Pulte AtoP's `FWDBANK`), with past stores `j < nS` and future loads
`nL ≤ j' < nF`: `none` — no past store writes `x`; `some (tf, vf)` — the po-latest past store `j` to `x`, `tf` its view,
and `vf` at most every future load that reads it, strictly for an AMO (rules 3, 12; M0). -/
def fwdG (X : Exec) (h nF nS nL x : Nat) : Option (Nat × Nat) → Prop
  | none => ∀ j, j < nS → (X.sk (h, j)).kind.isStore = true → touches (X.ev (h, j)) x = false
  | some (tf, vf) => ∃ j, j < nS ∧ (X.sk (h, j)).kind.isStore = true ∧ touches (X.ev (h, j)) x = true ∧
      (∀ j2, j < j2 → j2 < nS → (X.sk (h, j2)).kind.isStore = true → touches (X.ev (h, j2)) x = false) ∧
      tf = vo X (h, j) ∧
      ∀ j', nL ≤ j' → j' < nF → (X.sk (h, j')).kind.isLoad = true → touches (X.ev (h, j')) x = true →
        rfSrc X (h, j') x = some (h, j) → vf ≤ vo X (h, j') ∧
          ((X.sk (h, j')).kind.isStore = true → vf < vo X (h, j'))

/-- THE AMO SLOT against the builder (decision 5): empty iff no AMO is pending; while AMO `i` is pending (its read
done) it is the latest event and the slot holds its base, its per-byte answer timestamps (the load value axiom's
store, one for all bytes under NA-6) and its acquire bit (M10 (2): "aq comes from the read half"). -/
def rmwG (X : Exec) (h : Nat) (b : BSt) : Option PRmw → Prop
  | none => b.amo = none
  | some R => ∃ i, b.amo = some i ∧ i + 1 = b.ii ∧
      R = ⟨((X.ev (h, i)).pa : Int), List.replicate (X.sk (h, i)).sz (kts X (rfSrc X (h, i) (X.ev (h, i)).pa)),
        (X.sk (h, i)).aqSc⟩

/-- **THE SIMULATION INVARIANT** after the first `k` labels of hart `h`'s stream `L` (file header, conjunct by
conjunct): `X` is the execution, `ws` the machine's agent state, `prom` its promise set. -/
structure GInv (X : Exec) (h : Nat) (L : List PLabel) (k : Nat) (ws : PState) (prom : GSet Nat) : Prop where
  regv : ∀ r, domF (dv X h (bAt L k).amo) (· ∈ (bAt L k).taint r) (regv ws r)
  ldv : domF (dv X h (bAt L k).amo) (· ∈ (bAt L k).ldres) ws.wLdv
  vcap : domF (dv X h (bAt L k).amo) (fun j => j ∈ (bAt L k).ctl ∨
    ∃ m, m < (bAt L k).ii ∧ (X.sk (h, m)).kind.isMem = true ∧ j ∈ (X.sk (h, m)).adep) ws.wVcap
  vrOld : domF (dv X h (bAt L k).amo) (fun j => j < (bAt L k).ii ∧ (X.sk (h, j)).kind.isLoad = true) ws.wVrOld
  vwOld : domF (fun j => vo X (h, j)) (fun j => j < nWr (bAt L k) ∧ (X.sk (h, j)).kind.isStore = true) ws.wVwOld
  vrNew : ∀ j, (bAt L k).ii ≤ j → j < (evsOf L).length → (X.sk (h, j)).kind.isLoad = true →
    ws.wVrNew ≤ vo X (h, j) ∧ ((X.sk (h, j)).kind.isStore = true → ws.wVrNew < vo X (h, j))
  vwNew : ∀ j, nWr (bAt L k) ≤ j → j < (evsOf L).length → (X.sk (h, j)).kind.isStore = true →
    ws.wVwNew < vo X (h, j)
  coh1 : ∀ (x : Nat) j, nWr (bAt L k) ≤ j → j < (evsOf L).length → (X.sk (h, j)).kind.isStore = true →
    touches (X.ev (h, j)) x = true → coh ws x < vo X (h, j)
  coh2 : ∀ (x : Nat) j, (bAt L k).ii ≤ j → j < (evsOf L).length → (X.sk (h, j)).kind.isLoad = true →
    touches (X.ev (h, j)) x = true → ∀ w ∈ X.gmo, writesB (X.ev w) x = true → vo X w ≤ coh ws x →
      vo X w ≤ kts X (rfSrc X (h, j) x)
  fwd : ∀ x : Nat, fwdG X h (evsOf L).length (nWr (bAt L k)) (bAt L k).ii x (get? ws.wFwd (x : Int))
  prom : ∀ t, t ∈ prom ↔ ∃ j, nWr (bAt L k) ≤ j ∧ j < (evsOf L).length ∧ (X.sk (h, j)).kind.isStore = true ∧
    vo X (h, j) = t
  ifv : ws.wIfv = 0
  ifl : ws.wIfl = 0
  extra : ExtraInv X h (bAt L k).ii ws.wVRel ws.wRes
  lrAl : ∀ j, j < (bAt L k).ii → (X.sk (h, j)).kind = .lr → aligned (X.ev (h, j)) = true
  scRes : (bAt L k).scSeen = true → ws.wRes = none
  amo : rmwG X h (bAt L k) ws.wRmw

/-- **ONE LABEL SIMULATED**: the memory half performs, against the final memory `memOf X`, a label equal to the
stream's label `l` up to its answer timestamps, and the invariant holds after it. -/
def GStep (img : Image) (Ls : List (List PLabel)) (g : List EvId) (h : Nat) (L : List PLabel) (k : Nat)
    (ws : PState) (prom : GSet Nat) (l : PLabel) : Prop :=
  ∃ l' ots ws' prom', l'.erase = l.erase ∧
    memStep img (memOf (execOf img Ls g)) h prom ws l' ots ws' prom' ∧
    GInv (execOf img Ls g) h L (k + 1) ws' prom'

/-! ## 3. Basic facts -/

/-- `GInv` depends on `k` only through the builder `bAt L k` (for labels that build nothing: `LSilent`, `LIFetch`, an
end-of-SC `LExFail`). -/
theorem GInv.of_bAt {X : Exec} {h : Nat} {L : List PLabel} {k k' : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv X h L k ws prom) (hb : bAt L k' = bAt L k) : GInv X h L k' ws prom :=
  ⟨by rw [hb]; exact hinv.regv, by rw [hb]; exact hinv.ldv, by rw [hb]; exact hinv.vcap,
    by rw [hb]; exact hinv.vrOld, by rw [hb]; exact hinv.vwOld, by rw [hb]; exact hinv.vrNew,
    by rw [hb]; exact hinv.vwNew, by rw [hb]; exact hinv.coh1, by rw [hb]; exact hinv.coh2,
    by rw [hb]; exact hinv.fwd, by rw [hb]; exact hinv.prom, hinv.ifv, hinv.ifl, by rw [hb]; exact hinv.extra,
    by rw [hb]; exact hinv.lrAl, by rw [hb]; exact hinv.scRes, by rw [hb]; exact hinv.amo⟩

theorem bAt_succ {L : List PLabel} {k : Nat} {l : PLabel} (hk : L[k]? = some l) :
    bAt L (k + 1) = bStep (bAt L k) l := foldl_take_succ hk

theorem bAt_wf (L : List PLabel) (k : Nat) : (bAt L k).Wf := foldl_wf empty_wf _

theorem nWr_none {b : BSt} (h : b.amo = none) : nWr b = b.ii := by simp [nWr, h]

theorem nWr_some {b : BSt} {i : Nat} (h : b.amo = some i) : nWr b = i := by simp [nWr, h]

theorem dv_none (X : Exec) (h j : Nat) : dv X h none j = vo X (h, j) := by simp [dv]

theorem dv_le (X : Exec) (h : Nat) (am : Option Nat) (j : Nat) : dv X h am j ≤ vo X (h, j) := by
  unfold dv; split <;> omega

theorem dv_of_ne {X : Exec} {h : Nat} {am : Option Nat} {j : Nat} (hj : am ≠ some j) : dv X h am j = vo X (h, j) := by
  simp [dv, hj]

/-- Change the dominating function along a `domF` (the predicate's members must not shrink). -/
theorem domF_fn {f f' : Nat → Nat} {P : Nat → Prop} {v : Nat} (hv : domF f P v) (hff : ∀ j, P j → f j ≤ f' j) :
    domF f' P v := by
  rcases hv with h | ⟨j, hj, hle⟩
  · exact .inl h
  · exact .inr ⟨j, hj, Nat.le_trans hle (hff j hj)⟩

/-- A domination by `dv` becomes one by `vo` (the AMO completed or was never pending). -/
theorem domF_dv_vo {X : Exec} {h : Nat} {am : Option Nat} {P : Nat → Prop} {v : Nat} (hv : domF (dv X h am) P v) :
    domF (fun j => vo X (h, j)) P v := domF_fn hv (fun j _ => dv_le X h am j)

theorem vo_le_of_gB {X : Exec} {a b : EvId} (h : gB X.gmo a b = true) : vo X a ≤ vo X b :=
  (voG_mono X X.gmo a b h).1

theorem vo_lt_of_gB {X : Exec} {a b : EvId} (h : gB X.gmo a b = true) (hs : (X.sk b).kind.isStore = true) :
    vo X a < vo X b := (voG_mono X X.gmo a b h).2 hs

theorem touches_iff (v : Ev) (x : Nat) : touches v x = true ↔ v.pa ≤ x ∧ x < v.pa + v.sk.sz := by
  simp [touches]

theorem srcsView_cons (ws : PState) (d : Dsrc) (ds : List Dsrc) :
    srcsView ws (d :: ds) = max (dsrcView ws d) (srcsView ws ds) := rfl

/-- A source list's view is dominated by its builder sources (`regv` ↔ `taint`, `wLdv` ↔ `ldres`). -/
theorem srcsView_domF {f : Nat → Nat} {b : BSt} {ws : PState} (hr : ∀ r, domF f (· ∈ b.taint r) (regv ws r))
    (hl : domF f (· ∈ b.ldres) ws.wLdv) : ∀ ds : List Dsrc, domF f (· ∈ b.srcs ds) (srcsView ws ds)
  | [] => domF_zero _ _
  | d :: ds => by
    rw [srcsView_cons]
    have hsub : ∀ j, j ∈ b.srcs ds → j ∈ b.srcs (d :: ds) := fun j hj => by
      simp only [BSt.srcs, List.flatMap_cons, List.mem_append] at hj ⊢; exact .inr hj
    refine domF_max ?_ (domF_mono (srcsView_domF hr hl ds) hsub)
    cases d with
    | DReg r => exact domF_mono (hr r) (fun j hj => by simp only [BSt.srcs, List.flatMap_cons, List.mem_append]; exact .inl hj)
    | DLdRes => exact domF_mono hl (fun j hj => by simp only [BSt.srcs, List.flatMap_cons, List.mem_append]; exact .inl hj)

/-- The byte fold of a single-timestamp read, with an acquire bit (old `loadBytes_uniG`, more fields). -/
theorem loadBytes_uniG (aq : Bool) (vpre t : Nat) :
    ∀ (vs : List (BitVec 8)) (ws : PState) (a : Int),
      (loadBytes aq vpre ws a (uniTvs t vs)).wFwd = ws.wFwd ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wRegv = ws.wRegv ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wVcap = ws.wVcap ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wVRel = ws.wVRel ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wVwOld = ws.wVwOld ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wIfv = ws.wIfv ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wIfl = ws.wIfl ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wRes = ws.wRes ∧
      (loadBytes aq vpre ws a (uniTvs t vs)).wRmw = ws.wRmw ∧
      (∀ B, (∀ k, k < vs.length → max vpre (fwdView ws aq (a + k) t) ≤ B) →
        (loadBytes aq vpre ws a (uniTvs t vs)).wVrOld ≤ max ws.wVrOld B ∧
        (loadBytes aq vpre ws a (uniTvs t vs)).wLdv ≤ max ws.wLdv B ∧
        (loadBytes aq vpre ws a (uniTvs t vs)).wVrNew ≤ max ws.wVrNew (if aq then B else 0) ∧
        (loadBytes aq vpre ws a (uniTvs t vs)).wVwNew ≤ max ws.wVwNew (if aq then B else 0)) ∧
      (∀ b : Int, coh (loadBytes aq vpre ws a (uniTvs t vs)) b = coh ws b ∨
        ∃ k, k < vs.length ∧ b = a + k ∧
          coh (loadBytes aq vpre ws a (uniTvs t vs)) b = max (coh ws b) (max (max vpre (fwdView ws aq b t)) t))
  | [], ws, a => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun B _ => ⟨by simp [uniTvs, loadBytes]; omega,
      by simp [uniTvs, loadBytes]; omega, by simp [uniTvs, loadBytes]; omega, by simp [uniTvs, loadBytes]; omega⟩,
      fun b => .inl rfl⟩
  | v :: vs, ws, a => by
    have hcons : loadBytes aq vpre ws a (uniTvs t (v :: vs)) =
        loadBytes aq vpre (loadByte ws aq vpre a t) (a + 1) (uniTvs t vs) := rfl
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, iB, iC⟩ :=
      loadBytes_uniG aq vpre t vs (loadByte ws aq vpre a t) (a + 1)
    have hfv : ∀ b, fwdView (loadByte ws aq vpre a t) aq b t = fwdView ws aq b t := fun b => rfl
    rw [hcons]
    refine ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, fun B hB => ?_, fun b => ?_⟩
    · have h0 := hB 0 (by simp)
      rw [show a + ((0 : Nat) : Int) = a by omega] at h0
      obtain ⟨j1, j2, j3, j4⟩ := iB B (fun k hk => by
        rw [hfv]
        have := hB (k + 1) (by simp; omega)
        rwa [show a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) by push_cast; omega] at this)
      have e1 : (loadByte ws aq vpre a t).wVrOld = max ws.wVrOld (max vpre (fwdView ws aq a t)) := rfl
      have e2 : (loadByte ws aq vpre a t).wLdv = max ws.wLdv (max vpre (fwdView ws aq a t)) := rfl
      have e3 : (loadByte ws aq vpre a t).wVrNew =
          if aq then max ws.wVrNew (max vpre (fwdView ws aq a t)) else ws.wVrNew := rfl
      have e4 : (loadByte ws aq vpre a t).wVwNew =
          if aq then max ws.wVwNew (max vpre (fwdView ws aq a t)) else ws.wVwNew := rfl
      rw [e1] at j1; rw [e2] at j2; rw [e3] at j3; rw [e4] at j4
      cases aq
      · simp only [Bool.false_eq_true, if_false] at j3 j4 ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · simp only [if_true] at j3 j4 ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
    · have hc1 : coh (loadByte ws aq vpre a t) b =
          if a = b then max (coh ws a) (max (max vpre (fwdView ws aq a t)) t) else coh ws b :=
        coh_insert ws a b _
      rcases iC b with h | ⟨k, hk, hb, hc⟩
      · rw [h, hc1]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl]
          exact .inr ⟨0, by simp, by simp, rfl⟩
        · rw [if_neg hab]; exact .inl rfl
      · have hab : a ≠ b := by omega
        rw [hc, hc1, if_neg hab, hfv]
        exact .inr ⟨k + 1, by simp; omega, by rw [hb]; push_cast; omega, rfl⟩

theorem uniTvs_fst (t : Nat) (vs : List (BitVec 8)) : (uniTvs t vs).map Prod.fst = List.replicate vs.length t := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [uniTvs, List.map_cons, List.length_cons, List.replicate_succ] at ih ⊢; rw [ih]

section ctx

variable {img : Image} {Ls : List (List PLabel)} {g : List EvId} {h : Nat} {L : List PLabel}

set_option hygiene false in
/-- The execution of the streams (in this section's statements and proofs). -/
local notation "𝕏" => execOf img Ls g

theorem GCtx.hio (_ : GCtx img Ls g h L) : (execOf img Ls g).io = [] := rfl

theorem GCtx.id (c : GCtx img Ls g h L) {j : Nat} (hj : j < (evsOf L).length) : (h, j) ∈ (execOf img Ls g).ids :=
  mem_execOf_ids.2 ⟨L, c.hL, hj⟩

theorem GCtx.lt_of_id (c : GCtx img Ls g h L) {j : Nat} (hj : (h, j) ∈ (execOf img Ls g).ids) : j < (evsOf L).length := by
  obtain ⟨L', hL', hj'⟩ := mem_execOf_ids.1 hj
  rw [c.hL] at hL'; cases hL'; exact hj'

theorem GCtx.ev (c : GCtx img Ls g h L) {j : Nat} {e : Ev} (hj : (evsOf L)[j]? = some e) :
    (execOf img Ls g).ev (h, j) = e := by
  rw [execOf_ev img Ls g h j L c.hL, hj]; rfl

theorem GCtx.po (c : GCtx img Ls g h L) {j j' : Nat} (hjj : j < j') (hj' : j' < (evsOf L).length) :
    poX (execOf img Ls g) (h, j) (h, j') = true :=
  (execOf_po (c.id (by omega)) (c.id hj')).2 ⟨rfl, hjj⟩

theorem GCtx.gmo (c : GCtx img Ls g h L) {j : Nat} (hj : j < (evsOf L).length)
    (hm : ((execOf img Ls g).sk (h, j)).kind.isMem = true) : (h, j) ∈ (execOf img Ls g).gmo :=
  (mem_gmo c.ref _).2 ⟨c.id hj, hm⟩

/-- A same-hart identifier po-before `(h, n)` is an earlier event of `L`. -/
theorem GCtx.of_po (c : GCtx img Ls g h L) {e : EvId} {n : Nat} (he : e ∈ (execOf img Ls g).ids)
    (hn : n < (evsOf L).length) (hpo : poX (execOf img Ls g) e (h, n) = true) : e.1 = h ∧ e.2 < n :=
  (execOf_po he (c.id hn)).1 hpo

theorem GCtx.ii_le (_ : GCtx img Ls g h L) (k : Nat) : (bAt L k).ii ≤ (evsOf L).length := evsOf_prefix L k

theorem GCtx.dep_lt (c : GCtx img Ls g h L) {m : Nat} (hm : m < (evsOf L).length) {j : Nat}
    (hj : j ∈ ((execOf img Ls g).sk (h, m)).adep ++ ((execOf img Ls g).sk (h, m)).ddep ++
      ((execOf img Ls g).sk (h, m)).cdep) :
    j < m ∧ ((execOf img Ls g).sk (h, j)).kind.isMem = true := by
  obtain ⟨hid, hpo, hmem⟩ := execOf_dep_po (c.id hm) hj
  exact ⟨((execOf_po hid (c.id hm)).1 hpo).2, hmem⟩

/-- Builder sources name built events. -/
theorem srcs_lt (L : List PLabel) (k : Nat) {ds : List Dsrc} {j : Nat} (hj : j ∈ (bAt L k).srcs ds) :
    j < (bAt L k).ii := by
  obtain ⟨e, he, -⟩ := BSt.srcs_depsIn (bAt_wf L k) ds j hj
  exact (List.getElem?_eq_some_iff.1 he).1

theorem ctl_lt (L : List PLabel) (k : Nat) {j : Nat} (hj : j ∈ (bAt L k).ctl) : j < (bAt L k).ii := by
  obtain ⟨e, he, -⟩ := (bAt_wf L k).ctl j hj
  exact (List.getElem?_eq_some_iff.1 he).1

/-- The pending AMO read is one of this instruction's results (`DLdRes`). -/
theorem amo_ldres (b : BSt) (hb : ∀ i, b.amo = some i → i ∈ b.ldres) (l : PLabel) :
    ∀ i, (bStep b l).amo = some i → i ∈ (bStep b l).ldres := by
  intro i hi
  cases l
  case LAmoLd => simp only [bStep, BSt.push, Option.some.injEq] at hi ⊢; subst hi; simp
  case LAmoSt => simp only [bStep] at hi ⊢; split at hi <;> simp_all
  case LInstr => simp [bStep] at hi
  case LExFail => simp only [bStep] at hi ⊢; split at hi <;> simp_all [BSt.push]
  case LLoad | LExLoad | LExStore => simp only [bStep, BSt.push] at hi ⊢; simp [hb i hi]
  all_goals simp only [bStep, BSt.push] at hi ⊢; exact hb i hi

theorem bAt_amo_ldres (L : List PLabel) (k : Nat) {i : Nat} (hi : (bAt L k).amo = some i) : i ∈ (bAt L k).ldres := by
  have key : ∀ (M : List PLabel) (b : BSt), (∀ i, b.amo = some i → i ∈ b.ldres) →
      ∀ i, (M.foldl bStep b).amo = some i → i ∈ (M.foldl bStep b).ldres := by
    intro M
    induction M with
    | nil => intro b hb; exact hb
    | cons l M ih => intro b hb; exact ih (bStep b l) (amo_ldres b hb l)
  exact key _ {} (fun _ h => nomatch h) i hi

/-- The label classes that need no pending AMO (every label but those allowed between the halves). -/
def amoFree : PLabel → Bool
  | .LSilent | .LRegW .. | .LCtrl .. | .LInstr | .LAmoSt .. => false
  | _ => true

/-- **No AMO is pending at a label of these classes** (strict AMO adjacency, `shapeOk`). -/
theorem GCtx.amo_none (c : GCtx img Ls g h L) {k : Nat} {l : PLabel} (hk : L[k]? = some l)
    (hl : amoFree l = true) : (bAt L k).amo = none := by
  obtain ⟨s, s', -, hs, hi⟩ := shapeOk_at c.ok.2 hk
  refine hi.amoNone ?_
  cases l <;> simp only [amoFree] at hl <;> first | cases hl | skip
  all_goals simp only [shStep] at hs; split at hs <;> first | cases hs | skip
  all_goals rename_i hc; first | exact hc | exact hc.1

/-- A domination by events gmo-before `e` bounds the view by `e`'s, strictly when `e` is a store. -/
theorem domF_gB {X : Exec} {h : Nat} {P : Nat → Prop} {v : Nat} {e : EvId}
    (hv : domF (fun j => vo X (h, j)) P v) (hg : ∀ j, P j → gB X.gmo (h, j) e = true) (he : e ∈ X.gmo) :
    v ≤ vo X e ∧ ((X.sk e).kind.isStore = true → v < vo X e) := by
  refine ⟨domF_bound hv (fun j hj => vo_le_of_gB (hg j hj)), fun hs => ?_⟩
  have := voG_st_pos X X.gmo e he hs
  exact domF_lt hv (fun j hj => vo_lt_of_gB (hg j hj) hs) (by unfold vo; omega)

theorem GCtx.adep_lt (c : GCtx img Ls g h L) {m : Nat} (hm : m < (evsOf L).length) {j : Nat}
    (hj : j ∈ ((execOf img Ls g).sk (h, m)).adep) : j < m ∧ ((execOf img Ls g).sk (h, j)).kind.isMem = true :=
  c.dep_lt hm (List.mem_append_left _ (List.mem_append_left _ hj))

theorem GCtx.ddep_lt (c : GCtx img Ls g h L) {m : Nat} (hm : m < (evsOf L).length) {j : Nat}
    (hj : j ∈ ((execOf img Ls g).sk (h, m)).ddep) : j < m ∧ ((execOf img Ls g).sk (h, j)).kind.isMem = true :=
  c.dep_lt hm (List.mem_append_left _ (List.mem_append_right _ hj))

theorem GCtx.cdep_lt (c : GCtx img Ls g h L) {m : Nat} (hm : m < (evsOf L).length) {j : Nat}
    (hj : j ∈ ((execOf img Ls g).sk (h, m)).cdep) : j < m ∧ ((execOf img Ls g).sk (h, j)).kind.isMem = true :=
  c.dep_lt hm (List.mem_append_right _ hj)

theorem GCtx.vo_pos (c : GCtx img Ls g h L) {j : Nat} (hj : j < (evsOf L).length)
    (hs : ((execOf img Ls g).sk (h, j)).kind.isStore = true) : 1 ≤ vo (execOf img Ls g) (h, j) :=
  voG_st_pos _ _ _ (c.gmo hj (Kind.isMem_of_isStore _ hs)) hs

/-! ## 4. The initial state -/

/-- **THE INITIAL STATE** (after the promise phase): `psInit`, every own message of `memOf X` promised. -/
theorem ginv_init (c : GCtx img Ls g h L) (P0 : GSet Nat)
    (hP0 : ∀ t, t ∈ P0 ↔ 0 < t ∧ ownTs (memOf (execOf img Ls g)) h t) :
    GInv (execOf img Ls g) h L 0 psInit P0 := by
  have hcoh0 : ∀ x : Int, coh psInit x = 0 := fun x => by
    unfold coh; rw [show psInit.wCoh = ∅ from rfl, lookupEmpty]; rfl
  refine ⟨fun r => ?_, domF_zero _ _, domF_zero _ _, domF_zero _ _, domF_zero _ _,
    fun j _ hj _ => ⟨Nat.zero_le _, fun hs => c.vo_pos hj hs⟩, fun j _ hj hs => c.vo_pos hj hs,
    fun x j _ hj hs _ => by rw [hcoh0]; exact c.vo_pos hj hs, fun x j _ _ _ _ w hw hww hle => ?_, fun x => ?_,
    fun t => ?_, rfl, rfl, extra_init _ h, fun j hj => absurd hj (Nat.not_lt_zero _),
    fun h' => by simp [bAt] at h', rfl⟩
  · have : regv psInit r = 0 := by unfold regv; rw [show psInit.wRegv = ∅ from rfl, lookupEmpty]; rfl
    rw [this]; exact domF_zero _ _
  · rw [hcoh0] at hle
    have := voG_st_pos _ _ w hw (writesB_store hww)
    unfold vo at hle; omega
  · rw [show get? psInit.wFwd (x : Int) = none from lookupEmpty]
    intro j hj; exact absurd hj (Nat.not_lt_zero _)
  · rw [hP0 t]
    constructor
    · rintro ⟨ht, m, hm, htid⟩
      have hlen : t ≤ (memOf (execOf img Ls g)).length := by
        have := (List.getElem?_eq_some_iff.1 hm).1; omega
      obtain ⟨w, hw, hws, hv, hm'⟩ := memG_at _ _ (gmo_nodup c.ref) t ht hlen
      unfold memOf at hm
      rw [hm'] at hm
      cases hm
      simp only [msgOf, Option.some.injEq] at htid
      obtain ⟨w1, w2⟩ := w
      simp only at htid; subst htid
      exact ⟨w2, Nat.zero_le _, c.lt_of_id (ids_of_gmo hw c.ref), hws, hv⟩
    · rintro ⟨j, -, hj, hs, rfl⟩
      have hjg := c.gmo hj (Kind.isMem_of_isStore _ hs)
      refine ⟨c.vo_pos hj hs, msgOf (execOf img Ls g) (h, j), memG_voG _ _ _ hjg hs, rfl⟩

/-- An AMO read still pending at an `LInstr` (a failed `amocas`, or a stream cut between the halves) is never
upgraded: its final event is the `ld` it was pushed as (so it is no store, and `dv`/`nWr` agree on both sides of the
boundary). -/
theorem GCtx.pending_instr (c : GCtx img Ls g h L) {k i : Nat} (hk : L[k]? = some .LInstr)
    (hi : (bAt L k).amo = some i) : ((𝕏).sk (h, i)).kind = .ld := by
  obtain ⟨e, he, hek⟩ := (bAt_wf L k).amo i hi
  have hb' : bAt L (k + 1) = bStep (bAt L k) .LInstr := bAt_succ hk
  have hfin : (evsOf L)[i]? = some e :=
    evsOf_deps_fixed L (k + 1) i e (by show (bAt L (k + 1)).evs[i]? = _; rw [hb']; exact he)
      (by show (bAt L (k + 1)).amo ≠ _; rw [hb']; simp [bStep])
  show ((𝕏).ev (h, i)).sk.kind = _
  rw [c.ev hfin, hek]

/-- **AT THE END OF THE STREAM EVERY PROMISE IS FULFILLED**: no future store is left (a read still pending stays an
`ld`, `bClose`), so the solo run ends with the empty promise set (`statePhase`). -/
theorem ginv_done (c : GCtx img Ls g h L) {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L L.length ws prom) : prom = ∅ := by
  have hevs : evsOf L = (bAt L L.length).evs := by simp [bAt, evsOf, bClose]
  refine setEq.2 (fun t => ⟨fun ht => ?_, fun ht => absurd ht notElemOfEmpty⟩)
  obtain ⟨j, h1, h2, h3, -⟩ := (hinv.prom t).1 ht
  exfalso
  have hnF : (evsOf L).length = (bAt L L.length).ii := by rw [hevs]
  cases ham : (bAt L L.length).amo with
  | none => rw [nWr_none ham] at h1; omega
  | some i =>
    rw [nWr_some ham] at h1
    have hii : i + 1 = (bAt L L.length).ii := by
      have ha := hinv.amo
      revert ha
      cases ws.wRmw with
      | none => intro ha; simp only [rmwG] at ha; rw [ham] at ha; cases ha
      | some R => rintro ⟨i', hi', hii', -⟩; rw [ham] at hi'; cases hi'; exact hii'
    have hji : j = i := by omega
    subst hji
    obtain ⟨e, he, hek⟩ := (bAt_wf L L.length).amo j ham
    have hfin : (evsOf L)[j]? = some e := by rw [hevs]; exact he
    have : ((𝕏).sk (h, j)).kind = .ld := by show ((𝕏).ev (h, j)).sk.kind = _; rw [c.ev hfin, hek]
    rw [this] at h3; cases h3

/-! ## 5. Reading: the load operation of the label at `k` (no AMO pending) -/

/-- THE PRE-VIEW OF A LOAD OPERATION IS BELOW ITS VIEW (strictly for an AMO): the address view by rule 9, `vrNew`
by the invariant (rules 4, 5), the release view by rule 7 (an acquire), `vrOld ⊔ vwOld` by rule 6 (a release). -/
theorem ldPre_le (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv (execOf img Ls g) h L k ws prom) (hnp : (bAt L k).amo = none) {n : Nat} (hnk : (bAt L k).ii = n)
    (hn : n < (evsOf L).length) (hld : ((execOf img Ls g).sk (h, n)).kind.isLoad = true) {asrc : List Dsrc}
    (hadep : ∀ j ∈ (bAt L k).srcs asrc, j ∈ ((execOf img Ls g).sk (h, n)).adep) {aq rl : Bool}
    (haq : aq = true → ((execOf img Ls g).sk (h, n)).aqSc = true)
    (hrl : rl = true → ((execOf img Ls g).sk (h, n)).rlSc = true) :
    ldPre ws aq rl (srcsView ws asrc) ≤ vo (execOf img Ls g) (h, n) ∧
      (((execOf img Ls g).sk (h, n)).kind.isStore = true →
        ldPre ws aq rl (srcsView ws asrc) < vo (execOf img Ls g) (h, n)) := by
  have hem := Kind.isMem_of_isLoad _ hld
  have heg := c.gmo hn hem
  have hid := c.id hn
  have hpos : ((execOf img Ls g).sk (h, n)).kind.isStore = true → 0 < vo (execOf img Ls g) (h, n) :=
    fun hs => c.vo_pos hn hs
  have hva := domF_gB (domF_dv_vo (srcsView_domF hinv.regv hinv.ldv asrc)) (fun j hj => by
    have hjd := hadep j hj
    obtain ⟨hjn, hjm⟩ := c.adep_lt hn hjd
    exact gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r9 hjm hem (c.po hjn hn) hjd)) heg
  have hrn := hinv.vrNew n (by omega) hn hld
  have hvrel : (if aq then ws.wVRel else 0) ≤ vo (execOf img Ls g) (h, n) ∧
      (((execOf img Ls g).sk (h, n)).kind.isStore = true → (if aq then ws.wVRel else 0) < vo (execOf img Ls g) (h, n)) := by
    cases aq
    · exact ⟨Nat.zero_le _, fun hs => by simp only [Bool.false_eq_true, if_false]; exact hpos hs⟩
    · simp only [if_true]
      exact domF_gB hinv.extra.vrel (fun j ⟨hj, hjm, hjr⟩ => gB_of_ppo c.ref c.hio (c.id (by omega)) hid
        (ppo_r7 c.hio hjm hem (c.po (by omega) hn) hjr (haq rfl))) heg
  have hold : (if rl then max ws.wVrOld ws.wVwOld else 0) ≤ vo (execOf img Ls g) (h, n) ∧
      (((execOf img Ls g).sk (h, n)).kind.isStore = true →
        (if rl then max ws.wVrOld ws.wVwOld else 0) < vo (execOf img Ls g) (h, n)) := by
    cases rl
    · exact ⟨Nat.zero_le _, fun hs => by simp only [Bool.false_eq_true, if_false]; exact hpos hs⟩
    · simp only [if_true]
      have hr6 : ∀ j, j < n → ((execOf img Ls g).sk (h, j)).kind.isMem = true →
          gB (execOf img Ls g).gmo (h, j) (h, n) = true := fun j hj hjm =>
        gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r6 c.hio hjm hem (c.po hj hn) (hrl rfl))
      have e1 := domF_gB (domF_dv_vo hinv.vrOld) (fun j ⟨hj, hjl⟩ => hr6 j (by omega) (Kind.isMem_of_isLoad _ hjl)) heg
      have e2 := domF_gB hinv.vwOld (fun j ⟨hj, hjl⟩ => hr6 j (by rw [nWr_none hnp] at hj; omega)
        (Kind.isMem_of_isStore _ hjl)) heg
      exact ⟨by omega, fun hs => by have := e1.2 hs; have := e2.2 hs; omega⟩
  have hifv := hinv.ifv
  unfold ldPre
  refine ⟨by omega, fun hs => ?_⟩
  have a1 := hva.2 hs; have a2 := hrn.2 hs; have a3 := hvrel.2 hs; have a4 := hold.2 hs
  omega

/-- THE FORWARDED VIEW OF A LOAD OPERATION'S BYTE IS BELOW ITS VIEW (strictly for an AMO): rule 12 / rule 3
through the forward bank (`fwdG`), or the store it reads is gmo-before it. -/
theorem fwdView_le (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv (execOf img Ls g) h L k ws prom) (hnp : (bAt L k).amo = none) {n : Nat} (hnk : (bAt L k).ii = n)
    (hn : n < (evsOf L).length) (hld : ((execOf img Ls g).sk (h, n)).kind.isLoad = true) (aq : Bool) {x : Nat}
    (htx : touches ((execOf img Ls g).ev (h, n)) x = true) :
    fwdView ws aq (x : Int) (kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) x)) ≤ vo (execOf img Ls g) (h, n) ∧
      (((execOf img Ls g).sk (h, n)).kind.isStore = true →
        fwdView ws aq (x : Int) (kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) x)) <
          vo (execOf img Ls g) (h, n)) := by
  have hpos : ((𝕏).sk (h, n)).kind.isStore = true → 0 < vo 𝕏 (h, n) := fun hs => c.vo_pos hn hs
  have hG : (kts 𝕏 (rfSrc 𝕏 (h, n) x) ≤ vo 𝕏 (h, n) ∧
      (((𝕏).sk (h, n)).kind.isStore = true → kts 𝕏 (rfSrc 𝕏 (h, n) x) < vo 𝕏 (h, n))) ∨
      ∃ s0, rfSrc 𝕏 (h, n) x = some s0 ∧ gB (𝕏).gmo s0 (h, n) = false := by
    cases hs0 : rfSrc 𝕏 (h, n) x with
    | none => exact .inl ⟨Nat.zero_le _, hpos⟩
    | some s0 =>
      cases hg : gB (𝕏).gmo s0 (h, n)
      · exact .inr ⟨s0, rfl, hg⟩
      · exact .inl ⟨vo_le_of_gB hg, fun hs => vo_lt_of_gB hg hs⟩
  have hown : ∀ s0, rfSrc 𝕏 (h, n) x = some s0 → gB (𝕏).gmo s0 (h, n) = false →
      s0.1 = h ∧ s0.2 < n ∧ ((𝕏).sk s0).kind.isStore = true ∧ touches ((𝕏).ev s0) x = true ∧
      ∀ w ∈ (𝕏).ids, poX 𝕏 s0 w = true → poX 𝕏 w (h, n) = true → writesB ((𝕏).ev w) x = false := by
    intro s0 hs0 hg
    obtain ⟨hpo, hno⟩ := srcFwd c.ref c.hio hs0 hg
    obtain ⟨hsg, hsw, _⟩ := rfSrc_spec hs0
    obtain ⟨h1, h2⟩ := c.of_po (ids_of_gmo hsg c.ref) hn hpo
    exact ⟨h1, h2, writesB_store hsw, writesB_touches hsw, hno⟩
  have hfo := hinv.fwd x
  rw [nWr_none hnp, hnk] at hfo
  unfold fwdView
  revert hfo
  cases hf : get? ws.wFwd (x : Int) with
  | none =>
    intro hfo
    simp only
    rcases hG with hG | ⟨s0, hs0, hg⟩
    · exact hG
    · exfalso
      obtain ⟨h1, h2, h3, h4, _⟩ := hown s0 hs0 hg
      obtain ⟨a1, a2⟩ := s0
      simp only at h1 h2; subst a1
      rw [hfo a2 h2 h3] at h4; cases h4
  | some p =>
    obtain ⟨tf, vf⟩ := p
    rintro ⟨j0, hj0, hs0st, ht0, hlat, htf, hv⟩
    simp only
    split
    · rename_i heq
      have hj0g := c.gmo (j := j0) (by omega) (Kind.isMem_of_isStore _ hs0st)
      have hpos0 := voG_st_pos 𝕏 (𝕏).gmo (h, j0) hj0g hs0st
      have hsrc : rfSrc 𝕏 (h, n) x = some (h, j0) := by
        cases hs0 : rfSrc 𝕏 (h, n) x with
        | none => rw [hs0] at heq; simp only [kts] at heq; unfold vo at htf; omega
        | some s0 =>
          rw [hs0] at heq
          simp only [kts] at heq
          obtain ⟨hsg, hsw, _⟩ := rfSrc_spec hs0
          rw [voG_inj 𝕏 (𝕏).gmo s0 (h, j0) hsg hj0g (writesB_store hsw) hs0st (by unfold vo at heq htf; omega)]
      exact hv n (Nat.le_refl _) hn hld htx hsrc
    · rename_i hne
      rcases hG with hG | ⟨s0, hs0, hg⟩
      · exact hG
      · exfalso
        obtain ⟨h1, h2, h3, h4, hno⟩ := hown s0 hs0 hg
        obtain ⟨a1, js⟩ := s0
        simp only at h1 h2; subst a1
        rcases Nat.lt_trichotomy js j0 with hlt | heq | hgt
        · have hw2 : writesB ((𝕏).ev (h, j0)) x = true := by
            simp only [writesB, Bool.and_eq_true]; exact ⟨hs0st, ht0⟩
          rw [hno (h, j0) (c.id (by omega)) (c.po hlt (by omega)) (c.po hj0 hn)] at hw2; cases hw2
        · subst heq; apply hne; simp only [kts, hs0, htf]
        · rw [hlat js hgt h2 h3] at h4; cases h4

/-- An AMO's answer is strictly below its own view: the store it reads is gmo-before it (rule 1). -/
theorem GCtx.kts_lt_self (c : GCtx img Ls g h L) {n : Nat} (hn : n < (evsOf L).length)
    (hst : ((execOf img Ls g).sk (h, n)).kind.isStore = true) {x : Nat}
    (htx : touches ((execOf img Ls g).ev (h, n)) x = true) :
    kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) x) < vo (execOf img Ls g) (h, n) := by
  cases hs0 : rfSrc (execOf img Ls g) (h, n) x with
  | none => simp only [kts]; exact c.vo_pos hn hst
  | some s0 =>
    simp only [kts]
    obtain ⟨hsg, hsw, _⟩ := rfSrc_spec hs0
    have hg : gB (execOf img Ls g).gmo s0 (h, n) = true := by
      cases hg : gB (execOf img Ls g).gmo s0 (h, n)
      · obtain ⟨hpo0, _⟩ := srcFwd c.ref c.hio hs0 hg
        have := gB_of_ppo c.ref c.hio (ids_of_gmo hsg c.ref) (c.id hn)
          (ppo_r1 (Kind.isMem_of_isStore _ (writesB_store hsw)) hst hpo0
            (overlap_of_touch (writesB_touches hsw) htx))
        rw [hg] at this; cases this
      · rfl
    exact vo_lt_of_gB hg hst

/-- A memory operation's answer, and the operation, are strictly below every later own store to the byte
(rule 1). -/
theorem GCtx.kts_lt_store (c : GCtx img Ls g h L) {n : Nat} (hn : n < (evsOf L).length)
    (hnm : ((execOf img Ls g).sk (h, n)).kind.isMem = true) {x : Nat}
    (htx : touches ((execOf img Ls g).ev (h, n)) x = true) {j : Nat} (hnj : n < j) (hj : j < (evsOf L).length)
    (hjst : ((execOf img Ls g).sk (h, j)).kind.isStore = true) (hjx : touches ((execOf img Ls g).ev (h, j)) x = true) :
    kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) x) < vo (execOf img Ls g) (h, j) ∧
      vo (execOf img Ls g) (h, n) < vo (execOf img Ls g) (h, j) := by
  have hrj := gB_of_ppo c.ref c.hio (c.id hn) (c.id hj) (ppo_r1 hnm hjst (c.po hnj hj) (overlap_of_touch htx hjx))
  have hrlt := vo_lt_of_gB hrj hjst
  refine ⟨?_, hrlt⟩
  cases hs0 : rfSrc (execOf img Ls g) (h, n) x with
  | none => simp only [kts]; have := c.vo_pos hj hjst; omega
  | some s0 =>
    simp only [kts]
    obtain ⟨hsg, hsw, _⟩ := rfSrc_spec hs0
    cases hg : gB (execOf img Ls g).gmo s0 (h, n)
    · obtain ⟨hpo0, _⟩ := srcFwd c.ref c.hio hs0 hg
      exact vo_lt_of_gB (gB_of_ppo c.ref c.hio (ids_of_gmo hsg c.ref) (c.id hj)
        (ppo_r1 (Kind.isMem_of_isStore _ (writesB_store hsw)) hjst (poX_trans hpo0 (c.po hnj hj))
          (overlap_of_touch (writesB_touches hsw) hjx))) hjst
    · have := vo_le_of_gB hg; omega

/-- THE MACHINE READ OF A LOAD OPERATION IS ADMISSIBLE at a pre-view below its view (strictly below for an AMO):
every byte answered with the load value axiom's store, one timestamp for all bytes (NA-6). -/
theorem loadOk_ref (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv (execOf img Ls g) h L k ws prom) {n : Nat} (hnk : (bAt L k).ii = n)
    (hn : n < (evsOf L).length) (hld : ((execOf img Ls g).sk (h, n)).kind.isLoad = true) {vs : List (BitVec 8)}
    (hvs : ((execOf img Ls g).ev (h, n)).rdat = vs.map BitVec.toNat) {vpre : Nat}
    (hpre : vpre ≤ vo (execOf img Ls g) (h, n))
    (hpreS : ((execOf img Ls g).sk (h, n)).kind.isStore = true → vpre < vo (execOf img Ls g) (h, n)) :
    loadOk img (memOf (execOf img Ls g)) ws vpre (((execOf img Ls g).ev (h, n)).pa : Int)
      (uniTvs (kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) ((execOf img Ls g).ev (h, n)).pa)) vs) := by
  have hid := c.id hn
  have hrm := Kind.isMem_of_isLoad _ hld
  have hlen : ((𝕏).ev (h, n)).rdat.length = ((𝕏).sk (h, n)).sz := (c.ref.1.2.1 _ hid).1 hld
  unfold loadOk
  apply bytesAll_uni
  intro k v hv
  have hkv : k < vs.length := (List.getElem?_eq_some_iff.1 hv).1
  have hkl : k < ((𝕏).sk (h, n)).sz := by rw [← hlen, hvs, List.length_map]; exact hkv
  have hcast : (((𝕏).ev (h, n)).pa : Int) + (k : Int) = ((((𝕏).ev (h, n)).pa + k : Nat) : Int) := by push_cast; rfl
  rw [hcast]
  have hval := ldVal c.ref c.hio hid hld hkl
  rw [hvs, List.getElem?_map, hv] at hval
  simp only [Option.map_some, Option.some.injEq] at hval
  generalize hx : ((𝕏).ev (h, n)).pa + k = x at hval
  have htx : touches ((𝕏).ev (h, n)) x = true := by rw [touches_iff, ← hx]; unfold Exec.sk at hkl; omega
  have htp : touches ((𝕏).ev (h, n)) ((𝕏).ev (h, n)).pa = true := by rw [touches_iff]; unfold Exec.sk at hkl; omega
  rw [rfSrc_bytes c.ref c.ss hid hrm htp htx]
  refine ⟨?_, .inl ?_⟩
  · unfold lvVal at hval
    cases hs0 : rfSrc 𝕏 (h, n) x with
    | none =>
      rw [hs0] at hval
      simp only at hval
      simp only [kts, memByte]
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (c.himg (x : Int))
      have himgx : (𝕏).img x = u.toNat := by simp [execOf, hu]
      rw [himgx] at hval
      rw [hu, BitVec.eq_of_toNat_eq hval.symm]
    | some w =>
      rw [hs0] at hval
      simp only at hval
      obtain ⟨hwg, hww, _⟩ := rfSrc_spec hs0
      simp only [kts]
      rw [memByte_st c.ref _ hwg (writesB_store hww) (writesB_touches hww), ← hval]
      simp
  · intro hwr
    obtain ⟨w, hwg, hws, hww, hlo, hhi⟩ := writesIn_memOf c.ref hwr
    have hnf := nonFwdMax_uni_le ws (kts 𝕏 (rfSrc 𝕏 (h, n) x)) vs (((𝕏).ev (h, n)).pa : Int)
    have hcases : vo 𝕏 w ≤ coh ws x ∨ vo 𝕏 w ≤ vpre ∨ vo 𝕏 w ≤ kts 𝕏 (rfSrc 𝕏 (h, n) x) := by
      revert hhi; split <;> intro hhi <;> omega
    rcases hcases with h1 | h1 | h1
    · have := hinv.coh2 x n (by omega) hn hld htx w hwg hww h1; omega
    · by_cases hwe : w = (h, n)
      · subst hwe; have := hpreS hws; omega
      · have hgB := gB_of_voG_le 𝕏 (𝕏).gmo w _ hwg hws (c.gmo hn hrm) (Nat.le_trans h1 hpre) hwe
        have := kts_ge c.ref hwg hww (.inl hgB); omega
    · omega

/-- COH2 AFTER A READ: a later load of a byte the read raised the floor of reads a store coherence-after every
store at or below the new floor (CoRR through `corr`; the read's own answer and post-view). -/
theorem read_coh2 (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv (execOf img Ls g) h L k ws prom) {n : Nat} (hnk : (bAt L k).ii = n)
    (hn : n < (evsOf L).length) (hld : ((execOf img Ls g).sk (h, n)).kind.isLoad = true) {x : Nat}
    (htx : touches ((execOf img Ls g).ev (h, n)) x = true) {B : Nat} (hB : B ≤ vo (execOf img Ls g) (h, n))
    (hBS : ((execOf img Ls g).sk (h, n)).kind.isStore = true → B < vo (execOf img Ls g) (h, n)) {j : Nat}
    (hj1 : n < j) (hj2 : j < (evsOf L).length) (hjl : ((execOf img Ls g).sk (h, j)).kind.isLoad = true)
    (hjx : touches ((execOf img Ls g).ev (h, j)) x = true) {w : EvId} (hw : w ∈ (execOf img Ls g).gmo)
    (hww : writesB ((execOf img Ls g).ev w) x = true)
    (hle : vo (execOf img Ls g) w ≤ max (coh ws x) (max B (kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) x)))) :
    vo (execOf img Ls g) w ≤ kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, j) x) := by
  have hcorr := corr c.ref c.hio (c.id hn) (c.id hj2) hld hjl (c.po hj1 hj2) htx hjx
  by_cases h1 : vo (execOf img Ls g) w ≤ coh ws x
  · exact hinv.coh2 x j (by omega) hj2 hjl hjx w hw hww h1
  by_cases h2 : vo (execOf img Ls g) w ≤ kts (execOf img Ls g) (rfSrc (execOf img Ls g) (h, n) x)
  · omega
  have h3 : vo (execOf img Ls g) w ≤ B := by omega
  by_cases hwe : w = (h, n)
  · subst hwe; have := hBS (writesB_store hww); omega
  · have hgB := gB_of_voG_le _ _ w (h, n) hw (writesB_store hww) (c.gmo hn (Kind.isMem_of_isLoad _ hld))
      (Nat.le_trans h3 hB) hwe
    have := kts_ge c.ref hw hww (.inl hgB)
    omega

/-! ## 6. The AMO, read half -/

/-- The pending AMO read's final event (itself, or its in-place upgrade) keeps the read's address, bytes, size,
acquire bit and address dependencies, and is an `ld` or an `amo`. -/
theorem evUp_facts {e e' : Ev} (h : EvUp e e') :
    e'.pa = e.pa ∧ e'.rdat = e.rdat ∧ e'.sk.sz = e.sk.sz ∧ e'.sk.aqSc = e.sk.aqSc ∧
      (∀ j ∈ e.sk.adep, j ∈ e'.sk.adep) ∧ (e'.sk.kind = e.sk.kind ∨ e'.sk.kind = .amo) := by
  rcases h with rfl | ⟨rl, ad, dd, cd, d, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => h, .inl rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => List.mem_append_left _ hj, .inr rfl⟩

theorem fwdG_monoL {X : Exec} {h nF nS nL nL' x : Nat} {o : Option (Nat × Nat)} (hfo : fwdG X h nF nS nL x o)
    (hl : nL ≤ nL') : fwdG X h nF nS nL' x o := by
  match o, hfo with
  | none, hfo => exact hfo
  | some (tf, vf), ⟨j, h1, h2, h3, h4, h5, h6⟩ => exact ⟨j, h1, h2, h3, h4, h5, fun j' hj' => h6 j' (by omega)⟩

/-- **`LAmoLd aq x tvs asrc`: THE AMO'S READ HALF** (M10).  The machine reads every byte from the load value axiom's
store (one timestamp under NA-6) at `ldPre ws aq false va`: below the event's view, strictly when the final event is
an AMO (its single op is at its write timestamp, M0).  The read raises the read-side views (dominated by the pending
AMO, one below its view); the slot `wRmw` records its base, answer timestamps and acquire bit (`rmwG`). -/
theorem simAmoLd (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {aq : Bool} {x : Int} {tvs : List (Nat × BitVec 8)} {asrc : List Dsrc}
    (hk : L[k]? = some (.LAmoLd aq x tvs asrc)) : GStep img Ls g h L k ws prom (.LAmoLd aq x tvs asrc) := by
  have hnp := c.amo_none hk rfl
  have hx0 : 0 ≤ x := by
    obtain ⟨s, s', -, hs, -⟩ := shapeOk_at c.ok.2 hk
    simp only [shStep] at hs
    split at hs
    · rename_i hc; exact hc.2
    · cases hs
  obtain ⟨n, hnk⟩ : ∃ n, (bAt L k).ii = n := ⟨_, rfl⟩
  have hnk' : (bAt L k).evs.length = n := hnk
  have hb' : bAt L (k + 1) = bStep (bAt L k) (.LAmoLd aq x tvs asrc) := bAt_succ hk
  -- the builder after the label
  have hb'ii : (bAt L (k + 1)).ii = n + 1 := by rw [hb']; simp [bStep, BSt.push, BSt.ii, hnk']
  have hb'amo : (bAt L (k + 1)).amo = some n := by rw [hb']; simp [bStep, BSt.push, hnk']
  have hb'taint : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; rfl
  have hb'ldres : (bAt L (k + 1)).ldres = (bAt L k).ldres ++ [n] := by rw [hb']; simp [bStep, BSt.push, hnk']
  have hb'ctl : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; rfl
  have hb'sc : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']; rfl
  have hnWr : nWr (bAt L k) = n := by rw [nWr_none hnp, hnk]
  have hnWr' : nWr (bAt L (k + 1)) = n := nWr_some hb'amo
  -- the final event: the read, or its upgrade to the AMO
  obtain ⟨e', he', hup⟩ : ∃ e', (evsOf L)[n]? = some e' ∧ EvUp
      ⟨{ kind := .ld, ii := (bAt L k).ii, sz := tvs.length, aqSc := aq, adep := (bAt L k).srcs asrc,
         cdep := (bAt L k).ctl }, x.toNat, tvBytes tvs, []⟩ e' := by
    have he0 : (bAt L (k + 1)).evs[n]? = some
        ⟨{ kind := .ld, ii := (bAt L k).ii, sz := tvs.length, aqSc := aq, adep := (bAt L k).srcs asrc,
           cdep := (bAt L k).ctl }, x.toNat, tvBytes tvs, []⟩ := by
      rw [hb']; simp [bStep, BSt.push, ← hnk']
    exact evsOf_marked L (k + 1) n _ he0 hb'amo
  obtain ⟨hpa, hrd, hsz, haq', hadep', hkind⟩ := evUp_facts hup
  have hn : n < (evsOf L).length := (List.getElem?_eq_some_iff.1 he').1
  have hev : (𝕏).ev (h, n) = e' := c.ev he'
  have hsk : (𝕏).sk (h, n) = e'.sk := by show ((𝕏).ev (h, n)).sk = _; rw [hev]
  have hld : ((𝕏).sk (h, n)).kind.isLoad = true := by rw [hsk]; rcases hkind with e | e <;> rw [e] <;> rfl
  have hrm := Kind.isMem_of_isLoad _ hld
  have hnls : ((𝕏).sk (h, n)).kind.isLrSc = false := by rw [hsk]; rcases hkind with e | e <;> rw [e] <;> rfl
  have hnlr : ((𝕏).sk (h, n)).kind ≠ .lr := by rw [hsk]; rcases hkind with e | e <;> rw [e] <;> simp
  have hpaN : (((𝕏).ev (h, n)).pa : Int) = x := by rw [hev, hpa]; exact Int.toNat_of_nonneg hx0
  have hszN : ((𝕏).sk (h, n)).sz = tvs.length := by rw [hsk, hsz]
  have haqN : ((𝕏).sk (h, n)).aqSc = aq := by rw [hsk, haq']
  have hadepN : ∀ j ∈ (bAt L k).srcs asrc, j ∈ ((𝕏).sk (h, n)).adep := fun j hj => by rw [hsk]; exact hadep' j hj
  have hvs : ((𝕏).ev (h, n)).rdat = (tvs.map Prod.snd).map BitVec.toNat := by
    rw [hev, hrd]; simp [tvBytes, List.map_map, Function.comp_def]
  have hvsl : (tvs.map Prod.snd).length = ((𝕏).sk (h, n)).sz := by rw [List.length_map, hszN]
  -- the read
  obtain ⟨hpre, hpreS⟩ := ldPre_le c hinv hnp hnk hn hld hadepN (aq := aq) (rl := false)
    (fun e => by rw [haqN]; exact e) (fun e => by cases e)
  have hlok := loadOk_ref c hinv hnk hn hld hvs hpre hpreS
  rw [hpaN] at hlok
  generalize ht : kts 𝕏 (rfSrc 𝕏 (h, n) ((𝕏).ev (h, n)).pa) = t at hlok
  have hstep := memStep.amoLd0 (img := img) (log := memOf 𝕏) (i := h) (prom := prom) (ws := ws)
    (memOf_noInval 𝕏) hlok
  refine ⟨.LAmoLd aq x (uniTvs t (tvs.map Prod.snd)) asrc, none, _, prom, ?_, hstep, ?_⟩
  · simp only [PLabel.erase_LAmoLd, PLabel.LAmoLd.injEq, true_and, and_true]
    exact eraseTs_eq_iff.2 (uniTvs_snd _ _)
  -- the per-byte facts
  generalize hB : dv 𝕏 h (some n) n = B
  have hBle : B ≤ vo 𝕏 (h, n) := hB ▸ dv_le _ _ _ _
  have hBlt : ((𝕏).sk (h, n)).kind.isStore = true → B < vo 𝕏 (h, n) := fun hs => by
    have := c.vo_pos hn hs; rw [← hB]; simp only [dv, hs, and_self, if_true]; omega
  have hBof : ∀ v, v ≤ vo 𝕏 (h, n) → (((𝕏).sk (h, n)).kind.isStore = true → v < vo 𝕏 (h, n)) → v ≤ B := by
    intro v h1 h2
    rw [← hB]; unfold dv
    split
    · rename_i hc; have := h2 hc.2; omega
    · exact h1
  have hbyte : ∀ kk, kk < (tvs.map Prod.snd).length →
      touches ((𝕏).ev (h, n)) (((𝕏).ev (h, n)).pa + kk) = true ∧
      kts 𝕏 (rfSrc 𝕏 (h, n) (((𝕏).ev (h, n)).pa + kk)) = t ∧
      fwdView ws aq (x + kk) t ≤ vo 𝕏 (h, n) ∧
      (((𝕏).sk (h, n)).kind.isStore = true → fwdView ws aq (x + kk) t < vo 𝕏 (h, n)) := by
    intro kk hkk
    have htx : touches ((𝕏).ev (h, n)) (((𝕏).ev (h, n)).pa + kk) = true := by
      rw [touches_iff]; rw [hvsl] at hkk; unfold Exec.sk at hkk; omega
    have htp : touches ((𝕏).ev (h, n)) ((𝕏).ev (h, n)).pa = true := by
      rw [touches_iff]; rw [hvsl] at hkk; unfold Exec.sk at hkk; omega
    have hts : kts 𝕏 (rfSrc 𝕏 (h, n) (((𝕏).ev (h, n)).pa + kk)) = t := by
      rw [← ht, rfSrc_bytes c.ref c.ss (c.id hn) hrm htp htx]
    have hf := fwdView_le c hinv hnp hnk hn hld aq htx
    rw [hts, show ((((𝕏).ev (h, n)).pa + kk : Nat) : Int) = x + kk by rw [← hpaN]; push_cast; rfl] at hf
    exact ⟨htx, hts, hf⟩
  have hBb : ∀ kk, kk < (tvs.map Prod.snd).length →
      max (ldPre ws aq false (srcsView ws asrc)) (fwdView ws aq (x + kk) t) ≤ B := by
    intro kk hkk
    obtain ⟨-, -, f1, f2⟩ := hbyte kk hkk
    have a1 := hBof _ hpre hpreS
    have a2 := hBof _ f1 f2
    omega
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, -, iB, iC⟩ := loadBytes_uniG aq (ldPre ws aq false (srcsView ws asrc)) t
    (tvs.map Prod.snd) ws x
  obtain ⟨j1, j2, j3, j4⟩ := iB B hBb
  -- the post-state
  have hlr : loadRun ws aq false (srcsView ws asrc) x (uniTvs t (tvs.map Prod.snd)) =
      { loadBytes aq (ldPre ws aq false (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd)) with
        wVcap := max (srcsView ws asrc)
          (loadBytes aq (ldPre ws aq false (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd))).wVcap } := by rw [loadRun_eq] <;> rfl
  rw [hlr]
  generalize loadBytes aq (ldPre ws aq false (srcsView ws asrc)) ws x (uniTvs t (tvs.map Prod.snd)) = ws1
    at i1 i2 i3 i4 i5 i6 i7 i8 j1 j2 j3 j4 iC
  -- domination moves to the new mark for every event before `n`
  have hdv : ∀ j, j < n → dv 𝕏 h (bAt L k).amo j ≤ dv 𝕏 h (bAt L (k + 1)).amo j := by
    intro j hj; rw [hnp, hb'amo, dv_none, dv_of_ne (by simp; omega)]; exact Nat.le_refl _
  have hfutpo : ∀ j, n < j → j < (evsOf L).length → poX 𝕏 (h, n) (h, j) = true := fun j h1 h2 => c.po h1 h2
  have hacq : aq = true → ∀ j, n < j → j < (evsOf L).length → ((𝕏).sk (h, j)).kind.isMem = true →
      vo 𝕏 (h, n) ≤ vo 𝕏 (h, j) ∧ (((𝕏).sk (h, j)).kind.isStore = true → vo 𝕏 (h, n) < vo 𝕏 (h, j)) := by
    intro haq j h1 h2 hjm
    have hg := gB_of_ppo c.ref c.hio (c.id hn) (c.id h2)
      (ppo_r5 c.hio hrm hjm (hfutpo j h1 h2) (by rw [haqN]; exact haq))
    exact ⟨vo_le_of_gB hg, fun hs => vo_lt_of_gB hg hs⟩
  -- the coherence floor of a byte the read raised
  have hcohR : ∀ y : Nat, coh ws1 (y : Int) = coh ws (y : Int) ∨
      (touches ((𝕏).ev (h, n)) y = true ∧
        coh ws1 (y : Int) ≤ max (coh ws (y : Int)) (max B (kts 𝕏 (rfSrc 𝕏 (h, n) y)))) := by
    intro y
    rcases iC (y : Int) with e | ⟨kk, hkk, hyk, e⟩
    · exact .inl e
    · right
      have hyN : y = ((𝕏).ev (h, n)).pa + kk := by have := hpaN; omega
      obtain ⟨htx, hts, -, -⟩ := hbyte kk hkk
      have hb := hBb kk hkk
      rw [← hyN] at htx hts
      refine ⟨htx, ?_⟩
      rw [e, hts, hyk]
      omega
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y => ?_, fun tt => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- regv
    have e : regv { { ws1 with wVcap := max (srcsView ws asrc) ws1.wVcap } with
        wRmw := some ⟨x, (uniTvs t (tvs.map Prod.snd)).map Prod.fst, aq⟩ } r = regv ws r := by
      unfold regv; show (get? ws1.wRegv r).getD 0 = _; rw [i2]
    rw [e, hb'taint]
    exact domF_fn (hinv.regv r) (fun j hj => hdv j (hnk ▸ (List.getElem?_eq_some_iff.1
      (((bAt_wf L k).taint r j hj).choose_spec.1)).1))
  · -- ldv
    show domF _ _ ws1.wLdv
    rw [hb'ldres]
    refine domF_le (domF_max (domF_mono (domF_fn hinv.ldv (fun j hj => hdv j (hnk ▸ (List.getElem?_eq_some_iff.1
      ((bAt_wf L k).ldres j hj).choose_spec.1).1))) (fun j hj => List.mem_append_left _ hj))
      (domF_of _ n (List.mem_append_right _ (List.mem_singleton_self n)) (by rw [hb'amo, hB]; exact Nat.le_refl _))) j2
  · -- vcap: the AMO's address sources (rule 13 / rule 9 with `m` the AMO)
    show domF _ _ (max (srcsView ws asrc) ws1.wVcap)
    rw [i3, hb'ctl, hb'ii]
    refine domF_max (domF_mono (domF_fn (srcsView_domF hinv.regv hinv.ldv asrc)
      (fun j hj => hdv j (hnk ▸ srcs_lt L k hj))) (fun j hj => .inr ⟨n, by omega, hrm, hadepN j hj⟩))
      (domF_mono (domF_fn hinv.vcap (fun j hj => hdv j ?_)) (fun j hj => ?_))
    · rcases hj with hj | ⟨m, hm, -, hjm⟩
      · exact hnk ▸ ctl_lt L k hj
      · have := (c.adep_lt (by omega) hjm).1; omega
    · rcases hj with hj | ⟨m, hm, hmm, hjm⟩
      · exact .inl hj
      · exact .inr ⟨m, by omega, hmm, hjm⟩
  · -- vrOld: the AMO is a load
    show domF _ _ ws1.wVrOld
    rw [hb'ii]
    refine domF_le (domF_max (domF_mono (domF_fn hinv.vrOld (fun j hj => hdv j (by omega)))
      (fun j hj => ⟨by omega, hj.2⟩)) (domF_of _ n ⟨by omega, hld⟩ (by rw [hb'amo, hB]; exact Nat.le_refl _))) j1
  · -- vwOld: unchanged (the write is still to come)
    show domF _ _ ws1.wVwOld
    rw [i5, hnWr']
    have := hinv.vwOld; rw [hnWr] at this; exact this
  · -- vrNew: rule 5
    intro j h1 h2 h3
    show ws1.wVrNew ≤ _ ∧ (_ → ws1.wVrNew < _)
    rw [hb'ii] at h1
    have hold := hinv.vrNew j (by omega) h2 h3
    cases haq : aq
    · rw [haq] at j3; simp only [Bool.false_eq_true, if_false] at j3
      exact ⟨by omega, fun hs => by have := hold.2 hs; omega⟩
    · rw [haq] at j3; simp only [if_true] at j3
      have hg := hacq haq j (by omega) h2 (Kind.isMem_of_isLoad _ h3)
      exact ⟨by omega, fun hs => by have := hold.2 hs; have := hg.2 hs; omega⟩
  · -- vwNew: rule 5; the pending AMO itself strictly above `B`
    intro j h1 h2 h3
    show ws1.wVwNew < _
    rw [hnWr'] at h1
    have hold := hinv.vwNew j (by rw [hnWr]; exact h1) h2 h3
    cases haq : aq
    · rw [haq] at j4; simp only [Bool.false_eq_true, if_false] at j4; omega
    · rw [haq] at j4; simp only [if_true] at j4
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; have := hBlt h3; omega
      · have := (hacq haq j e h2 (Kind.isMem_of_isStore _ h3)).2 h3; omega
  · -- coh1: rule 1
    intro y j h1 h2 h3 h4
    show coh ws1 (y : Int) < _
    rw [hnWr'] at h1
    have hold := hinv.coh1 y j (by rw [hnWr]; exact h1) h2 h3 h4
    rcases hcohR y with e | ⟨hty, e⟩
    · rw [e]; exact hold
    · rcases Nat.eq_or_lt_of_le h1 with e' | e'
      · subst e'
        have := hBlt h3; have := c.kts_lt_self hn h3 hty; omega
      · obtain ⟨a1, a2⟩ := c.kts_lt_store hn hrm hty e' h2 h3 h4; omega
  · -- coh2: CoRR through the read
    intro y j h1 h2 h3 h4 w hw hww hle
    change vo 𝕏 w ≤ coh ws1 (y : Int) at hle
    rw [hb'ii] at h1
    rcases hcohR y with e | ⟨hty, e⟩
    · rw [e] at hle; exact hinv.coh2 y j (by omega) h2 h3 h4 w hw hww hle
    · exact read_coh2 c hinv hnk hn hld hty hBle hBlt (by omega) h2 h3 h4 hw hww (by omega)
  · -- fwd: unchanged bank, one more load done
    show fwdG _ _ _ _ _ _ (get? ws1.wFwd (y : Int))
    rw [i1, hnWr', hb'ii]
    have := hinv.fwd y; rw [hnWr, hnk] at this
    exact fwdG_monoL this (by omega)
  · -- prom: unchanged (the AMO's write is still promised)
    rw [hnWr', hinv.prom tt, hnWr]
  · show ws1.wIfv = 0; rw [i6]; exact hinv.ifv
  · show ws1.wIfl = 0; rw [i7]; exact hinv.ifl
  · -- the release view and the reservation: not an LR/SC, no release on the read half
    show ExtraInv _ _ _ ws1.wVRel ws1.wRes
    rw [i4, i8, hb'ii]
    have hx := hinv.extra; rw [hnk] at hx
    exact extra_mono hx (by omega) (fun j h1 h2 => by
      have : j = n := by omega
      subst this; exact hnls)
  · intro j hj hlr'
    rw [hb'ii] at hj
    rcases Nat.lt_or_ge j n with e | e
    · exact hinv.lrAl j (by omega) hlr'
    · have : j = n := by omega
      subst this; exact absurd hlr' hnlr
  · intro hs
    show ws1.wRes = none
    rw [i8]; exact hinv.scRes (hb'sc ▸ hs)
  · -- the AMO slot
    refine ⟨n, hb'amo, hb'ii.symm, ?_⟩
    rw [uniTvs_fst, List.length_map, ← hszN, hpaN, haqN, ← ht]

/-! ## 7. Writing: the store, SC or AMO write of event `w` -/

/-- A view dominated by `vo` is dominated by `dv` at no pending mark. -/
theorem domF_vo_dv {X : Exec} {h : Nat} {P : Nat → Prop} {v : Nat} (hv : domF (fun j => vo X (h, j)) P v) :
    domF (dv X h none) P v := domF_fn hv (fun j _ => by rw [dv_none]; exact Nat.le_refl _)

/-- The forward bank after a write that does not write byte `x`: one more past store, more loads done. -/
theorem fwdG_step {X : Exec} {h nF nS nL nL' x : Nat} {o : Option (Nat × Nat)} (hfo : fwdG X h nF nS nL x o)
    (hw : (X.sk (h, nS)).kind.isStore = true → touches (X.ev (h, nS)) x = false) (hl : nL ≤ nL') :
    fwdG X h nF (nS + 1) nL' x o := by
  match o, hfo with
  | none, hfo =>
    intro j hj hs
    rcases Nat.lt_or_ge j nS with e | e
    · exact hfo j e hs
    · have : j = nS := by omega
      subst this; exact hw hs
  | some (tf, vf), ⟨j, h1, h2, h3, h4, h5, h6⟩ =>
    refine ⟨j, by omega, h2, h3, fun j2 hj1 hj2 hs => ?_, h5, fun j' hj' => h6 j' (by omega)⟩
    rcases Nat.lt_or_ge j2 nS with e | e
    · exact h4 j2 hj1 e hs
    · have : j2 = nS := by omega
      subst this; exact hw hs

theorem storeBytes_other : ∀ (ws : PState) (a : Int) (n ts fv : Nat),
    (storeBytes ws a n ts fv).wIfl = ws.wIfl ∧ (storeBytes ws a n ts fv).wRes = ws.wRes ∧
      (storeBytes ws a n ts fv).wRmw = ws.wRmw
  | _, _, 0, _, _ => ⟨rfl, rfl, rfl⟩
  | ws, a, n + 1, ts, fv => storeBytes_other _ (a + 1) n ts fv

theorem cohBelow_of (ws : PState) (ts : Nat) :
    ∀ (n : Nat) (a : Int), (∀ k, k < n → coh ws (a + k) < ts) → cohBelow ws a n ts
  | 0, _, _ => trivial
  | n + 1, a, hk => ⟨by have := hk 0 (by omega); simpa using this, cohBelow_of ws ts n (a + 1) (fun k hk' => by
      have := hk (k + 1) (by omega)
      rwa [show a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) by push_cast; omega] at this)⟩

theorem exclOk_rep (log : List PMsg) (i ts t : Nat) : ∀ (len : Nat) (a : Int),
    (∀ k, k < len → ¬ writesInBy log (fun tid => tid ≠ some i) (a + k) t (ts - 1)) →
      exclOk log i a (List.replicate len t) ts
  | 0, _, _ => trivial
  | n + 1, a, hk => by
    refine ⟨by have := hk 0 (by omega); simpa using this, exclOk_rep log i ts t n (a + 1) (fun k hk' => ?_)⟩
    have := hk (k + 1) (by omega)
    rwa [show a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) by push_cast; omega] at this

/-- Every write by an author satisfying `Q` that `memOf X` holds in a window is a store of `X`. -/
theorem writesInBy_memOf {X : Exec} (hX : rvwmoRef X) {Q : Option Nat → Prop} {x : Nat} {lo hi : Nat}
    (h : writesInBy (memOf X) Q (x : Int) lo hi) :
    ∃ w, w ∈ X.gmo ∧ isSt X w = true ∧ writesB (X.ev w) x = true ∧ lo < vo X w ∧ vo X w ≤ hi ∧ Q (some w.1) := by
  obtain ⟨t, h1, h2, m, hm, hb, hq⟩ := h
  have hlen : t ≤ (memOf X).length := by
    have := (List.getElem?_eq_some_iff.1 hm).1; omega
  obtain ⟨w, hw, hws, hv, hm'⟩ := memG_at X X.gmo (gmo_nodup hX) t (by omega) hlen
  unfold memOf at hm
  rw [hm'] at hm
  cases hm
  rw [msgOf_byteAt hX ((mem_gmo hX w).1 hw).1 hws] at hb
  have ht : touches (X.ev w) x = true := by
    cases htt : touches (X.ev w) x
    · rw [htt] at hb; simp at hb
    · rfl
  refine ⟨w, hw, hws, ?_, by unfold vo; omega, by unfold vo; omega, hq⟩
  simp [writesB, ht]
  exact hws

/-- THE WRITE'S PRE-STATE (event `w` is the first whose write is outstanding: `nWr = w`; `w = n` for a store or SC,
`w = n - 1` for the pending AMO): COH (`cohBelow`, rule 1) and the parts of EXT the invariant bounds, each strictly
below `V w` — `wVcap` (rules 11, 13, 9), `wVwNew` (rules 4, 5), `vrOld ⊔ vwOld` for a release (rule 6), and any
source list whose builder sources before `w` are `w`'s address or data dependencies (rules 9, 10); the pending AMO's
own read is one below its view (`dv`). -/
theorem wPre (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {w : Nat} (hwS : nWr (bAt L k) = w) (hwn : (bAt L k).ii ≤ w + 1)
    (hw : w < (evsOf L).length) (hst : ((𝕏).sk (h, w)).kind.isStore = true)
    (hcd : ∀ j ∈ (bAt L k).ctl, j < w → j ∈ ((𝕏).sk (h, w)).cdep) :
    cohBelow ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) ∧
    ws.wVcap < vo 𝕏 (h, w) ∧ ws.wVwNew < vo 𝕏 (h, w) ∧
    (((𝕏).sk (h, w)).rlSc = true → max ws.wVrOld ws.wVwOld < vo 𝕏 (h, w)) ∧
    (∀ ds : List Dsrc, (∀ j ∈ (bAt L k).srcs ds, j < w → j ∈ ((𝕏).sk (h, w)).adep ∨ j ∈ ((𝕏).sk (h, w)).ddep) →
      srcsView ws ds < vo 𝕏 (h, w)) := by
  have hpos := c.vo_pos hw hst
  have hwm := Kind.isMem_of_isStore _ hst
  have hid := c.id hw
  have hdvlt : ∀ j, j < (bAt L k).ii → (j < w → gB (𝕏).gmo (h, j) (h, w) = true) →
      dv 𝕏 h (bAt L k).amo j < vo 𝕏 (h, w) := by
    intro j hj hg
    rcases Nat.lt_or_ge j w with e | e
    · exact Nat.lt_of_le_of_lt (dv_le _ _ _ _) (vo_lt_of_gB (hg e) hst)
    · have hjw : j = w := by omega
      subst hjw
      have ham : (bAt L k).amo = some j := by
        unfold nWr at hwS
        cases ham : (bAt L k).amo with
        | none => rw [ham] at hwS; simp at hwS; omega
        | some i => rw [ham] at hwS; simp at hwS; rw [hwS]
      simp only [dv, ham, hst, and_self, if_true]; omega
  refine ⟨cohBelow_of ws _ _ _ (fun kk hk => ?_), domF_lt hinv.vcap (fun j hj => hdvlt j ?_ (fun hjw => ?_)) hpos,
    hinv.vwNew w (by omega) hw hst, fun hrl => ?_, fun ds hds => domF_lt (srcsView_domF hinv.regv hinv.ldv ds)
      (fun j hj => hdvlt j (srcs_lt L k hj) (fun hjw => ?_)) hpos⟩
  · rw [show (((𝕏).ev (h, w)).pa : Int) + (kk : Int) = ((((𝕏).ev (h, w)).pa + kk : Nat) : Int) by push_cast; rfl]
    exact hinv.coh1 _ w (by omega) hw hst (by rw [touches_iff]; unfold Exec.sk at hk; omega)
  · rcases hj with hj | ⟨m, hm, -, hjm⟩
    · exact ctl_lt L k hj
    · have := (c.adep_lt (by omega) hjm).1; omega
  · rcases hj with hj | ⟨m, hm, hmm, hjm⟩
    · have hcj := hcd j hj hjw
      exact gB_of_ppo c.ref c.hio (c.id (by omega)) hid
        (ppo_r11 (c.cdep_lt hw hcj).2 hst (c.po hjw hw) hcj)
    · obtain ⟨hjm', hjmem⟩ := c.adep_lt (by omega) hjm
      rcases Nat.lt_or_ge m w with e | e
      · exact gB_of_ppo c.ref c.hio (c.id (by omega)) hid
          (ppo_r13 hjmem hst (c.id (by omega)) hmm (c.po hjm' (by omega)) (c.po e hw) hjm)
      · have : m = w := by omega
        subst this
        exact gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r9 hjmem hwm (c.po hjw hw) hjm)
  · have hr6 : ∀ j, j < w → ((𝕏).sk (h, j)).kind.isMem = true → gB (𝕏).gmo (h, j) (h, w) = true :=
      fun j hj hjm => gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r6 c.hio hjm hwm (c.po hj hw) hrl)
    have e1 := domF_lt hinv.vrOld (fun j hj => hdvlt j hj.1 (fun hjw => hr6 j hjw (Kind.isMem_of_isLoad _ hj.2))) hpos
    have e2 := domF_lt hinv.vwOld (fun j hj => by
      have hjw : j < w := by rw [hwS] at hj; exact hj.1
      exact vo_lt_of_gB (hr6 j hjw (Kind.isMem_of_isStore _ hj.2)) hst) hpos
    omega
  · have hjw' := srcs_lt L k hj
    rcases hds j hj hjw with hd | hd
    · exact gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r9 (c.adep_lt hw hd).2 hwm (c.po hjw hw) hd)
    · exact gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r10 (c.ddep_lt hw hd).2 hst (c.po hjw hw) hd)

/-- **THE WRITE'S POST-STATE** (a store, SC or AMO write of event `w` at `ts = V w`, `nWr = w` before, every write
up to `w` done after): `acqPost (storeRun …)` with forward view `fv` (at most every later load reading the store, the
`hfv` premise: rule 12 for a plain store, rule 3 for an SC or AMO), and the fields each arm sets itself given by the
caller (`wVrOld`, `wLdv`, `wRes`, `wRmw`, with their conjuncts).  COH's future form by rule 1, coh2 by the load value
axiom (the store is a candidate of every later load of its bytes), rule 5 for an acquire, rule 7's `wVRel` for a
release, rule 13 through the address. -/
theorem writePost (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {w : Nat} (hwS : nWr (bAt L k) = w) (hwn : (bAt L k).ii ≤ w + 1)
    (hw : w < (evsOf L).length) (hst : ((𝕏).sk (h, w)).kind.isStore = true)
    (hb'ii : (bAt L (k + 1)).ii = w + 1) (hb'amo : (bAt L (k + 1)).amo = none)
    (hctl : ∀ j ∈ (bAt L k).ctl, j ∈ (bAt L (k + 1)).ctl)
    {va : Nat} (hva : domF (fun j => vo 𝕏 (h, j)) (· ∈ ((𝕏).sk (h, w)).adep) va)
    {aq rl : Bool} (haq : aq = true → ((𝕏).sk (h, w)).aqSc = true)
    (hrl : rl = true → ((𝕏).sk (h, w)).rlSc = true)
    {fv : Nat} (hfv : ∀ j', w < j' → j' < (evsOf L).length → ((𝕏).sk (h, j')).kind.isLoad = true → ∀ x,
      touches ((𝕏).ev (h, j')) x = true → rfSrc 𝕏 (h, j') x = some (h, w) →
        fv ≤ vo 𝕏 (h, j') ∧ (((𝕏).sk (h, j')).kind.isStore = true → fv < vo 𝕏 (h, j')))
    {vrO ld : Nat} {rs : Option PResv} {rm : Option PRmw}
    (hregv : ∀ r, domF (dv 𝕏 h none) (· ∈ (bAt L (k + 1)).taint r) (regv ws r))
    (hld : domF (dv 𝕏 h none) (· ∈ (bAt L (k + 1)).ldres) ld)
    (hvrO : domF (dv 𝕏 h none) (fun j => j < w + 1 ∧ ((𝕏).sk (h, j)).kind.isLoad = true) vrO)
    (hres : resOk 𝕏 h (w + 1) rs)
    (hlrAl : ∀ j, j < w + 1 → ((𝕏).sk (h, j)).kind = .lr → aligned ((𝕏).ev (h, j)) = true)
    (hsc : (bAt L (k + 1)).scSeen = true → rs = none) (hrm : rmwG 𝕏 h (bAt L (k + 1)) rm) :
    GInv 𝕏 h L (k + 1)
      { acqPost (storeRun ws rl va fv (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w))) aq
          (vo 𝕏 (h, w)) with wVrOld := vrO, wLdv := ld, wRes := rs, wRmw := rm }
      (prom \ {vo 𝕏 (h, w)}) := by
  have hwm := Kind.isMem_of_isStore _ hst
  have hwg := c.gmo hw hwm
  have hid := c.id hw
  have hnWr' : nWr (bAt L (k + 1)) = w + 1 := by rw [nWr_none hb'amo, hb'ii]
  have hrange : ∀ y : Nat, ((((𝕏).ev (h, w)).pa : Int) ≤ (y : Int) ∧
      (y : Int) < (((𝕏).ev (h, w)).pa : Int) + (((𝕏).sk (h, w)).sz : Int)) ↔ touches ((𝕏).ev (h, w)) y = true := by
    intro y; rw [touches_iff]; unfold Exec.sk; omega
  have hacq : aq = true → ∀ j, w < j → j < (evsOf L).length → ((𝕏).sk (h, j)).kind.isMem = true →
      vo 𝕏 (h, w) ≤ vo 𝕏 (h, j) ∧ (((𝕏).sk (h, j)).kind.isStore = true → vo 𝕏 (h, w) < vo 𝕏 (h, j)) := by
    intro haq' j h1 h2 hjm
    have hg := gB_of_ppo c.ref c.hio hid (c.id h2) (ppo_r5 c.hio hwm hjm (c.po h1 h2) (haq haq'))
    exact ⟨vo_le_of_gB hg, fun hs => vo_lt_of_gB hg hs⟩
  have hsr : storeRun ws rl va fv (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) =
      { storeBytes ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv with
        wVwOld := max (storeBytes ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv).wVwOld
          (vo 𝕏 (h, w))
        wVRel := if rl then max (storeBytes ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv).wVRel
          (vo 𝕏 (h, w)) else (storeBytes ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv).wVRel
        wVcap := max va (storeBytes ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv).wVcap } := rfl
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, -, i10, i11⟩ :=
    storeBytes_spec ((𝕏).sk (h, w)).sz ws (((𝕏).ev (h, w)).pa : Int) (vo 𝕏 (h, w)) fv
  obtain ⟨o1, -, -⟩ := storeBytes_other ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv
  rw [hsr]
  generalize storeBytes ws (((𝕏).ev (h, w)).pa : Int) ((𝕏).sk (h, w)).sz (vo 𝕏 (h, w)) fv = S
    at i1 i2 i3 i4 i5 i6 i7 i8 i10 i11 o1
  have hdvo : ∀ (am : Option Nat) (P : Nat → Prop) (v : Nat), domF (dv 𝕏 h am) P v → domF (dv 𝕏 h none) P v :=
    fun am P v hv => domF_vo_dv (domF_dv_vo hv)
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y => ?_, fun tt => ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · show domF _ _ ((get? S.wRegv r).getD 0)
    rw [i3, hb'amo]; exact hregv r
  · rw [hb'amo]; exact hld
  · -- vcap: the write's address (rule 13 with `m` the write)
    show domF _ _ (max va S.wVcap)
    rw [i4, hb'amo, hb'ii]
    refine domF_max (domF_vo_dv (domF_mono hva (fun j hj => .inr ⟨w, by omega, hwm, hj⟩)))
      (domF_mono (hdvo _ _ _ hinv.vcap) (fun j hj => ?_))
    rcases hj with hj | ⟨m, hm, hmm, hjm⟩
    · exact .inl (hctl j hj)
    · exact .inr ⟨m, by omega, hmm, hjm⟩
  · rw [hb'amo, hb'ii]; exact hvrO
  · -- vwOld
    show domF _ _ (max S.wVwOld (vo 𝕏 (h, w)))
    rw [i6, hnWr']
    exact domF_max (domF_mono hinv.vwOld (fun j hj => ⟨by rw [hwS] at hj; omega, hj.2⟩))
      (domF_of _ w ⟨by omega, hst⟩ (Nat.le_refl _))
  · -- vrNew: rule 5
    intro j h1 h2 h3
    rw [hb'ii] at h1
    have hold := hinv.vrNew j (by omega) h2 h3
    show (if aq then max S.wVrNew (vo 𝕏 (h, w)) else S.wVrNew) ≤ _ ∧
      (_ → (if aq then max S.wVrNew (vo 𝕏 (h, w)) else S.wVrNew) < _)
    rw [i7]
    cases haq' : aq
    · exact hold
    · have hg := hacq haq' j (by omega) h2 (Kind.isMem_of_isLoad _ h3)
      exact ⟨by simp only [if_true]; omega, fun hs => by
        simp only [if_true]; have := hold.2 hs; have := hg.2 hs; omega⟩
  · -- vwNew: rule 5
    intro j h1 h2 h3
    rw [hnWr'] at h1
    have hold := hinv.vwNew j (by omega) h2 h3
    show (if aq then max S.wVwNew (vo 𝕏 (h, w)) else S.wVwNew) < _
    rw [i8]
    cases haq' : aq
    · exact hold
    · have := (hacq haq' j (by omega) h2 (Kind.isMem_of_isStore _ h3)).2 h3
      simp only [if_true]; omega
  · -- coh1: rule 1
    intro y j h1 h2 h3 h4
    rw [hnWr'] at h1
    show coh S (y : Int) < _
    rw [i1]
    have hold := hinv.coh1 y j (by omega) h2 h3 h4
    split
    · rename_i hin
      have htx := (hrange y).1 hin
      have := vo_lt_of_gB (gB_of_ppo c.ref c.hio hid (c.id h2)
        (ppo_r1 hwm h3 (c.po (by omega) h2) (overlap_of_touch htx h4))) h3
      omega
    · exact hold
  · -- coh2: the store is a candidate of every later load of its bytes
    intro y j h1 h2 h3 h4 w' hw' hww' hle
    rw [hb'ii] at h1
    change vo 𝕏 w' ≤ coh S (y : Int) at hle
    rw [i1] at hle
    split at hle
    · rename_i hin
      have htx := (hrange y).1 hin
      by_cases hc : vo 𝕏 w' ≤ coh ws (y : Int)
      · exact hinv.coh2 y j (by omega) h2 h3 h4 w' hw' hww' hc
      · have hwr : writesB ((𝕏).ev (h, w)) y = true := by
          simp only [writesB, Bool.and_eq_true]; exact ⟨hst, htx⟩
        have := kts_ge c.ref hwg hwr (.inr (c.po (by omega) h2))
        omega
    · exact hinv.coh2 y j (by omega) h2 h3 h4 w' hw' hww' hle
  · -- fwd
    show fwdG _ _ _ _ _ _ (get? S.wFwd (y : Int))
    rw [i2, hnWr', hb'ii]
    split
    · rename_i hin
      have htx := (hrange y).1 hin
      exact ⟨w, by omega, hst, htx, fun j2 hj1 hj2 _ => by omega, rfl,
        fun j' hj1 hj2 hj3 hj4 hsrc => hfv j' (by omega) hj2 hj3 y hj4 hsrc⟩
    · rename_i hout
      have := hinv.fwd y; rw [hwS] at this
      refine fwdG_step this (fun _ => ?_) hwn
      cases ht : touches ((𝕏).ev (h, w)) y
      · rfl
      · exact absurd ((hrange y).2 ht) hout
  · -- prom
    rw [elemOfDifference, elemOfSingleton, hinv.prom tt, hnWr', hwS]
    constructor
    · rintro ⟨⟨j, h1, h2, h3, h4⟩, hne⟩
      refine ⟨j, ?_, h2, h3, h4⟩
      rcases Nat.lt_or_ge j (w + 1) with h5 | h5
      · have : j = w := by omega
        subst this; exact absurd h4.symm hne
      · exact h5
    · rintro ⟨j, h1, h2, h3, rfl⟩
      refine ⟨⟨j, by omega, h2, h3, rfl⟩, fun he => ?_⟩
      have hjg := c.gmo h2 (Kind.isMem_of_isStore _ h3)
      have := voG_inj _ _ (h, j) (h, w) hjg hwg h3 hst he
      simp at this; omega
  · show S.wIfv = 0; rw [i10]; exact hinv.ifv
  · show S.wIfl = 0; rw [o1]; exact hinv.ifl
  · -- the release view (rule 7's `wVRel`)
    show domF _ _ (if rl then max S.wVRel (vo 𝕏 (h, w)) else S.wVRel)
    rw [i11, hb'ii]
    have hv0 : domF (fun j => vo 𝕏 (h, j)) (fun j => j < w + 1 ∧ ((𝕏).sk (h, j)).kind.isMem = true ∧
        ((𝕏).sk (h, j)).rlSc = true) ws.wVRel := domF_mono hinv.extra.vrel (fun j hj => ⟨by omega, hj.2⟩)
    cases hrl' : rl
    · exact hv0
    · exact domF_max hv0 (domF_of _ w ⟨by omega, hwm, hrl hrl'⟩ (Nat.le_refl _))
  · rw [hb'ii]; exact hres
  · rw [hb'ii]; exact hlrAl
  · exact hsc
  · exact hrm

/-! ## 8. The AMO, write half -/

/-- **`LAmoSt rl x d asrc vsrc`: THE AMO'S WRITE HALF** (M10 (2), (3)).  The pending AMO `i` (strict adjacency,
`shape_amo`) fulfils its promise at `ts = V i`: the slot holds its base and the timestamps of the bytes it read
(`rmwG`); nothing writes those bytes in `(t, ts)` (the read's store is the gmo-latest candidate, `kts_ge`), so the
atomicity window `exclOk` holds; COH and EXT at the post-read state by `wPre` (the read's own views are one below
`ts`); the post is `amoPost (storeRun …)` (the AMO is a load AND a store at `ts`, M0) with the read's acquire bit.
`hsa`: the write's address sources do not depend on the AMO's own read (file header: an open problem for the stream
shape; on Sail streams nothing but `LSilent` lies between the halves and `depsAddr` names registers only). -/
theorem simAmoSt (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {rl : Bool} {x : Int} {d : List (BitVec 8)} {asrc vsrc : List Dsrc}
    (hk : L[k]? = some (.LAmoSt rl x d asrc vsrc)) (hsa : ∀ j ∈ (bAt L k).srcs asrc, j + 1 < (bAt L k).ii) :
    GStep img Ls g h L k ws prom (.LAmoSt rl x d asrc vsrc) := by
  obtain ⟨i, e, hami, hii, hei, -, hepa, hesz, -, -, hx0⟩ := shape_amo c.ok.2 hk
  have hii' : (bAt L k).ii = i + 1 := hii.symm
  have hb' : bAt L (k + 1) = bStep (bAt L k) (.LAmoSt rl x d asrc vsrc) := bAt_succ hk
  have hb'evs : (bAt L (k + 1)).evs = (bAt L k).evs.modify i (amoUp rl (depsBelow i ((bAt L k).srcs asrc))
      (depsBelow i ((bAt L k).srcs vsrc)) (depsBelow i (bAt L k).ctl) d) := by rw [hb']; simp [bStep, hami]
  have hb'amo : (bAt L (k + 1)).amo = none := by rw [hb']; simp [bStep, hami]
  have hb'ii : (bAt L (k + 1)).ii = i + 1 := by
    show (bAt L (k + 1)).evs.length = _; rw [hb'evs, List.length_modify]; exact hii.symm
  have hb'taint : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; simp [bStep, hami]
  have hb'ldres : (bAt L (k + 1)).ldres = (bAt L k).ldres := by rw [hb']; simp [bStep, hami]
  have hb'ctl : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; simp [bStep, hami]
  have hb'sc : (bAt L (k + 1)).scSeen = (bAt L k).scSeen := by rw [hb']; simp [bStep, hami]
  have hnWr : nWr (bAt L k) = i := nWr_some hami
  -- the final event: the read upgraded to THE AMO
  have hfin : (evsOf L)[i]? = some (amoUp rl (depsBelow i ((bAt L k).srcs asrc)) (depsBelow i ((bAt L k).srcs vsrc))
      (depsBelow i (bAt L k).ctl) d e) :=
    evsOf_deps_fixed L (k + 1) i _ (by show (bAt L (k + 1)).evs[i]? = _; rw [hb'evs, List.getElem?_modify_eq, hei]; rfl)
      (by rw [hb'amo]; simp)
  have hn : i < (evsOf L).length := (List.getElem?_eq_some_iff.1 hfin).1
  have hev := c.ev hfin
  have hsk : (𝕏).sk (h, i) =
      { e.sk with kind := .amo, rlSc := rl, adep := e.sk.adep ++ depsBelow i ((bAt L k).srcs asrc),
                  ddep := depsBelow i ((bAt L k).srcs vsrc), cdep := depsBelow i (bAt L k).ctl } := by
    show ((𝕏).ev (h, i)).sk = _; rw [hev]; rfl
  have hst : ((𝕏).sk (h, i)).kind.isStore = true := by rw [hsk]; rfl
  have hwm := Kind.isMem_of_isStore _ hst
  have hwg := c.gmo hn hwm
  have hpaN : (((𝕏).ev (h, i)).pa : Int) = x := by rw [hev]; show ((e.pa : Nat) : Int) = x; rw [hepa]; exact Int.toNat_of_nonneg hx0
  have hszN : ((𝕏).sk (h, i)).sz = d.length := by rw [hsk]; exact hesz
  have hwdN : ((𝕏).ev (h, i)).wdat = wBytesOf d := by rw [hev]; rfl
  have hrlN : ((𝕏).sk (h, i)).rlSc = rl := by rw [hsk]
  -- the slot
  obtain ⟨R, hR, hRe⟩ : ∃ R, ws.wRmw = some R ∧ R = ⟨((((𝕏).ev (h, i)).pa : Nat) : Int),
      List.replicate ((𝕏).sk (h, i)).sz (kts 𝕏 (rfSrc 𝕏 (h, i) ((𝕏).ev (h, i)).pa)), ((𝕏).sk (h, i)).aqSc⟩ := by
    have ha := hinv.amo
    revert ha
    cases hr : ws.wRmw with
    | none => intro ha; simp only [rmwG] at ha; rw [hami] at ha; cases ha
    | some R => rintro ⟨i', hi', -, hR⟩; rw [hami] at hi'; cases hi'; exact ⟨R, rfl, hR⟩
  generalize hts : vo 𝕏 (h, i) = ts
  have hts1 : 1 ≤ ts := hts ▸ c.vo_pos hn hst
  -- the premises of the arm
  have hpr : ts ∈ prom := (hinv.prom ts).2 ⟨i, by omega, hn, hst, hts⟩
  have hlog : (memOf 𝕏)[ts - 1]? = some ⟨x, d, some h, .excl⟩ := by
    rw [← hts]
    refine (memG_voG _ _ _ hwg hst).trans ?_
    simp only [msgOf, Option.some.injEq]
    rw [hpaN, hwdN, wBytesOf_ofNat]
    unfold skCls; rw [hsk]
  have hexcl : exclOk (memOf 𝕏) h x R.rmTs ts := by
    rw [hRe, ← hpaN]
    refine exclOk_rep _ _ _ _ _ _ (fun kk hkk hw => ?_)
    rw [show (((𝕏).ev (h, i)).pa : Int) + (kk : Int) = ((((𝕏).ev (h, i)).pa + kk : Nat) : Int) by push_cast; rfl] at hw
    obtain ⟨w', hw'g, hw's, hw'w, hlo, hhi, -⟩ := writesInBy_memOf c.ref hw
    have htp : touches ((𝕏).ev (h, i)) ((𝕏).ev (h, i)).pa = true := by rw [touches_iff]; unfold Exec.sk at hkk; omega
    have htx : touches ((𝕏).ev (h, i)) (((𝕏).ev (h, i)).pa + kk) = true := by
      rw [touches_iff]; unfold Exec.sk at hkk; omega
    rw [rfSrc_bytes c.ref c.ss (c.id hn) hwm htp htx] at hlo
    have hgw : gB (𝕏).gmo w' (h, i) = true :=
      gB_of_voG_le _ _ w' _ hw'g hw's hwg (by unfold vo at hhi hts; omega) (fun e => by rw [e] at hhi; omega)
    have := kts_ge c.ref hw'g hw'w (.inl hgw)
    omega
  have hcd : ∀ j ∈ (bAt L k).ctl, j < i → j ∈ ((𝕏).sk (h, i)).cdep := fun j hj hji => by
    rw [hsk]; exact mem_depsBelow.2 ⟨hj, hji⟩
  obtain ⟨hcohb, hcap, hvwn, hrel, hsrcs⟩ := wPre c hinv hnWr (by omega) hn hst hcd
  have hva := hsrcs asrc (fun j hj hji => .inl (by rw [hsk]; exact List.mem_append_right _ (mem_depsBelow.2 ⟨hj, hji⟩)))
  have hvd := hsrcs vsrc (fun j hj hji => .inr (by rw [hsk]; exact mem_depsBelow.2 ⟨hj, hji⟩))
  have hstp : stPre ws rl (srcsView ws asrc) (srcsView ws vsrc) < ts := by
    rw [← hts]
    have hifv := hinv.ifv
    unfold stPre
    cases hrl' : rl
    · simp only [Bool.false_eq_true, if_false]; omega
    · have := hrel (by rw [hrlN, hrl']); simp only [if_true]; omega
  have hstep := memStep.amoSt (img := img) (log := memOf 𝕏) (i := h) prom ws rl x d asrc vsrc ts R hR
    (by rw [hRe, hpaN]) (by rw [hRe, List.length_replicate, hszN]) hpr hlog hexcl
    (by rw [← hpaN, ← hszN, ← hts]; exact hcohb) hstp
  refine ⟨_, _, _, _, rfl, hstep, ?_⟩
  -- the post-state, through `writePost`
  have hdvi : ∀ (P : Nat → Prop) (v : Nat), domF (dv 𝕏 h (bAt L k).amo) P v → domF (dv 𝕏 h none) P v :=
    fun P v hv => domF_vo_dv (domF_dv_vo hv)
  have hG := writePost c hinv hnWr (by omega) hn hst hb'ii hb'amo (fun j hj => by rw [hb'ctl]; exact hj)
    (va := srcsView ws asrc) (domF_mono (domF_fn (srcsView_domF hinv.regv hinv.ldv asrc) (fun j hj => by
      rw [hami, dv_of_ne (by have := hsa j hj; simp; omega)]; exact Nat.le_refl _))
      (fun j hj => by rw [hsk]; exact List.mem_append_right _ (mem_depsBelow.2 ⟨hj, by have := hsa j hj; omega⟩)))
    (aq := R.rmAq) (rl := rl) (fun ha => by rw [hRe] at ha; exact ha) (fun hr => by rw [hrlN]; exact hr)
    (fv := vo 𝕏 (h, i)) (fun j' h1 h2 h3 y h4 hsrc => by
      have hk' : y - ((𝕏).ev (h, j')).pa < ((𝕏).sk (h, j')).sz := by rw [touches_iff] at h4; unfold Exec.sk; omega
      have hxk : ((𝕏).ev (h, j')).pa + (y - ((𝕏).ev (h, j')).pa) = y := by rw [touches_iff] at h4; omega
      have hg := gB_of_ppo c.ref c.hio (c.id hn) (c.id h2) (ppo_r3 c.hio (by rw [hsk]; rfl) h3 (c.po h1 h2) hk'
        (by rw [hxk]; exact hsrc))
      exact ⟨vo_le_of_gB hg, fun hs => vo_lt_of_gB hg hs⟩)
    (vrO := max (storeRun ws rl (srcsView ws asrc) (vo 𝕏 (h, i)) (((𝕏).ev (h, i)).pa : Int) ((𝕏).sk (h, i)).sz
      (vo 𝕏 (h, i))).wVrOld (vo 𝕏 (h, i)))
    (ld := max (storeRun ws rl (srcsView ws asrc) (vo 𝕏 (h, i)) (((𝕏).ev (h, i)).pa : Int) ((𝕏).sk (h, i)).sz
      (vo 𝕏 (h, i))).wLdv (vo 𝕏 (h, i)))
    (rs := (storeRun ws rl (srcsView ws asrc) (vo 𝕏 (h, i)) (((𝕏).ev (h, i)).pa : Int) ((𝕏).sk (h, i)).sz
      (vo 𝕏 (h, i))).wRes) (rm := none)
    (fun r => by rw [hb'taint]; exact hdvi _ _ (hinv.regv r))
    (by
      obtain ⟨-, -, -, -, -, -, -, -, e9, -, -⟩ := storeBytes_spec ((𝕏).sk (h, i)).sz ws (((𝕏).ev (h, i)).pa : Int)
        (vo 𝕏 (h, i)) (vo 𝕏 (h, i))
      show domF _ _ (max (storeBytes ws _ _ _ _).wLdv _)
      rw [e9, hb'ldres]
      exact domF_max (hdvi _ _ hinv.ldv) (domF_of _ i (bAt_amo_ldres L k hami) (by rw [dv_none]; exact Nat.le_refl _)))
    (by
      obtain ⟨-, -, -, -, e5, -, -, -, -, -, -⟩ := storeBytes_spec ((𝕏).sk (h, i)).sz ws (((𝕏).ev (h, i)).pa : Int)
        (vo 𝕏 (h, i)) (vo 𝕏 (h, i))
      show domF _ _ (max (storeBytes ws _ _ _ _).wVrOld _)
      rw [e5]
      refine domF_max (domF_mono (hdvi _ _ hinv.vrOld) (fun j hj => ⟨by omega, hj.2⟩))
        (domF_of _ i ⟨by omega, by rw [hsk]; rfl⟩ (by rw [dv_none]; exact Nat.le_refl _)))
    (by
      show resOk _ _ _ (storeBytes ws _ _ _ _).wRes
      rw [(storeBytes_other ws _ _ _ _).2.1]
      have := hinv.extra.res; rw [hii'] at this; exact this)
    (fun j hj hlr => hinv.lrAl j (by omega) hlr)
    (fun hs => by
      show (storeBytes ws _ _ _ _).wRes = none
      rw [(storeBytes_other ws _ _ _ _).2.1]; exact hinv.scRes (hb'sc ▸ hs))
    hb'amo
  rw [hpaN, hszN, hts] at hG
  exact hG

/-! ## 9. A successful SC -/

/-- **`LExStore aq rl x d asrc vsrc`: A SUCCESSFUL SC** (M16).  The `sc` event `n` pairs with an LR `jr` (the
§zalrsc success conditions, `scAx`); no LR/SC event lies between them, so the reservation is `some R` with `R` the
LR's (`resOk`); atomicity (`exclOk`) and "every store the LR read precedes the SC's write" from the ATOMICITY AXIOM
for the ALIGNED pair (`lrAl`, `hal`) and the reservation set (`resvOk`); rule 8 bounds the LR's view; COH and EXT at
`stPreA` by `wPre`, rule 7 for an acquire.  Post: exclusive forward view `ts` (M1, rule 3), `wLdv ⊔= ts` (M4), no
reservation. -/
theorem simExStore (c : GCtx img Ls g h L) {k : Nat} {ws : PState} {prom : GSet Nat}
    (hinv : GInv 𝕏 h L k ws prom) {aq rl : Bool} {x : Int} {d : List (BitVec 8)} {asrc vsrc : List Dsrc}
    (hk : L[k]? = some (.LExStore aq rl x d asrc vsrc)) (hal : x.toNat % d.length = 0) :
    GStep img Ls g h L k ws prom (.LExStore aq rl x d asrc vsrc) := by
  have hnp := c.amo_none hk rfl
  have hx0 : 0 ≤ x := by
    obtain ⟨s, s', -, hs, -⟩ := shapeOk_at c.ok.2 hk
    simp only [shStep] at hs
    split at hs
    · rename_i hc; exact hc.2.1
    · cases hs
  obtain ⟨n, hnk⟩ : ∃ n, (bAt L k).ii = n := ⟨_, rfl⟩
  have hnk' : (bAt L k).evs.length = n := hnk
  have hb' : bAt L (k + 1) = bStep (bAt L k) (.LExStore aq rl x d asrc vsrc) := bAt_succ hk
  have hb'ii : (bAt L (k + 1)).ii = n + 1 := by rw [hb']; simp [bStep, BSt.push, BSt.ii, hnk']
  have hb'amo : (bAt L (k + 1)).amo = none := by rw [hb']; simp [bStep, BSt.push, hnp]
  have hb'taint : (bAt L (k + 1)).taint = (bAt L k).taint := by rw [hb']; rfl
  have hb'ldres : (bAt L (k + 1)).ldres = (bAt L k).ldres ++ [n] := by rw [hb']; simp [bStep, BSt.push, hnk']
  have hb'ctl : (bAt L (k + 1)).ctl = (bAt L k).ctl := by rw [hb']; rfl
  have hb'sc : (bAt L (k + 1)).scSeen = true := by rw [hb']; rfl
  have hnWr : nWr (bAt L k) = n := by rw [nWr_none hnp, hnk]
  -- the final event: the `sc`
  have hfin : (evsOf L)[n]? = some
      ⟨{ kind := .sc, ii := (bAt L k).ii, sz := d.length, aqSc := aq, rlSc := rl, adep := (bAt L k).srcs asrc,
         ddep := (bAt L k).srcs vsrc, cdep := (bAt L k).ctl }, x.toNat, [], wBytesOf d⟩ := by
    refine evsOf_deps_fixed L (k + 1) n _ ?_ (by rw [hb'amo]; simp)
    show (bAt L (k + 1)).evs[n]? = _
    rw [hb']; simp [bStep, BSt.push, ← hnk']
  have hn : n < (evsOf L).length := (List.getElem?_eq_some_iff.1 hfin).1
  have hev := c.ev hfin
  have hsk : (𝕏).sk (h, n) =
      { kind := .sc, ii := (bAt L k).ii, sz := d.length, aqSc := aq, rlSc := rl, adep := (bAt L k).srcs asrc,
        ddep := (bAt L k).srcs vsrc, cdep := (bAt L k).ctl } := by
    show ((𝕏).ev (h, n)).sk = _; rw [hev]
  have hkind : ((𝕏).sk (h, n)).kind = .sc := by rw [hsk]
  have hst : ((𝕏).sk (h, n)).kind.isStore = true := by rw [hkind]; rfl
  have hwm := Kind.isMem_of_isStore _ hst
  have hwg := c.gmo hn hwm
  have hid := c.id hn
  have hpaN : (((𝕏).ev (h, n)).pa : Int) = x := by rw [hev]; exact Int.toNat_of_nonneg hx0
  have hszN : ((𝕏).sk (h, n)).sz = d.length := by rw [hsk]
  generalize hts : vo 𝕏 (h, n) = ts
  have hts1 : 1 ≤ ts := hts ▸ c.vo_pos hn hst
  -- the paired LR and the reservation
  obtain ⟨r, hr, hpair, hresv⟩ := scAx_of c.ref hid hkind
  have hpo_r : poX 𝕏 r (h, n) = true := by simp only [pairedS, Bool.and_eq_true] at hpair; exact hpair.1.2
  obtain ⟨hrh, hjr⟩ := c.of_po hr hn hpo_r
  obtain ⟨r1, jr⟩ := r
  simp only at hrh hjr; subst hrh
  have hlr : ((𝕏).sk (r1, jr)).kind = .lr := by
    simp only [pairedS, Bool.and_eq_true, beq_iff_eq] at hpair; exact hpair.1.1.1
  have hrm : ((𝕏).sk (r1, jr)).kind.isMem = true := by rw [hlr]; rfl
  have hrg := c.gmo (by omega) hrm
  have hbetw : ∀ j, jr < j → j < n → ((𝕏).sk (r1, j)).kind.isLrSc = false := by
    intro j h1 h2
    have hall := hpair
    simp only [pairedS, Bool.and_eq_true, List.all_eq_true] at hall
    have := hall.2 (r1, j) (c.id (by omega))
    have hp1 := c.po h1 (by omega : j < (evsOf L).length)
    have hp2 := c.po h2 hn
    simp only [poX] at hp1 hp2
    simp only [hp1, hp2, Bool.true_and, Bool.not_eq_true'] at this
    exact this
  obtain ⟨R, hR, hRb, hRts, hRv⟩ : ∃ R, ws.wRes = some R ∧ R.rvBase = (((𝕏).ev (r1, jr)).pa : Int) ∧
      R.rvTs = List.replicate ((𝕏).sk (r1, jr)).sz (kts 𝕏 (rfSrc 𝕏 (r1, jr) ((𝕏).ev (r1, jr)).pa)) ∧
      R.rvView ≤ vo 𝕏 (r1, jr) := by
    have hres := hinv.extra.res
    rw [hnk] at hres
    revert hres
    cases hRw : ws.wRes with
    | none =>
      intro hres
      obtain ⟨j, h1, h2, h3⟩ := hres jr hjr hlr
      rw [hbetw j h1 h2] at h3; cases h3
    | some R =>
      rintro ⟨jr', h1, h2, h3, h4, h5, h6⟩
      rcases Nat.lt_trichotomy jr' jr with hlt | heq | hgt
      · have := h3 jr hlt hjr; rw [hlr] at this; cases this
      · subst heq; exact ⟨R, rfl, h4, h5, h6⟩
      · have := hbetw jr' hgt h1; rw [h2] at this; cases this
  have halr : aligned ((𝕏).ev (r1, jr)) = true := hinv.lrAl jr (by omega) hlr
  have halw : aligned ((𝕏).ev (r1, n)) = true := by
    simp only [aligned, beq_iff_eq]; rw [hev]; exact hal
  -- the premises of the SC arm
  have hpr : ts ∈ prom := (hinv.prom ts).2 ⟨n, by omega, hn, hst, hts⟩
  have hlog : (memOf 𝕏)[ts - 1]? = some ⟨x, d, some r1, .excl⟩ := by
    rw [← hts]
    refine (memG_voG _ _ _ hwg hst).trans ?_
    simp only [msgOf, Option.some.injEq]
    rw [hpaN, hev, wBytesOf_ofNat]
    unfold skCls; rw [hkind]
  have hexcl : exclOk (memOf 𝕏) r1 R.rvBase R.rvTs ts := by
    rw [hRb, hRts]
    refine exclOk_rep _ _ _ _ _ _ (fun kk hkk hw => ?_)
    rw [show (((𝕏).ev (r1, jr)).pa : Int) + (kk : Int) = ((((𝕏).ev (r1, jr)).pa + kk : Nat) : Int) by
      push_cast; rfl] at hw
    obtain ⟨w', hw'g, hw's, hw'w, hlo, hhi, hq⟩ := writesInBy_memOf c.ref hw
    have hw'i := ids_of_gmo hw'g c.ref
    have hne : w'.1 ≠ r1 := fun e => hq (by rw [e])
    have htp : touches ((𝕏).ev (r1, jr)) ((𝕏).ev (r1, jr)).pa = true := by
      rw [touches_iff]; unfold Exec.sk at hkk; omega
    have htx : touches ((𝕏).ev (r1, jr)) (((𝕏).ev (r1, jr)).pa + kk) = true := by
      rw [touches_iff]; unfold Exec.sk at hkk; omega
    rw [rfSrc_bytes c.ref c.ss (c.id (by omega)) hrm htp htx] at hlo
    have hgw : gB (𝕏).gmo w' (r1, n) = true :=
      gB_of_voG_le _ _ w' _ hw'g hw's hwg (by unfold vo at hhi hts; omega) (fun e => by rw [e] at hhi; omega)
    cases hs0 : rfSrc 𝕏 (r1, jr) (((𝕏).ev (r1, jr)).pa + kk) with
    | some s0 =>
      rw [hs0] at hlo
      simp only [kts] at hlo
      obtain ⟨hs0g, hs0w, _⟩ := rfSrc_spec hs0
      obtain ⟨_, hno⟩ := atomAx c.ref (c.id (by omega)) hid hpair halr halw hkk hs0
      have hg0 : gB (𝕏).gmo s0 w' = true :=
        gB_of_voG_le _ _ s0 w' hs0g (writesB_store hs0w) hw'g (by unfold vo at hlo; omega)
          (fun e => by rw [e] at hlo; omega)
      exact hno w' hw'i hw'w hne ⟨hg0, hgw⟩
    | none =>
      obtain ⟨R', hR1, _, hR3⟩ := hresv
      have hgr : gB (𝕏).gmo (r1, jr) w' = true := by
        rcases gB_total _ (r1, jr) w' hrg hw'g with e | e | e
        · rw [← e] at hw's; simp only [isSt] at hw's; rw [hlr] at hw's; cases hw's
        · exact e
        · obtain ⟨s1, hs1, _⟩ := rfSrc_max c.ref hw'g hw'w (.inl e)
          rw [hs0] at hs1; cases hs1
      exact hR3 w' hw'i hw's hne ⟨_, hR1 _ htx, hw'w⟩ ⟨hgr, hgw⟩
  have hlt : ∀ t ∈ R.rvTs, t < ts := by
    intro t ht
    rw [hRts] at ht
    have hpos : 0 < ((𝕏).sk (r1, jr)).sz := by
      rcases Nat.eq_zero_or_pos ((𝕏).sk (r1, jr)).sz with e | e
      · rw [e] at ht; simp at ht
      · exact e
    rw [List.eq_of_mem_replicate ht]
    cases hs0 : rfSrc 𝕏 (r1, jr) ((𝕏).ev (r1, jr)).pa with
    | none => simp only [kts]; omega
    | some s0 =>
      simp only [kts]
      have hs0' : rfSrc 𝕏 (r1, jr) (((𝕏).ev (r1, jr)).pa + 0) = some s0 := by rw [Nat.add_zero]; exact hs0
      obtain ⟨hg, _⟩ := atomAx c.ref (c.id (by omega)) hid hpair halr halw hpos hs0'
      rw [← hts]; exact vo_lt_of_gB hg hst
  have hrv : R.rvView < ts := by
    have := vo_lt_of_gB (gB_of_ppo c.ref c.hio (c.id (by omega)) hid (ppo_r8 hrm hwm hpair)) hst
    rw [hts] at this; omega
  have hcd : ∀ j ∈ (bAt L k).ctl, j < n → j ∈ ((𝕏).sk (r1, n)).cdep := fun j hj _ => by rw [hsk]; exact hj
  obtain ⟨hcohb, hcap, hvwn, hrel, hsrcs⟩ := wPre c hinv hnWr (by omega) hn hst hcd
  have hva := hsrcs asrc (fun j hj _ => .inl (by rw [hsk]; exact hj))
  have hvd := hsrcs vsrc (fun j hj _ => .inr (by rw [hsk]; exact hj))
  have hvrel : (if aq then ws.wVRel else 0) < ts := by
    rw [← hts]
    cases haq : aq
    · simp only [Bool.false_eq_true, if_false]; exact c.vo_pos hn hst
    · simp only [if_true]
      exact (domF_gB hinv.extra.vrel (fun j ⟨hj, hjm, hjr⟩ => gB_of_ppo c.ref c.hio (c.id (by omega)) hid
        (ppo_r7 c.hio hjm hwm (c.po (by omega) hn) hjr (by rw [hsk]; exact haq))) hwg).2 hst
  have hpre : max (stPreA ws aq rl (srcsView ws asrc) (srcsView ws vsrc)) R.rvView < ts := by
    rw [← hts]
    rw [← hts] at hrv hvrel
    have hifv := hinv.ifv
    unfold stPreA stPre
    cases hrl' : rl
    · simp only [Bool.false_eq_true, if_false]; omega
    · have := hrel (by rw [hsk]; exact hrl'); simp only [if_true]; omega
  have hstep := memStep.sc (img := img) (log := memOf 𝕏) (i := r1) prom ws aq rl x d asrc vsrc ts R hR hpr
    hlog hexcl hlt (by rw [← hpaN, ← hszN, ← hts]; exact hcohb) hpre
  refine ⟨_, _, _, _, rfl, hstep, ?_⟩
  -- the post-state, through `writePost`
  have hrmw : ws.wRmw = none := by
    have ha := hinv.amo
    revert ha
    cases ws.wRmw with
    | none => intro; rfl
    | some R => rintro ⟨i', hi', -⟩; rw [hnp] at hi'; cases hi'
  have hG := writePost c hinv hnWr (by omega) hn hst (by rw [hb'ii]) hb'amo (fun j hj => by rw [hb'ctl]; exact hj)
    (va := srcsView ws asrc) (domF_mono (domF_dv_vo (srcsView_domF hinv.regv hinv.ldv asrc))
      (fun j hj => by rw [hsk]; exact hj))
    (aq := aq) (rl := rl) (fun ha => by rw [hsk]; exact ha) (fun hr => by rw [hsk]; exact hr)
    (fv := vo 𝕏 (r1, n)) (fun j' h1 h2 h3 y h4 hsrc => by
      have hk' : y - ((𝕏).ev (r1, j')).pa < ((𝕏).sk (r1, j')).sz := by rw [touches_iff] at h4; unfold Exec.sk; omega
      have hxk : ((𝕏).ev (r1, j')).pa + (y - ((𝕏).ev (r1, j')).pa) = y := by rw [touches_iff] at h4; omega
      have hg := gB_of_ppo c.ref c.hio hid (c.id h2) (ppo_r3 c.hio (by rw [hkind]; rfl) h3 (c.po h1 h2) hk'
        (by rw [hxk]; exact hsrc))
      exact ⟨vo_le_of_gB hg, fun hs => vo_lt_of_gB hg hs⟩)
    (vrO := (storeRun ws rl (srcsView ws asrc) (vo 𝕏 (r1, n)) (((𝕏).ev (r1, n)).pa : Int) ((𝕏).sk (r1, n)).sz
      (vo 𝕏 (r1, n))).wVrOld)
    (ld := max (storeRun ws rl (srcsView ws asrc) (vo 𝕏 (r1, n)) (((𝕏).ev (r1, n)).pa : Int) ((𝕏).sk (r1, n)).sz
      (vo 𝕏 (r1, n))).wLdv (vo 𝕏 (r1, n)))
    (rs := none)
    (rm := (storeRun ws rl (srcsView ws asrc) (vo 𝕏 (r1, n)) (((𝕏).ev (r1, n)).pa : Int) ((𝕏).sk (r1, n)).sz
      (vo 𝕏 (r1, n))).wRmw)
    (fun r => by rw [hb'taint, ← hnp]; exact hinv.regv r)
    (by
      obtain ⟨-, -, -, -, -, -, -, -, e9, -, -⟩ := storeBytes_spec ((𝕏).sk (r1, n)).sz ws
        (((𝕏).ev (r1, n)).pa : Int) (vo 𝕏 (r1, n)) (vo 𝕏 (r1, n))
      show domF _ _ (max (storeBytes ws _ _ _ _).wLdv _)
      rw [e9, hb'ldres]
      refine domF_max (domF_mono (by rw [← hnp]; exact hinv.ldv) (fun j hj => List.mem_append_left _ hj))
        (domF_of _ n (List.mem_append_right _ (List.mem_singleton_self n)) (by rw [dv_none]; exact Nat.le_refl _)))
    (by
      obtain ⟨-, -, -, -, e5, -, -, -, -, -, -⟩ := storeBytes_spec ((𝕏).sk (r1, n)).sz ws
        (((𝕏).ev (r1, n)).pa : Int) (vo 𝕏 (r1, n)) (vo 𝕏 (r1, n))
      show domF _ _ (storeBytes ws _ _ _ _).wVrOld
      rw [e5]
      have := hinv.vrOld; rw [hnp, hnk] at this
      exact domF_mono this (fun j hj => ⟨by omega, hj.2⟩))
    (fun jr' hjr' hlr' => by
      have hjn : jr' < n := by
        rcases Nat.lt_or_ge jr' n with e | e
        · exact e
        · have : jr' = n := by omega
          subst this; rw [hkind] at hlr'; cases hlr'
      exact ⟨n, hjn, by omega, by rw [hkind]; rfl⟩)
    (fun j hj hlr' => by
      rcases Nat.lt_or_ge j n with e | e
      · exact hinv.lrAl j (by omega) hlr'
      · have : j = n := by omega
        subst this; rw [hkind] at hlr'; cases hlr')
    (fun _ => rfl)
    (by
      show rmwG _ _ _ (storeBytes ws _ _ _ _).wRmw
      rw [(storeBytes_other ws _ _ _ _).2.2, hrmw]; exact hb'amo)
  rw [hpaN, hszN, hts] at hG
  exact hG

end ctx

end Weak.Prom.Cpl
