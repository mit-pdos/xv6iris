/-
Weak/Litmus: **TEN ROWS over Sail, through the one base logic**: `<row>_forbidden (Pr) : Logic.SailForbidden Pr Program.Lit.<row>
O_<row>`, at every reservation policy `Pr`, for lbCtrlsBeq, wsub, armWeak, coh, seqT, lbfd59, rng, lbAcq, lbRel,
ramAq.  Each `O_<row>` is the herd condition of the original test (RefTests.lean / RefLitmus2.lean;
notes/progress/U-final.md §3) over the label streams `T` and the final
bytes `B` (Logic/Verdict.lean's `obsL`, `doneL`, `memVal`); a final-memory condition is read once the harts whose writes it
constrains are done (`doneL`).

Each row's two halves, from ONE adequacy call per valid run (`Logic.SailForbidden.intro`):
* the FORBIDDEN half: one SailL wp proof per hart over its Sail instructions (the leaves of Logic.Leaf/SailLExcl, the
  end idiom `wp_spinP`), its trace invariant over the memory entries a q-shape recording the hart's order fact (a
  data/control dependency, a fence, coherence, an AMO's acquire/release or atomicity), then `Hart.adeq_row`
  (`sail_adequacy_textF`, `noCmo`, the exports; over Litmus.Harts's write predicate `LowW`) and a logic-free
  contradiction over the exports;
* the NO-HAVOC half `Logic.NoHavoc` (no hart of a valid run is at a Sail error node): the last export of the
  same call (`Hart.adeq_row`'s `Logic.NoHavocRun`), from the logic: the hart wp is false at an error node
  unless the hart's invariant is already vacuous there (`doomed`), and in a valid run no started hart is doomed.
The machine arguments:
* VALUE-COPY LB (`lbv_core`): hart `a` read a non-zero byte at `x` from source `s`, every write of `a` is above `s`;
  the only other writer of `x` is the copy hart `b` (`lw r,(y); sw r,(x)`, `qLDv`: its store's data IS its load's
  bytes); so `b` read that byte at `y` from a write of `a` below `s` — rng, seqT, lbfd59, lbAcq, lbRel;
* lbCtrlsBeq: `lb_core` (control dependencies through `beq`, Litmus.Harts's op-generic `hartLC`); armWeak: the copy
  chain through two copy harts;
* coh: coherence of a store then a load of the same location on both harts; wsub: the fence and the data dependency put
  hart 1's first store to `x` above hart 0's, so `x` is not finally 3; ramAq: `amoW_glue` (the AMO's acquire orders its
  write before the later store).
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and `NoHavoc` is about VALID runs
(a hart that errs with its own promise outstanding, HAVOC-PROM, is an open owner question: Logic/Verdict.lean); no FENCE.I, no
devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Spec.InScope`), proved for every `<row>_rvwmo` program in
Litmus.Rows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Harts
import Weak.Logic.Excl

namespace Weak.Litmus.ValueCopy

open Weak.Emit Weak.Logic Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum dsrcsOfNums)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv q2 q2_cases isSt isLd tsOf src0 tvsOf PFRun PFRun.trace PFRun.traceWf PFRun.fulfils
    PFRun.obsLoad exU tidAt noCmo loadsOf obsOf loadLikeTvs src_of_val kit_read kit_read0 memByte_succ lastByte)
open Weak.Logic (q3 q3_cases isAmoLd isAmoSt)
open Weak.PromiseMach (readsOf)
open Weak.Emit (bndClean bndClean_none)
open Weak.Walk (agree wordOf)
open Weak.Walk (mPin wrX)
open Weak.Instr (ixL)
open Weak.Instr (memA stBytes KAddr KPre ldVal)
open Weak.Program (Program enc codeBase file_pc file_gpr file_agree start_get text_data)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel
open Weak.Litmus.Hart (LowL LowW lowL_st lowW_of)

/-! ## 1. Small facts -/

/-- Instruction `k` of a hart's program: in its code, and encodable. -/
theorem encK {P : Program} (hP : P.wf) {h : Nat} {is : List instruction} (hprog : P.prog h = is) (k : Nat)
    {i : instruction} (hk : is[k]? = some i) : (P.code h)[k]? = some i ∧ ∃ w, enc i = some w :=
  ⟨code_k hprog hk, enc_k hP (code_k hprog hk)⟩

/-- **A copied word**: a sign-extended word load stored back as a word writes the answered bytes. -/
theorem stBytes_ldVal {b : Nat → BitVec 8} {ltvs : List (Nat × BitVec 8)} (ha : answers 4 (wordOf b 4) ltvs) :
    stBytes 4 (ldVal true 4 b) = ltvs.map Prod.snd := by
  have hl : (stBytes 4 (ldVal true 4 b)).length = 4 := Emit.wbytesLength 4 _
  apply List.ext_getElem (by rw [hl, List.length_map, ha.1])
  intro j h1 h2
  have hj : j < 4 := by omega
  have e := ha.2 j hj
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at e
  rw [e]
  simp only [stBytes, Weak.Emit.wbytes, List.getElem_map, List.getElem_range', ldVal, if_true,
    MachCSL.nthByte]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hk, decide_true, Bool.true_and]
  have h32 : 8 * j + k < 32 := by omega
  have h64 : 8 * j + k < 64 := by omega
  simp [h32, h64]

/-! ## 2. Patterns -/

/-- **THE VALUE-COPY HART** `lw r,(a0); sw r,(a1)`: a load, then a store of the load's OWN bytes above every byte's
source (no CMO ⇒). -/
def qLDv (M : List PMsg) (a0 a1 : Int) (n : Nat) (as0 as1 vs1 : List Dsrc) : Trace → Prop :=
  q2 (isLd a0 n as0) (fun e0 e1 => isSt a1 ((tvsOf e0).map Prod.snd) as1 vs1 e1 ∧
    (noCmo M → ∀ p ∈ tvsOf e0, p.1 < tsOf e1))

section pat

variable {M : List PMsg} {a0 a1 : Int} {n : Nat} {as0 as1 vs1 : List Dsrc} {ev : Trace} {e : PEv} {t : Nat}

/-- A copy hart's timestamped entry is its store of `n` bytes, and it is the only one. -/
theorem qLDv_writer (hQ : qLDv M a0 a1 n as0 as1 vs1 ev) (he : e ∈ ev) (ht : e.2 = some t) :
    ∃ d, d.length = n ∧ e = (LStore false false a1 d as1 vs1, some t) ∧
      ∀ e' ∈ ev, ∀ t', e'.2 = some t' → t' = t := by
  rcases q2_cases hQ with rfl | ⟨e0, rfl, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, rfl, ⟨tvs, rfl, hl⟩, ⟨⟨t1, _, rfl⟩, _⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have huniq : ∀ e' ∈ [(LLoad false false a0 tvs as0, (none : Option Nat)),
        (LStore false false a1 ((tvsOf (LLoad false false a0 tvs as0, none)).map Prod.snd) as1 vs1, some t1)],
        ∀ t', e'.2 = some t' → t' = t1 := by
      intro e' he' t' ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl <;> cases ht'; rfl
    rcases he with rfl | rfl
    · cases ht
    · cases ht
      exact ⟨_, by simp [tvsOf, readsOf, labelReads, hl], rfl, huniq⟩

end pat

theorem lowW_qLDv {M : List PMsg} {a0 a1 : Int} {n : Nat} {as0 as1 vs1 : List Dsrc}
    (hb : a1 + n ≤ (codeBase 0 : Int)) :
    ∀ ev, qLDv M a0 a1 n as0 as1 vs1 ev → LowW ev := fun _ hQ e he t ht => by
  obtain ⟨d, hd, rfl, _⟩ := qLDv_writer hQ he ht
  exact ⟨_, _, by rw [hd]; exact hb, .inl ⟨_, _, rfl⟩⟩

/-- **THE READER-FIRST HART** (hart `a` of `lbv_core`): a first entry `P0` (a load-like read), then entries whose
timestamped ones are low writes above the sources `B` of the first entry's answers (no CMO ⇒): a data or control
dependency (`B = id`), coherence, or an AMO's acquire/release (`B = (·.take 1)`, byte 0). -/
def qLA (M : List PMsg) (P0 : PEv → Prop) (B : List (Nat × BitVec 8) → List (Nat × BitVec 8)) : Trace → Prop
  | [] => True
  | e0 :: rest => P0 e0 ∧ ∀ e ∈ rest, ∀ t, e.2 = some t → LowL e.1 ∧ 0 < t ∧
      (noCmo M → ∀ p ∈ B (tvsOf e0), p.1 < t)

theorem lowW_qLA {M : List PMsg} {P0 : PEv → Prop} {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)}
    (h0 : ∀ e0, P0 e0 → e0.2 = none) : ∀ ev, qLA M P0 B ev → LowW ev
  | [], _, _, he, _, _ => by cases he
  | e0 :: rest, ⟨hP, hR⟩, e, he, t, ht => by
    rcases List.mem_cons.1 he with rfl | he
    · rw [h0 _ hP] at ht; cases ht
    · exact (hR e he t ht).1

/-- An entry with no timestamp keeps `qLA`. -/
theorem qLA_none {M : List PMsg} {P0 : PEv → Prop} {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)}
    {ev : Trace} (hQ : qLA M P0 B ev) (hne : ev ≠ []) (l : PLabel) : qLA M P0 B (ev ++ [(l, none)]) := by
  obtain ⟨e0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨hQ.1, fun e he t ht => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact hQ.2 e he t ht
  · rw [List.mem_singleton] at he; subst he; cases ht

/-- A timestamped low write above the first entry's sources keeps `qLA`. -/
theorem qLA_some {M : List PMsg} {P0 : PEv → Prop} {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)}
    {ev : Trace} (hQ : qLA M P0 B ev) {e0 : PEv} (h0 : ev.head? = some e0) {l : PLabel} {t : Nat} (hl : LowL l)
    (ht : 0 < t) (hB : noCmo M → ∀ p ∈ B (tvsOf e0), p.1 < t) : qLA M P0 B (ev ++ [(l, some t)]) := by
  cases ev with
  | nil => cases h0
  | cons e0' rest =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    refine ⟨hQ.1, fun e he t' ht' => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact hQ.2 e he t' ht'
    · rw [List.mem_singleton] at he; subst he; cases ht'; exact ⟨hl, ht, hB⟩

/-- An AMO pair (its read untimestamped, its write a low write above the first entry's sources) keeps `qLA`. -/
theorem qLA_amo {M : List PMsg} {P0 : PEv → Prop} {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)}
    {ev : Trace} (hQ : qLA M P0 B ev) {e0 : PEv} (h0 : ev.head? = some e0) (l1 : PLabel) {l2 : PLabel} {t : Nat}
    (hl : LowL l2) (ht : 0 < t) (hB : noCmo M → ∀ p ∈ B (tvsOf e0), p.1 < t) :
    qLA M P0 B (ev ++ [(l1, none), (l2, some t)]) := by
  have hne : ev ≠ [] := fun e => by rw [e] at h0; cases h0
  rw [show ev ++ [(l1, none), (l2, some t)] = (ev ++ [(l1, none)]) ++ [(l2, some t)] by simp]
  exact qLA_some (qLA_none hQ hne l1) (by rw [List.head?_append, h0]; rfl) hl ht hB

/-! ## 3. Read-back: the copy step and the value-copy LB core -/

section readback

variable {P D : Type} {run : PFRun P D} {M : List PMsg}

/-- **THE WRITER OF A READ BYTE** that differs from the image's: a memory entry of some hart, at the byte's source,
writing the byte. -/
theorem writer_of (hpart : PartOk run M) (hwf : run.traceWf M) {s : Nat} {z : Int} {v b : BitVec 8}
    (hr : memByte run.cfg.pcImg M s z = some v) (hi : run.cfg.pcImg z = some b) (hne : v ≠ b) :
    ∃ h, ∃ e ∈ memEvS (run.trace h), e.2 = some s ∧ ∃ m : PMsg, labelWrite e.1 = some (m.pa, m.data) ∧
      m.byteAt z = some v := by
  obtain ⟨k, m, rfl, hm, hbm⟩ := src_of_val hr hi hne
  obtain ⟨h', e', he', het, hlw⟩ := writerS hpart hwf hm
  exact ⟨h', e', he', het, m, hlw, hbm⟩

/-- **THE COPY STEP**: a message of the copy hart `b` (`qLDv`, `y → x`) writing `v` at byte `x + j` was copied from
`b`'s load, which read `v` at `y + j` from a source below the message. -/
theorem copy_back (hwf : run.traceWf M) (hnc : noCmo M) {b : Nat} {x y : Int} {n j : Nat}
    {as0 as1 vs1 : List Dsrc} (hQ : qLDv M y x n as0 as1 vs1 (memEvS (run.trace b))) {e : PEv}
    (he : e ∈ memEvS (run.trace b)) {s : Nat} (het : e.2 = some s) {m : PMsg}
    (hlw : labelWrite e.1 = some (m.pa, m.data)) {v : BitVec 8} (hbm : m.byteAt (x + j) = some v) :
    ∃ s', s' < s ∧ memByte run.cfg.pcImg M s' (y + j) = some v := by
  rcases q2_cases hQ with hev | ⟨e0, hev, ⟨_, rfl, _⟩⟩ | ⟨e0, e1, hev, ⟨tvs, rfl, hl⟩, ⟨⟨t1, _, rfl⟩, hord⟩⟩
  · rw [hev] at he; cases he
  · rw [hev, List.mem_singleton] at he; subst he; cases het
  have hm0 : (LLoad false false y tvs as0, (none : Option Nat)) ∈ run.trace b :=
    mem_of_memEvS (by rw [hev]; simp)
  rw [hev] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases het
  cases het
  obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
  rw [Logic.byteAt_dat hpa, hda] at hbm
  simp only [tvsOf, readsOf, labelReads, List.getElem?_map] at hbm
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hbm
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  refine ⟨(tvs[j]).1, hord hnc _ (by simp [tvsOf, readsOf, labelReads]), ?_⟩
  exact kit_readj hwf hm0 rfl j hj

/-- **THE VALUE-COPY LB CORE**: hart `a` read the non-zero byte `v` at `x + j` from source `s`, and every write of
`a` is above `s`; the copy hart `b` (`qLDv`, `y → x`, its store holding no byte of `y + j`) is the only other hart
with memory entries; the image holds 0 at `x + j` and `y + j`.  Contradiction: `s` is `b`'s store, which copied `v`
from a write of `a` at `y + j` below `s`. -/
theorem lbv_core (hpart : PartOk run M) (hwf : run.traceWf M) (hnc : noCmo M) {a b : Nat} {x y : Int} {n j : Nat}
    {bs0 bs1 ws1 : List Dsrc} (hx0 : run.cfg.pcImg (x + j) = some 0) (hy0 : run.cfg.pcImg (y + j) = some 0)
    (hxy : ∀ m : PMsg, m.pa = x → m.data.length = n → m.byteAt (y + j) = none)
    (hQb : qLDv M y x n bs0 bs1 ws1 (memEvS (run.trace b)))
    (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = [])
    {s : Nat} {v : BitVec 8} (hv : v ≠ 0) (hr : memByte run.cfg.pcImg M s (x + j) = some v)
    (hA : ∀ e ∈ memEvS (run.trace a), ∀ t, e.2 = some t → s < t) : False := by
  obtain ⟨h1, e1, he1, het1, m1, hlw1, hbm1⟩ := writer_of hpart hwf hr hx0 hv
  by_cases ha1 : h1 = a
  · subst ha1; exact absurd (hA e1 he1 s het1) (Nat.lt_irrefl _)
  by_cases hb1 : h1 = b
  · subst hb1
    obtain ⟨s', hs', hr'⟩ := copy_back hwf hnc hQb he1 het1 hlw1 hbm1
    obtain ⟨h2, e2, he2, het2, m2, hlw2, hbm2⟩ := writer_of hpart hwf hr' hy0 hv
    by_cases ha2 : h2 = a
    · subst ha2; have := hA e2 he2 s' het2; omega
    by_cases hb2 : h2 = h1
    · subst hb2
      obtain ⟨d, hd, rfl, _⟩ := qLDv_writer hQb he2 het2
      obtain ⟨hpa, hda⟩ := Logic.lw_st hlw2
      rw [hxy m2 hpa (by rw [hda, hd])] at hbm2; cases hbm2
    · rw [hnot h2 ha2 hb2] at he2; cases he2
  · rw [hnot h1 ha1 hb1] at he1; cases he1

/-- The first read of a `qLA` hart: its first loaded value is its first entry's, every byte `j` read at `x + j`
from its source, and every timestamped entry above the sources `B` (no CMO ⇒). -/
theorem qLA_obs (hwf : run.traceWf M) {a : Nat} {P0 : PEv → Prop}
    {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)} {x : Int} {n : Nat}
    (hP0 : ∀ e0, P0 e0 → ∃ tvs, e0.2 = none ∧ labelReads e0.1 = some (x, tvs) ∧ loadLikeTvs e0.1 = some tvs ∧
      tvs.length = n)
    (hQ : qLA M P0 B (memEvS (run.trace a))) {v : Nat} (ho : run.obsLoad a 0 = some v) :
    ∃ tvs : List (Nat × BitVec 8), obsOf tvs = v ∧ tvs.length = n ∧
      (∀ j (hj : j < tvs.length), memByte run.cfg.pcImg M (tvs[j]).1 (x + j) = some (tvs[j]).2) ∧
      ∀ e ∈ memEvS (run.trace a), ∀ t, e.2 = some t → noCmo M → ∀ p ∈ B tvs, p.1 < t := by
  rw [obsLoad_memEvS] at ho
  have hsub : ∀ e ∈ memEvS (run.trace a), e ∈ run.trace a := fun e he => mem_of_memEvS he
  revert hQ ho hsub
  generalize memEvS (run.trace a) = ev
  intro hQ ho hsub
  match ev, hQ with
  | [], _ => simp [loadsOf] at ho
  | e0 :: rest, ⟨hP, hR⟩ =>
    obtain ⟨tvs, hn, hr, hl, hlen⟩ := hP0 e0 hP
    have hm0 : e0 ∈ run.trace a := hsub e0 (List.mem_cons_self ..)
    simp only [loadsOf, List.filterMap_cons, hl, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq] at ho
    have ht0 : tvsOf e0 = tvs := by simp [tvsOf, readsOf, hr]
    refine ⟨tvs, ho, hlen, fun j hj => kit_readj hwf hm0 hr j hj, fun e he t ht hnc => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · rw [hn] at ht; cases ht
    · have := (hR e he t ht).2.2 hnc
      rwa [ht0] at this

/-- **A VALUE-COPY LB ROW**: hart `a` is a `qLA` reader of `x` whose first loaded value `v` has a byte `j` that is
non-zero and among the sources `B` (`hsel`); hart `b` copies `y` to `x` (`qLDv`); no other hart has memory entries;
the image holds 0 on `x`'s and `y`'s 4 bytes, `x` and `y` disjoint.  Then hart `a` cannot load `v`. -/
theorem lbv_row (hpart : PartOk run M) (hwf : run.traceWf M) (hnc : noCmo M) {a b : Nat} {x y : Int}
    {P0 : PEv → Prop} {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)} {bs0 bs1 ws1 : List Dsrc}
    (hP0 : ∀ e0, P0 e0 → ∃ tvs, e0.2 = none ∧ labelReads e0.1 = some (x, tvs) ∧ loadLikeTvs e0.1 = some tvs ∧
      tvs.length = 4)
    (hQa : qLA M P0 B (memEvS (run.trace a))) (hQb : qLDv M y x 4 bs0 bs1 ws1 (memEvS (run.trace b)))
    (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = [])
    (hx0 : ∀ j : Nat, j < 4 → run.cfg.pcImg (x + j) = some 0) (hy0 : ∀ j : Nat, j < 4 → run.cfg.pcImg (y + j) = some 0)
    (hxy : ∀ m : PMsg, m.pa = x → m.data.length = 4 → ∀ j : Nat, j < 4 → m.byteAt (y + j) = none)
    {v : Nat} (ho : run.obsLoad a 0 = some v)
    (hsel : ∀ tvs : List (Nat × BitVec 8), obsOf tvs = v → tvs.length = 4 →
      ∃ j, ∃ hj : j < tvs.length, tvs[j] ∈ B tvs ∧ (tvs[j]).2 ≠ 0) : False := by
  obtain ⟨tvs, hv, hl, hrd, hA⟩ := qLA_obs hwf hP0 hQa ho
  obtain ⟨j, hj, hjB, hj0⟩ := hsel tvs hv hl
  have hj4 : j < 4 := hl ▸ hj
  exact lbv_core hpart hwf hnc (hx0 j hj4) (hy0 j hj4) (fun m hpa hd => hxy m hpa hd j hj4) hQb hnot hj0 (hrd j hj)
    (fun e he t ht => hA e he t ht hnc _ hjB)

end readback

/-- Byte 0 of a loaded 1 is non-zero, and it is the first of the sources `B` (`id` or `take 1`). -/
theorem sel1 {B : List (Nat × BitVec 8) → List (Nat × BitVec 8)} (hB : ∀ tv r, tv ∈ B (tv :: r))
    (tvs : List (Nat × BitVec 8)) (hv : obsOf tvs = 1) (hl : tvs.length = 4) :
    ∃ j, ∃ hj : j < tvs.length, tvs[j] ∈ B tvs ∧ (tvs[j]).2 ≠ 0 := by
  obtain ⟨tv, r, rfl⟩ : ∃ tv r, tvs = tv :: r := by
    cases tvs with
    | nil => simp at hl
    | cons tv r => exact ⟨tv, r, rfl⟩
  refine ⟨0, by simp, hB tv r, fun h0 => ?_⟩
  have := PromiseMach.obsOf_b0 hv
  simp only [List.getElem_cons_zero] at h0
  rw [h0] at this; simp at this

/-- A non-zero loaded value has a non-zero byte (all sources, `B = id`). -/
theorem selNZ {v : Nat} (hv0 : v ≠ 0) (tvs : List (Nat × BitVec 8)) (hv : obsOf tvs = v) (_ : tvs.length = 4) :
    ∃ j, ∃ hj : j < tvs.length, tvs[j] ∈ id tvs ∧ (tvs[j]).2 ≠ 0 := by
  obtain ⟨p, hp, hp0⟩ := obsOf_ne0 (by rw [hv]; exact hv0)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  exact ⟨j, hj, List.getElem_mem hj, hp0⟩

/-- A load's first entry (`isLd`) reads its location. -/
theorem p0_ld {x : Int} {as0 : List Dsrc} : ∀ e0, isLd x 4 as0 e0 → ∃ tvs, e0.2 = none ∧
    labelReads e0.1 = some (x, tvs) ∧ loadLikeTvs e0.1 = some tvs ∧ tvs.length = 4 := by
  rintro _ ⟨tvs, rfl, hl⟩; exact ⟨tvs, rfl, rfl, rfl, hl⟩

/-- An AMO read half (`isAmoLd`) reads its location. -/
theorem p0_amo {aq : Bool} {x : Int} {as0 : List Dsrc} : ∀ e0, isAmoLd aq x 4 as0 e0 → ∃ tvs, e0.2 = none ∧
    labelReads e0.1 = some (x, tvs) ∧ loadLikeTvs e0.1 = some tvs ∧ tvs.length = 4 := by
  rintro _ ⟨tvs, rfl, hl⟩; exact ⟨tvs, rfl, rfl, rfl, hl⟩

/-! ## 4. View facts through the posts -/

theorem memEvS_nil : memEvS [] = [] := rfl

/-! `regv_fr`, `srcsView_reg1`, `alu_regv` and the coherence floor through the posts (`coh_*`, `cohBelow_b0`) are
Litmus/Toolkit.lean's. -/

theorem vcap_stPost (ws : PState) (a : Int) (n : Nat) (asrc vsrc : List Dsrc) (ts : Nat) :
    ws.wVcap ≤ (stPost ws a n asrc vsrc ts).wVcap := by
  show ws.wVcap ≤ (storeRun ws false (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) a n ts).wVcap
  rw [(PromiseMach.storeRun_mono ..).2.2.2.2.2.1]; omega

theorem vcap_ldPost (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) :
    ws.wVcap ≤ (ldPost ws a tvs asrc vi).wVcap := by
  show ws.wVcap ≤ max _ (loadBytes false _ ws a tvs).wVcap
  rw [(PromiseMach.loadBytes_mono ..).2.2.2.1]; omega

/-- A branch's first control label raises the capture view to the view of its first source register. -/
theorem brL_vcap (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) {rs1 : BitVec 5} (hr : rs1 ≠ 0)
    (rs2 : BitVec 5) (taken tick : Bool) :
    regv ws rs1.toNat ≤ (qWs (fpost (qpost ws LInstr) pc tvs vf) (brL rs1 rs2 taken ++ tickL tick)).wVcap := by
  unfold brL
  rw [List.cons_append, show ∀ (ws : PState) (l : PLabel) (ls : List PLabel), qWs ws (l :: ls) =
    qWs (qpost ws l) ls from fun _ _ _ => rfl]
  refine Nat.le_trans ?_ (qWs_vcap _ _)
  show regv ws rs1.toNat ≤ max (srcsView _ (dsrcsOfNums [(rs1.toNat : Int), (rs2.toNat : Int)])) _
  simp only [dsrcsOfNums, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, Hart.dsrc_reg hr]
  simp only [srcsView, List.foldr_cons, List.cons_append, dsrcView, Hart.regv_fpost, Hart.regv_LInstr]
  omega

/-- A branch target `k + d` instructions ahead. -/
theorem bTgt_at (h k d : Nat) (off : BitVec 12)
    (hoff : BitVec.signExtend 64 (off ++ 0#1) = BitVec.ofNat 64 (4 * d)) :
    Instr.bTgt (Instr.LineCov.pcAt h k) off = Instr.LineCov.pcAt h (k + d) := by
  rw [Instr.bTgt, hoff]
  apply BitVec.eq_of_toNat_eq
  simp only [Instr.LineCov.pcAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A jump target `k + d` instructions ahead. -/
theorem jTgt_at (h k d : Nat) (off : BitVec 20)
    (hoff : BitVec.signExtend 64 (off ++ 0#1) = BitVec.ofNat 64 (4 * d)) :
    Instr.jTgt (Instr.LineCov.pcAt h k) off = Instr.LineCov.pcAt h (k + d) := by
  rw [Instr.jTgt, hoff]
  apply BitVec.eq_of_toNat_eq
  simp only [Instr.LineCov.pcAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem off8 : (BitVec.ofInt 13 8 : BitVec 13) = 4#12 ++ 0#1 := by decide
theorem off16 : (BitVec.ofInt 13 16 : BitVec 13) = 8#12 ++ 0#1 := by decide
theorem offJ12 : (BitVec.ofInt 21 12 : BitVec 21) = 6#20 ++ 0#1 := by decide

/-- A store label at a known base. -/
theorem stLab0 {g : RegFile} {rs2 rs1 : BitVec 5} {a : BitVec 64} (h : uxaXget g rs1 = a) :
    stLab g 4 (BitVec.ofInt 12 0) rs2 rs1 =
      LStore false false (paZ a) (stBytes 4 (uxaXget g rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) := by
  simp only [stLab, Hart.memA0, h]

theorem amoData_length (op : amoop) (n : Nat) (x : BitVec 64) (b : Nat → BitVec 8) :
    (Instr.amoData op n x b).length = n := Emit.wbytesLength n _

theorem lowL_amo {op : amoop} {rl : Bool} {a : BitVec 64} {x : BitVec 64} {b : Nat → BitVec 8}
    {as1 vs1 : List Dsrc} (h : paZ a + 4 ≤ (codeBase 0 : Int)) :
    LowL (LAmoSt rl (paZ a) (Instr.amoData op (4 : Int).toNat x b) as1 vs1) :=
  ⟨paZ a, _, by rw [amoData_length]; exact h, .inr ⟨_, _, _, rfl⟩⟩

/-- A word answer has a first byte. -/
theorem tvs4 {ltvs : List (Nat × BitVec 8)} (h : ltvs.length = 4) : ∃ tv r, ltvs = tv :: r := by
  cases ltvs with
  | nil => simp at h
  | cons tv r => exact ⟨tv, r, rfl⟩

theorem mem_take1 {tv p : Nat × BitVec 8} {r : List (Nat × BitVec 8)} (h : p ∈ (tv :: r).take 1) : p = tv := by
  simpa using h

/-- `amoswap` of the value 1 writes the word 1. -/
theorem amoSwap_data (b : Nat → BitVec 8) : Instr.amoData .AMOSWAP (4 : Int).toNat 1#64 b = stBytes 4 1#64 := by
  show Weak.Emit.wbytes 4 ((1#64 : BitVec 64).setWidth 32) = Weak.Emit.wbytes 4 (1#64 : BitVec 64)
  decide

/-- **WSUB's reader** (hart 1 of row 52): a load of `y`, a store to `x` of the load's OWN bytes above every byte's
source (the copy), then a store of `v` to `x`. -/
def qWsub1 (M : List PMsg) (ay ax : Int) (v : BitVec 64) : Trace → Prop :=
  q3 (isLd ay 4 (Loc.ds 9)) (fun e0 e1 => isSt ax ((tvsOf e0).map Prod.snd) (Loc.ds 8) (Loc.ds 10) e1 ∧
    (noCmo M → ∀ p ∈ tvsOf e0, p.1 < tsOf e1)) (fun _ _ e2 => isSt ax (stBytes 4 v) (Loc.ds 8) (Loc.ds 28) e2)

theorem lowW_qWsub1 {M : List PMsg} {ay : Int} {v : BitVec 64} : ∀ ev, qWsub1 M ay Loc.lX v ev → LowW ev := by
  intro ev hQ e he t ht
  rcases Logic.q3_cases hQ with rfl | ⟨_, rfl, ⟨_, rfl, _⟩⟩ | ⟨_, _, rfl, ⟨_, rfl, hl⟩, ⟨⟨_, _, rfl⟩, _⟩⟩ |
    ⟨_, _, _, rfl, ⟨_, rfl, hl⟩, ⟨⟨_, _, rfl⟩, _⟩, ⟨_, _, rfl⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl
    · cases ht
    · exact ⟨Loc.lX, _, by simp only [List.length_map, tvsOf, readsOf, labelReads, hl]; decide, .inl ⟨_, _, rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · exact ⟨Loc.lX, _, by simp only [List.length_map, tvsOf, readsOf, labelReads, hl]; decide, .inl ⟨_, _, rfl⟩⟩
    · exact lowL_st (by decide)

/-! ## 5. The harts, in the logic -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

open Weak.Litmus.Hart (se0 memA0 dsrc_reg pc0 endPC_eq code_eq lwI swI)
open Weak.Instr.LineCov (pcAt pcAt_succ uxaXget_wrX_ne)
open Weak.Instr (bTgt)

/-- **THE VALUE-COPY HART** `lw r,0(ra); sw r,0(rb); j .` proves `qLDv` (`hartLD` of Litmus.Harts, with the store's
data: the copied word IS the answered bytes, `stBytes_ldVal`). -/
theorem hartLDv {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (r ra rb : BitVec 5) {xa xb : BitVec 64} (hprog : Pg.prog h = [lwI r ra, swI r rb])
    (hr0 : r ≠ 0) (hne : r ≠ rb) (hrr : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f r v) r = v)
    (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb) (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLDv M (paZ xa) (paZ xb) 4 (dsrcOfNum ra.toNat) (dsrcOfNum rb.toNat)
      (dsrcOfNum r.toNat))) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have ha0 : paZ (uxaXget (Pg.file c) ra + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xa := by
    rw [se0, BitVec.add_zero, hra]
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none (Hart.enc_lw r ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (Hart.enc_lw r ra) (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hra]; exact hka)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLDv, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hb : uxaXget g1 rb = xb := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne, hrb]
  have hv : uxaXget g1 r = ldVal true 4 (la 0) := by rw [uxaXget_frame hfr1, hrr]
  have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 r.toNat := by
    intro p hp
    rw [hws1, ldW_regv _ hr0 tick]
    exact ld_ldvj rfl p hp
  iapply (wp_sw (ws := ws1) (τ := tr1) hcl1 (Hart.enc_sw r rb)
    (kpreT hP (k := 1) hh (by rw [hcode]; rfl) (Hart.enc_sw r rb) hag1 hpc1')
    (by rw [memA0, hb]; exact hkb)
    (fun tvs vf ts hst _ => by
      have hlab : stLab g1 4 (BitVec.ofInt 12 0) r rb = LStore false false (paZ xb) (ltvs0.map Prod.snd)
          (dsrcOfNum rb.toNat) (dsrcOfNum r.toNat) := by
        simp only [stLab, memA0, hb, hv, stBytes_ldVal hans0]
      rw [hlab, hev1]
      dsimp only [qLDv, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨ts, by have := hst.2.2; omega, rfl⟩, fun _ p hp => ?_⟩
      have h1 := (stOk_lt hst).2.1
      rw [dsrc_reg hr0] at h1
      have h1' : regv ws1 r.toNat < ts := by simpa [srcsView, dsrcView, regv_fr] using h1
      exact Nat.lt_of_le_of_lt (hdd p hp) h1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %ts %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag2, by rw [hpc2, hpc1', pcAt_succ, endPC_eq hprog]; rfl, hcl2⟩
  · iexact Hst

/-- **RNG's reader** `lw x10,0(x8); addi x5,x10,1; sw x5,0(x9); j .` proves `qLA` with `B = id`: the store's data
source `x5` has the view of `x10`, the load-result view, above every byte's source (the data dependency through the
ALU). -/
theorem hartRng {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.lw 10 8, Program.Asm.addi 5 10 1, Program.Asm.sw 5 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (Loc.ds 8)) id)) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  have ha0 : paZ (uxaXget (Pg.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hx]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLA, memEvS, List.filter, List.nil_append]
      exact ⟨⟨ltvs, rfl, hl⟩, fun e he => by simp at he⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hv10 : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 10 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 10).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj rfl p hp
  -- `addi x5,x10,1`
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hv5 : ∀ p ∈ ltvs0, p.1 ≤ regv ws2 5 := by
    intro p hp
    rw [hws2]
    show p.1 ≤ regv _ (r5 5).toNat
    rw [alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_pos rfl]
    show p.1 ≤ srcsView _ [.DReg 10]
    rw [srcsView_reg1]
    exact hv10 p hp
  have hy2 : uxaXget g2 (r5 9) = ay := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have hlab : stLab g2 4 (BitVec.ofInt 12 0) (r5 5) (r5 9) =
      LStore false false (paZ ay) (stBytes 4 (uxaXget g2 (r5 5))) (Loc.ds 9) (Loc.ds 5) := by
    simp only [stLab, memA0, hy2]
  -- `sw x5,0(x9)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [memA0, hy2]; exact hky)
    (fun tvs vf ts hst hR => by
      rw [hev2, hev1] at hR
      rw [hlab, hev2, hev1]
      simp only [memEvS_nil, List.nil_append] at hR ⊢
      refine qLA_some hR rfl (lowL_st hly) (by have := hst.2.2; omega) (fun _ p hp => ?_)
      have h1 := (stOk_lt hst).2.1
      rw [dsrc_reg (by decide), srcsView_reg1, regv_fr] at h1
      exact Nat.lt_of_le_of_lt (hv5 p hp) h1))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **LBfd's reader** `lw x10,0(x8); bnez x10,L1; li x5,1; sw x5,0(x9); j L2; L1: li x5,1; sw x5,0(x9); L2: j .`
proves `qLA` with `B = id`: on both paths the store follows the branch, whose `LCtrl` raised the capture view to the
view of `x10`, above every byte's source (rule 11, a syntactic control dependency). -/
theorem hartLbfd {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.lw 10 8, Program.Asm.bne 10 0 16, Program.Asm.addi 5 0 1, Program.Asm.sw 5 9,
      Program.Asm.j 12, Program.Asm.addi 5 0 1, Program.Asm.sw 5 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (Loc.ds 8)) id)) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  have hk1 : (Pg.code h)[1]? = some (.BTYPE (8#12 ++ 0#1, .Regidx 0#5, .Regidx (r5 10), .BNE)) := by
    rw [← off16]; exact code_k hprog (k := 1) rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  obtain ⟨hk3, w3, he3⟩ := encK hP hprog 3 rfl
  have hk4 : (Pg.code h)[4]? = some (.JAL (6#20 ++ 0#1, .Regidx 0#5)) := by
    rw [← offJ12]; exact code_k hprog (k := 4) rfl
  obtain ⟨hk5, w5, he5⟩ := encK hP hprog 5 rfl
  obtain ⟨hk6, w6, he6⟩ := encK hP hprog 6 rfl
  obtain ⟨w1, he1⟩ := enc_k hP hk1
  obtain ⟨w4, he4⟩ := enc_k hP hk4
  have ha0 : paZ (uxaXget (Pg.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hx]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLA, memEvS, List.filter, List.nil_append]
      exact ⟨⟨ltvs, rfl, hl⟩, fun e he => by simp at he⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hv10 : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 10 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 10).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj rfl p hp
  have hy1 : uxaXget g1 (r5 9) = ay := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  -- `bnez x10,L1`
  iapply (wp_btype (off := 8#12) (rs2 := 0#5) (rs1 := r5 10) (op := .BNE) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hcap2 : ∀ p ∈ ltvs0, p.1 ≤ ws2.wVcap := fun p hp =>
    Nat.le_trans (hv10 p hp) (by rw [hws2]; exact brL_vcap (rs1 := r5 10) _ _ _ _ (by decide) _ _ _)
  have hy2 : uxaXget g2 (r5 9) = ay := by rw [uxaXget_frame hfr2, hy1]
  have hne2 : memEvS tr2 ≠ [] := by rw [hev2, hev1]; simp
  have hh2 : (memEvS tr2).head? = some (LLoad false false (paZ ax) ltvs0 (Loc.ds 8), none) := by
    rw [hev2, hev1]; rfl
  split at hpc2
  · -- taken: `L1: li x5,1; sw x5,0(x9)`
    have hpc2' : g2 .PC = pcAt h 5 := by rw [hpc2, hpc1', bTgt_at h 1 4 _ (by decide)]
    iapply (wp_addi (ws := ws2) (τ := tr2) hcl2 he5 (kpreT hP hh hk5 he5 hag2 hpc2'))
    iframe Hst
    inext
    iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
    obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
    have hpc3' : g3 .PC = pcAt h 6 := by rw [hpc3, hpc2', pcAt_succ]
    have hy3 : uxaXget g3 (r5 9) = ay := by rw [uxaXget_frame hfr3, uxaXget_wrX_ne _ _ (by decide), hy2]
    have hcap3 : ∀ p ∈ ltvs0, p.1 ≤ ws3.wVcap := fun p hp =>
      Nat.le_trans (hcap2 p hp) (by rw [hws3]; exact qWs_vcap (fpost (qpost ws2 LInstr) _ _ _) _)
    iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he6 (kpreT hP hh hk6 he6 hag3 hpc3') (by rw [memA0, hy3]; exact hky)
      (fun tvs vf ts hst hR => by
        rw [stLab0 hy3, hev3]
        rw [hev3] at hR
        refine qLA_some hR hh2 (lowL_st hly) (by have := hst.2.2; omega) (fun _ p hp => ?_)
        have h1 := (stOk_lt hst).2.2.1
        rw [fr_vcap] at h1
        exact Nat.lt_of_le_of_lt (hcap3 p hp) h1))
    iframe Hst
    inext
    iintro %tick4 %tvs4 %vf4 %ts %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
    obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
    iapply (wp_spinP hP hh)
    · ipureintro
      exact ⟨hag4, by rw [hpc4, hpc3', pcAt_succ, endPC_eq hprog]; rfl, hcl4⟩
    · iexact Hst
  · -- not taken: `li x5,1; sw x5,0(x9); j L2`
    have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
    iapply (wp_addi (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2'))
    iframe Hst
    inext
    iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
    obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
    have hpc3' : g3 .PC = pcAt h 3 := by rw [hpc3, hpc2', pcAt_succ]
    have hy3 : uxaXget g3 (r5 9) = ay := by rw [uxaXget_frame hfr3, uxaXget_wrX_ne _ _ (by decide), hy2]
    have hcap3 : ∀ p ∈ ltvs0, p.1 ≤ ws3.wVcap := fun p hp =>
      Nat.le_trans (hcap2 p hp) (by rw [hws3]; exact qWs_vcap (fpost (qpost ws2 LInstr) _ _ _) _)
    iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he3 (kpreT hP hh hk3 he3 hag3 hpc3') (by rw [memA0, hy3]; exact hky)
      (fun tvs vf ts hst hR => by
        rw [stLab0 hy3, hev3]
        rw [hev3] at hR
        refine qLA_some hR hh2 (lowL_st hly) (by have := hst.2.2; omega) (fun _ p hp => ?_)
        have h1 := (stOk_lt hst).2.2.1
        rw [fr_vcap] at h1
        exact Nat.lt_of_le_of_lt (hcap3 p hp) h1))
    iframe Hst
    inext
    iintro %tick4 %tvs4 %vf4 %ts %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
    obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
    have hpc4' : g4 .PC = pcAt h 4 := by rw [hpc4, hpc3', pcAt_succ]
    -- `j L2`
    iapply (wp_jal (off := 6#20) hcl4 he4 (kpreT hP hh hk4 he4 hag4 hpc4'))
    iframe Hst
    inext
    iintro %tick5 %tvs5 %vf5 %g5 %tr5 %ws5 %hend5 %_ %_ Hst
    obtain ⟨hpc5, hag5, _, hcl5⟩ := hend5
    iapply (wp_spinP hP hh)
    · ipureintro
      exact ⟨hag5, by rw [hpc5, hpc4', jTgt_at h 4 3 _ (by decide), endPC_eq hprog]; rfl, hcl5⟩
    · iexact Hst

/-- **SEQ's reader** `lw x10,0(x8); li x5,1; beq x10,x5,L; sw x5,0(x8); L: lw x11,0(x8); sw x11,0(x9); j .`
proves `qLA` with `B = id`: every store follows the branch, whose `LCtrl` raised the capture view to the view of
`x10`, above every byte's source (rule 11); the capture view only grows through the store and the load. -/
theorem hartSeq {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.lw 10 8, Program.Asm.addi 5 0 1, Program.Asm.beq 10 5 8, Program.Asm.sw 5 8,
      Program.Asm.lw 11 8, Program.Asm.sw 11 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hlx : paZ ax + 4 ≤ (codeBase 0 : Int)) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (Loc.ds 8)) id)) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  have hk2 : (Pg.code h)[2]? = some (.BTYPE (4#12 ++ 0#1, .Regidx (r5 5), .Regidx (r5 10), .BEQ)) := by
    rw [← off8]; exact code_k hprog (k := 2) rfl
  obtain ⟨hk3, w3, he3⟩ := encK hP hprog 3 rfl
  obtain ⟨hk4, w4, he4⟩ := encK hP hprog 4 rfl
  obtain ⟨hk5, w5, he5⟩ := encK hP hprog 5 rfl
  obtain ⟨w2, he2⟩ := enc_k hP hk2
  have ha0 : paZ (uxaXget (Pg.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hx]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLA, memEvS, List.filter, List.nil_append]
      exact ⟨⟨ltvs, rfl, hl⟩, fun e he => by simp at he⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hv10 : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 10 := by
    intro p hp
    rw [hws1]
    show p.1 ≤ regv _ (r5 10).toNat
    rw [ldW_regv _ (by decide) tick]
    exact ld_ldvj rfl p hp
  have hx1 : uxaXget g1 (r5 8) = ax := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx]
  have hy1 : uxaXget g1 (r5 9) = ay := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have hne1 : memEvS tr1 ≠ [] := by rw [hev1]; simp
  have hh1 : (memEvS tr1).head? = some (LLoad false false (paZ ax) ltvs0 (Loc.ds 8), none) := by rw [hev1]; rfl
  -- `li x5,1`
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hv10' : ∀ p ∈ ltvs0, p.1 ≤ regv ws2 10 := by
    intro p hp
    rw [hws2, alu_regv _ _ _ _ (by decide) _ _ _ (by decide) (by decide), if_neg (by decide)]
    exact hv10 p hp
  have hx2 : uxaXget g2 (r5 8) = ax := by rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), hx1]
  have hy2 : uxaXget g2 (r5 9) = ay := by rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), hy1]
  -- `beq x10,x5,L`
  iapply (wp_btype (off := 4#12) (rs2 := r5 5) (rs1 := r5 10) (op := .BEQ) hcl2 he2
    (kpreT hP hh hk2 he2 hag2 hpc2'))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  have hcap3 : ∀ p ∈ ltvs0, p.1 ≤ ws3.wVcap := fun p hp =>
    Nat.le_trans (hv10' p hp) (by rw [hws3]; exact brL_vcap (rs1 := r5 10) _ _ _ _ (by decide) _ _ _)
  have hx3 : uxaXget g3 (r5 8) = ax := by rw [uxaXget_frame hfr3, hx2]
  have hy3 : uxaXget g3 (r5 9) = ay := by rw [uxaXget_frame hfr3, hy2]
  -- the tail `L: lw x11,0(x8); sw x11,0(x9); j .` from a state at `L` whose capture view holds the sources
  have tail : ∀ (g : RegFile) (ix : Ix) (ws : PState) (τ : Trace) (mt : Bool), bndClean ix → g .PC = pcAt h 4 →
      agree (mPin mt) g → uxaXget g (r5 8) = ax → uxaXget g (r5 9) = ay → (∀ p ∈ ltvs0, p.1 ≤ ws.wVcap) →
      memEvS τ ≠ [] → (memEvS τ).head? = some (LLoad false false (paZ ax) ltvs0 (Loc.ds 8), none) →
      ⊢@{IProp GF} hartSt γ ws τ -∗
        wpH γ ⟨Pr, Pg.img, M, h⟩ (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (Loc.ds 8)) id)) ⟨c, .pure (), g, none, ix⟩ := by
    intro g ix ws τ mt hcl hpc hag hxg hyg hcap hne hhd
    iintro Hst
    iapply (wp_lw (ws := ws) (τ := τ) hcl he4 (kpreT hP hh hk4 he4 hag hpc)
      (by rw [se0, BitVec.add_zero, hxg]; exact hkx)
      (fun tvs vf ltvs vi hl _ hR => qLA_none hR hne _))
    iframe Hst
    inext
    iintro %tickA %laA %tvsA %vfA %ltvsA %viA %gA %trA %wsA %_ %_ %hendA %hevA %hwsA Hst
    obtain ⟨hpcA, hagA, hfrA, hclA⟩ := hendA
    have hpcA' : gA .PC = pcAt h 5 := by rw [hpcA, hpc, pcAt_succ]
    have hyA : uxaXget gA (r5 9) = ay := by rw [uxaXget_frame hfrA, uxaXget_wrX_ne _ _ (by decide), hyg]
    have hcapA : ∀ p ∈ ltvs0, p.1 ≤ wsA.wVcap := fun p hp => Nat.le_trans (hcap p hp) (by
      rw [hwsA]
      exact Nat.le_trans (vcap_ldPost (fr ws _ _ _) _ _ _ _) (qWs_vcap _ _))
    iapply (wp_sw (ws := wsA) (τ := trA) hclA he5 (kpreT hP hh hk5 he5 hagA hpcA') (by rw [memA0, hyA]; exact hky)
      (fun tvs vf ts hst hR => by
        rw [stLab0 hyA]
        refine qLA_some hR (by rw [hevA, List.head?_append, hhd]; rfl) (lowL_st hly) (by have := hst.2.2; omega)
          (fun _ p hp => ?_)
        have h1 := (stOk_lt hst).2.2.1
        rw [fr_vcap] at h1
        exact Nat.lt_of_le_of_lt (hcapA p hp) h1))
    iframe Hst
    inext
    iintro %tickB %tvsB %vfB %ts %gB %trB %wsB %_ %hendB %_ %_ Hst
    obtain ⟨hpcB, hagB, _, hclB⟩ := hendB
    iapply (wp_spinP hP hh)
    · ipureintro
      exact ⟨hagB, by rw [hpcB, hpcA', pcAt_succ, endPC_eq hprog]; rfl, hclB⟩
    · iexact Hst
  split at hpc3
  · -- taken: straight to `L`
    iapply (tail g3 _ ws3 tr3 _ hcl3 (by rw [hpc3, hpc2', bTgt_at h 2 2 _ (by decide)]) hag3 hx3 hy3 hcap3
      (by rw [hev3, hev2]; exact hne1) (by rw [hev3, hev2]; exact hh1))
    iexact Hst
  · -- not taken: `sw x5,0(x8)`, then `L`
    have hpc3' : g3 .PC = pcAt h 3 := by rw [hpc3, hpc2', pcAt_succ]
    iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he3 (kpreT hP hh hk3 he3 hag3 hpc3') (by rw [memA0, hx3]; exact hkx)
      (fun tvs vf ts hst hR => by
        rw [stLab0 hx3]
        refine qLA_some hR (by rw [hev3, hev2]; exact hh1) (lowL_st hlx) (by have := hst.2.2; omega)
          (fun _ p hp => ?_)
        have h1 := (stOk_lt hst).2.2.1
        rw [fr_vcap] at h1
        exact Nat.lt_of_le_of_lt (hcap3 p hp) h1))
    iframe Hst
    inext
    iintro %tick4 %tvs4 %vf4 %ts %g4 %tr4 %ws4 %_ %hend4 %hev4 %hws4 Hst
    obtain ⟨hpc4, hag4, hfr4, hcl4⟩ := hend4
    iapply (tail g4 _ ws4 tr4 _ hcl4 (by rw [hpc4, hpc3', pcAt_succ]) hag4 (by rw [uxaXget_frame hfr4, hx3])
      (by rw [uxaXget_frame hfr4, hy3])
      (fun p hp => Nat.le_trans (hcap3 p hp) (by
        rw [hws4]; exact Nat.le_trans (vcap_stPost (fr ws3 _ _ _) _ _ _ _ _) (qWs_vcap _ _)))
      (by rw [hev4]; simp)
      (by rw [hev4, List.head?_append, hev3, hev2, hh1]; rfl))
    iexact Hst

/-- **ARM-weak's writer** `lw x10,0(x8); li x5,1; sw x5,0(x8); j .` proves `qLA` with `B = take 1`: COH — the load
raised the coherence floor of `x` to its byte-0 source, the store to `x` is above it. -/
theorem hartArm0 {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.lw 10 8, Program.Asm.addi 5 0 1, Program.Asm.sw 5 8])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hkx : KAddr ax 4) (hlx : paZ ax + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (Loc.ds 8)) (·.take 1)))
      (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  have ha0 : paZ (uxaXget (Pg.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hx]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLA, memEvS, List.filter, List.nil_append]
      exact ⟨⟨ltvs, rfl, hl⟩, fun e he => by simp at he⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  rw [ha0] at hws1
  obtain ⟨⟨s0, b0⟩, r0, rfl⟩ := tvs4 hans0.1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hcoh1 : s0 ≤ coh ws1 (paZ ax) := by
    rw [hws1, coh_qWs]; exact coh_ldPost _ _ _ _ _ _ _
  -- `li x5,1`
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hx2 : uxaXget g2 (r5 8) = ax := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx]
  have hcoh2 : s0 ≤ coh ws2 (paZ ax) := by rw [hws2, coh_qWs]; exact hcoh1
  -- `sw x5,0(x8)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [memA0, hx2]; exact hkx)
    (fun tvs vf ts hst hR => by
      rw [stLab0 hx2]
      refine qLA_some hR (by rw [hev2, hev1]; rfl) (lowL_st hlx) (by have := hst.2.2; omega) (fun _ p hp => ?_)
      have hlt := cohBelow_b0 hst.2.1 (Nat.lt_of_lt_of_eq (by decide) (Emit.wbytesLength 4 _).symm)
      rw [memA0, hx2] at hlt
      rw [mem_take1 hp]
      exact Nat.lt_of_le_of_lt hcoh2 hlt))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **LBa's reader** `amoor.w.aq x10,x0,(x8); li x5,1; sw x5,0(x9); j .` proves `qLA` with `B = take 1` and the
AMO read first: the AMO's write is above its read's byte-0 source (`amoOk_src0`), and its ACQUIRE raises the store
floor to the AMO's write (`amoStPost_ts`), below the store (rule 5). -/
theorem hartAcq {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.amoor 4 10 0 8 (aq := true), Program.Asm.addi 5 0 1, Program.Asm.sw 5 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hlx : paZ ax + 4 ≤ (codeBase 0 : Int)) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLA M (isAmoLd true (paZ ax) 4 (Loc.ds 8)) (·.take 1)))
      (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  -- `amoor.w.aq x10,x0,(x8)`
  iapply (wp_amo (op := .AMOOR) (fun e => by cases e) (.inl rfl) (ws := psInit) (τ := []) bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (by rw [hx]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hx]
      dsimp only [qLA, memEvS, List.filter, List.nil_append]
      exact ⟨⟨ltvs, rfl, hl⟩, fun e he => by simp at he⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs4 hans.1
      rw [hx] at hamo ⊢
      dsimp only [qLA, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨_, rfl, hans.1⟩, fun e he t ht => ?_⟩
      rw [List.mem_singleton] at he
      subst he
      cases ht
      refine ⟨lowL_amo hlx, Nat.lt_of_le_of_lt (Nat.zero_le _) (amoOk_lt hamo).1, fun hnc p hp => ?_⟩
      rw [mem_take1 hp]
      exact amoOk_src0 hnc hamo))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %ts0 %g1 %tr1 %ws1 %hans0 %hamo0 %hend1 %hcl1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1⟩ := hend1
  obtain ⟨⟨s0, b0⟩, r0, rfl⟩ := tvs4 hans0.1
  rw [hx] at hev1 hamo0
  have hsrc : noCmo M → s0 < ts0 := fun hnc => amoOk_src0 hnc hamo0
  have hvw1 : ts0 ≤ ws1.wVwNew := by
    rw [hws1]
    refine Nat.le_trans ?_ (qWs_v _ _).2.2.2.2
    exact ((amoStPost_ts _ _ _ _ _ _ _).2.2.2 rfl).2
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  -- `li x5,1`
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hy2 : uxaXget g2 (r5 9) = ay := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have hvw2 : ts0 ≤ ws2.wVwNew := by
    rw [hws2]; exact Nat.le_trans hvw1 (qWs_v (fpost (qpost ws1 LInstr) _ _ _) _).2.2.2.2
  -- `sw x5,0(x9)`
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [memA0, hy2]; exact hky)
    (fun tvs vf ts hst hR => by
      rw [stLab0 hy2]
      refine qLA_some hR (by rw [hev2, hev1]; rfl) (lowL_st hly) (by have := hst.2.2; omega) (fun hnc p hp => ?_)
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      rw [mem_take1 hp]
      exact Nat.lt_trans (hsrc hnc) (Nat.lt_of_le_of_lt hvw2 h1)))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **LBr's reader** `lw x10,0(x8); li x5,1; amoswap.w.rl x0,x5,(x9); j .` proves `qLA` with `B = take 1`: the load
raised the load view `vrOld` to its byte-0 source (`ld_b0`), and the AMO's RELEASE write is above `vrOld`
(`amoOk_lt`, rule 7). -/
theorem hartRel {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.lw 10 8, Program.Asm.addi 5 0 1, Program.Asm.amoswap 4 0 5 9 (rl := true)])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (Loc.ds 8)) (·.take 1)))
      (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  have ha0 : paZ (uxaXget (Pg.file c) (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hx]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [qLA, memEvS, List.filter, List.nil_append]
      exact ⟨⟨ltvs, rfl, hl⟩, fun e he => by simp at he⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  obtain ⟨⟨s0, b0⟩, r0, rfl⟩ := tvs4 hans0.1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hvr1 : noCmo M → s0 ≤ ws1.wVrOld := fun hnc => by
    rw [hws1, (qWs_v _ _).1]; exact ld_b0 (w := ⟨Pr, Pg.img, M, h⟩) hnc hld0 rfl
  -- `li x5,1`
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hy2 : uxaXget g2 (r5 9) = ay := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have hvr2 : noCmo M → s0 ≤ ws2.wVrOld := fun hnc => by
    rw [hws2, (qWs_v _ _).1]; exact hvr1 hnc
  have hne2 : memEvS tr2 ≠ [] := by rw [hev2, hev1]; simp
  have hh2 : (memEvS tr2).head? = some (LLoad false false (paZ ax) ((s0, b0) :: r0) (Loc.ds 8), none) := by
    rw [hev2, hev1]; rfl
  -- `amoswap.w.rl x0,x5,(x9)`
  iapply (wp_amo (op := .AMOSWAP) (fun e => by cases e) (.inl rfl) (ws := ws2) (τ := tr2) hcl2 he2
    (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [hy2]; exact hky)
    (fun tvs vf ltvs vi hl _ hR => qLA_none hR hne2 _)
    (fun la tvs vf ltvs vi ts hans hamo hR => by
      refine qLA_amo hR hh2 _ (lowL_amo (by rw [hy2]; exact hly))
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (amoOk_lt hamo).1) (fun hnc p hp => ?_)
      have h1 := ((amoOk_lt hamo).2.2.2 rfl).1
      rw [(fr_v ..).1] at h1
      rw [mem_take1 hp]
      exact Nat.lt_of_le_of_lt (hvr2 hnc) h1))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs3 %vi3 %ts3 %g3 %tr3 %ws3 %_ %_ %hend3 %hcl3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **COH's hart** `li x5,v; sw x5,0(x8); lw x10,0(x8); j .` proves `qWR x x` (COH: the store raised the coherence
floor of `x` to its timestamp, the load's byte-0 source sees no write to `x` between it and the store;
RowCo's `hart_SL` with the `li`). -/
theorem hartCoh {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax vv : BitVec 64} {imm : Int}
    (hprog : Pg.prog h = [Program.Asm.addi 5 0 imm, Program.Asm.sw 5 8, Program.Asm.lw 10 8])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hkx : KAddr ax 4)
    (hv : ∀ f : RegFile, uxaXget (wrX f (r5 5)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 imm))) (r5 5) = vv) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (Logic.qWR M (paZ ax) (paZ ax) 4 (stBytes 4 vv) (Loc.ds 8) (Loc.ds 5)
      (Loc.ds 8))) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  -- `li x5,v`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %g1 %tr1 %ws1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hx1 : uxaXget g1 (r5 8) = ax := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx]
  have hv1 : uxaXget g1 (r5 5) = vv := by rw [uxaXget_frame hfr1, hv]
  -- `sw x5,0(x8)`
  iapply (wp_sw (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1') (by rw [memA0, hx1]; exact hkx)
    (fun tvs vf ts hst _ => by
      rw [stLab0 hx1, hv1, hev1]
      dsimp only [Logic.qWR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %t0 %g2 %tr2 %ws2 %hst1 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [stLab0 hx1, hv1, hev1] at hev2
  rw [memA0, hx1] at hws2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hx2 : uxaXget g2 (r5 8) = ax := by rw [uxaXget_frame hfr2, hx1]
  have hcoh : t0 ≤ coh ws2 (paZ ax) := by
    rw [hws2, coh_qWs]
    exact coh_stPost _ _ (Nat.lt_of_lt_of_eq (by decide) (Emit.wbytesLength 4 _).symm) _ _ _
  have ha2 : paZ (uxaXget g2 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx2]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2')
    (by rw [se0, BitVec.add_zero, hx2]; exact hkx)
    (fun tvs vf ltvs vi hl hld _ => by
      have hord : noCmo M → ¬ writesIn M (paZ ax) (src0 (LLoad false false (paZ ax) ltvs (Loc.ds 8), none)) t0 := by
        intro hnc
        obtain ⟨⟨s1, b1⟩, r1, rfl⟩ := tvs4 hl
        have hw := (PromiseMach.loadOk_b0nc hnc hld.1).2
        rw [coh_fr, ha2] at hw
        exact fun hwi => hw (PromiseMach.writesIn_mono hwi (Nat.le_trans hcoh (Nat.le_max_right _ _)))
      rw [ldLab, ha2, hev2]
      dsimp only [Logic.qWR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨t0, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩, hord⟩))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs3 %vi3 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **RAM-AQ's writer** `li x5,1; amoswap.w.aq x10,x5,(x8); li x7,1; sw x7,0(x9); j .` proves `qAW` (Logic.Excl):
the AMO's ACQUIRE raises the store floor to its write (`amoStPost_ts`), below the store (rule 5). -/
theorem hartRamAq {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.addi 5 0 1, Program.Asm.amoswap 4 10 5 8 (aq := true), Program.Asm.addi 7 0 1,
      Program.Asm.sw 7 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4)
    (hv5 : ∀ f : RegFile, uxaXget (wrX f (r5 5)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 1))) (r5 5) = 1#64)
    (hv7 : ∀ f : RegFile, uxaXget (wrX f (r5 7)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 1))) (r5 7) = 1#64) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (Logic.qAW (paZ ax) (paZ ay) 4 true false (· = stBytes 4 1#64)
      (stBytes 4 1#64) (Loc.ds 8) (Loc.ds 5) (Loc.ds 9) (Loc.ds 7))) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  obtain ⟨hk3, w3, he3⟩ := encK hP hprog 3 rfl
  -- `li x5,1`
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %g1 %tr1 %ws1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hx1 : uxaXget g1 (r5 8) = ax := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx]
  have hy1 : uxaXget g1 (r5 9) = ay := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have h51 : uxaXget g1 (r5 5) = 1#64 := by rw [uxaXget_frame hfr1, hv5]
  -- `amoswap.w.aq x10,x5,(x8)`
  iapply (wp_amo (op := .AMOSWAP) (fun e => by cases e) (.inl rfl) (ws := ws1) (τ := tr1) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 hpc1') (by rw [hx1]; exact hkx)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [hx1, hev1]
      dsimp only [Logic.qAW, Logic.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      rw [hx1, h51, amoSwap_data, hev1]
      dsimp only [Logic.qAW, Logic.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs, rfl, hans.1⟩, _, ⟨ts, Nat.lt_of_le_of_lt (Nat.zero_le _) (amoOk_lt hamo).1, rfl⟩, rfl⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs0 %vi0 %ts0 %g2 %tr2 %ws2 %hans0 %hamo0 %hend2 %hcl2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2⟩ := hend2
  rw [hx1, h51, amoSwap_data, hev1] at hev2
  have hts0 : 0 < ts0 := Nat.lt_of_le_of_lt (Nat.zero_le _) (amoOk_lt hamo0).1
  have hvw2 : ts0 ≤ ws2.wVwNew := by
    rw [hws2]
    refine Nat.le_trans ?_ (qWs_v _ _).2.2.2.2
    exact ((amoStPost_ts _ _ _ _ _ _ _).2.2.2 rfl).2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hy2 : uxaXget g2 (r5 9) = ay := by rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), hy1]
  -- `li x7,1`
  iapply (wp_addi (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2'))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %g3 %tr3 %ws3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  have hpc3' : g3 .PC = pcAt h 3 := by rw [hpc3, hpc2', pcAt_succ]
  have hy3 : uxaXget g3 (r5 9) = ay := by rw [uxaXget_frame hfr3, uxaXget_wrX_ne _ _ (by decide), hy2]
  have h73 : uxaXget g3 (r5 7) = 1#64 := by rw [uxaXget_frame hfr3, hv7]
  have hvw3 : ts0 ≤ ws3.wVwNew := by
    rw [hws3]; exact Nat.le_trans hvw2 (qWs_v (fpost (qpost ws2 LInstr) _ _ _) _).2.2.2.2
  -- `sw x7,0(x9)`
  iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he3 (kpreT hP hh hk3 he3 hag3 hpc3') (by rw [memA0, hy3]; exact hky)
    (fun tvs vf ts hst _ => by
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      rw [stLab0 hy3, h73, hev3, hev2]
      dsimp only [Logic.qAW, Logic.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨_, ⟨ts0, hts0, rfl⟩, rfl⟩, ⟨ts, by omega, rfl⟩,
        by simp only [tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %ts %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag4, by rw [hpc4, hpc3', pcAt_succ, endPC_eq hprog]; rfl, hcl4⟩
  · iexact Hst

/-- **WSUB's writer** `li x6,3; li x7,1; sw x6,0(x8); fence w,w; sw x7,0(x9); j .` proves `qWW` (Litmus.Harts's
`hartWW` after the two `li`s: the fence orders the stores). -/
theorem hartWsub0 {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.addi 6 0 3, Program.Asm.addi 7 0 1, Program.Asm.sw 6 8, Program.Asm.fWW,
      Program.Asm.sw 7 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4)
    (hv6 : ∀ f : RegFile, uxaXget (wrX f (r5 6)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 3))) (r5 6) = 3#64)
    (hv7 : ∀ f : RegFile, uxaXget (wrX f (r5 7)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 1))) (r5 7) = 1#64) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (PromiseMach.qWW (paZ ax) (paZ ay) (stBytes 4 3#64) (stBytes 4 1#64) (Loc.ds 8)
      (Loc.ds 6) (Loc.ds 9) (Loc.ds 7))) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  obtain ⟨hk3, w3, he3⟩ := encK hP hprog 3 rfl
  obtain ⟨hk4, w4, he4⟩ := encK hP hprog 4 rfl
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %g1 %tr1 %ws1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  iapply (wp_addi (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hx2 : uxaXget g2 (r5 8) = ax := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx]
  have h62 : uxaXget g2 (r5 6) = 3#64 := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, hv6]
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [memA0, hx2]; exact hkx)
    (fun tvs vf ts hst _ => by
      rw [stLab0 hx2, h62, hev2, hev1]
      dsimp only [PromiseMach.qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %tx %g3 %tr3 %ws3 %hst3 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  rw [stLab0 hx2, h62, hev2, hev1] at hev3
  have hpc3' : g3 .PC = pcAt h 3 := by rw [hpc3, hpc2', pcAt_succ]
  iapply (wp_fence (pred := 1#4) (succ := 1#4) hcl3 he3 (.inr (by decide)) (kpreT hP hh hk3 he3 hag3 hpc3'))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %g4 %tr4 %ws4 %hend4 %hev4 %hws4 Hst
  obtain ⟨hpc4, hag4, hfr4, hcl4⟩ := hend4
  have hpc4' : g4 .PC = pcAt h 4 := by rw [hpc4, hpc3', pcAt_succ]
  have hy4 : uxaXget g4 (r5 9) = ay := by rw [uxaXget_frame hfr4, uxaXget_frame hfr3, uxaXget_frame hfr2,
    uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have h74 : uxaXget g4 (r5 7) = 1#64 := by rw [uxaXget_frame hfr4, uxaXget_frame hfr3, uxaXget_frame hfr2, hv7]
  have hvw : tx ≤ ws4.wVwNew := by
    rw [hws4, show Instr.fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick4) false false)
    rw [(fpost_v ..).2.1, hws3, (qWs_v ..).2.1]
    exact stPost_vw ..
  iapply (wp_sw (ws := ws4) (τ := tr4) hcl4 he4 (kpreT hP hh hk4 he4 hag4 hpc4') (by rw [memA0, hy4]; exact hky)
    (fun tvs vf ts hst _ => by
      rw [stLab0 hy4, h74, hev4, hev3]
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      dsimp only [PromiseMach.qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨tx, by have := hst3.2.2; omega, rfl⟩, ⟨ts, by omega, rfl⟩, by simp only [tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick5 %tvs5 %vf5 %ty %g5 %tr5 %ws5 %_ %hend5 %_ %_ Hst
  obtain ⟨hpc5, hag5, _, hcl5⟩ := hend5
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag5, by rw [hpc5, hpc4', pcAt_succ, endPC_eq hprog]; rfl, hcl5⟩
  · iexact Hst

/-- **WSUB's reader** `li x28,2; lw x10,0(x9); sw x10,0(x8); sw x28,0(x8); j .` proves `qWsub1`: the copy is data
dependent on the load (every byte's source below its store), then the store of 2. -/
theorem hartWsub1 {Pg : Program} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Program.Asm.addi 28 0 2, Program.Asm.lw 10 9, Program.Asm.sw 10 8, Program.Asm.sw 28 8])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4)
    (hv28 : ∀ f : RegFile, uxaXget (wrX f (r5 28)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 2))) (r5 28) = 2#64) :
    ⊢@{IProp GF} Logic.wp Pr Pg.img M h (ΨR Pg.txt (qWsub1 M (paZ ay) (paZ ax) 2#64)) (hartInit c (Pg.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  obtain ⟨hk0, w0, he0⟩ := encK hP hprog 0 rfl
  obtain ⟨hk1, w1, he1⟩ := encK hP hprog 1 rfl
  obtain ⟨hk2, w2, he2⟩ := encK hP hprog 2 rfl
  obtain ⟨hk3, w3, he3⟩ := encK hP hprog 3 rfl
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %g1 %tr1 %ws1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hy1 : uxaXget g1 (r5 9) = ay := by rw [uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hy]
  have ha1 : paZ (uxaXget g1 (r5 9) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ay := by
    rw [se0, BitVec.add_zero, hy1]
  have hf1 : ∀ pc tvs vf, (fr ws1 pc tvs vf).wFwd = ∅ := fun pc tvs vf => by
    rw [(fr_v ..).2.2.1, hws1, (qWs_v ..).2.2.1]; rfl
  iapply (wp_lw (ws := ws1) (τ := tr1) hcl1 he1 (kpreT hP hh hk1 he1 hag1 hpc1')
    (by rw [se0, BitVec.add_zero, hy1]; exact hky)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha1, hev1]
      dsimp only [qWsub1, Logic.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick2 %la %tvs2 %vf2 %ltvs0 %vi0 %g2 %tr2 %ws2 %hans0 %hld0 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  rw [ldLab, ha1, hev1] at hev2
  have hpc2' : g2 .PC = pcAt h 2 := by rw [hpc2, hpc1', pcAt_succ]
  have hx2 : uxaXget g2 (r5 8) = ax := by
    rw [uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, uxaXget_wrX_ne _ _ (by decide), hx]
  have hv10 : uxaXget g2 (r5 10) = ldVal true 4 (la 0) := by
    rw [uxaXget_frame hfr2]
    exact (fun (f : RegFile) (v : BitVec 64) => (rfl : uxaXget (wrX f (r5 10) v) (r5 10) = v)) _ _
  have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws2 10 := fun p hp => by
    rw [hws2]; show p.1 ≤ regv _ (r5 10).toNat; rw [ldW_regv _ (by decide) tick2]; exact ld_ldvj (hf1 _ _ _) p hp
  have hdep : ∀ {pc tvs vf a d ts}, StOk ⟨Pr, Pg.img, M, h⟩ (fr ws2 pc tvs vf) a d (dsrcOfNum (r5 8).toNat)
      (dsrcOfNum (r5 10).toNat) ts →
      ∀ p ∈ ltvs0, p.1 < ts := fun hst p hp => by
    have h1 := (stOk_lt hst).2.1
    rw [dsrc_reg (by decide), srcsView_reg1, regv_fr] at h1
    exact Nat.lt_of_le_of_lt (hdd p hp) h1
  have hlab2 : stLab g2 4 (BitVec.ofInt 12 0) (r5 10) (r5 8) =
      LStore false false (paZ ax) (ltvs0.map Prod.snd) (Loc.ds 8) (Loc.ds 10) := by
    rw [stLab0 hx2, hv10, stBytes_ldVal hans0]
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [memA0, hx2]; exact hkx)
    (fun tvs vf ts hst _ => by
      rw [hlab2, hev2]
      dsimp only [qWsub1, Logic.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨ts, by have := hst.2.2; omega, rfl⟩, fun _ => hdep hst⟩))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %t1 %g3 %tr3 %ws3 %hst2 %hend3 %hev3 %hws3 Hst
  obtain ⟨hpc3, hag3, hfr3, hcl3⟩ := hend3
  rw [hlab2, hev2] at hev3
  have hpc3' : g3 .PC = pcAt h 3 := by rw [hpc3, hpc2', pcAt_succ]
  have hx3 : uxaXget g3 (r5 8) = ax := by rw [uxaXget_frame hfr3, hx2]
  have h283 : uxaXget g3 (r5 28) = 2#64 := by
    rw [uxaXget_frame hfr3, uxaXget_frame hfr2, uxaXget_wrX_ne _ _ (by decide), uxaXget_frame hfr1, hv28]
  iapply (wp_sw (ws := ws3) (τ := tr3) hcl3 he3 (kpreT hP hh hk3 he3 hag3 hpc3') (by rw [memA0, hx3]; exact hkx)
    (fun tvs vf ts hst _ => by
      rw [stLab0 hx3, h283, hev3]
      dsimp only [qWsub1, Logic.q3, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨ltvs0, rfl, hans0.1⟩, ⟨⟨t1, by have := hst2.2.2; omega, rfl⟩, fun _ => hdep hst2⟩,
        ⟨ts, by have := hst.2.2; omega, rfl⟩⟩))
  iframe Hst
  inext
  iintro %tick4 %tvs4 %vf4 %t2 %g4 %tr4 %ws4 %_ %hend4 %_ %_ Hst
  obtain ⟨hpc4, hag4, _, hcl4⟩ := hend4
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag4, by rw [hpc4, hpc3', pcAt_succ, endPC_eq hprog]; rfl, hcl4⟩
  · iexact Hst

end harts

/-! ## 6. The litmus locations: the image, disjointness -/

/-- The image of a program with no initial bytes holds 0 on `x`'s and `y`'s 4 bytes. -/
theorem img0 {Pr : BitVec 64 → Bool} {Pg : Program} (hm : Pg.mem = []) {d0 : DevStates} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PromiseMach.validRun (step Pr) Pg.img d0 Pg.start M run) :
    ∀ (a : Int), a = Loc.lX ∨ a = Loc.lY → ∀ j : Nat, j < 4 → run.cfg.pcImg (a + j) = some 0 := by
  intro a ha j hj
  rw [PromiseMach.validRun_img hv.1]
  exact Hart.img_low _ hm (by rcases ha with rfl | rfl <;> simp only [codeBase, Loc.lX, Loc.lY] <;> omega)

/-- A 4-byte message at `x` holds no byte of `y`, and conversely. -/
theorem offXY : ∀ (a b : Int), (a = Loc.lX ∧ b = Loc.lY ∨ a = Loc.lY ∧ b = Loc.lX) → ∀ m : PMsg, m.pa = b →
    m.data.length = 4 → ∀ j : Nat, j < 4 → m.byteAt (a + j) = none := by
  intro a b hab m hpa hd j hj
  refine Logic.byteAt_off hpa ?_
  rw [hd]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Loc.lX, Loc.lY] <;> omega

/-- **ONE SIDE OF COH**: hart `a` stored `da` to `x` then loaded `x` (`qWR x x`); it read a byte `v ≠ 0` (image 0)
that its own store does not hold; hart `b` (`qWR x x`) is the only other hart with memory entries.  Then the source
is `b`'s store, and it is above `a`'s (COH: `a`'s load sees no write between its source and its store). -/
theorem coh_side {P D : Type} {run : PFRun P D} {M : List PMsg} (hpart : PartOk run M) (hwf : run.traceWf M)
    (hnc : noCmo M) {a b : Nat} {x : Int} {da db : List (BitVec 8)} {as0 vs0 as1 bs0 ws0 bs1 : List Dsrc}
    (hQa : Logic.qWR M x x 4 da as0 vs0 as1 (memEvS (run.trace a)))
    (hQb : Logic.qWR M x x 4 db bs0 ws0 bs1 (memEvS (run.trace b)))
    (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = [])
    (hx0 : run.cfg.pcImg x = some 0) (hda : 0 < da.length) {v : Nat} (ho : run.obsLoad a 0 = some v)
    (hv0 : v % 256 ≠ 0) (hva : ∀ c, da[0]? = some c → c.toNat ≠ v % 256) :
    ∃ ta tb, (LStore false false x da as0 vs0, some ta) ∈ memEvS (run.trace a) ∧
      (LStore false false x db bs0 ws0, some tb) ∈ memEvS (run.trace b) ∧ ta < tb := by
  obtain ⟨s, c, ta, hr, hc, hta, hin, hord⟩ := Logic.qWR_out hwf (by decide) hQa ho
  obtain ⟨m, hm, hpa, hd⟩ := st_msg hwf hin
  have hbm : m.byteAt x = da[0]? := by
    have := Logic.byteAt_dat hpa 0; rw [hd] at this; simpa using this
  obtain ⟨k, rfl⟩ : ∃ k, ta = k + 1 := ⟨ta - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  have hne : s ≠ k + 1 := by
    rintro rfl
    simp only [memByte, hm, Option.bind_some, hbm] at hr
    exact hva c hr hc
  have hge : k + 1 ≤ s := by
    refine Nat.le_of_not_lt fun hlt => hord hnc (PromiseMach.writesIn_of (k := k) hm ?_ (by omega) (Nat.le_refl _))
    rw [hbm]; exact Option.isSome_iff_exists.2 ⟨_, List.getElem?_eq_getElem hda⟩
  have hc0 : c ≠ 0 := fun e => hv0 (by rw [← hc, e]; rfl)
  obtain ⟨h', e, he, het, m', hlw, hbm'⟩ := writer_of hpart hwf hr hx0 hc0
  by_cases ha : h' = a
  · subst ha; exact absurd (Logic.qWR_st_uniq hQa he het hin rfl) hne
  by_cases hb : h' = b
  · subst hb
    obtain rfl := Logic.qWR_writer hQb he het
    exact ⟨k + 1, s, hin, he, by omega⟩
  · rw [hnot h' ha hb] at he; cases he

end Weak.Litmus.ValueCopy

/-! ## 7. The rows -/

namespace Weak.Litmus

open Weak.Logic Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Dsrc)
open Weak.Litmus.ValueCopy
open Weak.Litmus.Loc (lX lY ds kaX kaY)
open Weak.PromiseMach (Trace PFRun PFRun.trace PFRun.obsLoad isLd tvsOf loadsOf loadLikeTvs kit_read0 lastByte)
open Weak.Logic (isAmoLd)
open Weak.PromiseMach (readsOf)
open PLabel
open Weak.Instr (stBytes)
open Weak.Program (Program codeBase file_gpr start_get)
open Weak.Logic (obsL doneL memVal SailForbidden EraseInv)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Weak.Litmus.Hart (LowL LowW lowL_st lowW_of)

/-! ### Row 4′, LB+ctrls with `beq` (lbCtrlsBeq) -/

/-- **`O_lbCtrlsBeq`** (RefTests `lbCtrlsBeq`, `ands [r 0 5 1, r 1 5 1]`): both harts' first loads return 1. -/
def _root_.Weak.Litmus.O_lbCtrlsBeq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

theorem lbCtrlsBeq_eraseInv : EraseInv Litmus.O_lbCtrlsBeq :=
  EraseInv.of_self fun T B => by simp [Litmus.O_lbCtrlsBeq]

/-- Ψ of lbCtrlsBeq: both harts `ld; st` with the store above every byte's source of the load (`qLD`). -/
def RLbB (M : List PMsg) : Nat → Trace → Prop
  | 0 => Logic.qLD M lX lY 4 (ds 6) (ds 8) (ds 7)
  | 1 => Logic.qLD M lY lX 4 (ds 6) (ds 8) (ds 7)
  | _ => Logic.q0

/-- **ROW 4′, `lbCtrlsBeq_forbidden`: LB+ctrls with `beq` is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(RefTests `lbCtrlsBeq`, the `beq` variant of row 4; herd `exists (0:x5=1 /\ 1:x5=1)`), through the one base logic: each
hart's store is control dependent on its load (`beq x5,x0,+4`: the branch's `LCtrl` raises the capture view, rule 11),
so `lb_core`; and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
theorem lbCtrlsBeq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbCtrlsBeq Litmus.O_lbCtrlsBeq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbB M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => Hart.lowSt_qLD (by decide) ev hR
      | 1, hR => Hart.lowSt_qLD (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact Hart.lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact Hart.hartLC Program.Lit.lbCtrlsBeq_wf M c hc (by decide) .BEQ (r5 5) (r5 6) (r5 7) (r5 8)
          (xa := 0x80001000#64) (xb := 0x80002000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact Hart.hartLC Program.Lit.lbCtrlsBeq_wf M c hc (by decide) .BEQ (r5 5) (r5 6) (r5 7) (r5 8)
          (xa := 0x80002000#64) (xb := 0x80001000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbCtrlsBeq, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbCtrlsBeq) rfl hv
  exact lb_core hpart hwf hnc (a := 0) (b := 1) (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inl ⟨rfl, rfl⟩))
    (offXY _ _ (.inr ⟨rfl, rfl⟩)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (va := 1) (vb := 1) (by decide) (by decide) hO

/-! ### Row 60, RNG (rng) -/

/-- **`O_rng`** (RefTests `rng`, `not (0:x10=0)`): hart 0's load returned a non-zero value. -/
def _root_.Weak.Litmus.O_rng (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  ∃ v, obsL (T 0) 0 = some v ∧ v ≠ 0

theorem rng_eraseInv : EraseInv Litmus.O_rng := EraseInv.of_self fun T B => by simp [Litmus.O_rng]

/-- Ψ of RNG: hart 0 reads `x` then writes above every byte's source (`qLA`); hart 1 copies `y` to `x`. -/
def RRng (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) id
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => Logic.q0

/-- **ROW 60, `rng_forbidden`: RNG is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `rng`, SLR;
herd `exists (not (0:x10=0))`): H0 `lw a,(x); addi t,a,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: hart 0's load cannot
return a non-zero value — a non-zero byte comes from hart 1's store, which copied it from hart 0's store, which is above
the byte's source (`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of
the statement: M-mode programs (the boot pins). -/
theorem rng_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.rng Litmus.O_rng := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RRng M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRng Program.Lit.rng_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.rng_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  obtain ⟨v, hO, hv0⟩ := hO
  rw [← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.rng) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO (selNZ hv0)

/-! ### Row 59, LBfd (lbfd59) -/

/-- **`O_lbfd59`** (RefTests `lbfd`, `ands [r 0 10 1, r 1 11 1]`): both harts' loads return 1. -/
def _root_.Weak.Litmus.O_lbfd59 (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

theorem lbfd59_eraseInv : EraseInv Litmus.O_lbfd59 := EraseInv.of_self fun T B => by simp [Litmus.O_lbfd59]

/-- Ψ of LBfd: hart 0 reads `x`, every write above every byte's source (`qLA`); hart 1 copies `y` to `x`. -/
def RLbfd (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) id
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => Logic.q0

/-- **ROW 59, `lbfd59_forbidden`: LBfd is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbfd`,
XMM/Promising'17; herd `exists (0:x10=1 /\ 1:x11=1)`): H0 `lw a,(x); bnez a,L1; li t,1; sw t,(y); j L2; L1: li t,1; sw
t,(y); L2:` ‖ H1 `lw b,(y); sw b,(x)`: both paths store 1 to `y`, but the store is control dependent on the load (rule
11's syntactic dependency), so hart 0's load cannot see hart 1's copy of its own store (`lbv_row`); and no hart of a
valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins).
-/
theorem lbfd59_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbfd59 Litmus.O_lbfd59 := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbfd M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartLbfd Program.Lit.lbfd59_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.lbfd59_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbfd59, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbfd59) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO.1
    (sel1 (fun tv r => List.mem_cons_self ..))

/-! ### Row 58, SEQ (seqT) -/

/-- **`O_seqT`** (RefTests `seqT`, `r 0 10 1`): hart 0's first load returns 1. -/
def _root_.Weak.Litmus.O_seqT (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem seqT_eraseInv : EraseInv Litmus.O_seqT := EraseInv.of_self fun T B => by simp [Litmus.O_seqT]

/-- Ψ of SEQ: hart 0 reads `x`, every write above every byte's source (`qLA`); hart 1 copies `y` to `x`. -/
def RSeq (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) id
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 12)
  | _ => Logic.q0

/-- **ROW 58, `seqT_forbidden`: SEQ is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `seqT`, XMM;
herd `exists (0:x10=1)`): H0 `lw a,(x); li t,1; beq a,t,L; sw t,(x); L: lw u,(x); sw u,(y)` ‖ H1 `lw v,(y); sw v,(x)`:
every store of hart 0 follows the branch on `a` (rule 11), so the 1 hart 0's first load reads is no store of its own and
comes from hart 1's copy of a store of hart 0 above it (`lbv_row`); and no hart of a valid run is at a Sail error node
(`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins). -/
theorem seqT_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.seqT Litmus.O_seqT := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RSeq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartSeq Program.Lit.seqT_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide) (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.seqT_wf M c hc (by decide) (r5 12) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_seqT, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.seqT) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => List.mem_cons_self ..))

/-! ### Row 54, LBa (lbAcq) -/

/-- **`O_lbAcq`** (RefTests `lbAcq`, `r 0 10 1`): hart 0's AMO read returns 1. -/
def _root_.Weak.Litmus.O_lbAcq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem lbAcq_eraseInv : EraseInv Litmus.O_lbAcq := EraseInv.of_self fun T B => by simp [Litmus.O_lbAcq]

/-- Ψ of LBa: hart 0's AMO reads `x`, every write above its byte-0 source (`qLA`); hart 1 copies `y` to `x`. -/
def RLbAcq (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isAmoLd true lX 4 (ds 8)) (·.take 1)
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => Logic.q0

/-- **ROW 54, `lbAcq_forbidden`: LBa is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbAcq`,
Promising'17; herd `exists (0:x10=1)`): H0 `amoor.w.aq a0,x0,(x); li t,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the AMO's
write is above its read, and its acquire orders it before the store (rule 5), so the 1 the AMO reads comes from hart 1's
copy of a later store (`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope
of the statement: M-mode programs (the boot pins). -/
theorem lbAcq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbAcq Litmus.O_lbAcq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbAcq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartAcq Program.Lit.lbAcq_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide) (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.lbAcq_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbAcq, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbAcq) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_amo (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => by simp))

/-! ### Row 55, LBr (lbRel) -/

/-- **`O_lbRel`** (RefTests `lbRel`, `r 0 10 1`): hart 0's load returns 1. -/
def _root_.Weak.Litmus.O_lbRel (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem lbRel_eraseInv : EraseInv Litmus.O_lbRel := EraseInv.of_self fun T B => by simp [Litmus.O_lbRel]

/-- Ψ of LBr: hart 0 reads `x`, every write above its byte-0 source (`qLA`); hart 1 copies `y` to `x`. -/
def RLbRel (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) (·.take 1)
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => Logic.q0

/-- **ROW 55, `lbRel_forbidden`: LBr is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `lbRel`,
Promising'17; herd `exists (0:x10=1)`): H0 `lw a0,(x); li t,1; amoswap.w.rl x0,t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the
release AMO's write is above the load (rule 7), so the 1 the load reads comes from hart 1's copy of a later write
(`lbv_row`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
theorem lbRel_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.lbRel Litmus.O_lbRel := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RLbRel M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRel Program.Lit.lbRel_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.lbRel_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_lbRel, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.lbRel) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => by simp))

/-! ### Row 53, ARM-weak (armWeak) -/

/-- **`O_armWeak`** (RefTests `armWeak`, `r 0 10 1`): hart 0's load returns 1. -/
def _root_.Weak.Litmus.O_armWeak (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem armWeak_eraseInv : EraseInv Litmus.O_armWeak := EraseInv.of_self fun T B => by simp [Litmus.O_armWeak]

/-- Ψ of ARM-weak: hart 0 reads `x` and stores `x` above its byte-0 source (COH, `qLA`); hart 1 copies `x` to `y`,
hart 2 copies `y` to `x`. -/
def RArm (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) (·.take 1)
  | 1 => qLDv M lX lY 4 (ds 8) (ds 9) (ds 11)
  | 2 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 12)
  | _ => Logic.q0

/-- **ROW 53, `armWeak_forbidden`: ARM-weak is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests
`armWeak`, Promising'17; herd `exists (0:x10=1)`): H0 `lw a0,(x); li t,1; sw t,(x)` ‖ H1 `lw a1,(x); sw a1,(y)` ‖ H2 `lw
a2,(y); sw a2,(x)`: the 1 hart 0 reads is not its own later store (COH), so it is hart 2's copy of hart 1's copy of a
write to `x` below it — which is neither hart 0's store (above the read) nor hart 2's (above the copies); and no hart of
a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot
pins). -/
theorem armWeak_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.armWeak Litmus.O_armWeak := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RArm M)
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | _ + 3 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | 2, hR => lowW_qLDv (by decide) ev hR
      | _ + 3, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartArm0 Program.Lit.armWeak_wf M c hc (by decide) (ax := 0x80001000#64) rfl
          (by rw [file_gpr, hc]; decide) kaX (by decide)
      | 1, _, hc =>
        exact hartLDv Program.Lit.armWeak_wf M c hc (by decide) (r5 11) (r5 8) (r5 9) (xa := 0x80001000#64)
          (xb := 0x80002000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 2, _, hc =>
        exact hartLDv Program.Lit.armWeak_wf M c hc (by decide) (r5 12) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_armWeak, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.armWeak) rfl hv
  have hout : ∀ h, 3 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 3 := ⟨h - 3, by omega⟩; exact hQ (n + 3)
  obtain ⟨tvs, hv1, hl, hrd, hA⟩ := qLA_obs hwf p0_ld (hQ 0) hO
  obtain ⟨j, hj, hjB, hj0⟩ := sel1 (B := (·.take 1)) (fun tv r => by simp) tvs hv1 hl
  have hj4 : j < 4 := hl ▸ hj
  have hA' : ∀ e ∈ memEvS (run.trace 0), ∀ t, e.2 = some t → (tvs[j]).1 < t :=
    fun e he t ht => hA e he t ht hnc _ hjB
  -- hart 1 writes only `y`, hart 2 only `x`
  have hw1 : ∀ e ∈ memEvS (run.trace 1), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt (lX + j) = none := by
    intro e he t ht m hlw
    obtain ⟨d, hd, rfl, _⟩ := qLDv_writer (hQ 1) he ht
    obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
    exact offXY _ _ (.inl ⟨rfl, rfl⟩) m hpa (by rw [hda, hd]) j hj4
  have hw2 : ∀ e ∈ memEvS (run.trace 2), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt (lY + j) = none := by
    intro e he t ht m hlw
    obtain ⟨d, hd, rfl, _⟩ := qLDv_writer (hQ 2) he ht
    obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
    exact offXY _ _ (.inr ⟨rfl, rfl⟩) m hpa (by rw [hda, hd]) j hj4
  -- the copy chain: `x` ← hart 2 ← `y` ← hart 1 ← `x`
  obtain ⟨h1, e1, he1, het1, m1, hlw1, hbm1⟩ := writer_of hpart hwf (hrd j hj) (h0 _ (.inl rfl) j hj4) hj0
  rcases (show h1 = 0 ∨ h1 = 1 ∨ h1 = 2 ∨ 3 ≤ h1 by omega) with rfl | rfl | rfl | h3
  · exact absurd (hA' e1 he1 _ het1) (Nat.lt_irrefl _)
  · rw [hw1 e1 he1 _ het1 m1 hlw1] at hbm1; cases hbm1
  · obtain ⟨s', hs', hr'⟩ := copy_back hwf hnc (hQ 2) he1 het1 hlw1 hbm1
    obtain ⟨h2, e2, he2, het2, m2, hlw2, hbm2⟩ := writer_of hpart hwf hr' (h0 _ (.inr rfl) j hj4) hj0
    rcases (show h2 = 0 ∨ h2 = 1 ∨ h2 = 2 ∨ 3 ≤ h2 by omega) with rfl | rfl | rfl | h3
    · have := hA' e2 he2 _ het2; omega
    · obtain ⟨s'', hs'', hr''⟩ := copy_back hwf hnc (hQ 1) he2 het2 hlw2 hbm2
      obtain ⟨h3, e3, he3, het3, m3, hlw3, hbm3⟩ := writer_of hpart hwf hr'' (h0 _ (.inl rfl) j hj4) hj0
      rcases (show h3 = 0 ∨ h3 = 1 ∨ h3 = 2 ∨ 3 ≤ h3 by omega) with rfl | rfl | rfl | h3'
      · have := hA' e3 he3 _ het3; omega
      · rw [hw1 e3 he3 _ het3 m3 hlw3] at hbm3; cases hbm3
      · obtain ⟨_, _, _, huniq⟩ := qLDv_writer (hQ 2) he3 het3
        have := huniq e1 he1 _ het1; omega
      · rw [hout _ h3'] at he3; cases he3
    · rw [hw2 e2 he2 _ het2 m2 hlw2] at hbm2; cases hbm2
    · rw [hout _ h3] at he2; cases he2
  · rw [hout _ h3] at he1; cases he1

/-! ### Row 57, COH (coh) -/

/-- **`O_coh`** (RefTests `coh`, `ands [r 0 10 2, r 1 10 1]`): each hart reads the other's value. -/
def _root_.Weak.Litmus.O_coh (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 2 ∧ obsL (T 1) 0 = some 1

theorem coh_eraseInv : EraseInv Litmus.O_coh := EraseInv.of_self fun T B => by simp [Litmus.O_coh]

/-- Ψ of COH: each hart stores its value to `x`, then loads `x` with no write between its source and its store. -/
def RCoh (M : List PMsg) : Nat → Trace → Prop
  | 0 => Logic.qWR M lX lX 4 (stBytes 4 1#64) (ds 8) (ds 5) (ds 8)
  | 1 => Logic.qWR M lX lX 4 (stBytes 4 2#64) (ds 8) (ds 5) (ds 8)
  | _ => Logic.q0

/-- **ROW 57, `coh_forbidden`: COH is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefTests `coh`,
Promising'17; herd `exists (0:x10=2 /\ 1:x10=1)`): `sw 1,(x); lw a,(x)` ‖ `sw 2,(x); lw b,(x)`: each load sees no write
between its source and its own store (COH), so hart 0 reading 2 puts hart 1's store above hart 0's and hart 1 reading 1
the converse (`coh_side` twice); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope
of the statement: M-mode programs (the boot pins). -/
theorem coh_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.coh Litmus.O_coh := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RCoh M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => lowW_of <| match h, hR with
      | 0, hR => Hart.lowSt_qWR (by decide) ev hR
      | 1, hR => Hart.lowSt_qWR (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact Hart.lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartCoh Program.Lit.coh_wf M c hc (by decide) (ax := 0x80001000#64) (imm := 1) rfl
          (by rw [file_gpr, hc]; decide) kaX (fun _ => rfl)
      | 1, _, hc =>
        exact hartCoh Program.Lit.coh_wf M c hc (by decide) (ax := 0x80001000#64) (imm := 2) rfl
          (by rw [file_gpr, hc]; decide) kaX (fun _ => rfl)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_coh, ← Logic.obsLoad_obsL] at hO
  have hx0 : run.cfg.pcImg lX = some 0 := by
    have := img0 (Pg := Program.Lit.coh) rfl hv lX (.inl rfl) 0 (by decide); simpa using this
  have hnot01 : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2)
  obtain ⟨t0, t1, hin0, hin1, h01⟩ := coh_side hpart hwf hnc (hQ 0) (hQ 1) hnot01 hx0 (by decide) hO.1
    (by decide) (fun c hc => by simp [stBytes, Weak.Emit.wbytes] at hc; subst hc; decide)
  obtain ⟨t1', t0', hin1', hin0', h10⟩ := coh_side hpart hwf hnc (hQ 1) (hQ 0)
    (fun h h1 h0 => hnot01 h h0 h1) hx0 (by decide) hO.2
    (by decide) (fun c hc => by simp [stBytes, Weak.Emit.wbytes] at hc; subst hc; decide)
  have e0 := Logic.qWR_st_uniq (hQ 0) hin0 rfl hin0' rfl
  have e1 := Logic.qWR_st_uniq (hQ 1) hin1 rfl hin1' rfl
  omega

/-! ### RAM-AQ (ramAq, RefLitmus2) -/

/-- **`O_ramAq`** (RefLitmus2 `ramAq`, `ands [r 1 10 1, r 1 11 0]`): hart 1 sees the flag and misses the AMO's
write. -/
def _root_.Weak.Litmus.O_ramAq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem ramAq_eraseInv : EraseInv Litmus.O_ramAq := EraseInv.of_self fun T B => by simp [Litmus.O_ramAq]

/-- Ψ of RAM-AQ: hart 0 the AMO at `x` then the store to `y` above its write (`qAW`); hart 1 the MP reader. -/
def RRamAq (M : List PMsg) : Nat → Trace → Prop
  | 0 => Logic.qAW lX lY 4 true false (· = stBytes 4 1#64) (stBytes 4 1#64) (ds 8) (ds 5) (ds 9) (ds 7)
  | 1 => PromiseMach.qRR M lY lX 4 (ds 9) (ds 8)
  | _ => Logic.q0

/-- **RAM-AQ, `ramAq_forbidden`: FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr` (RefLitmus2 `ramAq`, the
same-class contrast of IO-AQ; herd `exists (1:x10=1 /\ 1:x11=0)`): H0 `li t,1; amoswap.w.aq a0,t,(x); li t2,1; sw
t2,(y)` ‖ H1 `lw b0,(y); fence r,r; lw b1,(x)`: the AMO's acquire orders its write before the store to `y` (rule 5), so
a reader that sees the store and fences sees the AMO's write (`amoW_glue`); and no hart of a valid run is at a Sail
error node (`NoHavoc`, from the logic). Scope of the statement: M-mode programs (the boot pins). -/
theorem ramAq_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.ramAq Litmus.O_ramAq := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RRamAq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => fun e he t ht => by
        rcases Logic.qAW_writer hR he ht with ⟨d, rfl, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨lX, stBytes 4 1#64, by decide, .inr ⟨_, _, _, rfl⟩⟩
        · exact lowL_st (by decide)
      | 1, hR => lowW_of (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRamAq Program.Lit.ramAq_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl) (fun _ => rfl)
      | 1, _, hc =>
        exact Hart.hartRR Program.Lit.ramAq_wf M c hc (by decide) (r5 10) (r5 9) (r5 11) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  simp only [Litmus.O_ramAq, ← Logic.obsLoad_obsL] at hO
  have h0 := img0 (Pg := Program.Lit.ramAq) rfl hv
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (by decide)
    (by simpa using h0 lX (.inl rfl) 0 (by decide)) (by simpa using h0 lY (.inr rfl) 0 (by decide))
    (fun d m hd hpa hda => by
      subst hd
      exact ⟨by rw [PromiseMach.byteAt_some_of hpa hda (v := 1#8) (by decide)]; rfl,
        by rw [PromiseMach.byteAt_some_of hpa hda (v := 1#8) (by decide)]; decide, PromiseMach.byteAt_none_of hpa hda (by decide)⟩)
    (fun m hpa hd => PromiseMach.byteAt_none_of hpa hd (by decide)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ### Row 52, write subsumption (wsub) -/

/-- **`O_wsub`** (RefTests `wsub`, `ands [r 1 10 1, m4 X 3]`): hart 1's load returns 1 and, once hart 1 is done (its
3 memory accesses), `x` (4 bytes) is finally 3. -/
def _root_.Weak.Litmus.O_wsub (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ doneL 3 (T 1) ∧ memVal B Program.locX 4 = 3

theorem wsub_eraseInv : EraseInv Litmus.O_wsub :=
  EraseInv.of_self fun T B => by simp [Litmus.O_wsub]

/-- Ψ of WSUB: hart 0 `st x 3; fence w,w; st y 1` (`qWW`); hart 1 `ld y; st x (copy); st x 2`. -/
def RWsub (M : List PMsg) : Nat → Trace → Prop
  | 0 => PromiseMach.qWW lX lY (stBytes 4 3#64) (stBytes 4 1#64) (ds 8) (ds 6) (ds 9) (ds 7)
  | 1 => qWsub1 M lY lX 2#64
  | _ => Logic.q0

/-- **ROW 52, `wsub_forbidden`: write subsumption is FORBIDDEN END TO END ON SAIL** at every reservation policy `Pr`
(RefTests `wsub`, mm-explanatory.adoc:1724–1755; herd `exists (1:x10=1 /\ x=3)`): H0 `li t1,3; li t2,1; sw t1,(x); fence
w,w; sw t2,(y)` ‖ H1 `li t3,2; lw a0,(y); sw a0,(x); sw t3,(x)`: hart 1 reading 1 from `y` puts hart 0's store of 3
below the fence's store of 1, below hart 1's copy to `x` (its data dependency), so the 3 is not the last write to `x`
(`last_order`); and no hart of a valid run is at a Sail error node (`NoHavoc`, from the logic). Scope of the statement:
M-mode programs (the boot pins). -/
theorem wsub_forbidden (Pr : BitVec 64 → Bool) : SailForbidden Pr Program.Lit.wsub Litmus.O_wsub := by
  refine .intro fun d0 M run hv => ?_
  obtain ⟨hQ, hpart, hwf, hnc, hN⟩ := Hart.adeq_row hv (RWsub M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_of (Hart.lowSt_qWW (by decide) (by decide) ev hR)
      | 1, hR => lowW_qWsub1 ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWsub0 Program.Lit.wsub_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl) (fun _ => rfl)
      | 1, _, hc =>
        exact hartWsub1 Program.Lit.wsub_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  refine ⟨fun hO => ?_, hN⟩
  obtain ⟨ho1, hd1, hmv⟩ := hO
  have h0 := img0 (Pg := Program.Lit.wsub) rfl hv
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩; exact hQ (n + 2)
  -- hart 1's three entries; its load read 1 at `y`
  obtain ⟨e0, e1, e2, hev, ⟨tvs, rfl, hl⟩, ⟨⟨t1, ht1, rfl⟩, hord1⟩, ⟨t2, ht2, rfl⟩⟩ :=
    Logic.q3_full (hQ 1) ((Logic.doneL_trace 3 _).1 hd1)
  obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs4 hl
  rw [← Logic.obsLoad_obsL, obsLoad_memEvS, hev] at ho1
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq] at ho1
  have hb1 : b.toNat = 1 := by have := PromiseMach.obsOf_b0 ho1; simpa using this
  have hr : PromiseMach.memByte run.cfg.pcImg M s lY = some b := kit_read0 hwf
    (mem_of_memEvS (e := (LLoad false false lY ((s, b) :: r) (ds 9), none)) (by rw [hev]; simp)) rfl
  -- hart 1's writes hold no byte of `y`, and their byte at `x` is `b` (= 1) or 2, not 3
  have h1w : ∀ e ∈ memEvS (run.trace 1), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt lY = none ∧ ∃ c : BitVec 8, m.byteAt lX = some c ∧ c.toNat ≠ 3 := by
    intro e he t ht m hlw
    rw [hev] at he
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
      refine ⟨PromiseMach.byteAt_none_of hpa hda ?_, b, PromiseMach.byteAt_some_of hpa hda (by simp [tvsOf, readsOf, labelReads]),
        by omega⟩
      rw [if_pos (by decide)]
      exact List.getElem?_eq_none (by simp only [List.length_map, tvsOf, readsOf, labelReads]; rw [hl]; decide)
    · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
      exact ⟨PromiseMach.byteAt_none_of hpa hda (by decide), 2#8, PromiseMach.byteAt_some_of hpa hda (by decide), by decide⟩
  -- the writer of `s` is hart 0's store to `y`, above hart 0's store of 3 to `x`
  obtain ⟨tx, htx, hinx, hlt⟩ : ∃ tx, 0 < tx ∧
      (LStore false false lX (stBytes 4 3#64) (ds 8) (ds 6), some tx) ∈ memEvS (run.trace 0) ∧ tx < s := by
    obtain ⟨h', e, he, het, m, hlw, hbm⟩ := writer_of hpart hwf hr (by simpa using h0 lY (.inr rfl) 0 (by decide))
      (fun e => by rw [e] at hb1; cases hb1)
    rcases (show h' = 0 ∨ h' = 1 ∨ 2 ≤ h' by omega) with rfl | rfl | h2
    · rcases PromiseMach.qWW_writer (hQ 0) he het with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
      · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
        rw [PromiseMach.byteAt_none_of hpa hda (by decide)] at hbm; cases hbm
      · exact ⟨t0, ht0, hin, hlt⟩
    · rw [(h1w e he _ het m hlw).1] at hbm; cases hbm
    · rw [hout _ h2] at he; cases he
  have hst1 : s < t1 := hord1 hnc (s, b) (by simp [tvsOf, readsOf, labelReads])
  -- the final byte of `x` is 3: the last writer is hart 0's store of 3, above hart 1's copy
  have hlast : lastByte Program.Lit.wsub.img M lX = 3 := by
    have := Logic.memVal_b0 (B := fun x => lastByte Program.Lit.wsub.img M x) (a := Program.locX) (n := 4) (by decide)
      (Logic.lastByte_lt _ _ _)
    rw [hmv] at this
    exact this.symm
  have himg : Program.Lit.wsub.img lX = some 0 := by
    rw [← PromiseMach.validRun_img hv.1]; simpa using h0 lX (.inl rfl) 0 (by decide)
  have hin1 : (LStore false false lX (((s, b) :: r).map Prod.snd) (ds 8) (ds 10), some t1) ∈
      memEvS (run.trace 1) := by rw [hev]; simp [tvsOf, readsOf, labelReads]
  obtain ⟨m1, hm1, hpa1, hd1'⟩ := st_msg hwf hin1
  obtain ⟨c1, hc1, hc13⟩ := (h1w _ hin1 _ rfl m1 (by rw [hpa1, hd1']; rfl)).2
  have := Logic.last_order hlast (by rw [himg]; decide) hm1 (by rw [hc1]; rfl)
    (by rw [hc1]; exact hc13) (j := tx - 1) (fun k m hm hs hv3 => by
      obtain ⟨h', hh', e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
      rcases (show h' = 0 ∨ h' = 1 by omega) with rfl | rfl
      · rcases PromiseMach.qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩
        · have := Logic.qWW_first (hQ 0) (by decide) he hinx; omega
        · obtain ⟨hpa, hda⟩ := Logic.lw_st hlw
          rw [PromiseMach.byteAt_none_of hpa hda (by decide)] at hs; cases hs
      · obtain ⟨c, hc, hc3⟩ := (h1w e he _ het m hlw).2
        rw [hc] at hv3; exact absurd hv3 hc3)
  omega

end Weak.Litmus
