/-
Weak/Prom: **LANE H: TEN MORE ROWS over Sail, through the one base logic** (plan of record rev 2 §2 row lanes "H",
§1.7; decisions Q7): `sail_<row> : Prog.SailForbidden Prog.Lit.<row> O_<row>` for lbCtrlsBeq, wsub, armWeak, coh,
seqT, lbfd59, rng, lbAcq, lbRel, ramAq.  Each `O_<row>` is the herd condition of the original test (RefTests.lean /
RefLitmus2.lean at U-base `uvsxwtovlovs`) over the label streams `T` and the final bytes `B` (SRow.lean's `obsL`,
`doneL`, `memVal`); a final-memory condition is read once the harts whose writes it constrains are done (`doneL`).

Each row's two halves:
* the FORBIDDEN half: one SailL wp proof per hart over its Sail instructions (the leaves of SailLLeaf/SailLExcl, the
  end idiom `wp_spinP`), its trace invariant over the memory entries a q-shape recording the hart's order fact (a
  data/control dependency, a fence, coherence, an AMO's acquire/release or atomicity), then `adeqW`
  (`sail_adequacy_textF`, `noCmo`, the exports) and a logic-free contradiction over the exports;
* the NO-ERROR half `NoErrF`: one straight-line cover per hart (SailKCoverL `noErrF_lines`; for the AMO harts the
  same cover with an AMO arm, `noErrF_linesA` here).
The machine arguments (none of these rows had a `lit_` proof at U-base):
* VALUE-COPY LB (`lbv_core`): hart `a` read a non-zero byte at `x` from source `s`, every write of `a` is above `s`;
  the only other writer of `x` is the copy hart `b` (`lw r,(y); sw r,(x)`, `qLDv`: its store's data IS its load's
  bytes); so `b` read that byte at `y` from a write of `a` below `s` — rng, seqT, lbfd59, lbAcq, lbRel;
* lbCtrlsBeq: `lb_core` (control dependencies through `beq`); armWeak: the copy chain through two copy harts;
* coh: coherence of a store then a load of the same location on both harts; wsub: the fence and the data
  dependency put hart 1's first store to `x` above hart 0's, so `x` is not finally 3; ramAq: `amoW_glue` (the AMO's
  acquire orders its write before the later store).
Scope (decisions Q2), for every verdict here: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLHart
import Weak.Prom.SailLExcl

namespace Weak.Prom.SailL.RowH

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum dsrcsOfNums)
open Weak.Prom
open Weak.Prom.SailL
open Weak.Prom.PF (Trace PEv q2 q3 q2_cases q3_cases isSt isLd isAmoLd isAmoSt tsOf src0 tvsOf PFRun PFRun.trace
  PFRun.traceWf PFRun.fulfils PFRun.obsLoad exU tidAt noCmo loadsOf obsOf loadLikeTvs src_of_val kit_read kit_read0
  memByte_succ lastByte)
open Weak.Prom.Mach (readsOf)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree wordOf)
open Weak.Prom.SailS0b (mPin wrX ixL)
open Weak.Prom.SailK (memA stBytes KAddr KPre ldVal)
open Weak.Prom.Prog (SProg enc codeBase file_pc file_gpr file_agree start_get text_data)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Small facts -/

theorem code_k {P : SProg} {h : Nat} {is : List instruction} (hprog : P.prog h = is) {k : Nat} {i : instruction}
    (hk : is[k]? = some i) : (P.code h)[k]? = some i := by
  rw [SProg.code, hprog, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk

theorem enc_k {P : SProg} (hP : P.wf) {h k : Nat} {i : instruction} (hk : (P.code h)[k]? = some i) :
    ∃ w, enc i = some w :=
  Option.isSome_iff_exists.1 (hP.enc h i (List.mem_of_getElem? hk))

/-- Instruction `k` of a hart's program: in its code, and encodable. -/
theorem encK {P : SProg} (hP : P.wf) {h : Nat} {is : List instruction} (hprog : P.prog h = is) (k : Nat)
    {i : instruction} (hk : is[k]? = some i) : (P.code h)[k]? = some i ∧ ∃ w, enc i = some w :=
  ⟨code_k hprog hk, enc_k hP (code_k hprog hk)⟩

/-- **A copied word**: a sign-extended word load stored back as a word writes the answered bytes. -/
theorem stBytes_ldVal {b : Nat → BitVec 8} {ltvs : List (Nat × BitVec 8)} (ha : answers 4 (wordOf b 4) ltvs) :
    stBytes 4 (ldVal true 4 b) = ltvs.map Prod.snd := by
  have hl : (stBytes 4 (ldVal true 4 b)).length = 4 := Weak.wbytesLength 4 _
  apply List.ext_getElem (by rw [hl, List.length_map, ha.1])
  intro j h1 h2
  have hj : j < 4 := by omega
  have e := ha.2 j hj
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at e
  rw [e]
  simp only [stBytes, Weak.WeakInterpProj.wbytes, List.getElem_map, List.getElem_range', ldVal, if_true,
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

/-- A plain store or an AMO write wholly below the code (so: no CMO, off the text). -/
def LowL (l : PLabel) : Prop :=
  ∃ (a : Int) (d : List (BitVec 8)), a + d.length ≤ (codeBase 0 : Int) ∧
    ((∃ as1 vs1, l = LStore false false a d as1 vs1) ∨ ∃ rl as1 vs1, l = LAmoSt rl a d as1 vs1)

/-- Every timestamped memory entry is low (`SailLHart.LowSt` with AMO writes). -/
def LowW (ev : Trace) : Prop := ∀ e ∈ ev, ∀ t, e.2 = some t → LowL e.1

theorem lowL_st {a : Int} {n : Nat} {v : BitVec 64} {as1 vs1 : List Dsrc} (h : a + n ≤ (codeBase 0 : Int)) :
    LowL (LStore false false a (stBytes n v) as1 vs1) :=
  ⟨a, _, by rw [show (stBytes n v).length = n from Weak.wbytesLength n v]; exact h, .inl ⟨_, _, rfl⟩⟩

theorem lowW_of {ev : Trace} (h : Hart.LowSt ev) : LowW ev := fun e he t ht => by
  obtain ⟨a, d, as1, vs1, he1, hb⟩ := h e he t ht
  exact ⟨a, d, hb, .inl ⟨as1, vs1, he1⟩⟩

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

/-- **THE ADEQUACY OF A ROW WITH AMO WRITES** (`SailLHart.adeq_row` with `LowW`): harts proving `ΨR Pg.txt (R h)`
whose timestamped entries are plain stores or AMO writes below the code give `R h` of every hart's final memory
entries, the exports (iii), (v), no cache-block operation, and the fetch export. -/
theorem adeqW {Pg : SProg} {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 Pg.img d0 Pg.start M run) (R : Nat → Trace → Prop) (hR0 : ∀ h, R h [])
    (hlow : ∀ h ev, R h ev → LowW ev)
    (hwp : ∀ (h : Nat) (s : HState), Pg.start[h]? = some s → ∀ [InvGS_gen HasLC.hasLC sailGF],
      ⊢@{IProp sailGF} wp Pg.img M h (ΨR Pg.txt (R h)) s) :
    (∀ h, R h (memEvS (run.trace h))) ∧
    (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh)) ∧
    run.traceWf M ∧ noCmo M ∧ ∀ h, fetchesOk Pg.txt (run.trace h) := by
  have hQT : ∀ h τ, R h (memEvS τ) → ∀ e ∈ τ, e.2.isSome = true → wrOff Pg.text e.1 := by
    intro h τ hq
    refine wrOff_of (R := R h) (fun ev hR e he hs b d hlw j hj => ?_) hq
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, d', hb, ⟨as1, vs1, he1⟩ | ⟨rl, as1, vs1, he1⟩⟩ := hlow h ev hR e he t ht <;>
    · rw [he1] at hlw
      simp only [labelWrite, Option.some.injEq, Prod.mk.injEq] at hlw
      obtain ⟨rfl, rfl⟩ := hlw
      exact text_data _ (by omega)
  obtain ⟨hQ, hpart, _, hwf, hF⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Pg.text
    (fun h τ => R h (memEvS τ)) (fun h => hR0 h) hQT (fun h s hs _ => hwp h s hs)
  have hQf : ∀ h, R h (memEvS (run.trace h)) := fun h => by
    have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this
  refine ⟨hQf, hpart, hwf, noCmo_of hv (fun hh e he hs k b len a hcm => ?_), hF⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
  obtain ⟨_, _, _, ⟨_, _, he1⟩ | ⟨_, _, _, he1⟩⟩ := hlow hh _ (hQf hh) e hm t ht <;>
  · rw [he1] at hcm; cases hcm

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
  obtain ⟨hpa, hda⟩ := PF.lw_st hlw
  rw [PF.byteAt_dat hpa, hda] at hbm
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
      obtain ⟨hpa, hda⟩ := PF.lw_st hlw2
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
  have := PF.obsOf_b0 hv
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

/-! ## 4. The straight-line cover with an AMO arm (SailKCoverL's, plus `amo<op>.w/.d` at a pinned base) -/

section cover

open Weak.Prom.SailS0 (LAns Tm)
open Weak.Prom.SailK (WalkC KStepXP ProgCover KSide walkC_of_KStepP kstepI_sound amo_classP cycW bTgt jTgt NoErrFP
  noErrFP_of_cover noErrF_of_P)
open Weak.Prom.SailK.LineCov (pinV pinV_mem pinV_none kaddrB kaddr_of addrB atIdx atIdx_of lineOk covL pins_end
  pins_wrX addr_of pcAt pcAt_succ)
open Weak.Prom.SailL (kpreT)

/-- `walkC_of_K` with an end channel that follows the stream (the AMO's read slot). -/
theorem walkC_of_KA {P : BitVec 64 → Bool} {F : Image} {Cov : HState → Prop} {cpu : CPU} {mt : Bool} {f : RegFile}
    {w : BitVec 32} {ixE : LAns → Ix} {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hK : ∀ tick sc la, KStepXP P F mt tick la sc f w (ixE la) (tm la) pc' (fC la))
    (hE : ∀ tick la (g : RegFile), g .PC = pc' → agree (mPin (mt || tick)) g → (∀ r, r ∉ cycW → g r = fC la r) →
      Cov ⟨cpu, .pure (), g, none, ixE la⟩) :
    WalkC P F Cov cpu f := by
  intro tick
  refine ⟨fun sc la => ?_, fun sc la res e => ?_⟩
  · obtain ⟨g, W, wd, la', e, -⟩ := hK tick sc la
    exact ⟨_, e⟩
  · obtain ⟨g, W, wd, la', e', hpc, hag, hfr⟩ := hK tick sc la
    rw [e'] at e
    cases e
    exact hE tick la g hpc hag hfr

/-- THE LINE CHECK with an AMO arm: `amo<op>` (not `amocas`) of 4 or 8 bytes at a pinned base, aligned in RAM, its
destination unpinned; any other instruction as SailKCoverL's `lineOk`. -/
def lineOkA (G : List (BitVec 5 × BitVec 64)) (h n k : Nat) : instruction → Bool
  | .AMO (op, _, _, .Regidx _, .Regidx rs1, w, .Regidx rd) =>
      (op != .AMOCAS) && (w == 4 || w == 8) &&
        (match pinV G rs1 with | some v => kaddrB v w.toNat | none => false) && (pinV G rd).isNone &&
        decide (k + 1 < n)
  | i => lineOk G h n k i

def linesOkA (G : List (BitVec 5 × BitVec 64)) (h n : Nat) : Nat → List instruction → Bool
  | _, [] => true
  | k, i :: is => lineOkA G h n k i && linesOkA G h n (k + 1) is

theorem linesOkA_get {G : List (BitVec 5 × BitVec 64)} {h n : Nat} :
    ∀ {k : Nat} {l : List instruction}, linesOkA G h n k l = true → ∀ {j : Nat} {i : instruction},
      l[j]? = some i → lineOkA G h n (k + j) i = true
  | _, [], _, _, _, hj => by cases hj
  | k, i0 :: l, hl, j, i, hj => by
    simp only [linesOkA, Bool.and_eq_true] at hl
    cases j with
    | zero => cases hj; exact hl.1
    | succ j =>
      have := linesOkA_get hl.2 (j := j) (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-- **THE STRAIGHT-LINE COVER WITH AMOs IS A PROGRAM COVER** (SailKCoverL `progCover_line`, plus the AMO arm through
`amo_classP`, whose end channel is the read slot `ixA`). -/
theorem progCover_lineA (P : BitVec 64 → Bool) {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    (G : List (BitVec 5 × BitVec 64)) (h0 : G.all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : linesOkA G h (Pg.code h).length 0 (Pg.code h) = true) : ProgCover P Pg h (covL Pg h G) := by
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    refine ⟨c, 0, _, _, false, hc, rfl, bndClean_none, by simp [SProg.code], by rw [file_pc, hc]; rfl,
      file_agree _ _, fun p hp => ?_⟩
    rw [file_gpr, hc]
    have := List.all_eq_true.1 h0 p hp
    simpa using this
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hs
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hG⟩ := hs
    have hki : (Pg.code h)[k]? = some (Pg.code h)[k] := List.getElem?_eq_getElem hk
    obtain ⟨w, he⟩ := Option.isSome_iff_exists.1 (hP.enc h _ (List.getElem_mem hk))
    have hp := kpreT hP hh hki he hag hpc
    have hl : lineOkA G h (Pg.code h).length k (Pg.code h)[k] = true := by
      have := linesOkA_get hok hki; rwa [Nat.zero_add] at this
    have next : ∀ (k' : Nat) (ix' : Ix) (mt' : Bool) (g fC : RegFile), k' < (Pg.code h).length → bndClean ix' →
        g .PC = pcAt h k' → agree (mPin mt') g → (∀ r, r ∉ cycW → g r = fC r) →
        (∀ p ∈ G, uxaXget fC p.1 = uxaXget f p.1) → covL Pg h G ⟨c, .pure (), g, none, ix'⟩ :=
      fun k' ix' mt' g fC hk' hcl' hpc' hag' hfr hC => ⟨c, k', g, ix', mt', hc, rfl, hcl', hk', hpc', hag',
        pins_end hG hfr hC⟩
    generalize (Pg.code h)[k] = i at he hp hl
    cases i with
    | AMO x =>
      obtain ⟨op, aq, rl, ⟨rs2⟩, ⟨rs1⟩, n, ⟨rd⟩⟩ := x
      simp only [lineOkA, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        at hl
      obtain ⟨⟨⟨⟨hop0, hn⟩, ha⟩, hrd⟩, hk1⟩ := hl
      have hop : op ≠ .AMOCAS := fun e => by rw [e] at hop0; exact absurd hop0 (by decide)
      have hka : KAddr (uxaXget f rs1) n.toNat := by
        split at ha
        · next v hv => rw [hG _ (pinV_mem hv)]; exact kaddr_of ha
        · cases ha
      have hK := fun tick la => amo_classP P Pg.txt mt tick la f op hop aq rl hn he hp hka
      exact walkC_of_KA (fun tick sc la => (hK tick la).1 sc)
        (fun tick la g hpc' hag' hfr => next (k + 1) _ _ g _ hk1 (hK tick la).2 (by rw [hpc', hpc, pcAt_succ])
          hag' hfr (pins_wrX _ hrd))
    | STORE x =>
      obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
      obtain ⟨⟨hn, ha⟩, hk1⟩ := hl
      have hs : KSide f (.STORE (imm, .Regidx rs2, .Regidx rs1, n)) :=
        ⟨by rcases hn with ((h1 | h1) | h1) | h1 <;> simp [h1], addr_of hG ha⟩
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hs)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (fun _ _ => rfl))
    | LOAD x =>
      obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true'] at hl
      obtain ⟨⟨⟨hn, ha⟩, hrd⟩, hk1⟩ := hl
      have hs : KSide f (.LOAD (imm, .Regidx rs1, .Regidx rd, u, n)) :=
        ⟨by rcases hn with ((h1 | h1) | h1) | ⟨h1, h2⟩ <;> simp [*], addr_of hG ha⟩
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hs)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ _ g _ hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (pins_wrX _ hrd))
    | ITYPE x =>
      obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp trivial)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ _ g _ hl.2 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (pins_wrX _ hl.1))
    | RTYPE x =>
      obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp trivial)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ _ g _ hl.2 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (pins_wrX _ hl.1))
    | FENCE x =>
      obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        decide_eq_true_eq] at hl
      obtain ⟨⟨⟨⟨hfm, hr1⟩, hrd⟩, hnp⟩, hk1⟩ := hl
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp ⟨hfm, hr1, hrd, hnp⟩)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (fun _ _ => rfl))
    | BTYPE x =>
      obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
      obtain ⟨⟨hb, hk1⟩, ht⟩ := hl
      obtain ⟨k', hk', hkt⟩ := atIdx_of ht
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hb)
        (fun tick la g hcl' hpc' hag' hfr => by
          split at hpc'
          · exact next k' _ _ g f hk' hcl' (by rw [hpc', hpc, hkt]) hag' hfr (fun _ _ => rfl)
          · exact next (k + 1) _ _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr (fun _ _ => rfl))
    | JAL x =>
      obtain ⟨imm, ⟨rd⟩⟩ := x
      simp only [lineOkA, lineOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
      obtain ⟨⟨hrd, hb⟩, ht⟩ := hl
      obtain ⟨k', hk', hkt⟩ := atIdx_of ht
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp ⟨hrd, hb⟩)
        (fun tick la g hcl' hpc' hag' hfr => next k' _ _ g f hk' hcl' (by rw [hpc', hpc, hkt]) hag' hfr
          (fun _ _ => rfl))
    | _ => simp [lineOkA, lineOk] at hl

/-- **`Prog.NoErrF` FROM THE LINE CHECKS WITH AMOs** (`SailKCoverL.noErrF_lines` with `linesOkA`). -/
theorem noErrF_linesA {Pg : SProg} (hP : Pg.wf) (Gs : Nat → List (BitVec 5 × BitVec 64))
    (h0 : ∀ h < Pg.harts.length, (Gs h).all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : ∀ h < Pg.harts.length, linesOkA (Gs h) h (Pg.code h).length 0 (Pg.code h) = true) : Prog.NoErrF Pg :=
  noErrF_of_P (noErrFP_of_cover fun h hh => ⟨_, progCover_lineA _ hP hh (Gs h) (h0 h hh) (hok h hh)⟩)

end cover

/-! ## 5. View facts through the posts -/

theorem memEvS_nil : memEvS [] = [] := rfl

theorem regv_fr (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) (r : Nat) :
    regv (fr ws pc tvs vf) r = regv ws r := rfl

theorem srcsView_reg1 (ws : PState) (r : Nat) : srcsView ws [.DReg r] = regv ws r := by simp [srcsView, dsrcView]

/-- The register views after an ALU instruction (lane D2's `alu_regv`). -/
theorem alu_regv (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) {rd : BitVec 5} (hrd : rd ≠ 0)
    (srcs : List Dsrc) (tick : Bool) (r : Nat) (hr1 : r ≠ 49) (hr2 : r ≠ 41) :
    regv (qWs (fpost (qpost ws LInstr) pc tvs vf) (aluL rd srcs ++ tickL tick)) r =
      if r = rd.toNat then srcsView (qpost (fpost (qpost ws LInstr) pc tvs vf) (LCtrl [])) srcs else regv ws r := by
  rw [qWs_append, tick_regv _ _ _ hr1 hr2]
  unfold aluL
  rw [if_neg hrd]
  show regv (qpost (qpost (fpost (qpost ws LInstr) pc tvs vf) (LCtrl [])) (LRegW rd.toNat srcs)) r = _
  rw [qpost_regv]
  rfl

theorem vcap_stPost (ws : PState) (a : Int) (n : Nat) (asrc vsrc : List Dsrc) (ts : Nat) :
    ws.wVcap ≤ (stPost ws a n asrc vsrc ts).wVcap := by
  show ws.wVcap ≤ (storeRun ws false (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) a n ts).wVcap
  rw [(PF.storeRun_mono ..).2.2.2.2.2.1]; omega

theorem vcap_ldPost (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) :
    ws.wVcap ≤ (ldPost ws a tvs asrc vi).wVcap := by
  show ws.wVcap ≤ max _ (loadBytes false _ ws a tvs).wVcap
  rw [(PF.loadBytes_mono ..).2.2.2.1]; omega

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
    SailK.bTgt (SailK.LineCov.pcAt h k) off = SailK.LineCov.pcAt h (k + d) := by
  rw [SailK.bTgt, hoff]
  apply BitVec.eq_of_toNat_eq
  simp only [SailK.LineCov.pcAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A jump target `k + d` instructions ahead. -/
theorem jTgt_at (h k d : Nat) (off : BitVec 20)
    (hoff : BitVec.signExtend 64 (off ++ 0#1) = BitVec.ofNat 64 (4 * d)) :
    SailK.jTgt (SailK.LineCov.pcAt h k) off = SailK.LineCov.pcAt h (k + d) := by
  rw [SailK.jTgt, hoff]
  apply BitVec.eq_of_toNat_eq
  simp only [SailK.LineCov.pcAt, BitVec.toNat_add, BitVec.toNat_ofNat]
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
    (SailK.amoData op n x b).length = n := Weak.wbytesLength n _

theorem lowL_amo {op : amoop} {rl : Bool} {a : BitVec 64} {x : BitVec 64} {b : Nat → BitVec 8}
    {as1 vs1 : List Dsrc} (h : paZ a + 4 ≤ (codeBase 0 : Int)) :
    LowL (LAmoSt rl (paZ a) (SailK.amoData op (4 : Int).toNat x b) as1 vs1) :=
  ⟨paZ a, _, by rw [amoData_length]; exact h, .inr ⟨_, _, _, rfl⟩⟩

/-- A word answer has a first byte. -/
theorem tvs4 {ltvs : List (Nat × BitVec 8)} (h : ltvs.length = 4) : ∃ tv r, ltvs = tv :: r := by
  cases ltvs with
  | nil => simp at h
  | cons tv r => exact ⟨tv, r, rfl⟩

theorem mem_take1 {tv p : Nat × BitVec 8} {r : List (Nat × BitVec 8)} (h : p ∈ (tv :: r).take 1) : p = tv := by
  simpa using h

/-- `amoswap` of the value 1 writes the word 1. -/
theorem amoSwap_data (b : Nat → BitVec 8) : SailK.amoData .AMOSWAP (4 : Int).toNat 1#64 b = stBytes 4 1#64 := by
  show Weak.WeakInterpProj.wbytes 4 ((1#64 : BitVec 64).setWidth 32) = Weak.WeakInterpProj.wbytes 4 (1#64 : BitVec 64)
  decide

/-- **WSUB's reader** (hart 1 of row 52): a load of `y`, a store to `x` of the load's OWN bytes above every byte's
source (the copy), then a store of `v` to `x`. -/
def qWsub1 (M : List PMsg) (ay ax : Int) (v : BitVec 64) : Trace → Prop :=
  q3 (isLd ay 4 (RowF.ds 9)) (fun e0 e1 => isSt ax ((tvsOf e0).map Prod.snd) (RowF.ds 8) (RowF.ds 10) e1 ∧
    (noCmo M → ∀ p ∈ tvsOf e0, p.1 < tsOf e1)) (fun _ _ e2 => isSt ax (stBytes 4 v) (RowF.ds 8) (RowF.ds 28) e2)

theorem lowW_qWsub1 {M : List PMsg} {ay : Int} {v : BitVec 64} : ∀ ev, qWsub1 M ay RowF.lX v ev → LowW ev := by
  intro ev hQ e he t ht
  rcases PF.q3_cases hQ with rfl | ⟨_, rfl, ⟨_, rfl, _⟩⟩ | ⟨_, _, rfl, ⟨_, rfl, hl⟩, ⟨⟨_, _, rfl⟩, _⟩⟩ |
    ⟨_, _, _, rfl, ⟨_, rfl, hl⟩, ⟨⟨_, _, rfl⟩, _⟩, ⟨_, _, rfl⟩⟩
  · cases he
  · rw [List.mem_singleton] at he; subst he; cases ht
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl
    · cases ht
    · exact ⟨RowF.lX, _, by simp only [List.length_map, tvsOf, readsOf, labelReads, hl]; decide, .inl ⟨_, _, rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · exact ⟨RowF.lX, _, by simp only [List.length_map, tvsOf, readsOf, labelReads, hl]; decide, .inl ⟨_, _, rfl⟩⟩
    · exact lowL_st (by decide)

/-! Coherence through the posts (lane D1b's §1, the deleted CoreLitH/CoreLitCo). -/

theorem coh_qpost (ws : PState) (l : PLabel) (a : Int) : coh (qpost ws l) a = coh ws a := by
  cases l <;> rfl

theorem coh_qWs : ∀ (ws : PState) (ls : List PLabel) (a : Int), coh (qWs ws ls) a = coh ws a
  | _, [], _ => rfl
  | ws, l :: ls, a => (coh_qWs (qpost ws l) ls a).trans (coh_qpost ws l a)

/-- A store raises the coherence floor of its byte 0 to its timestamp. -/
theorem coh_stPost (ws : PState) (a : Int) {n : Nat} (hn : 0 < n) (asr vsr : List Dsrc) (ts : Nat) :
    ts ≤ coh (stPost ws a n asr vsr ts) a := by
  unfold stPost
  rw [PF.acqPost_false]
  have := (PF.storeRun_mono ws false (srcsView ws asr) (max (srcsView ws asr) (srcsView ws vsr)) a n
    ts).2.2.2.2.2.2.2.2.2.2.1 0 hn
  simpa using this

/-- A load raises the coherence floor of its byte 0 to the byte's source. -/
theorem coh_ldPost (ws : PState) (a : Int) (t : Nat) (v : BitVec 8) (r : List (Nat × BitVec 8)) (asr : List Dsrc)
    (vi : Nat) : t ≤ coh (ldPost ws a ((t, v) :: r) asr vi) a := by
  have e : coh (ldPost ws a ((t, v) :: r) asr vi) a = coh (loadBytes false
      (max (ldPre ws false false (srcsView ws asr)) vi)
      (loadByte ws false (max (ldPre ws false false (srcsView ws asr)) vi) a t) (a + 1) r) a := rfl
  rw [e]
  refine Nat.le_trans ?_ ((PF.loadBytes_mono false _ _ (a + 1) r).2.2.2.2.2.2.2.2.2.2.1 a)
  show t ≤ coh { ws with wCoh := insert ws.wCoh a (max (coh ws a)
    (max (max (max (ldPre ws false false (srcsView ws asr)) vi) (fwdView ws false a t)) t)) } a
  rw [PF.coh_insert_self]
  omega

theorem coh_fr (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) (a : Int) :
    coh (fr ws pc tvs vf) a = coh ws a := rfl

/-- COH of a store's byte 0. -/
theorem cohBelow_b0 {ws : PState} {base : Int} {n ts : Nat} (h : cohBelow ws base n ts) (hn : 0 < n) :
    coh ws base < ts := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h.1

/-! ## 6. The harts, in the logic -/

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

open Weak.Prom.SailL.Hart (se0 memA0 dsrc_reg pc0 endPC_eq code_eq lwI swI)
open Weak.Prom.SailK.LineCov (pcAt pcAt_succ uxaXget_wrX_ne)
open Weak.Prom.SailK (bTgt)

/-- **THE VALUE-COPY HART** `lw r,0(ra); sw r,0(rb); j .` proves `qLDv` (`hartLD` of SailLHart, with the store's
data: the copied word IS the answered bytes, `stBytes_ldVal`). -/
theorem hartLDv {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (r ra rb : BitVec 5) {xa xb : BitVec 64} (hprog : Pg.prog h = [lwI r ra, swI r rb])
    (hr0 : r ≠ 0) (hne : r ≠ rb) (hrr : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f r v) r = v)
    (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb) (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLDv M (paZ xa) (paZ xb) 4 (dsrcOfNum ra.toNat) (dsrcOfNum rb.toNat)
      (dsrcOfNum r.toNat))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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

/-- The branch `b<op> r, x0, +4` (to the next instruction either way). -/
abbrev brNextI (op : bop) (r : BitVec 5) : instruction := .BTYPE (BitVec.ofInt 13 4, .Regidx 0#5, .Regidx r, op)

/-- **LB+CTRL, any branch op** `lw r,0(ra); b<op> r,x0,+4; sw d,0(rb); j .` proves `qLD` (SailLHart's `hartLC`
with the branch op a parameter: `beq` for lbCtrlsBeq). -/
theorem hartLCo {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) (op : bop) (r ra d rb : BitVec 5) {xa xb vd : BitVec 64}
    (hprog : Pg.prog h = [lwI r ra, brNextI op r, swI d rb]) (hr0 : r ≠ 0) (hne1 : r ≠ rb) (hne2 : r ≠ d)
    (hra : uxaXget (Pg.file c) ra = xa) (hrb : uxaXget (Pg.file c) rb = xb) (hd : uxaXget (Pg.file c) d = vd)
    (hka : KAddr xa 4) (hkb : KAddr xb 4) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (PF.qLD M (paZ xa) (paZ xb) 4 (dsrcOfNum ra.toNat) (dsrcOfNum rb.toNat)
      (dsrcOfNum d.toNat))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hcode := code_eq hprog
  have ha0 : paZ (uxaXget (Pg.file c) ra + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ xa := by
    rw [se0, BitVec.add_zero, hra]
  have heb : enc (.BTYPE (2#12 ++ 0#1, .Regidx 0#5, .Regidx r, op)) = some _ :=
    Prog.enc_btypeU (rs2 := 0#5) (rs1 := r) 2#12 op _ rfl
  iapply (wp_lw (ws := psInit) (τ := []) bndClean_none (Hart.enc_lw r ra)
    (kpreT hP (k := 0) hh (by rw [hcode]; rfl) (Hart.enc_lw r ra) (file_agree _ _) (pc0 hc))
    (by rw [se0, BitVec.add_zero, hra]; exact hka)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, ha0]
      dsimp only [PF.qLD, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %hld0 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  rw [ldLab, ha0] at hev1
  have hpc1' : g1 .PC = pcAt h 1 := by rw [hpc1, pc0 hc, pcAt_succ]
  have hdd : ∀ p ∈ ltvs0, p.1 ≤ regv ws1 r.toNat := by
    intro p hp
    rw [hws1, ldW_regv _ hr0 tick]
    exact ld_ldvj rfl p hp
  iapply (wp_btype (off := 2#12) (rs2 := 0#5) (rs1 := r) (op := op) hcl1 heb
    (kpreT hP (k := 1) hh (by rw [hcode, ← Hart.off4]; rfl) heb hag1 hpc1'))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %g2 %tr2 %ws2 %hend2 %hev2 %hws2 Hst
  obtain ⟨hpc2, hag2, hfr2, hcl2⟩ := hend2
  have hpc2' : g2 .PC = pcAt h 2 := by
    rw [hpc2, Hart.bTgt4, ite_self, hpc1', pcAt_succ]
  have hb : uxaXget g2 rb = xb := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne1, hrb]
  have hd' : uxaXget g2 d = vd := by
    rw [uxaXget_frame hfr2, uxaXget_frame hfr1, uxaXget_wrX_ne _ _ hne2, hd]
  have hlab : stLab g2 4 (BitVec.ofInt 12 0) d rb =
      LStore false false (paZ xb) (stBytes 4 vd) (dsrcOfNum rb.toNat) (dsrcOfNum d.toNat) := by
    simp only [stLab, memA0, hb, hd']
  have hcap : regv ws1 r.toNat ≤ ws2.wVcap := by rw [hws2]; exact brL_vcap _ _ _ _ hr0 _ _ _
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 (Hart.enc_sw d rb)
    (kpreT hP (k := 2) hh (by rw [hcode]; rfl) (Hart.enc_sw d rb) hag2 hpc2')
    (by rw [memA0, hb]; exact hkb)
    (fun tvs vf ts hst _ => by
      rw [hlab, hev2, hev1]
      dsimp only [PF.qLD, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      refine ⟨⟨ltvs0, rfl, hans0.1⟩, _, Weak.wbytesLength 4 _, ⟨ts, by have := hst.2.2; omega, rfl⟩,
        fun _ p hp => ?_⟩
      have h1 := (stOk_lt hst).2.2.1
      rw [fr_vcap] at h1
      exact Nat.lt_of_le_of_lt (Nat.le_trans (hdd p hp) hcap) h1))
  iframe Hst
  inext
  iintro %tick3 %tvs3 %vf3 %ts %g3 %tr3 %ws3 %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **RNG's reader** `lw x10,0(x8); addi x5,x10,1; sw x5,0(x9); j .` proves `qLA` with `B = id`: the store's data
source `x5` has the view of `x10`, the load-result view, above every byte's source (the data dependency through the
ALU). -/
theorem hartRng {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.lw 10 8, Prog.Asm.addi 5 10 1, Prog.Asm.sw 5 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (RowF.ds 8)) id)) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
      LStore false false (paZ ay) (stBytes 4 (uxaXget g2 (r5 5))) (RowF.ds 9) (RowF.ds 5) := by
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
theorem hartLbfd {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.lw 10 8, Prog.Asm.bne 10 0 16, Prog.Asm.addi 5 0 1, Prog.Asm.sw 5 9,
      Prog.Asm.j 12, Prog.Asm.addi 5 0 1, Prog.Asm.sw 5 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (RowF.ds 8)) id)) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
  have hh2 : (memEvS tr2).head? = some (LLoad false false (paZ ax) ltvs0 (RowF.ds 8), none) := by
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
theorem hartSeq {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.lw 10 8, Prog.Asm.addi 5 0 1, Prog.Asm.beq 10 5 8, Prog.Asm.sw 5 8,
      Prog.Asm.lw 11 8, Prog.Asm.sw 11 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hlx : paZ ax + 4 ≤ (codeBase 0 : Int)) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (RowF.ds 8)) id)) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
  have hh1 : (memEvS tr1).head? = some (LLoad false false (paZ ax) ltvs0 (RowF.ds 8), none) := by rw [hev1]; rfl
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
      memEvS τ ≠ [] → (memEvS τ).head? = some (LLoad false false (paZ ax) ltvs0 (RowF.ds 8), none) →
      ⊢@{IProp GF} hartSt γ ws τ -∗
        wpH γ ⟨Pg.img, M, h⟩ (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (RowF.ds 8)) id)) ⟨c, .pure (), g, none, ix⟩ := by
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
theorem hartArm0 {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.lw 10 8, Prog.Asm.addi 5 0 1, Prog.Asm.sw 5 8])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hkx : KAddr ax 4) (hlx : paZ ax + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (RowF.ds 8)) (·.take 1)))
      (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
      have hlt := cohBelow_b0 hst.2.1 (Nat.lt_of_lt_of_eq (by decide) (Weak.wbytesLength 4 _).symm)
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
theorem hartAcq {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.amoor 4 10 0 8 (aq := true), Prog.Asm.addi 5 0 1, Prog.Asm.sw 5 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hlx : paZ ax + 4 ≤ (codeBase 0 : Int)) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLA M (isAmoLd true (paZ ax) 4 (RowF.ds 8)) (·.take 1)))
      (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
theorem hartRel {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.lw 10 8, Prog.Asm.addi 5 0 1, Prog.Asm.amoswap 4 0 5 9 (rl := true)])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4) (hly : paZ ay + 4 ≤ (codeBase 0 : Int)) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qLA M (isLd (paZ ax) 4 (RowF.ds 8)) (·.take 1)))
      (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
    rw [hws1, (qWs_v _ _).1]; exact ld_b0 (w := ⟨Pg.img, M, h⟩) hnc hld0 rfl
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
  have hh2 : (memEvS tr2).head? = some (LLoad false false (paZ ax) ((s0, b0) :: r0) (RowF.ds 8), none) := by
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
floor of `x` to its timestamp, the load's byte-0 source sees no write to `x` between it and the store; lane D1b's
`hart_SL` with the `li`). -/
theorem hartCoh {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax vv : BitVec 64} {imm : Int}
    (hprog : Pg.prog h = [Prog.Asm.addi 5 0 imm, Prog.Asm.sw 5 8, Prog.Asm.lw 10 8])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hkx : KAddr ax 4)
    (hv : ∀ f : RegFile, uxaXget (wrX f (r5 5)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 imm))) (r5 5) = vv) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (PF.qWR M (paZ ax) (paZ ax) 4 (stBytes 4 vv) (RowF.ds 8) (RowF.ds 5)
      (RowF.ds 8))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
      dsimp only [PF.qWR, q2, memEvS, List.filter, List.nil_append]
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
    exact coh_stPost _ _ (Nat.lt_of_lt_of_eq (by decide) (Weak.wbytesLength 4 _).symm) _ _ _
  have ha2 : paZ (uxaXget g2 (r5 8) + BitVec.signExtend 64 (BitVec.ofInt 12 0)) = paZ ax := by
    rw [se0, BitVec.add_zero, hx2]
  -- `lw x10,0(x8)`
  iapply (wp_lw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2')
    (by rw [se0, BitVec.add_zero, hx2]; exact hkx)
    (fun tvs vf ltvs vi hl hld _ => by
      have hord : noCmo M → ¬ writesIn M (paZ ax) (src0 (LLoad false false (paZ ax) ltvs (RowF.ds 8), none)) t0 := by
        intro hnc
        obtain ⟨⟨s1, b1⟩, r1, rfl⟩ := tvs4 hl
        have hw := (PF.loadOk_b0nc hnc hld.1).2
        rw [coh_fr, ha2] at hw
        exact fun hwi => hw (PF.writesIn_mono hwi (Nat.le_trans hcoh (Nat.le_max_right _ _)))
      rw [ldLab, ha2, hev2]
      dsimp only [PF.qWR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨t0, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩, hord⟩))
  iframe Hst
  inext
  iintro %tick3 %la3 %tvs3 %vf3 %ltvs3 %vi3 %g3 %tr3 %ws3 %_ %_ %hend3 %_ %_ Hst
  obtain ⟨hpc3, hag3, _, hcl3⟩ := hend3
  iapply (wp_spinP hP hh)
  · ipureintro
    exact ⟨hag3, by rw [hpc3, hpc2', pcAt_succ, endPC_eq hprog]; rfl, hcl3⟩
  · iexact Hst

/-- **RAM-AQ's writer** `li x5,1; amoswap.w.aq x10,x5,(x8); li x7,1; sw x7,0(x9); j .` proves `qAW` (SailLExcl):
the AMO's ACQUIRE raises the store floor to its write (`amoStPost_ts`), below the store (rule 5). -/
theorem hartRamAq {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.addi 5 0 1, Prog.Asm.amoswap 4 10 5 8 (aq := true), Prog.Asm.addi 7 0 1,
      Prog.Asm.sw 7 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4)
    (hv5 : ∀ f : RegFile, uxaXget (wrX f (r5 5)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 1))) (r5 5) = 1#64)
    (hv7 : ∀ f : RegFile, uxaXget (wrX f (r5 7)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 1))) (r5 7) = 1#64) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (SailL.qAW (paZ ax) (paZ ay) 4 true false (· = stBytes 4 1#64)
      (stBytes 4 1#64) (RowF.ds 8) (RowF.ds 5) (RowF.ds 9) (RowF.ds 7))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
      dsimp only [SailL.qAW, PF.q3, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩)
    (fun la tvs vf ltvs vi ts hans hamo _ => by
      rw [hx1, h51, amoSwap_data, hev1]
      dsimp only [SailL.qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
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
      dsimp only [SailL.qAW, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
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

/-- **WSUB's writer** `li x6,3; li x7,1; sw x6,0(x8); fence w,w; sw x7,0(x9); j .` proves `qWW` (SailLHart's
`hartWW` after the two `li`s: the fence orders the stores). -/
theorem hartWsub0 {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.addi 6 0 3, Prog.Asm.addi 7 0 1, Prog.Asm.sw 6 8, Prog.Asm.fWW,
      Prog.Asm.sw 7 9])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4)
    (hv6 : ∀ f : RegFile, uxaXget (wrX f (r5 6)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 3))) (r5 6) = 3#64)
    (hv7 : ∀ f : RegFile, uxaXget (wrX f (r5 7)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 1))) (r5 7) = 1#64) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (PF.qWW (paZ ax) (paZ ay) (stBytes 4 3#64) (stBytes 4 1#64) (RowF.ds 8)
      (RowF.ds 6) (RowF.ds 9) (RowF.ds 7))) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
      dsimp only [PF.qWW, q2, memEvS, List.filter, List.nil_append]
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
    rw [hws4, show SailK.fenceLs 1#4 1#4 = [LFence false true false true] by decide]
    refine Nat.le_trans ?_ (qWs_fenceW _ [LCtrl []] (tickL tick4) false false)
    rw [(fpost_v ..).2.1, hws3, (qWs_v ..).2.1]
    exact stPost_vw ..
  iapply (wp_sw (ws := ws4) (τ := tr4) hcl4 he4 (kpreT hP hh hk4 he4 hag4 hpc4') (by rw [memA0, hy4]; exact hky)
    (fun tvs vf ts hst _ => by
      rw [stLab0 hy4, h74, hev4, hev3]
      have h1 := (stOk_lt hst).2.2.2
      rw [(fr_v ..).2.2.2.2.1] at h1
      dsimp only [PF.qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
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
theorem hartWsub1 {Pg : SProg} (hP : Pg.wf) (M : List PMsg) (c : CPU) {h : Nat} (hc : c.val = h)
    (hh : h < Pg.harts.length) {ax ay : BitVec 64}
    (hprog : Pg.prog h = [Prog.Asm.addi 28 0 2, Prog.Asm.lw 10 9, Prog.Asm.sw 10 8, Prog.Asm.sw 28 8])
    (hx : uxaXget (Pg.file c) (r5 8) = ax) (hy : uxaXget (Pg.file c) (r5 9) = ay) (hkx : KAddr ax 4)
    (hky : KAddr ay 4)
    (hv28 : ∀ f : RegFile, uxaXget (wrX f (r5 28)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 2))) (r5 28) = 2#64) :
    ⊢@{IProp GF} wp Pg.img M h (ΨR Pg.txt (qWsub1 M (paZ ay) (paZ ax) 2#64)) (hartInit c (Pg.file c)) := by
  unfold wp hartInit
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
      dsimp only [qWsub1, PF.q3, memEvS, List.filter, List.nil_append]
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
  have hdep : ∀ {pc tvs vf a d ts}, StOk ⟨Pg.img, M, h⟩ (fr ws2 pc tvs vf) a d (dsrcOfNum (r5 8).toNat)
      (dsrcOfNum (r5 10).toNat) ts →
      ∀ p ∈ ltvs0, p.1 < ts := fun hst p hp => by
    have h1 := (stOk_lt hst).2.1
    rw [dsrc_reg (by decide), srcsView_reg1, regv_fr] at h1
    exact Nat.lt_of_le_of_lt (hdd p hp) h1
  have hlab2 : stLab g2 4 (BitVec.ofInt 12 0) (r5 10) (r5 8) =
      LStore false false (paZ ax) (ltvs0.map Prod.snd) (RowF.ds 8) (RowF.ds 10) := by
    rw [stLab0 hx2, hv10, stBytes_ldVal hans0]
  iapply (wp_sw (ws := ws2) (τ := tr2) hcl2 he2 (kpreT hP hh hk2 he2 hag2 hpc2') (by rw [memA0, hx2]; exact hkx)
    (fun tvs vf ts hst _ => by
      rw [hlab2, hev2]
      dsimp only [qWsub1, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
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
      dsimp only [qWsub1, PF.q3, memEvS, List.filter, List.nil_append, List.cons_append]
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

/-! ## 7. The litmus locations: the image, disjointness -/

/-- The image of a program with no initial bytes holds 0 on `x`'s and `y`'s 4 bytes. -/
theorem img0 {Pg : SProg} (hm : Pg.mem = []) {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 Pg.img d0 Pg.start M run) :
    ∀ (a : Int), a = RowF.lX ∨ a = RowF.lY → ∀ j : Nat, j < 4 → run.cfg.pcImg (a + j) = some 0 := by
  intro a ha j hj
  rw [PF.validRun_img hv.1]
  exact Hart.img_low _ hm (by rcases ha with rfl | rfl <;> simp only [codeBase, RowF.lX, RowF.lY] <;> omega)

/-- A 4-byte message at `x` holds no byte of `y`, and conversely. -/
theorem offXY : ∀ (a b : Int), (a = RowF.lX ∧ b = RowF.lY ∨ a = RowF.lY ∧ b = RowF.lX) → ∀ m : PMsg, m.pa = b →
    m.data.length = 4 → ∀ j : Nat, j < 4 → m.byteAt (a + j) = none := by
  intro a b hab m hpa hd j hj
  refine PF.byteAt_off hpa ?_
  rw [hd]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [RowF.lX, RowF.lY] <;> omega

/-- **ONE SIDE OF COH**: hart `a` stored `da` to `x` then loaded `x` (`qWR x x`); it read a byte `v ≠ 0` (image 0)
that its own store does not hold; hart `b` (`qWR x x`) is the only other hart with memory entries.  Then the source
is `b`'s store, and it is above `a`'s (COH: `a`'s load sees no write between its source and its store). -/
theorem coh_side {P D : Type} {run : PFRun P D} {M : List PMsg} (hpart : PartOk run M) (hwf : run.traceWf M)
    (hnc : noCmo M) {a b : Nat} {x : Int} {da db : List (BitVec 8)} {as0 vs0 as1 bs0 ws0 bs1 : List Dsrc}
    (hQa : PF.qWR M x x 4 da as0 vs0 as1 (memEvS (run.trace a)))
    (hQb : PF.qWR M x x 4 db bs0 ws0 bs1 (memEvS (run.trace b)))
    (hnot : ∀ h, h ≠ a → h ≠ b → memEvS (run.trace h) = [])
    (hx0 : run.cfg.pcImg x = some 0) (hda : 0 < da.length) {v : Nat} (ho : run.obsLoad a 0 = some v)
    (hv0 : v % 256 ≠ 0) (hva : ∀ c, da[0]? = some c → c.toNat ≠ v % 256) :
    ∃ ta tb, (LStore false false x da as0 vs0, some ta) ∈ memEvS (run.trace a) ∧
      (LStore false false x db bs0 ws0, some tb) ∈ memEvS (run.trace b) ∧ ta < tb := by
  obtain ⟨s, c, ta, hr, hc, hta, hin, hord⟩ := SailL.qWR_out hwf (by decide) hQa ho
  obtain ⟨m, hm, hpa, hd⟩ := st_msg hwf hin
  have hbm : m.byteAt x = da[0]? := by
    have := PF.byteAt_dat hpa 0; rw [hd] at this; simpa using this
  obtain ⟨k, rfl⟩ : ∃ k, ta = k + 1 := ⟨ta - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  have hne : s ≠ k + 1 := by
    rintro rfl
    simp only [memByte, hm, Option.bind_some, hbm] at hr
    exact hva c hr hc
  have hge : k + 1 ≤ s := by
    refine Nat.le_of_not_lt fun hlt => hord hnc (PF.writesIn_of (k := k) hm ?_ (by omega) (Nat.le_refl _))
    rw [hbm]; exact Option.isSome_iff_exists.2 ⟨_, List.getElem?_eq_getElem hda⟩
  have hc0 : c ≠ 0 := fun e => hv0 (by rw [← hc, e]; rfl)
  obtain ⟨h', e, he, het, m', hlw, hbm'⟩ := writer_of hpart hwf hr hx0 hc0
  by_cases ha : h' = a
  · subst ha; exact absurd (PF.qWR_st_uniq hQa he het hin rfl) hne
  by_cases hb : h' = b
  · subst hb
    obtain rfl := PF.qWR_writer hQb he het
    exact ⟨k + 1, s, hin, he, by omega⟩
  · rw [hnot h' ha hb] at he; cases he

end Weak.Prom.SailL.RowH

/-! ## 8. The rows -/

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Dsrc)
open Weak.Prom
open Weak.Prom.SailL.RowH
open Weak.Prom.SailL.RowF (lX lY ds kaX kaY)
open Weak.Prom.PF (Trace PFRun PFRun.trace PFRun.obsLoad isLd isAmoLd tvsOf loadsOf loadLikeTvs kit_read0 lastByte)
open Weak.Prom.Mach (readsOf)
open PLabel
open Weak.Prom.SailK.LineCov (noErrF_lines)
open Weak.Prom.SailK (stBytes)
open Weak.Prom.Prog (SProg codeBase file_gpr start_get obsL doneL memVal SailForbidden EraseInv)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode

/-! ### Row 4′, LB+ctrls with `beq` (lbCtrlsBeq) -/

/-- **`O_lbCtrlsBeq`** (RefTests `lbCtrlsBeq`, `ands [r 0 5 1, r 1 5 1]`): both harts' first loads return 1. -/
def _root_.Weak.Prom.Prog.O_lbCtrlsBeq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

theorem lbCtrlsBeq_eraseInv : EraseInv Prog.O_lbCtrlsBeq :=
  EraseInv.of_self fun T B => by simp [Prog.O_lbCtrlsBeq]

/-- `lbCtrlsBeq` has no error (straight-line covers; bases `x6`, `x8`; `beq` to the next instruction). -/
theorem lbCtrlsBeq_noErrF : Prog.NoErrF Prog.Lit.lbCtrlsBeq :=
  noErrF_lines Prog.Lit.lbCtrlsBeq_wf (fun h => if h = 0 then [(r5 6, 0x80001000#64), (r5 8, 0x80002000#64)]
    else [(r5 6, 0x80002000#64), (r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of lbCtrlsBeq: both harts `ld; st` with the store above every byte's source of the load (`qLD`). -/
def RLbB (M : List PMsg) : Nat → Trace → Prop
  | 0 => PF.qLD M lX lY 4 (ds 6) (ds 8) (ds 7)
  | 1 => PF.qLD M lY lX 4 (ds 6) (ds 8) (ds 7)
  | _ => PF.q0

/-- **ROW 4′, `sail_lbCtrlsBeq`: LB+ctrls with `beq` is FORBIDDEN END TO END ON SAIL** (RefTests `lbCtrlsBeq`, the
`beq` variant of row 4; herd `exists (0:x5=1 /\ 1:x5=1)`), through the one base logic: each hart's store is control
dependent on its load (`beq x5,x0,+4`: the branch's `LCtrl` raises the capture view, rule 11), so `lb_core`; and no
hart havocs (`NoErrF`).  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_lbCtrlsBeq : SailForbidden Prog.Lit.lbCtrlsBeq Prog.O_lbCtrlsBeq := by
  refine ⟨fun d0 M run hv hO => ?_, lbCtrlsBeq_noErrF⟩
  simp only [Prog.O_lbCtrlsBeq, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := Hart.adeq_row hv (RLbB M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Hart.lowSt_qLD (by decide) ev hR
      | 1, hR => Hart.lowSt_qLD (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact Hart.lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartLCo Prog.Lit.lbCtrlsBeq_wf M c hc (by decide) .BEQ (r5 5) (r5 6) (r5 7) (r5 8)
          (xa := 0x80001000#64) (xb := 0x80002000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY
      | 1, _, hc =>
        exact hartLCo Prog.Lit.lbCtrlsBeq_wf M c hc (by decide) .BEQ (r5 5) (r5 6) (r5 7) (r5 8)
          (xa := 0x80002000#64) (xb := 0x80001000#64) (vd := 1#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.lbCtrlsBeq) rfl hv
  exact lb_core hpart hwf hnc (a := 0) (b := 1) (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inl ⟨rfl, rfl⟩))
    (offXY _ _ (.inr ⟨rfl, rfl⟩)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by
      match h, h0, h1 with
      | n + 2, _, _ => exact hQ (n + 2)) (va := 1) (vb := 1) (by decide) (by decide) hO

/-! ### Row 60, RNG (rng) -/

/-- **`O_rng`** (RefTests `rng`, `not (0:x10=0)`): hart 0's load returned a non-zero value. -/
def _root_.Weak.Prom.Prog.O_rng (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  ∃ v, obsL (T 0) 0 = some v ∧ v ≠ 0

theorem rng_eraseInv : EraseInv Prog.O_rng := EraseInv.of_self fun T B => by simp [Prog.O_rng]

/-- `rng` has no error (straight-line covers; bases `x8`, `x9`). -/
theorem rng_noErrF : Prog.NoErrF Prog.Lit.rng :=
  noErrF_lines Prog.Lit.rng_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of RNG: hart 0 reads `x` then writes above every byte's source (`qLA`); hart 1 copies `y` to `x`. -/
def RRng (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) id
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => PF.q0

/-- **ROW 60, `sail_rng`: RNG is FORBIDDEN END TO END ON SAIL** (RefTests `rng`, SLR; herd `exists (not (0:x10=0))`):
H0 `lw a,(x); addi t,a,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: hart 0's load cannot return a non-zero value — a
non-zero byte comes from hart 1's store, which copied it from hart 0's store, which is above the byte's source
(`lbv_row`); and no hart havocs.  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_rng : SailForbidden Prog.Lit.rng Prog.O_rng := by
  refine ⟨fun d0 M run hv hO => ?_, rng_noErrF⟩
  obtain ⟨v, hO, hv0⟩ := hO
  rw [← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RRng M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRng Prog.Lit.rng_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Prog.Lit.rng_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.rng) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO (selNZ hv0)

/-! ### Row 59, LBfd (lbfd59) -/

/-- **`O_lbfd59`** (RefTests `lbfd`, `ands [r 0 10 1, r 1 11 1]`): both harts' loads return 1. -/
def _root_.Weak.Prom.Prog.O_lbfd59 (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 1 ∧ obsL (T 1) 0 = some 1

theorem lbfd59_eraseInv : EraseInv Prog.O_lbfd59 := EraseInv.of_self fun T B => by simp [Prog.O_lbfd59]

/-- `lbfd59` has no error (straight-line covers; bases `x8`, `x9`; the branch and the jump inside the code). -/
theorem lbfd59_noErrF : Prog.NoErrF Prog.Lit.lbfd59 :=
  noErrF_lines Prog.Lit.lbfd59_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of LBfd: hart 0 reads `x`, every write above every byte's source (`qLA`); hart 1 copies `y` to `x`. -/
def RLbfd (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) id
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => PF.q0

/-- **ROW 59, `sail_lbfd59`: LBfd is FORBIDDEN END TO END ON SAIL** (RefTests `lbfd`, XMM/Promising'17; herd
`exists (0:x10=1 /\ 1:x11=1)`): H0 `lw a,(x); bnez a,L1; li t,1; sw t,(y); j L2; L1: li t,1; sw t,(y); L2:` ‖
H1 `lw b,(y); sw b,(x)`: both paths store 1 to `y`, but the store is control dependent on the load (rule 11's
syntactic dependency), so hart 0's load cannot see hart 1's copy of its own store (`lbv_row`); and no hart havocs.
Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_lbfd59 : SailForbidden Prog.Lit.lbfd59 Prog.O_lbfd59 := by
  refine ⟨fun d0 M run hv hO => ?_, lbfd59_noErrF⟩
  simp only [Prog.O_lbfd59, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RLbfd M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartLbfd Prog.Lit.lbfd59_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Prog.Lit.lbfd59_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.lbfd59) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO.1
    (sel1 (fun tv r => List.mem_cons_self ..))

/-! ### Row 58, SEQ (seqT) -/

/-- **`O_seqT`** (RefTests `seqT`, `r 0 10 1`): hart 0's first load returns 1. -/
def _root_.Weak.Prom.Prog.O_seqT (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem seqT_eraseInv : EraseInv Prog.O_seqT := EraseInv.of_self fun T B => by simp [Prog.O_seqT]

/-- `seqT` has no error (straight-line covers; bases `x8`, `x9`; the branch inside the code). -/
theorem seqT_noErrF : Prog.NoErrF Prog.Lit.seqT :=
  noErrF_lines Prog.Lit.seqT_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of SEQ: hart 0 reads `x`, every write above every byte's source (`qLA`); hart 1 copies `y` to `x`. -/
def RSeq (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) id
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 12)
  | _ => PF.q0

/-- **ROW 58, `sail_seqT`: SEQ is FORBIDDEN END TO END ON SAIL** (RefTests `seqT`, XMM; herd `exists (0:x10=1)`):
H0 `lw a,(x); li t,1; beq a,t,L; sw t,(x); L: lw u,(x); sw u,(y)` ‖ H1 `lw v,(y); sw v,(x)`: every store of hart 0
follows the branch on `a` (rule 11), so the 1 hart 0's first load reads is no store of its own and comes from hart
1's copy of a store of hart 0 above it (`lbv_row`); and no hart havocs.  Scope: no FENCE.I, fetch-image-only,
single-size (NA-6), no devices/CMOs. -/
theorem sail_seqT : SailForbidden Prog.Lit.seqT Prog.O_seqT := by
  refine ⟨fun d0 M run hv hO => ?_, seqT_noErrF⟩
  simp only [Prog.O_seqT, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RSeq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartSeq Prog.Lit.seqT_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide) (by decide)
      | 1, _, hc =>
        exact hartLDv Prog.Lit.seqT_wf M c hc (by decide) (r5 12) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.seqT) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => List.mem_cons_self ..))

/-! ### Row 54, LBa (lbAcq) -/

/-- **`O_lbAcq`** (RefTests `lbAcq`, `r 0 10 1`): hart 0's AMO read returns 1. -/
def _root_.Weak.Prom.Prog.O_lbAcq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem lbAcq_eraseInv : EraseInv Prog.O_lbAcq := EraseInv.of_self fun T B => by simp [Prog.O_lbAcq]

/-- `lbAcq` has no error (straight-line covers with the AMO arm; bases `x8`, `x9`). -/
theorem lbAcq_noErrF : Prog.NoErrF Prog.Lit.lbAcq :=
  noErrF_linesA Prog.Lit.lbAcq_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of LBa: hart 0's AMO reads `x`, every write above its byte-0 source (`qLA`); hart 1 copies `y` to `x`. -/
def RLbAcq (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isAmoLd true lX 4 (ds 8)) (·.take 1)
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => PF.q0

/-- **ROW 54, `sail_lbAcq`: LBa is FORBIDDEN END TO END ON SAIL** (RefTests `lbAcq`, Promising'17; herd
`exists (0:x10=1)`): H0 `amoor.w.aq a0,x0,(x); li t,1; sw t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the AMO's write is
above its read, and its acquire orders it before the store (rule 5), so the 1 the AMO reads comes from hart 1's copy
of a later store (`lbv_row`); and no hart havocs.  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no
devices/CMOs. -/
theorem sail_lbAcq : SailForbidden Prog.Lit.lbAcq Prog.O_lbAcq := by
  refine ⟨fun d0 M run hv hO => ?_, lbAcq_noErrF⟩
  simp only [Prog.O_lbAcq, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RLbAcq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartAcq Prog.Lit.lbAcq_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide) (by decide)
      | 1, _, hc =>
        exact hartLDv Prog.Lit.lbAcq_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.lbAcq) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_amo (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => by simp))

/-! ### Row 55, LBr (lbRel) -/

/-- **`O_lbRel`** (RefTests `lbRel`, `r 0 10 1`): hart 0's load returns 1. -/
def _root_.Weak.Prom.Prog.O_lbRel (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem lbRel_eraseInv : EraseInv Prog.O_lbRel := EraseInv.of_self fun T B => by simp [Prog.O_lbRel]

/-- `lbRel` has no error (straight-line covers with the AMO arm; bases `x8`, `x9`). -/
theorem lbRel_noErrF : Prog.NoErrF Prog.Lit.lbRel :=
  noErrF_linesA Prog.Lit.lbRel_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of LBr: hart 0 reads `x`, every write above its byte-0 source (`qLA`); hart 1 copies `y` to `x`. -/
def RLbRel (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) (·.take 1)
  | 1 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 11)
  | _ => PF.q0

/-- **ROW 55, `sail_lbRel`: LBr is FORBIDDEN END TO END ON SAIL** (RefTests `lbRel`, Promising'17; herd
`exists (0:x10=1)`): H0 `lw a0,(x); li t,1; amoswap.w.rl x0,t,(y)` ‖ H1 `lw b,(y); sw b,(x)`: the release AMO's
write is above the load (rule 7), so the 1 the load reads comes from hart 1's copy of a later write
(`lbv_row`); and no hart havocs.  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_lbRel : SailForbidden Prog.Lit.lbRel Prog.O_lbRel := by
  refine ⟨fun d0 M run hv hO => ?_, lbRel_noErrF⟩
  simp only [Prog.O_lbRel, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RLbRel M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_qLA (fun _ ⟨_, e, _⟩ => by rw [e]) ev hR
      | 1, hR => lowW_qLDv (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRel Prog.Lit.lbRel_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (by decide)
      | 1, _, hc =>
        exact hartLDv Prog.Lit.lbRel_wf M c hc (by decide) (r5 11) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.lbRel) rfl hv
  exact lbv_row hpart hwf hnc (a := 0) (b := 1) p0_ld (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2))
    (h0 _ (.inl rfl)) (h0 _ (.inr rfl)) (offXY _ _ (.inr ⟨rfl, rfl⟩)) hO
    (sel1 (fun tv r => by simp))

/-! ### Row 53, ARM-weak (armWeak) -/

/-- **`O_armWeak`** (RefTests `armWeak`, `r 0 10 1`): hart 0's load returns 1. -/
def _root_.Weak.Prom.Prog.O_armWeak (T : Nat → List PLabel) (_B : Nat → Nat) : Prop := obsL (T 0) 0 = some 1

theorem armWeak_eraseInv : EraseInv Prog.O_armWeak := EraseInv.of_self fun T B => by simp [Prog.O_armWeak]

/-- `armWeak` has no error (straight-line covers; bases `x8` / `x8`, `x9`). -/
theorem armWeak_noErrF : Prog.NoErrF Prog.Lit.armWeak :=
  noErrF_lines Prog.Lit.armWeak_wf (fun h => if h = 0 then [(r5 8, 0x80001000#64)]
    else [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of ARM-weak: hart 0 reads `x` and stores `x` above its byte-0 source (COH, `qLA`); hart 1 copies `x` to `y`,
hart 2 copies `y` to `x`. -/
def RArm (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLA M (isLd lX 4 (ds 8)) (·.take 1)
  | 1 => qLDv M lX lY 4 (ds 8) (ds 9) (ds 11)
  | 2 => qLDv M lY lX 4 (ds 9) (ds 8) (ds 12)
  | _ => PF.q0

/-- **ROW 53, `sail_armWeak`: ARM-weak is FORBIDDEN END TO END ON SAIL** (RefTests `armWeak`, Promising'17; herd
`exists (0:x10=1)`): H0 `lw a0,(x); li t,1; sw t,(x)` ‖ H1 `lw a1,(x); sw a1,(y)` ‖ H2 `lw a2,(y); sw a2,(x)`: the 1
hart 0 reads is not its own later store (COH), so it is hart 2's copy of hart 1's copy of a write to `x` below it —
which is neither hart 0's store (above the read) nor hart 2's (above the copies); and no hart havocs.  Scope: no
FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_armWeak : SailForbidden Prog.Lit.armWeak Prog.O_armWeak := by
  refine ⟨fun d0 M run hv hO => ?_, armWeak_noErrF⟩
  simp only [Prog.O_armWeak, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RArm M)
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
        exact hartArm0 Prog.Lit.armWeak_wf M c hc (by decide) (ax := 0x80001000#64) rfl
          (by rw [file_gpr, hc]; decide) kaX (by decide)
      | 1, _, hc =>
        exact hartLDv Prog.Lit.armWeak_wf M c hc (by decide) (r5 11) (r5 8) (r5 9) (xa := 0x80001000#64)
          (xb := 0x80002000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaX kaY
      | 2, _, hc =>
        exact hartLDv Prog.Lit.armWeak_wf M c hc (by decide) (r5 12) (r5 9) (r5 8) (xa := 0x80002000#64)
          (xb := 0x80001000#64) rfl (by decide) (by decide) (fun _ _ => rfl) (by rw [file_gpr, hc]; decide)
          (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 3, hlt, _ => exact absurd hlt (by show ¬ n + 3 < 3; omega))
  have h0 := img0 (Pg := Prog.Lit.armWeak) rfl hv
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
    obtain ⟨hpa, hda⟩ := PF.lw_st hlw
    exact offXY _ _ (.inl ⟨rfl, rfl⟩) m hpa (by rw [hda, hd]) j hj4
  have hw2 : ∀ e ∈ memEvS (run.trace 2), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt (lY + j) = none := by
    intro e he t ht m hlw
    obtain ⟨d, hd, rfl, _⟩ := qLDv_writer (hQ 2) he ht
    obtain ⟨hpa, hda⟩ := PF.lw_st hlw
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
def _root_.Weak.Prom.Prog.O_coh (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 0) 0 = some 2 ∧ obsL (T 1) 0 = some 1

theorem coh_eraseInv : EraseInv Prog.O_coh := EraseInv.of_self fun T B => by simp [Prog.O_coh]

/-- `coh` has no error (straight-line covers; base `x8`). -/
theorem coh_noErrF : Prog.NoErrF Prog.Lit.coh :=
  noErrF_lines Prog.Lit.coh_wf (fun _ => [(r5 8, 0x80001000#64)]) (by decide +kernel) (by decide +kernel)

/-- Ψ of COH: each hart stores its value to `x`, then loads `x` with no write between its source and its store. -/
def RCoh (M : List PMsg) : Nat → Trace → Prop
  | 0 => PF.qWR M lX lX 4 (stBytes 4 1#64) (ds 8) (ds 5) (ds 8)
  | 1 => PF.qWR M lX lX 4 (stBytes 4 2#64) (ds 8) (ds 5) (ds 8)
  | _ => PF.q0

/-- **ROW 57, `sail_coh`: COH is FORBIDDEN END TO END ON SAIL** (RefTests `coh`, Promising'17; herd
`exists (0:x10=2 /\ 1:x10=1)`): `sw 1,(x); lw a,(x)` ‖ `sw 2,(x); lw b,(x)`: each load sees no write between its
source and its own store (COH), so hart 0 reading 2 puts hart 1's store above hart 0's and hart 1 reading 1 the
converse (`coh_side` twice); and no hart havocs.  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no
devices/CMOs. -/
theorem sail_coh : SailForbidden Prog.Lit.coh Prog.O_coh := by
  refine ⟨fun d0 M run hv hO => ?_, coh_noErrF⟩
  simp only [Prog.O_coh, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := Hart.adeq_row hv (RCoh M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => Hart.lowSt_qWR (by decide) ev hR
      | 1, hR => Hart.lowSt_qWR (by decide) ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; exact Hart.lowSt_nil)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartCoh Prog.Lit.coh_wf M c hc (by decide) (ax := 0x80001000#64) (imm := 1) rfl
          (by rw [file_gpr, hc]; decide) kaX (fun _ => rfl)
      | 1, _, hc =>
        exact hartCoh Prog.Lit.coh_wf M c hc (by decide) (ax := 0x80001000#64) (imm := 2) rfl
          (by rw [file_gpr, hc]; decide) kaX (fun _ => rfl)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have hx0 : run.cfg.pcImg lX = some 0 := by
    have := img0 (Pg := Prog.Lit.coh) rfl hv lX (.inl rfl) 0 (by decide); simpa using this
  have hnot01 : ∀ h, h ≠ 0 → h ≠ 1 → memEvS (run.trace h) = [] := fun h h0 h1 => by
    match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2)
  obtain ⟨t0, t1, hin0, hin1, h01⟩ := coh_side hpart hwf hnc (hQ 0) (hQ 1) hnot01 hx0 (by decide) hO.1
    (by decide) (fun c hc => by simp [stBytes, Weak.WeakInterpProj.wbytes] at hc; subst hc; decide)
  obtain ⟨t1', t0', hin1', hin0', h10⟩ := coh_side hpart hwf hnc (hQ 1) (hQ 0)
    (fun h h1 h0 => hnot01 h h0 h1) hx0 (by decide) hO.2
    (by decide) (fun c hc => by simp [stBytes, Weak.WeakInterpProj.wbytes] at hc; subst hc; decide)
  have e0 := PF.qWR_st_uniq (hQ 0) hin0 rfl hin0' rfl
  have e1 := PF.qWR_st_uniq (hQ 1) hin1 rfl hin1' rfl
  omega

/-! ### RAM-AQ (ramAq, RefLitmus2) -/

/-- **`O_ramAq`** (RefLitmus2 `ramAq`, `ands [r 1 10 1, r 1 11 0]`): hart 1 sees the flag and misses the AMO's
write. -/
def _root_.Weak.Prom.Prog.O_ramAq (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 0

theorem ramAq_eraseInv : EraseInv Prog.O_ramAq := EraseInv.of_self fun T B => by simp [Prog.O_ramAq]

/-- `ramAq` has no error (straight-line covers with the AMO arm; bases `x8`, `x9`). -/
theorem ramAq_noErrF : Prog.NoErrF Prog.Lit.ramAq :=
  noErrF_linesA Prog.Lit.ramAq_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of RAM-AQ: hart 0 the AMO at `x` then the store to `y` above its write (`qAW`); hart 1 the MP reader. -/
def RRamAq (M : List PMsg) : Nat → Trace → Prop
  | 0 => SailL.qAW lX lY 4 true false (· = stBytes 4 1#64) (stBytes 4 1#64) (ds 8) (ds 5) (ds 9) (ds 7)
  | 1 => PF.qRR M lY lX 4 (ds 9) (ds 8)
  | _ => PF.q0

/-- **RAM-AQ, `sail_ramAq`: FORBIDDEN END TO END ON SAIL** (RefLitmus2 `ramAq`, the same-class contrast of IO-AQ;
herd `exists (1:x10=1 /\ 1:x11=0)`): H0 `li t,1; amoswap.w.aq a0,t,(x); li t2,1; sw t2,(y)` ‖ H1 `lw b0,(y);
fence r,r; lw b1,(x)`: the AMO's acquire orders its write before the store to `y` (rule 5), so a reader that sees the
store and fences sees the AMO's write (`amoW_glue`); and no hart havocs.  Scope: no FENCE.I, fetch-image-only,
single-size (NA-6), no devices/CMOs. -/
theorem sail_ramAq : SailForbidden Prog.Lit.ramAq Prog.O_ramAq := by
  refine ⟨fun d0 M run hv hO => ?_, ramAq_noErrF⟩
  simp only [Prog.O_ramAq, ← Prog.obsLoad_obsL] at hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RRamAq M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => fun e he t ht => by
        rcases SailL.qAW_writer hR he ht with ⟨d, rfl, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨lX, stBytes 4 1#64, by decide, .inr ⟨_, _, _, rfl⟩⟩
        · exact lowL_st (by decide)
      | 1, hR => lowW_of (Hart.lowSt_qRR ev hR)
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartRamAq Prog.Lit.ramAq_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl) (fun _ => rfl)
      | 1, _, hc =>
        exact Hart.hartRR Prog.Lit.ramAq_wf M c hc (by decide) (r5 10) (r5 9) (r5 11) (r5 8) _ _ (pw := false)
          (sw := false) (xa := 0x80002000#64) (xb := 0x80001000#64) rfl (by decide) (by decide) (by decide)
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaY kaX
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.ramAq) rfl hv
  exact amoW_glue hpart hwf hnc (w := 0) (r := 1) (by decide)
    (by simpa using h0 lX (.inl rfl) 0 (by decide)) (by simpa using h0 lY (.inr rfl) 0 (by decide))
    (fun d m hd hpa hda => by
      subst hd
      exact ⟨by rw [PF.byteAt_some_of hpa hda (v := 1#8) (by decide)]; rfl,
        by rw [PF.byteAt_some_of hpa hda (v := 1#8) (by decide)]; decide, PF.byteAt_none_of hpa hda (by decide)⟩)
    (fun m hpa hd => PF.byteAt_none_of hpa hd (by decide)) (hQ 0) (hQ 1)
    (fun h h0 h1 => by match h, h0, h1 with | n + 2, _, _ => exact hQ (n + 2)) (by decide) hO

/-! ### Row 52, write subsumption (wsub) -/

/-- **`O_wsub`** (RefTests `wsub`, `ands [r 1 10 1, m4 X 3]`): hart 1's load returns 1 and, once hart 1 is done (its
3 memory accesses), `x` (4 bytes) is finally 3. -/
def _root_.Weak.Prom.Prog.O_wsub (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  obsL (T 1) 0 = some 1 ∧ doneL 3 (T 1) ∧ memVal B Prog.locX 4 = 3

theorem wsub_eraseInv : EraseInv Prog.O_wsub :=
  EraseInv.of_self fun T B => by simp [Prog.O_wsub]

/-- `wsub` has no error (straight-line covers; bases `x8`, `x9`). -/
theorem wsub_noErrF : Prog.NoErrF Prog.Lit.wsub :=
  noErrF_lines Prog.Lit.wsub_wf (fun _ => [(r5 8, 0x80001000#64), (r5 9, 0x80002000#64)]) (by decide +kernel)
    (by decide +kernel)

/-- Ψ of WSUB: hart 0 `st x 3; fence w,w; st y 1` (`qWW`); hart 1 `ld y; st x (copy); st x 2`. -/
def RWsub (M : List PMsg) : Nat → Trace → Prop
  | 0 => PF.qWW lX lY (stBytes 4 3#64) (stBytes 4 1#64) (ds 8) (ds 6) (ds 9) (ds 7)
  | 1 => qWsub1 M lY lX 2#64
  | _ => PF.q0

/-- **ROW 52, `sail_wsub`: write subsumption is FORBIDDEN END TO END ON SAIL** (RefTests `wsub`,
mm-explanatory.adoc:1724–1755; herd `exists (1:x10=1 /\ x=3)`): H0 `li t1,3; li t2,1; sw t1,(x); fence w,w;
sw t2,(y)` ‖ H1 `li t3,2; lw a0,(y); sw a0,(x); sw t3,(x)`: hart 1 reading 1 from `y` puts hart 0's store of 3 below
the fence's store of 1, below hart 1's copy to `x` (its data dependency), so the 3 is not the last write to `x`
(`last_order`); and no hart havocs.  Scope: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_wsub : SailForbidden Prog.Lit.wsub Prog.O_wsub := by
  refine ⟨fun d0 M run hv hO => ?_, wsub_noErrF⟩
  obtain ⟨ho1, hd1, hmv⟩ := hO
  obtain ⟨hQ, hpart, hwf, hnc, -⟩ := adeqW hv (RWsub M)
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h ev hR => match h, hR with
      | 0, hR => lowW_of (Hart.lowSt_qWW (by decide) (by decide) ev hR)
      | 1, hR => lowW_qWsub1 ev hR
      | _ + 2, hR => by rw [show ev = [] from hR]; intro e he; cases he)
    (fun h s hs _ => by
      obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
      match h, hlt, hc with
      | 0, _, hc =>
        exact hartWsub0 Prog.Lit.wsub_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl) (fun _ => rfl)
      | 1, _, hc =>
        exact hartWsub1 Prog.Lit.wsub_wf M c hc (by decide) (ax := 0x80001000#64) (ay := 0x80002000#64) rfl
          (by rw [file_gpr, hc]; decide) (by rw [file_gpr, hc]; decide) kaX kaY (fun _ => rfl)
      | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega))
  have h0 := img0 (Pg := Prog.Lit.wsub) rfl hv
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩; exact hQ (n + 2)
  -- hart 1's three entries; its load read 1 at `y`
  obtain ⟨e0, e1, e2, hev, ⟨tvs, rfl, hl⟩, ⟨⟨t1, ht1, rfl⟩, hord1⟩, ⟨t2, ht2, rfl⟩⟩ :=
    PF.q3_full (hQ 1) ((Prog.doneL_trace 3 _).1 hd1)
  obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs4 hl
  rw [← Prog.obsLoad_obsL, obsLoad_memEvS, hev] at ho1
  simp only [loadsOf, List.filterMap_cons, loadLikeTvs, List.filterMap_nil, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq] at ho1
  have hb1 : b.toNat = 1 := by have := PF.obsOf_b0 ho1; simpa using this
  have hr : memByte run.cfg.pcImg M s lY = some b := kit_read0 hwf
    (mem_of_memEvS (e := (LLoad false false lY ((s, b) :: r) (ds 9), none)) (by rw [hev]; simp)) rfl
  -- hart 1's writes hold no byte of `y`, and their byte at `x` is `b` (= 1) or 2, not 3
  have h1w : ∀ e ∈ memEvS (run.trace 1), ∀ t, e.2 = some t → ∀ m : PMsg, labelWrite e.1 = some (m.pa, m.data) →
      m.byteAt lY = none ∧ ∃ c : BitVec 8, m.byteAt lX = some c ∧ c.toNat ≠ 3 := by
    intro e he t ht m hlw
    rw [hev] at he
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ht
    · obtain ⟨hpa, hda⟩ := PF.lw_st hlw
      refine ⟨PF.byteAt_none_of hpa hda ?_, b, PF.byteAt_some_of hpa hda (by simp [tvsOf, readsOf, labelReads]),
        by omega⟩
      rw [if_pos (by decide)]
      exact List.getElem?_eq_none (by simp only [List.length_map, tvsOf, readsOf, labelReads]; rw [hl]; decide)
    · obtain ⟨hpa, hda⟩ := PF.lw_st hlw
      exact ⟨PF.byteAt_none_of hpa hda (by decide), 2#8, PF.byteAt_some_of hpa hda (by decide), by decide⟩
  -- the writer of `s` is hart 0's store to `y`, above hart 0's store of 3 to `x`
  obtain ⟨tx, htx, hinx, hlt⟩ : ∃ tx, 0 < tx ∧
      (LStore false false lX (stBytes 4 3#64) (ds 8) (ds 6), some tx) ∈ memEvS (run.trace 0) ∧ tx < s := by
    obtain ⟨h', e, he, het, m, hlw, hbm⟩ := writer_of hpart hwf hr (by simpa using h0 lY (.inr rfl) 0 (by decide))
      (fun e => by rw [e] at hb1; cases hb1)
    rcases (show h' = 0 ∨ h' = 1 ∨ 2 ≤ h' by omega) with rfl | rfl | h2
    · rcases PF.qWW_writer (hQ 0) he het with rfl | ⟨rfl, t0, ht0, hin, hlt⟩
      · obtain ⟨hpa, hda⟩ := PF.lw_st hlw
        rw [PF.byteAt_none_of hpa hda (by decide)] at hbm; cases hbm
      · exact ⟨t0, ht0, hin, hlt⟩
    · rw [(h1w e he _ het m hlw).1] at hbm; cases hbm
    · rw [hout _ h2] at he; cases he
  have hst1 : s < t1 := hord1 hnc (s, b) (by simp [tvsOf, readsOf, labelReads])
  -- the final byte of `x` is 3: the last writer is hart 0's store of 3, above hart 1's copy
  have hlast : lastByte Prog.Lit.wsub.img M lX = 3 := by
    have := Prog.memVal_b0 (B := fun x => lastByte Prog.Lit.wsub.img M x) (a := Prog.locX) (n := 4) (by decide)
      (PF.lastByte_lt _ _ _)
    rw [hmv] at this
    exact this.symm
  have himg : Prog.Lit.wsub.img lX = some 0 := by
    rw [← PF.validRun_img hv.1]; simpa using h0 lX (.inl rfl) 0 (by decide)
  have hin1 : (LStore false false lX (((s, b) :: r).map Prod.snd) (ds 8) (ds 10), some t1) ∈
      memEvS (run.trace 1) := by rw [hev]; simp [tvsOf, readsOf, labelReads]
  obtain ⟨m1, hm1, hpa1, hd1'⟩ := st_msg hwf hin1
  obtain ⟨c1, hc1, hc13⟩ := (h1w _ hin1 _ rfl m1 (by rw [hpa1, hd1']; rfl)).2
  have := PF.last_order hlast (by rw [himg]; decide) hm1 (by rw [hc1]; rfl)
    (by rw [hc1]; exact hc13) (j := tx - 1) (fun k m hm hs hv3 => by
      obtain ⟨h', hh', e, he, het, hlw⟩ := writer_cases hpart hwf 2 hout hm
      rcases (show h' = 0 ∨ h' = 1 by omega) with rfl | rfl
      · rcases PF.qWW_writer (hQ 0) he het with rfl | ⟨rfl, _⟩
        · have := PF.qWW_first (hQ 0) (by decide) he hinx; omega
        · obtain ⟨hpa, hda⟩ := PF.lw_st hlw
          rw [PF.byteAt_none_of hpa hda (by decide)] at hs; cases hs
      · obtain ⟨c, hc, hc3⟩ := (h1w e he _ het m hlw).2
        rw [hc] at hv3; exact absurd hv3 hc3)
  omega

end Weak.Prom.SailL
