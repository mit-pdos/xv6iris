/-
Weak/Litmus: **ROW 22, THE COHERENCE ROWS WITH THEIR FULL CONDITIONS, over the Sail model through the base logic**
(rows coWW … coRR2, the rows marked **full** at RefTests.lean:211-230, the test file the outcomes are read against:
notes/progress/U-final.md §3).

Programs (Program/Litmus.lean, `x = locX`): `Program.Lit.coWW`, `coWR0`, `coWR`, `coRW1`, `coRW2`, `coRR`, `coRR2` — the model's
own instructions, encoded by `enc`, at physical RAM addresses.  Each row is `<row>_forbidden (Pr) : Logic.SailForbidden Pr
Program.Lit.<row> O_<row>` at every reservation policy `Pr`, with `O_<row>` exactly the row's outcome (over the
label streams `T` and the final bytes `B`; `ob h k v := obsL (T h) k = some v`, `dn h n := doneL n (T h)`, `mv a n :=
memVal B a n`):
* the OUTCOME half through `sail_adequacy_textF` (Logic/Adequacy.lean): one `Logic.wp` proof per hart (§3, the leaves
  `wp_store`/`wp_load`/`wp_addi` of Logic/Leaf.lean and the end idiom `wp_spinP`), whose trace invariant over the
  memory entries records the hart's COHERENCE fact — the machine facts:
  COH (`cohBelow` at a store) above the coherence floor `coh`, which a store (`stPost`) or a load
  (`ldPost`) raises at its byte 0, and the coherence floor in `loadOk`; the row then reads the exports with the
  row kit (Logic/RowKit.lean: the q-shapes, `writer_cases`, value domains `LocDom`, the `lastByte` read-back);
* the HAVOC half `NoHavoc` (Logic/Verdict.lean: no hart of a valid run is at a Sail error node) from the SAME adequacy call,
  its `NoHavocRun` export (given a text byte, `Program.text_start`): the hart wp is false at an error node unless the
  hart's invariant is already vacuous there (`doomed`, Logic/Wp.lean).
The FULL conditions (coWR0, coRW1, coRW2, coRR) are discharged from the VALUE DOMAIN of `x` (every value read or left
at `x` is 0 or a stored value: `LocDom`) and coherence. §2 holds the location `x6 = locX` and the PCs; §4 also holds
the read-back shared by the rows: the writer of a read byte (`src_entry`/`src_st`, `src_zero`), stores of different
values have different timestamps (`ts_ne`, `st_val`), and THE FINAL VALUE of `x` is the store fulfilled at the top
timestamp `|M|` (`final_x`: every message writes `x`). Rows: §5 coWW, §6 coWR0, §7 coRW1, §8 coWR, §9 coRW2, §10 coRR,
§11 coRR2.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and their havoc half is about VALID
runs (a run in which a hart errs with its own promise outstanding is not one: HAVOC-PROM, an open owner question); no
FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Spec.InScope`), proved for every `<row>_rvwmo`
program in Litmus/<Phenomenon>.lean.
The verdict theorems `<row>_forbidden` are in the phenomenon modules (Litmus/Coherence.lean: `coWW_forbidden`,
`coWR0_forbidden`, `coRW1_forbidden`, `coWR_forbidden`, `coRW2_forbidden`, `coRR_forbidden`, `coRR2_forbidden`); this
module holds their outcomes and the lemmas their proofs use.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Litmus.Harts

namespace Weak.Litmus.Coherence

open Weak.Emit Weak.Logic Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc dsrcOfNum)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv PFRun PFRun.trace q2 q2_cases qWW qRR isSt isLd src0 tsOf noCmo)
open Weak.Logic (qWR qLW qS)
open Weak.Emit (bndClean_none)
open Weak.Walk (wrX)
open Weak.Instr (KAddr memA stBytes)
open Weak.Program (Program enc codeBase locX file_pc file_gpr file_agree)
open Weak.Program.Asm (X)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Machine facts (the coherence floor through the posts: Litmus/Toolkit.lean) -/

theorem stBytes_length (n : Nat) (v : BitVec 64) : (stBytes n v).length = n := Emit.wbytesLength n v

/-! ## 2. The program side: the location `x6 = locX`, the PCs -/

/-- The location `x` (`x6`'s value) as a byte address. -/
abbrev xI : Int := (locX : Int)

/-- `x6`'s location: the address of every access of the coherence rows. -/
theorem paX {f : RegFile} (hx : uxaXget f (r5 6) = BitVec.ofNat 64 locX) :
    paZ (memA f (BitVec.ofInt 12 0) (r5 6)) = xI := by
  rw [memA, hx]; rfl

theorem kaddrX {f : RegFile} (hx : uxaXget f (r5 6) = BitVec.ofNat 64 locX) {n : Nat} (hn : n = 4 ∨ n = 8) :
    KAddr (memA f (BitVec.ofInt 12 0) (r5 6)) n := by
  unfold KAddr; rw [memA, hx]; rcases hn with rfl | rfl <;> decide

theorem pc_next (h k : Nat) :
    BitVec.ofNat 64 (codeBase h + 4 * k) + 4 = BitVec.ofNat 64 (codeBase h + 4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]
  omega

theorem pc0 {P : Program} {c : CPU} {h : Nat} (hc : c.val = h) : P.file c .PC = BitVec.ofNat 64 (codeBase h + 4 * 0) := by
  rw [file_pc, hc]; rfl

/-! ## 3. The harts, in the logic

Each lemma is ONE HART'S `Logic.wp` proof over its Sail program (the leaves `wp_store`, `wp_load`, `wp_addi`, then the
end idiom `wp_spinP`), at a program `P` whose hart `h` is the given instruction list; its trace invariant over the
memory entries records the hart's COHERENCE fact. -/

/-- The address sources of every access (`x6`). -/
abbrev dX : List Dsrc := dsrcOfNum (r5 6).toNat
/-- The sources of register `r`. -/
abbrev dR (r : Nat) : List Dsrc := dsrcOfNum (r5 r).toNat

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}
variable {P : Program} {h : Nat} {M : List PMsg} {c : CPU}

theorem ldW4 {n : Nat} (hn : n = 4 ∨ n = 8) : LdW false n := by rcases hn with rfl | rfl <;> decide
theorem stW4 {n : Nat} (hn : n = 4 ∨ n = 8) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by rcases hn with rfl | rfl <;> simp
theorem npos {n : Nat} (hn : n = 4 ∨ n = 8) : 0 < n := by rcases hn with rfl | rfl <;> decide

/-- **One store** `s{w,d} r, 0(x6)` proves `qS` (Litmus.Harts's width-generic `Hart.hartS` at `x6 = locX`). -/
theorem hart_S (hP : P.wf) (hh : h < P.harts.length) {n r : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.STORE (BitVec.ofInt 12 0, X r, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX) {v : BitVec 64} (hv : P.gpr h (r5 r) = v) :
    ⊢@{IProp GF} Logic.wp Pr P.img M h (ΨR P.txt (qS xI (stBytes n v) dX (dR r))) (hartInit c (P.file c)) :=
  Hart.hartS hP M c hc hh (r5 6) (r5 r) (n := n) (xa := BitVec.ofNat 64 locX) (va := v) hprog
    (by rw [file_gpr, hc, hx]) (by rw [file_gpr, hc, hv]) (by unfold KAddr; rcases hn with rfl | rfl <;> decide)
    (stW4 hn)

/-- **`li r, imm; s{w,d} r, 0(x6)`** proves `qS` of the value the `li` wrote. -/
theorem hart_LiS (hP : P.wf) (hh : h < P.harts.length) {n r : Nat} {imm : Int} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.ITYPE (BitVec.ofInt 12 imm, X 0, X r, .ADDI),
      .STORE (BitVec.ofInt 12 0, X r, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX)
    (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 r) v) (r5 6) = uxaXget f (r5 6)) {v : BitVec 64}
    (hv : ∀ f : RegFile, uxaXget (wrX f (r5 r)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 imm))) (r5 r) = v) :
    ⊢@{IProp GF} Logic.wp Pr P.img M h (ΨR P.txt (qS xI (stBytes n v) dX (dR r))) (hartInit c (P.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  have hk1 := code_k hprog (k := 1) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  obtain ⟨w1, he1⟩ := enc_k hP hk1
  have hx0 : uxaXget (P.file c) (r5 6) = BitVec.ofNat 64 locX := by rw [file_gpr, hc, hx]
  iapply (wp_addi (ws := psInit) (τ := []) bndClean_none he0 (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)))
  iframe Hst
  inext
  iintro %tick %tvs %vf %g1 %tr1 %ws1 %hend1 %hev1 %_ Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hx1 : uxaXget g1 (r5 6) = BitVec.ofNat 64 locX := by rw [uxaXget_frame hfr1, h6, hx0]
  have hv1 : uxaXget g1 (r5 r) = v := by rw [uxaXget_frame hfr1, hv]
  iapply (wp_store (ws := ws1) (τ := tr1) (stW4 hn) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 (by rw [hpc1, pc0 hc, pc_next])) (kaddrX hx1 hn)
    (fun tvs vf ts hst _ => by
      rw [stLab, paX hx1, hv1, hev1]
      dsimp only [qS, Logic.q1, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %t1 %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, Program.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

/-- **`s{w,d} r0, 0(x6); s{w,d} r1, 0(x6)`** proves `qWW x x` (COH: the second store is above the coherence floor
the first raised). -/
theorem hart_SS (hP : P.wf) (hh : h < P.harts.length) {n r0 r1 : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.STORE (BitVec.ofInt 12 0, X r0, X 6, (n : Int)),
      .STORE (BitVec.ofInt 12 0, X r1, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX) {v0 v1 : BitVec 64} (hv0 : P.gpr h (r5 r0) = v0)
    (hv1 : P.gpr h (r5 r1) = v1) :
    ⊢@{IProp GF} Logic.wp Pr P.img M h (ΨR P.txt (qWW xI xI (stBytes n v0) (stBytes n v1) dX (dR r0) dX (dR r1)))
      (hartInit c (P.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  have hk1 := code_k hprog (k := 1) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  obtain ⟨w1, he1⟩ := enc_k hP hk1
  have hx0 : uxaXget (P.file c) (r5 6) = BitVec.ofNat 64 locX := by rw [file_gpr, hc, hx]
  have hv0' : uxaXget (P.file c) (r5 r0) = v0 := by rw [file_gpr, hc, hv0]
  iapply (wp_store (ws := psInit) (τ := []) (stW4 hn) bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (kaddrX hx0 hn)
    (fun tvs vf ts hst _ => by
      rw [stLab, paX hx0, hv0']
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %t0 %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hx1 : uxaXget g1 (r5 6) = BitVec.ofNat 64 locX := by rw [uxaXget_frame hfr1, hx0]
  have hv1' : uxaXget g1 (r5 r1) = v1 := by rw [uxaXget_frame hfr1, file_gpr, hc, hv1]
  have hcoh : t0 ≤ coh ws1 xI := by
    rw [hws1, coh_qWs, show xI = paZ (memA (P.file c) (BitVec.ofInt 12 0) (r5 6)) from (paX hx0).symm]
    exact coh_stPost _ _ (by rw [stBytes_length]; exact npos hn) _ _ _
  iapply (wp_store (ws := ws1) (τ := tr1) (stW4 hn) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 (by rw [hpc1, pc0 hc, pc_next])) (kaddrX hx1 hn)
    (fun tvs vf ts hst _ => by
      have hlt := cohBelow_b0 hst.2.1 (by rw [stBytes_length]; exact npos hn)
      rw [coh_fr, paX hx1] at hlt
      rw [stLab, paX hx1, hv1', hev1, stLab, paX hx0, hv0']
      dsimp only [qWW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨t0, by have := hst1.2.2; omega, rfl⟩, ⟨ts, by omega, rfl⟩,
        by simp only [tsOf, Option.getD_some]; omega⟩))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %t1 %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, Program.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

/-- A load's answers are non-empty. -/
theorem tvs_cons' {tvs : List (Nat × BitVec 8)} {n : Nat} (hl : tvs.length = n) (hn : n = 4 ∨ n = 8) :
    ∃ tv r, tvs = tv :: r := by
  cases tvs with
  | nil => simp only [List.length_nil] at hl; rcases hn with rfl | rfl <;> cases hl
  | cons tv r => exact ⟨tv, r, rfl⟩

/-- **`s{w,d} r, 0(x6); l{w,d} d, 0(x6)`** proves `qWR x x` (the coherence floor after the store: no write to `x`
between the load's source and the store). -/
theorem hart_SL (hP : P.wf) (hh : h < P.harts.length) {n r d : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.STORE (BitVec.ofInt 12 0, X r, X 6, (n : Int)),
      .LOAD (BitVec.ofInt 12 0, X 6, X d, false, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX) {v : BitVec 64} (hv : P.gpr h (r5 r) = v) :
    ⊢@{IProp GF} Logic.wp Pr P.img M h (ΨR P.txt (qWR M xI xI n (stBytes n v) dX (dR r) dX)) (hartInit c (P.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  have hk1 := code_k hprog (k := 1) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  obtain ⟨w1, he1⟩ := enc_k hP hk1
  have hx0 : uxaXget (P.file c) (r5 6) = BitVec.ofNat 64 locX := by rw [file_gpr, hc, hx]
  have hv0 : uxaXget (P.file c) (r5 r) = v := by rw [file_gpr, hc, hv]
  iapply (wp_store (ws := psInit) (τ := []) (stW4 hn) bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (kaddrX hx0 hn)
    (fun tvs vf ts hst _ => by
      rw [stLab, paX hx0, hv0]
      dsimp only [qWR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %t0 %g1 %tr1 %ws1 %hst1 %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hx1 : uxaXget g1 (r5 6) = BitVec.ofNat 64 locX := by rw [uxaXget_frame hfr1, hx0]
  have hcoh : t0 ≤ coh ws1 xI := by
    rw [hws1, coh_qWs, show xI = paZ (memA (P.file c) (BitVec.ofInt 12 0) (r5 6)) from (paX hx0).symm]
    exact coh_stPost _ _ (by rw [stBytes_length]; exact npos hn) _ _ _
  iapply (wp_load (ws := ws1) (τ := tr1) (ldW4 hn) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 (by rw [hpc1, pc0 hc, pc_next])) (kaddrX hx1 hn)
    (fun tvs vf ltvs vi hl hld _ => by
      have hord : noCmo M → ¬ writesIn M xI (src0 (LLoad false false xI ltvs dX, none)) t0 := by
        intro hnc
        obtain ⟨⟨s1, b1⟩, r1, rfl⟩ := tvs_cons' hl hn
        have hw := (PromiseMach.loadOk_b0nc hnc hld.1).2
        rw [coh_fr, paX hx1] at hw
        exact fun hwi => hw (PromiseMach.writesIn_mono hwi (Nat.le_trans hcoh (Nat.le_max_right _ _)))
      rw [ldLab, paX hx1, hev1, stLab, paX hx0, hv0]
      dsimp only [qWR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨t0, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩, hord⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g2 %tr2 %ws2 %_ %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, Program.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

/-- **`l{w,d} d, 0(x6); s{w,d} r, 0(x6)`** proves `qLW x x` (COH: the store is above the coherence floor the load
raised to its source). -/
theorem hart_LS (hP : P.wf) (hh : h < P.harts.length) {n d r : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.LOAD (BitVec.ofInt 12 0, X 6, X d, false, (n : Int)),
      .STORE (BitVec.ofInt 12 0, X r, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX)
    (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 d) v) (r5 6) = uxaXget f (r5 6))
    (hdr : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 d) v) (r5 r) = uxaXget f (r5 r))
    {v : BitVec 64} (hv : P.gpr h (r5 r) = v) :
    ⊢@{IProp GF} Logic.wp Pr P.img M h (ΨR P.txt (qLW M xI xI n (stBytes n v) dX dX (dR r))) (hartInit c (P.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  have hk1 := code_k hprog (k := 1) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  obtain ⟨w1, he1⟩ := enc_k hP hk1
  have hx0 : uxaXget (P.file c) (r5 6) = BitVec.ofNat 64 locX := by rw [file_gpr, hc, hx]
  iapply (wp_load (ws := psInit) (τ := []) (ldW4 hn) bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (kaddrX hx0 hn)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, paX hx0]
      dsimp only [qLW, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %_ %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hx1 : uxaXget g1 (r5 6) = BitVec.ofNat 64 locX := by rw [uxaXget_frame hfr1, h6, hx0]
  have hv1 : uxaXget g1 (r5 r) = v := by rw [uxaXget_frame hfr1, hdr, file_gpr, hc, hv]
  have hl0 : ltvs0.length = n := hans0.1
  obtain ⟨⟨s0, b0⟩, r0, rfl⟩ := tvs_cons' hl0 hn
  have hcoh : s0 ≤ coh ws1 xI := by
    rw [hws1, coh_qWs, show xI = paZ (memA (P.file c) (BitVec.ofInt 12 0) (r5 6)) from (paX hx0).symm]
    exact coh_ldPost _ _ _ _ _ _ _
  iapply (wp_store (ws := ws1) (τ := tr1) (stW4 hn) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 (by rw [hpc1, pc0 hc, pc_next])) (kaddrX hx1 hn)
    (fun tvs vf ts hst _ => by
      have hlt := cohBelow_b0 hst.2.1 (by rw [stBytes_length]; exact npos hn)
      rw [coh_fr, paX hx1] at hlt
      rw [stLab, paX hx1, hv1, hev1, ldLab, paX hx0]
      dsimp only [qLW, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨_, rfl, hl0⟩, ⟨ts, by omega, rfl⟩, fun _ => by show s0 < ts; omega⟩))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %t1 %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, Program.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

/-- **`l{w,d} d0, 0(x6); l{w,d} d1, 0(x6)`** proves `qRR x x` (the coherence floor the first load raised to its
source: no write to `x` between the second load's source and the first's). -/
theorem hart_LL (hP : P.wf) (hh : h < P.harts.length) {n d0 d1 : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.LOAD (BitVec.ofInt 12 0, X 6, X d0, false, (n : Int)),
      .LOAD (BitVec.ofInt 12 0, X 6, X d1, false, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX)
    (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 d0) v) (r5 6) = uxaXget f (r5 6)) :
    ⊢@{IProp GF} Logic.wp Pr P.img M h (ΨR P.txt (qRR M xI xI n dX dX)) (hartInit c (P.file c)) := by
  unfold Logic.wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  have hk1 := code_k hprog (k := 1) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  obtain ⟨w1, he1⟩ := enc_k hP hk1
  have hx0 : uxaXget (P.file c) (r5 6) = BitVec.ofNat 64 locX := by rw [file_gpr, hc, hx]
  iapply (wp_load (ws := psInit) (τ := []) (ldW4 hn) bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (kaddrX hx0 hn)
    (fun tvs vf ltvs vi hl _ _ => by
      rw [ldLab, paX hx0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append]
      exact ⟨ltvs, rfl, hl⟩))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs0 %vi0 %g1 %tr1 %ws1 %hans0 %_ %hend1 %hev1 %hws1 Hst
  obtain ⟨hpc1, hag1, hfr1, hcl1⟩ := hend1
  have hx1 : uxaXget g1 (r5 6) = BitVec.ofNat 64 locX := by rw [uxaXget_frame hfr1, h6, hx0]
  have hl0 : ltvs0.length = n := hans0.1
  obtain ⟨⟨s0, b0⟩, r0, rfl⟩ := tvs_cons' hl0 hn
  have hcoh : s0 ≤ coh ws1 xI := by
    rw [hws1, coh_qWs, show xI = paZ (memA (P.file c) (BitVec.ofInt 12 0) (r5 6)) from (paX hx0).symm]
    exact coh_ldPost _ _ _ _ _ _ _
  iapply (wp_load (ws := ws1) (τ := tr1) (ldW4 hn) hcl1 he1
    (kpreT hP hh hk1 he1 hag1 (by rw [hpc1, pc0 hc, pc_next])) (kaddrX hx1 hn)
    (fun tvs vf ltvs vi hl hld _ => by
      have hord : noCmo M → ¬ writesIn M xI (src0 (LLoad false false xI ltvs dX, none)) s0 := by
        intro hnc
        obtain ⟨⟨s1, b1⟩, r1, rfl⟩ := tvs_cons' hl hn
        have hw := (PromiseMach.loadOk_b0nc hnc hld.1).2
        rw [coh_fr, paX hx1] at hw
        exact fun hwi => hw (PromiseMach.writesIn_mono hwi (Nat.le_trans hcoh (Nat.le_max_right _ _)))
      rw [ldLab, paX hx1, hev1, ldLab, paX hx0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨_, rfl, hl0⟩, ⟨ltvs, rfl, hl⟩, hord⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g2 %tr2 %ws2 %_ %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, Program.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

end harts

/-! ## 4. The rows' read-back: writers, no CMO, the value domain of `x` -/

/-- Every FULFILLING entry of `ev` is a store of `n` bytes at `x` of a value of `V` below 256. -/
def WrV (n : Nat) (V : Nat → Prop) (ev : Trace) : Prop :=
  ∀ e ∈ ev, ∀ t, e.2 = some t → ∃ v asr vsr, V v ∧ v < 256 ∧
    e.1 = LStore false false xI (stBytes n (BitVec.ofNat 64 v)) asr vsr

section wrv

variable {n : Nat} {V : Nat → Prop} {ev : Trace} {M : List PMsg} {m : Nat} {as0 vs0 as1 vs1 : List Dsrc}

theorem q0_wrV (h : Logic.q0 ev) : WrV n V ev := by
  intro e he; rw [show ev = [] from h] at he; cases he

theorem qS_wrV {v : Nat} (hQ : qS xI (stBytes n (BitVec.ofNat 64 v)) as0 vs0 ev) (hV : V v) (hv : v < 256) :
    WrV n V ev :=
  fun e he t ht => ⟨v, as0, vs0, hV, hv, by rw [Logic.qS_writer hQ he ht]⟩

theorem qWW_wrV {v0 v1 : Nat}
    (hQ : qWW xI xI (stBytes n (BitVec.ofNat 64 v0)) (stBytes n (BitVec.ofNat 64 v1)) as0 vs0 as1 vs1 ev)
    (hV0 : V v0) (hV1 : V v1) (h0 : v0 < 256) (h1 : v1 < 256) : WrV n V ev := by
  intro e he t ht
  rcases PromiseMach.qWW_writer hQ he ht with h | ⟨h, _⟩ <;> rw [h]
  · exact ⟨v0, _, _, hV0, h0, rfl⟩
  · exact ⟨v1, _, _, hV1, h1, rfl⟩

theorem qWR_wrV {v : Nat} (hQ : qWR M xI xI m (stBytes n (BitVec.ofNat 64 v)) as0 vs0 as1 ev) (hV : V v)
    (hv : v < 256) : WrV n V ev :=
  fun e he t ht => ⟨v, as0, vs0, hV, hv, by rw [Logic.qWR_writer hQ he ht]⟩

theorem qLW_wrV {v : Nat} (hQ : qLW M xI xI m (stBytes n (BitVec.ofNat 64 v)) as0 as1 vs1 ev) (hV : V v)
    (hv : v < 256) : WrV n V ev :=
  fun e he t ht => ⟨v, as1, vs1, hV, hv, by rw [(Logic.qLW_writer hQ he ht).1]⟩

theorem qRR_wrV (hQ : qRR M xI xI m as0 as1 ev) : WrV n V ev :=
  fun e he t ht => by rw [PromiseMach.qRR_nots hQ he] at ht; cases ht

/-- Such stores are plain stores below the code (`Hart.LowSt`). -/
theorem lowSt_wrV (hn : n ≤ 8) (hW : WrV n V ev) : Hart.LowSt ev := fun e he t ht => by
  obtain ⟨v, asr, vsr, _, _, he1⟩ := hW e he t ht
  exact ⟨_, _, _, _, he1, by rw [stBytes_length]; simp only [xI, codeBase, locX]; omega⟩

/-- The text-range obligation of the adequacy (`hQT`): the writes are at `x`, below the text. -/
theorem wrOff_wrV {P : Program} (hn : n ≤ 8) {τ : Trace} (hW : WrV n V (memEvS τ)) :
    ∀ e ∈ τ, e.2.isSome = true → wrOff P.text e.1 :=
  Hart.lowW_off (Hart.lowW_of (lowSt_wrV hn hW))

/-- No cache-block operation in a run whose every fulfilling memory entry is such a store. -/
theorem noCmo_wrV {Pr : BitVec 64 → Bool} {P : Program} {d0 : DevStates} {run : PFRun HState DevStates}
    (hv : PromiseMach.validRun (step Pr) P.img d0 P.start M run) (hW : ∀ h, WrV n V (memEvS (run.trace h)))
    (hn : n ≤ 8 := by decide) : noCmo M :=
  Hart.noCmo_lowW hv fun h => Hart.lowW_of (lowSt_wrV hn (hW h))

variable {P D : Type} {run : PFRun P D}

/-- **Every message is such a store** (its author's memory entry, `writerS`). -/
theorem msg_wrV (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PromiseMach.exU (fun h => t ∈ run.fulfils h ∧ PromiseMach.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) {k : Nat} {msg : PMsg}
    (hm : M[k]? = some msg) : ∃ v, V v ∧ v < 256 ∧ msg.pa = xI ∧ msg.data = stBytes n (BitVec.ofNat 64 v) := by
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  obtain ⟨v, _, _, hV, hv, he1⟩ := hW h e he _ het
  rw [he1] at hlw
  obtain ⟨hpa, hd⟩ := Logic.lw_st hlw
  exact ⟨v, hV, hv, hpa, hd⟩

/-- Byte 0 of such a message at `x` is its value. -/
theorem msg_b0 {msg : PMsg} {v : Nat} (hpa : msg.pa = xI) (hd : msg.data = stBytes n (BitVec.ofNat 64 v))
    (hv : v < 256) (hn : 0 < n) : msg.byteAt xI = some (BitVec.ofNat 8 v) := by
  have := Logic.byteAt_dat hpa 0
  rw [hd, Logic.stBytes_small hv hn, if_pos rfl] at this
  simpa using this

/-- **A zero byte 0 read at `x` is the image's** (no message holds 0 there). -/
theorem src_zero (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PromiseMach.exU (fun h => t ∈ run.fulfils h ∧ PromiseMach.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hV0 : ∀ v, V v → v ≠ 0) (hn : 0 < n)
    {s : Nat} {b : BitVec 8} (hr : memByte run.cfg.pcImg M s xI = some b) (hb : b.toNat = 0) : s = 0 := by
  cases s with
  | zero => rfl
  | succ k =>
    obtain ⟨msg, hm, hmb⟩ := PromiseMach.memByte_succ hr
    obtain ⟨v, hV, hv, hpa, hd⟩ := msg_wrV hpart hwf hW hm
    rw [msg_b0 hpa hd hv hn] at hmb
    cases hmb
    rw [Logic.toNat_ofNat8 hv] at hb
    exact absurd hb (hV0 v hV)

/-- A message at `x` covers byte `x`. -/
theorem msg_cov {msg : PMsg} {v : Nat} (hpa : msg.pa = xI) (hd : msg.data = stBytes n (BitVec.ofNat 64 v))
    (hv : v < 256) (hn : 0 < n) : (msg.byteAt xI).isSome = true := by
  rw [msg_b0 hpa hd hv hn]; rfl

/-- **THE VALUE DOMAIN OF `x`**: with no initial bytes, every value read or left at `x` is 0 or a stored value. -/
theorem locDom_wrV {Pr : BitVec 64 → Bool} {Pg : Program} (hmem : Pg.mem = []) {run : PFRun HState DevStates}
    {d0 : DevStates} (hv : PromiseMach.validRun (step Pr) Pg.img d0 Pg.start M run)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PromiseMach.exU (fun h => t ∈ run.fulfils h ∧ PromiseMach.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n) (hn8 : n ≤ 8) :
    Logic.LocDom run.cfg.pcImg M xI n (fun v => v = 0 ∨ V v) := by
  rw [PromiseMach.validRun_img hv.1]
  refine Logic.locDom_of (v0 := 0) (fun j hj => ?_) (.inl rfl) (by decide) (fun k msg j hm _ _ => ?_) hn
  · rw [Program.img_mem _ (Program.text_data _ (by simp only [xI, codeBase, locX]; omega))]
    simp only [Program.memByte, hmem, List.find?_nil, Option.map_none, Option.getD_none]
    split <;> rfl
  · obtain ⟨v, hV, hv, hpa, hd⟩ := msg_wrV hpart hwf hW hm
    exact ⟨hpa, v, .inr hV, hv, hd⟩

end wrv

/-- A load's value at `x` lies in the value domain (`Logic.obsOf_dom`). -/
theorem ld_dom {P D : Type} {run : PFRun P D} {M : List PMsg} {n : Nat} {V : Nat → Prop} (hwf : run.traceWf M)
    {h : Nat} {tvs : List (Nat × BitVec 8)} {asr : List Dsrc}
    (he : (LLoad false false xI tvs asr, none) ∈ memEvS (run.trace h)) (hl : tvs.length = n) (hn : 0 < n)
    (hD : Logic.LocDom run.cfg.pcImg M xI n V) : V (PromiseMach.obsOf tvs) :=
  Logic.obsOf_dom hD (PromiseMach.kit_read hwf (mem_of_memEvS he) rfl) hl hn

/-- The image holds 0 at `x` (no initial bytes). -/
theorem img_x0 {Pg : Program} (hmem : Pg.mem = []) : Pg.img xI = some 0 := by
  rw [Program.img_mem _ (Program.text_data _ (by simp only [xI, codeBase, locX]; omega))]
  simp only [Program.memByte, hmem, List.find?_nil, Option.map_none, Option.getD_none]

/-- **The final value of `x` is its final byte 0** (the other bytes stay 0, `LocDom`). -/
theorem memVal_x {img : Image} {M : List PMsg} {n : Nat} {V : Nat → Prop} (hD : Logic.LocDom img M xI n V)
    (himg : ∀ a, (img a).isSome = true) (hn : 0 < n) :
    Logic.memVal (fun x => PromiseMach.lastByte img M x) locX n = PromiseMach.lastByte img M xI :=
  Logic.memVal_low (B := fun x => PromiseMach.lastByte img M x) hn (fun k hk0 hkn => by
    obtain ⟨b, hb, he⟩ := Logic.lastByte_dom (hD.2 k hk0 hkn) (himg _)
    have hb' : b = 0 := hb
    show PromiseMach.lastByte img M ((locX + k : Nat) : Int) = 0
    rw [show ((locX + k : Nat) : Int) = (locX : Int) + (k : Int) by omega, he, hb']; rfl)

section src

variable {P D : Type} {run : PFRun P D} {M : List PMsg} {n : Nat} {V : Nat → Prop}

/-- **The source of a non-zero byte 0 read at `x`**: a message (timestamp `k + 1`) that is the store of that value
by a memory entry of some hart. -/
theorem src_entry (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PromiseMach.exU (fun h => t ∈ run.fulfils h ∧ PromiseMach.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n)
    (himg : run.cfg.pcImg xI = some 0) {s : Nat} {b : BitVec 8} (hr : memByte run.cfg.pcImg M s xI = some b)
    (hb : b ≠ 0) :
    ∃ k msg, s = k + 1 ∧ M[k]? = some msg ∧ (msg.byteAt xI).isSome = true ∧
      ∃ h, ∃ e ∈ memEvS (run.trace h), e.2 = some (k + 1) ∧
        ∃ asr vsr, e.1 = LStore false false xI (stBytes n (BitVec.ofNat 64 b.toNat)) asr vsr := by
  obtain ⟨k, msg, rfl, hm, hbm⟩ := PromiseMach.src_msg hr himg hb
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  obtain ⟨v, asr, vsr, _, hv, he1⟩ := hW h e he _ het
  have hlw' := hlw
  rw [he1] at hlw'
  obtain ⟨hpa, hd⟩ := Logic.lw_st hlw'
  rw [msg_b0 hpa hd hv hn] at hbm
  cases hbm
  exact ⟨k, msg, rfl, hm, by rw [msg_b0 hpa hd hv hn]; rfl, h, e, he, het, asr, vsr,
    by rw [he1, Logic.toNat_ofNat8 hv]⟩

/-- `src_entry` with the store entry as a membership. -/
theorem src_st (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PromiseMach.exU (fun h => t ∈ run.fulfils h ∧ PromiseMach.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n)
    (himg : run.cfg.pcImg xI = some 0) {s : Nat} {b : BitVec 8} (hr : memByte run.cfg.pcImg M s xI = some b)
    (hb : b ≠ 0) :
    ∃ k msg, s = k + 1 ∧ M[k]? = some msg ∧ (msg.byteAt xI).isSome = true ∧
      ∃ h asr vsr, (LStore false false xI (stBytes n (BitVec.ofNat 64 b.toNat)) asr vsr, some s) ∈
        memEvS (run.trace h) := by
  obtain ⟨k, msg, rfl, hm, hc, h, e, he, het, asr, vsr, hel⟩ := src_entry hpart hwf hW hn himg hr hb
  have hE : e = (LStore false false xI (stBytes n (BitVec.ofNat 64 b.toNat)) asr vsr, some (k + 1)) :=
    Prod.ext hel het
  refine ⟨k, msg, rfl, hm, hc, h, asr, vsr, ?_⟩
  rw [← hE]; exact he

end src

/-- Two stores of small values with equal bytes store the same value. -/
theorem stBytes_inj {n v v' : Nat} (hn : 0 < n) (hv : v < 256) (hv' : v' < 256)
    (h : stBytes n (BitVec.ofNat 64 v) = stBytes n (BitVec.ofNat 64 v')) : v = v' := by
  have h0 := Logic.stBytes_small hv hn
  rw [h, Logic.stBytes_small hv' hn] at h0
  have h1 := Option.some.inj h0
  rw [if_pos rfl, if_pos rfl] at h1
  have h2 := congrArg BitVec.toNat h1
  rw [Logic.toNat_ofNat8 hv', Logic.toNat_ofNat8 hv] at h2
  exact h2.symm

/-- Two store labels at `x` of small values with equal data store the same value. -/
theorem st_val {n v v' : Nat} {a s a' s' : List Dsrc} (hn : 0 < n) (hv : v < 256) (hv' : v' < 256)
    (h : LStore false false xI (stBytes n (BitVec.ofNat 64 v)) a s =
      LStore false false xI (stBytes n (BitVec.ofNat 64 v')) a' s') : v = v' :=
  stBytes_inj hn hv hv' (PLabel.LStore.inj h).2.2.2.1

/-- **Stores of different values have different timestamps** (one message each). -/
theorem ts_ne {P D : Type} {run : PFRun P D} {M : List PMsg} (hwf : run.traceWf M) {n h h' v v' t t' : Nat}
    {a s a' s' : List Dsrc} (hn : 0 < n) (hv : v < 256) (hv' : v' < 256) (hne : v ≠ v')
    (he : (LStore false false xI (stBytes n (BitVec.ofNat 64 v)) a s, some t) ∈ memEvS (run.trace h))
    (he' : (LStore false false xI (stBytes n (BitVec.ofNat 64 v')) a' s', some t') ∈ memEvS (run.trace h')) :
    t ≠ t' := by
  rintro rfl
  obtain ⟨m, hm, -, hd⟩ := st_msg hwf he
  obtain ⟨m', hm', -, hd'⟩ := st_msg hwf he'
  rw [hm] at hm'
  cases hm'
  exact hne (stBytes_inj hn hv hv' (hd.symm.trans hd'))

/-- **THE FINAL VALUE OF `x`** (no initial bytes; every fulfilling entry a store at `x` of a small value of `V`): the
value of the store entry fulfilled at the top timestamp `|M|` (every message writes `x`, so the last one is the last
writer). -/
theorem final_x {Pr : BitVec 64 → Bool} {Pg : Program} (hmem : Pg.mem = []) {M : List PMsg}
    {run : PFRun HState DevStates} {d0 : DevStates} (hv : PromiseMach.validRun (step Pr) Pg.img d0 Pg.start M run)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PromiseMach.exU (fun h => t ∈ run.fulfils h ∧ PromiseMach.tidAt M t = some h))
    (hwf : run.traceWf M) {n : Nat} {V : Nat → Prop} (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n)
    (hn8 : n ≤ 8) (hM : 0 < M.length) :
    ∃ v, V v ∧ v < 256 ∧ Logic.memVal (fun x => PromiseMach.lastByte Pg.img M x) locX n = v ∧
      ∃ h asr vsr, (LStore false false xI (stBytes n (BitVec.ofNat 64 v)) asr vsr, some M.length) ∈
        memEvS (run.trace h) := by
  obtain ⟨m, hm⟩ : ∃ m, M[M.length - 1]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  have het' : e.2 = some M.length := by rw [het]; congr 1; omega
  obtain ⟨v, asr, vsr, hV, hv8, he1⟩ := hW h e he _ het'
  rw [he1] at hlw
  obtain ⟨hpa, hd⟩ := Logic.lw_st hlw
  have hD := locDom_wrV hmem hv hpart hwf hW hn hn8
  rw [PromiseMach.validRun_img hv.1] at hD
  refine ⟨v, hV, hv8, ?_, h, asr, vsr, ?_⟩
  · rw [memVal_x hD (Program.img_total _) hn, Logic.lastByte_eq_of hm (msg_cov hpa hd hv8 hn)
      (fun k m' hk hm' => absurd (List.getElem?_eq_some_iff.1 hm').1 (by omega)), msg_b0 hpa hd hv8 hn]
    exact Logic.toNat_ofNat8 hv8
  · have hE : e = (LStore false false xI (stBytes n (BitVec.ofNat 64 v)) asr vsr, some M.length) := Prod.ext he1 het'
    rw [← hE]; exact he

/-- The `k`-th loaded value of a hart is read off its memory entries. -/
theorem obsL_mem {P D : Type} (run : PFRun P D) (h k : Nat) :
    Logic.obsL ((run.trace h).map (·.1)) k = ((PromiseMach.loadsOf (memEvS (run.trace h)))[k]?).map PromiseMach.obsOf := by
  rw [← Logic.obsLoad_obsL, obsLoad_memEvS]

/-- The whole memory trace of a hart, from its prefixes. -/
theorem qfull {P D : Type} {run : PFRun P D} {R : Nat → Trace → Prop}
    (hQ : ∀ h k, R h (memEvS ((run.trace h).take k))) (h : Nat) : R h (memEvS (run.trace h)) := by
  have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this

end Weak.Litmus.Coherence

namespace Weak.Litmus

open Weak.Emit Weak.Logic Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak.PromiseMach (Image Dsrc)
open Weak.Emit (paZ)
open Weak.PromiseMach (Trace PEv PFRun PFRun.trace qWW qRR isSt isLd src0 tsOf noCmo lastByte)
open Weak.Logic (q2_full qWR qLW qS)
open Weak.Instr (stBytes)
open Weak.Program (Program locX start_get)
open Weak.Logic (SailForbidden obsL doneL memVal doneL_trace)
open Weak.Program.Asm (sw sd lw ld addi)
open Weak.Litmus.Coherence
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 5. CoWW -/

/-- **`O_coWW`** (RefTests `coWW`, repo `CO/CoWW` `exists (not (x=2))`): hart 0 made both its memory
accesses, and `x` (4 bytes) is not 2 finally. -/
def O_coWW (T : Nat → List PLabel) (B : Nat → Nat) : Prop := doneL 2 (T 0) ∧ memVal B locX 4 ≠ 2

/-- CoWW's invariants: hart 0 `sw x5,0(x6); sw x7,0(x6)` (`x5 = 1`, `x7 = 2`, `x6 = x`). -/
def RCoWW : Nat → Trace → Prop
  | 0 => qWW xI xI (stBytes 4 (BitVec.ofNat 64 1)) (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 5) dX (dR 7)
  | _ => Logic.q0

theorem coWW_wrV : ∀ h τ, RCoWW h τ → WrV 4 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qWW_wrV hq (.inl rfl) (.inr rfl) (by decide) (by decide)
  | _ + 1, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoWW's harts in the logic (§3). -/
theorem coWW_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coWW.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coWW.img M h (ΨR Program.Lit.coWW.txt (RCoWW h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hart_SS Program.Lit.coWW_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide) (by decide)
  | n + 1, hlt, _ => exact absurd hlt (by show ¬ n + 1 < 1; omega)

end wp

/-! ## 6. CoWR0 -/

/-- **`O_coWR0`** (FULL condition, RefTests.lean:213-214; repo `CO/CoWR0`,
`exists (not (0:x7=1 /\ x=1))`): hart 0 made both its memory accesses, and not (its load returned 1 and `x` is 1
finally). -/
def O_coWR0 (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ ¬(obsL (T 0) 0 = some 1 ∧ memVal B locX 4 = 1)

/-- CoWR0's invariants: hart 0 `sw x5,0(x6); lw x7,0(x6)` (`x5 = 1`). -/
def RCoWR0 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWR M xI xI 4 (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5) dX
  | _ => Logic.q0

theorem coWR0_wrV (M : List PMsg) : ∀ h τ, RCoWR0 M h τ → WrV 4 (· = 1) τ
  | 0, _, hq => qWR_wrV hq rfl (by decide)
  | _ + 1, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoWR0's hart in the logic (§3). -/
theorem coWR0_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coWR0.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coWR0.img M h (ΨR Program.Lit.coWR0.txt (RCoWR0 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_SL Program.Lit.coWR0_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide)
  | n + 1, hlt, _ => exact absurd hlt (by show ¬ n + 1 < 1; omega)

end wp

/-! ## 7. CoRW1 -/

/-- **`O_coRW1`** (FULL condition, RefTests.lean:220-221; repo `CO/CoRW1`,
`exists (not (0:x5=0 /\ x=1))`): hart 0 made both its memory accesses, and not (its load returned 0 and `x` is 1
finally). -/
def O_coRW1 (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ ¬(obsL (T 0) 0 = some 0 ∧ memVal B locX 4 = 1)

/-- CoRW1's invariants: hart 0 `lw x5,0(x6); sw x7,0(x6)` (`x7 = 1`). -/
def RCoRW1 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLW M xI xI 4 (stBytes 4 (BitVec.ofNat 64 1)) dX dX (dR 7)
  | _ => Logic.q0

theorem coRW1_wrV (M : List PMsg) : ∀ h τ, RCoRW1 M h τ → WrV 4 (· = 1) τ
  | 0, _, hq => qLW_wrV hq rfl (by decide)
  | _ + 1, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoRW1's hart in the logic (§3). -/
theorem coRW1_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coRW1.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coRW1.img M h (ΨR Program.Lit.coRW1.txt (RCoRW1 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hart_LS Program.Lit.coRW1_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
      (by decide)
  | n + 1, hlt, _ => exact absurd hlt (by show ¬ n + 1 < 1; omega)

end wp

/-! ## 8. CoWR (HAND, doublewords) -/

/-- **`O_coWR`** (RefTests `coWR`, repo `HAND/CoWR` `~exists (x=1 /\ 0:x7=2)`, doublewords): `x` (8 bytes)
is 1 finally and hart 0's load returned 2. -/
def O_coWR (T : Nat → List PLabel) (B : Nat → Nat) : Prop := memVal B locX 8 = 1 ∧ obsL (T 0) 0 = some 2

/-- CoWR's invariants: hart 0 `sd x5,0(x6); ld x7,0(x6)` (`x5 = 1`), hart 1 `sd x5,0(x6)` (`x5 = 2`). -/
def RCoWR (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWR M xI xI 8 (stBytes 8 (BitVec.ofNat 64 1)) dX (dR 5) dX
  | 1 => qS xI (stBytes 8 (BitVec.ofNat 64 2)) dX (dR 5)
  | _ => Logic.q0

theorem coWR_wrV (M : List PMsg) : ∀ h τ, RCoWR M h τ → WrV 8 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qWR_wrV hq (.inl rfl) (by decide)
  | 1, _, hq => qS_wrV hq (.inr rfl) (by decide)
  | _ + 2, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoWR's harts in the logic (§3). -/
theorem coWR_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coWR.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coWR.img M h (ΨR Program.Lit.coWR.txt (RCoWR M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_SL Program.Lit.coWR_wf (by decide) (.inr rfl) rfl hc (by decide) (by decide)
  | 1, _, hc => exact hart_S Program.Lit.coWR_wf (by decide) (.inr rfl) rfl hc (by decide) (by decide)
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end wp

/-! ## 9. CoRW2 -/

/-- **`O_coRW2`** (FULL condition, RefTests.lean:223-225; repo `CO/CoRW2`): both harts made all their
memory accesses, and not ((hart 1's load returned 0 and `x` is 2 or 1 finally) or (it returned 1 and `x` is 2)). -/
def O_coRW2 (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 1 (T 0) ∧ doneL 2 (T 1) ∧
    ¬((obsL (T 1) 0 = some 0 ∧ (memVal B locX 4 = 2 ∨ memVal B locX 4 = 1)) ∨
      (obsL (T 1) 0 = some 1 ∧ memVal B locX 4 = 2))

/-- CoRW2's invariants: hart 0 `sw x5,0(x6)` (`x5 = 1`), hart 1 `lw x5,0(x6); sw x7,0(x6)` (`x7 = 2`). -/
def RCoRW2 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5)
  | 1 => qLW M xI xI 4 (stBytes 4 (BitVec.ofNat 64 2)) dX dX (dR 7)
  | _ => Logic.q0

theorem coRW2_wrV (M : List PMsg) : ∀ h τ, RCoRW2 M h τ → WrV 4 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qS_wrV hq (.inl rfl) (by decide)
  | 1, _, hq => qLW_wrV hq (.inr rfl) (by decide)
  | _ + 2, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoRW2's harts in the logic (§3). -/
theorem coRW2_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coRW2.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coRW2.img M h (ΨR Program.Lit.coRW2.txt (RCoRW2 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_S Program.Lit.coRW2_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide)
  | 1, _, hc =>
    exact hart_LS Program.Lit.coRW2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
      (by decide)
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end wp

/-! ## 10. CoRR -/

/-- **`O_coRR`** (FULL condition, RefTests.lean:227-229; repo `CO/CoRR`): both harts made all their
memory accesses, and not (`x` is 1 finally and hart 1's loads returned (0, 0), (0, 1) or (1, 1)). -/
def O_coRR (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 1 (T 0) ∧ doneL 2 (T 1) ∧
    ¬(memVal B locX 4 = 1 ∧ ((obsL (T 1) 0 = some 0 ∧ (obsL (T 1) 1 = some 0 ∨ obsL (T 1) 1 = some 1)) ∨
      (obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 1)))

/-- CoRR's invariants: hart 0 `sw x5,0(x6)` (`x5 = 1`), hart 1 `lw x5,0(x6); lw x7,0(x6)`. -/
def RCoRR (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5)
  | 1 => qRR M xI xI 4 dX dX
  | _ => Logic.q0

theorem coRR_wrV (M : List PMsg) : ∀ h τ, RCoRR M h τ → WrV 4 (· = 1) τ
  | 0, _, hq => qS_wrV hq rfl (by decide)
  | 1, _, hq => qRR_wrV hq
  | _ + 2, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoRR's harts in the logic (§3). -/
theorem coRR_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coRR.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coRR.img M h (ΨR Program.Lit.coRR.txt (RCoRR M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_S Program.Lit.coRR_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide)
  | 1, _, hc => exact hart_LL Program.Lit.coRR_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl)
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end wp

/-! ## 11. CoRR2 (SLR §2.3, four harts) -/

/-- **`O_coRR2`** (RefTests `coRR2`, SLR §2.3): with `x := 1 ‖ x := 2`, reader 2 sees 1 then 2 and reader
3 sees 2 then 1. -/
def O_coRR2 (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 2) 0 = some 1 ∧ obsL (T 2) 1 = some 2 ∧ obsL (T 3) 0 = some 2 ∧ obsL (T 3) 1 = some 1

/-- CoRR2's invariants: harts 0, 1 `li x5,v; sw x5,0(x6)` (`v = 1, 2`), harts 2, 3 `lw x10,0(x6); lw x11,0(x6)`. -/
def RCoRR2 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5)
  | 1 => qS xI (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 5)
  | 2 => qRR M xI xI 4 dX dX
  | 3 => qRR M xI xI 4 dX dX
  | _ => Logic.q0

theorem coRR2_wrV (M : List PMsg) : ∀ h τ, RCoRR2 M h τ → WrV 4 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qS_wrV hq (.inl rfl) (by decide)
  | 1, _, hq => qS_wrV hq (.inr rfl) (by decide)
  | 2, _, hq => qRR_wrV hq
  | 3, _, hq => qRR_wrV hq
  | _ + 4, _, hq => q0_wrV hq

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}

/-- CoRR2's harts in the logic (§3). -/
theorem coRR2_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Program.Lit.coRR2.start[h]? = some s) :
    ⊢@{IProp GF} Logic.wp Pr Program.Lit.coRR2.img M h (ΨR Program.Lit.coRR2.txt (RCoRR2 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hart_LiS Program.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ => rfl)
  | 1, _, hc =>
    exact hart_LiS Program.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ => rfl)
  | 2, _, hc => exact hart_LL Program.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl)
  | 3, _, hc => exact hart_LL Program.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl)
  | n + 4, hlt, _ => exact absurd hlt (by show ¬ n + 4 < 4; omega)

end wp

end Weak.Litmus
