/-
Weak/Prom: **ROW 22, THE COHERENCE ROWS WITH THEIR FULL CONDITIONS, over the Sail model through the SailL logic**
(plan of record rev 2, series U, §1.7 rows coWW … coRR2, the rows marked **full** at RefTests.lean:211-230 of U-base
`uvsxwtovlovs`; lane D1b).

Programs (SLitmus.lean, `x = locX`): `Prog.Lit.coWW`, `coWR0`, `coWR`, `coRW1`, `coRW2`, `coRR`, `coRR2` — the model's
own instructions, encoded by `enc`, at physical RAM addresses.  Each row is `sail_<row> : Prog.SailForbidden
Prog.Lit.<row> O_<row>`, with `O_<row>` exactly plan §1.7's outcome (over the label streams `T` and the final bytes
`B`; `ob h k v := obsL (T h) k = some v`, `dn h n := doneL n (T h)`, `mv a n := memVal B a n`):
* the VALID-RUN half through `sail_adequacy_textF` (SailLAdeq.lean): one SailL wp proof per hart (§3, the leaves
  `wp_store`/`wp_load`/`wp_addi` of SailLLeaf.lean and the end idiom `wp_spinP`), whose trace invariant over the
  memory entries records the hart's COHERENCE fact — the machine facts are the deleted CoreLitH/CoreLitCo's
  (U-base): COH (`cohBelow` at a store) above the coherence floor `coh`, which a store (`stPost`) or a load
  (`ldPost`) raises at its byte 0, and the coherence floor in `loadOk`; the row then reads the exports with the
  row kit (SailLRowKit.lean: the q-shapes, `writer_cases`, value domains `LocDom`, the `lastByte` read-back);
* the `NoErrF` half from ONE program cover per hart (§2, `CoI`: every instruction a store or load at `x6 = locX` or
  an `addi` that leaves `x6`; `ProgCover` through `walkC_of_KStepP` and THE DISPATCH `kstepI_sound`,
  SailKStepI.lean), at EVERY reservation predicate (`NoErrFP`).
The FULL conditions (coWR0, coRW1, coRW2, coRR) are discharged from the VALUE DOMAIN of `x` (every value read or
left at `x` is 0 or a stored value: `LocDom`) and coherence.  §4 also holds the read-back shared by the rows: the
writer of a read byte (`src_entry`/`src_st`, `src_zero`), stores of different values have different timestamps
(`ts_ne`, `st_val`), and THE FINAL VALUE of `x` is the store fulfilled at the top timestamp `|M|` (`final_x`: every
message writes `x`).  Rows: §5 coWW, §6 coWR0, §7 coRW1, §8 coWR, §9 coRW2, §10 coRR, §11 coRR2.
Scope (decisions Q2), for every row: no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLRowKit
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI

namespace Weak.Prom.SailL.Co

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum)
open Weak.Prom
open Weak.Prom.PF (Trace PEv PFRun PFRun.trace q2 q2_cases qWW qRR qWR qLW qS isSt isLd src0 tsOf noCmo)
open Weak.Prom.HL (bndClean bndClean_none)
open Weak.Prom.SailS0 (agree)
open Weak.Prom.SailS0b (wrX ixL mPin)
open Weak.Prom.SailK (KAddr KPre memA stBytes cycW ProgCover Cover WalkC walkC_of_KStepP kstepI_sound KSide
  jSelf_classP NoErrFP noErrFP_of_cover noErrF_of_P)
open Weak.Prom.Prog (SProg enc codeBase locX file_pc file_gpr file_agree start_get)
open Weak.Prom.Prog.Asm (X)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Machine facts: the coherence floor through the posts -/

theorem coh_qpost (ws : PState) (l : PLabel) (a : Int) : coh (qpost ws l) a = coh ws a := by
  cases l <;> rfl

theorem coh_qWs : ∀ (ws : PState) (ls : List PLabel) (a : Int), coh (qWs ws ls) a = coh ws a
  | _, [], _ => rfl
  | ws, l :: ls, a => (coh_qWs (qpost ws l) ls a).trans (coh_qpost ws l a)

theorem coh_fr (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) (a : Int) :
    coh (fr ws pc tvs vf) a = coh ws a := rfl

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

/-- COH of a store's byte 0 (CoreKitV `cohBelow_b0`). -/
theorem cohBelow_b0 {ws : PState} {base : Int} {n ts : Nat} (h : cohBelow ws base n ts) (hn : 0 < n) :
    coh ws base < ts := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h.1

theorem stBytes_length (n : Nat) (v : BitVec 64) : (stBytes n v).length = n := Weak.wbytesLength n v

/-! ## 2. The program side: instructions at `x6 = locX`, their PCs, the cover -/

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

theorem pc0 {P : SProg} {c : CPU} {h : Nat} (hc : c.val = h) : P.file c .PC = BitVec.ofNat 64 (codeBase h + 4 * 0) := by
  rw [file_pc, hc]; rfl

theorem code_k {P : SProg} {h : Nat} {is : List instruction} (hprog : P.prog h = is) {k : Nat} {i : instruction}
    (hk : is[k]? = some i) : (P.code h)[k]? = some i := by
  rw [SProg.code, hprog, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk

theorem enc_k {P : SProg} (hP : P.wf) {h k : Nat} {i : instruction} (hk : (P.code h)[k]? = some i) :
    ∃ w, enc i = some w :=
  Option.isSome_iff_exists.1 (hP.enc h i (List.mem_of_getElem? hk))

/-- **THE INSTRUCTIONS OF THE COHERENCE HARTS**: a store or load of 4 or 8 bytes at `0(x6)`, the load's
destination leaving `x6` (and the next instruction's registers), or `li` (`addi rd, x0, imm`) leaving `x6`. -/
inductive CoI : instruction → Prop
  | st (r : Nat) (n : Int) (hn : n = 4 ∨ n = 8) : CoI (.STORE (BitVec.ofInt 12 0, X r, X 6, n))
  | ld (rd : Nat) (n : Int) (hn : n = 4 ∨ n = 8)
      (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 rd) v) (r5 6) = uxaXget f (r5 6)) :
      CoI (.LOAD (BitVec.ofInt 12 0, X 6, X rd, false, n))
  | li (rd : Nat) (imm : Int)
      (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 rd) v) (r5 6) = uxaXget f (r5 6)) :
      CoI (.ITYPE (BitVec.ofInt 12 imm, X 0, X rd, .ADDI))

/-- The covered states of hart `h`: instruction boundaries at instruction `k ≤ |prog|` with `x6 = locX`. -/
def covCo (P : SProg) (h : Nat) (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = h ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndClean ix ∧ k ≤ (P.prog h).length ∧ f .PC = BitVec.ofNat 64 (codeBase h + 4 * k) ∧ agree (mPin mt) f ∧
    uxaXget f (r5 6) = BitVec.ofNat 64 locX

/-- **THE COVER of a coherence hart**, at every platform `Pr`. -/
theorem cover_co (Pr : BitVec 64 → Bool) {P : SProg} (hP : P.wf) {h : Nat} (hh : h < P.harts.length)
    (hI : ∀ i ∈ P.prog h, CoI i) (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX) : ProgCover Pr P h (covCo P h) := by
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    exact ⟨c, 0, _, _, false, hc, rfl, bndClean_none, Nat.zero_le _, pc0 hc, file_agree _ _,
      by rw [file_gpr, hc, hx]⟩
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hs
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hx6⟩ := hs
    have next : ∀ (k' : Nat) (w : BitVec 32) (mt' : Bool) (g fC : RegFile), k' ≤ (P.prog h).length →
        bndClean (ixL w) → g .PC = BitVec.ofNat 64 (codeBase h + 4 * k') → agree (mPin mt') g →
        (∀ r, r ∉ cycW → g r = fC r) → uxaXget fC (r5 6) = BitVec.ofNat 64 locX →
        covCo P h ⟨c, .pure (), g, none, ixL w⟩ := fun k' w mt' g fC hk' hcl' hpc' hag' hfr e6 =>
      ⟨c, k', g, ixL w, mt', hc, rfl, hcl', hk', hpc', hag', by rw [uxaXget_frame hfr, e6]⟩
    rcases Nat.lt_or_ge k (P.prog h).length with hlt | hge
    · -- instruction `k` of the program
      obtain ⟨i, hi⟩ : ∃ i, (P.prog h)[k]? = some i := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hk' := code_k rfl hi
      obtain ⟨w, he⟩ := enc_k hP hk'
      have hp := kpreT hP hh hk' he hag hpc
      have hpc' : f .PC + 4 = BitVec.ofNat 64 (codeBase h + 4 * (k + 1)) := by rw [hpc, pc_next]
      cases hI i (List.mem_of_getElem? hi) with
      | st r n hn =>
        exact walkC_of_KStepP (fun tick la => kstepI_sound Pr P.txt mt tick la f he hp
            ⟨by rcases hn with rfl | rfl <;> decide, kaddrX hx6 (by rcases hn with rfl | rfl <;> decide)⟩)
          (fun tick la g hcl' hpc'' hag' hfr => next (k + 1) _ _ g f (by omega) hcl' (by rw [hpc'', hpc']) hag' hfr hx6)
      | ld rd n hn h6 =>
        exact walkC_of_KStepP (fun tick la => kstepI_sound Pr P.txt mt tick la f he hp
            ⟨by rcases hn with rfl | rfl <;> decide, kaddrX hx6 (by rcases hn with rfl | rfl <;> decide)⟩)
          (fun tick la g hcl' hpc'' hag' hfr => next (k + 1) _ _ g _ (by omega) hcl' (by rw [hpc'', hpc']) hag' hfr
            (by rw [h6, hx6]))
      | li rd imm h6 =>
        exact walkC_of_KStepP (fun tick la => kstepI_sound Pr P.txt mt tick la f he hp trivial)
          (fun tick la g hcl' hpc'' hag' hfr => next (k + 1) _ _ g _ (by omega) hcl' (by rw [hpc'', hpc']) hag' hfr
            (by rw [h6, hx6]))
    · -- the end idiom `j .`
      have hkl : k = (P.prog h).length := by omega
      subst hkl
      have hk' : (P.code h)[(P.prog h).length]? = some SProg.jSelf := by simp [SProg.code]
      have hp := kpreT hP hh hk' Prog.enc_jSelf' hag hpc
      exact walkC_of_KStepP (fun tick la => jSelf_classP Pr P.txt mt tick la f hp)
        (fun tick la g hcl' hpc' hag' hfr => next _ _ _ g f (Nat.le_refl _) hcl'
          (by rw [hpc', hpc]; simp [SailK.jTgt]) hag' hfr hx6)

/-- **NO ERROR, at every platform**, for a program whose every hart is a coherence hart. -/
theorem noErrFP_co (Pr : BitVec 64 → Bool) {P : SProg} (hP : P.wf)
    (hI : ∀ h < P.harts.length, ∀ i ∈ P.prog h, CoI i)
    (hx : ∀ h < P.harts.length, P.gpr h (r5 6) = BitVec.ofNat 64 locX) : NoErrFP Pr P :=
  noErrFP_of_cover fun h hh => ⟨_, cover_co Pr hP hh (hI h hh) (hx h hh)⟩

/-! ## 3. The harts, in the logic

Each lemma is ONE HART'S SailL wp proof over its Sail program (the leaves `wp_store`, `wp_load`, `wp_addi`, then the
end idiom `wp_spinP`), at a program `P` whose hart `h` is the given instruction list; its trace invariant over the
memory entries records the hart's COHERENCE fact (the deleted CoreLitH's `hWWc_hart`, `hWRc_hart`, `hRWc_hart`,
`hRRc_hart`, `hW_hart`, `hLW_hart`, U-base). -/

/-- The address sources of every access (`x6`). -/
abbrev dX : List Dsrc := dsrcOfNum (r5 6).toNat
/-- The sources of register `r`. -/
abbrev dR (r : Nat) : List Dsrc := dsrcOfNum (r5 r).toNat

section harts

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {P : SProg} {h : Nat} {M : List PMsg} {c : CPU}

theorem ldW4 {n : Nat} (hn : n = 4 ∨ n = 8) : LdW false n := by rcases hn with rfl | rfl <;> decide
theorem stW4 {n : Nat} (hn : n = 4 ∨ n = 8) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by rcases hn with rfl | rfl <;> simp
theorem npos {n : Nat} (hn : n = 4 ∨ n = 8) : 0 < n := by rcases hn with rfl | rfl <;> decide

/-- **One store** `s{w,d} r, 0(x6)` proves `qS`. -/
theorem hart_S (hP : P.wf) (hh : h < P.harts.length) {n r : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.STORE (BitVec.ofInt 12 0, X r, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX) {v : BitVec 64} (hv : P.gpr h (r5 r) = v) :
    ⊢@{IProp GF} wp P.img M h (ΨR P.txt (qS xI (stBytes n v) dX (dR r))) (hartInit c (P.file c)) := by
  unfold wp hartInit
  iintro %γ Hst
  have hk0 := code_k hprog (k := 0) rfl
  obtain ⟨w0, he0⟩ := enc_k hP hk0
  have hx0 : uxaXget (P.file c) (r5 6) = BitVec.ofNat 64 locX := by rw [file_gpr, hc, hx]
  have hv0 : uxaXget (P.file c) (r5 r) = v := by rw [file_gpr, hc, hv]
  iapply (wp_store (ws := psInit) (τ := []) (stW4 hn) bndClean_none he0
    (kpreT hP hh hk0 he0 (file_agree _ _) (pc0 hc)) (kaddrX hx0 hn)
    (fun tvs vf ts hst _ => by
      rw [stLab, paX hx0, hv0]
      dsimp only [qS, PF.q1, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick %tvs %vf %t0 %g1 %tr1 %ws1 %_ %hend1 %_ %_ Hst
  obtain ⟨hpc1, hag1, _, hcl1⟩ := hend1
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag1, by rw [hpc1, pc0 hc, pc_next, SProg.endPC, hprog]; rfl, hcl1⟩
  · iexact Hst

/-- **`li r, imm; s{w,d} r, 0(x6)`** proves `qS` of the value the `li` wrote. -/
theorem hart_LiS (hP : P.wf) (hh : h < P.harts.length) {n r : Nat} {imm : Int} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.ITYPE (BitVec.ofInt 12 imm, X 0, X r, .ADDI),
      .STORE (BitVec.ofInt 12 0, X r, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX)
    (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 r) v) (r5 6) = uxaXget f (r5 6)) {v : BitVec 64}
    (hv : ∀ f : RegFile, uxaXget (wrX f (r5 r)
      (uxaXget f (r5 0) + LeanRV64D.Functions.sign_extend (m := 64) (BitVec.ofInt 12 imm))) (r5 r) = v) :
    ⊢@{IProp GF} wp P.img M h (ΨR P.txt (qS xI (stBytes n v) dX (dR r))) (hartInit c (P.file c)) := by
  unfold wp hartInit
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
      dsimp only [qS, PF.q1, memEvS, List.filter, List.nil_append]
      exact ⟨ts, by have := hst.2.2; omega, rfl⟩))
  iframe Hst
  inext
  iintro %tick2 %tvs2 %vf2 %t1 %g2 %tr2 %ws2 %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, SProg.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

/-- **`s{w,d} r0, 0(x6); s{w,d} r1, 0(x6)`** proves `qWW x x` (COH: the second store is above the coherence floor
the first raised). -/
theorem hart_SS (hP : P.wf) (hh : h < P.harts.length) {n r0 r1 : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.STORE (BitVec.ofInt 12 0, X r0, X 6, (n : Int)),
      .STORE (BitVec.ofInt 12 0, X r1, X 6, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX) {v0 v1 : BitVec 64} (hv0 : P.gpr h (r5 r0) = v0)
    (hv1 : P.gpr h (r5 r1) = v1) :
    ⊢@{IProp GF} wp P.img M h (ΨR P.txt (qWW xI xI (stBytes n v0) (stBytes n v1) dX (dR r0) dX (dR r1)))
      (hartInit c (P.file c)) := by
  unfold wp hartInit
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
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, SProg.endPC, hprog]; rfl, hcl2⟩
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
    ⊢@{IProp GF} wp P.img M h (ΨR P.txt (qWR M xI xI n (stBytes n v) dX (dR r) dX)) (hartInit c (P.file c)) := by
  unfold wp hartInit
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
        have hw := (PF.loadOk_b0nc hnc hld.1).2
        rw [coh_fr, paX hx1] at hw
        exact fun hwi => hw (PF.writesIn_mono hwi (Nat.le_trans hcoh (Nat.le_max_right _ _)))
      rw [ldLab, paX hx1, hev1, stLab, paX hx0, hv0]
      dsimp only [qWR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨t0, by have := hst1.2.2; omega, rfl⟩, ⟨ltvs, rfl, hl⟩, hord⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g2 %tr2 %ws2 %_ %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, SProg.endPC, hprog]; rfl, hcl2⟩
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
    ⊢@{IProp GF} wp P.img M h (ΨR P.txt (qLW M xI xI n (stBytes n v) dX dX (dR r))) (hartInit c (P.file c)) := by
  unfold wp hartInit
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
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, SProg.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

/-- **`l{w,d} d0, 0(x6); l{w,d} d1, 0(x6)`** proves `qRR x x` (the coherence floor the first load raised to its
source: no write to `x` between the second load's source and the first's). -/
theorem hart_LL (hP : P.wf) (hh : h < P.harts.length) {n d0 d1 : Nat} (hn : n = 4 ∨ n = 8)
    (hprog : P.prog h = [.LOAD (BitVec.ofInt 12 0, X 6, X d0, false, (n : Int)),
      .LOAD (BitVec.ofInt 12 0, X 6, X d1, false, (n : Int))]) (hc : c.val = h)
    (hx : P.gpr h (r5 6) = BitVec.ofNat 64 locX)
    (h6 : ∀ (f : RegFile) (v : BitVec 64), uxaXget (wrX f (r5 d0) v) (r5 6) = uxaXget f (r5 6)) :
    ⊢@{IProp GF} wp P.img M h (ΨR P.txt (qRR M xI xI n dX dX)) (hartInit c (P.file c)) := by
  unfold wp hartInit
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
        have hw := (PF.loadOk_b0nc hnc hld.1).2
        rw [coh_fr, paX hx1] at hw
        exact fun hwi => hw (PF.writesIn_mono hwi (Nat.le_trans hcoh (Nat.le_max_right _ _)))
      rw [ldLab, paX hx1, hev1, ldLab, paX hx0]
      dsimp only [qRR, q2, memEvS, List.filter, List.nil_append, List.cons_append]
      exact ⟨⟨_, rfl, hl0⟩, ⟨ltvs, rfl, hl⟩, hord⟩))
  iframe Hst
  inext
  iintro %tick2 %la2 %tvs2 %vf2 %ltvs2 %vi2 %g2 %tr2 %ws2 %_ %_ %hend2 %_ %_ Hst
  obtain ⟨hpc2, hag2, _, hcl2⟩ := hend2
  iapply (wp_spinP hP hh)
  · ipureintro; exact ⟨hag2, by rw [hpc2, hpc1, pc0 hc, pc_next, pc_next, SProg.endPC, hprog]; rfl, hcl2⟩
  · iexact Hst

end harts

/-! ## 4. The rows' read-back: writers, no CMO, the value domain of `x` -/

/-- Every FULFILLING entry of `ev` is a store of `n` bytes at `x` of a value of `V` below 256. -/
def WrV (n : Nat) (V : Nat → Prop) (ev : Trace) : Prop :=
  ∀ e ∈ ev, ∀ t, e.2 = some t → ∃ v asr vsr, V v ∧ v < 256 ∧
    e.1 = LStore false false xI (stBytes n (BitVec.ofNat 64 v)) asr vsr

section wrv

variable {n : Nat} {V : Nat → Prop} {ev : Trace} {M : List PMsg} {m : Nat} {as0 vs0 as1 vs1 : List Dsrc}

theorem q0_wrV (h : PF.q0 ev) : WrV n V ev := by
  intro e he; rw [show ev = [] from h] at he; cases he

theorem qS_wrV {v : Nat} (hQ : qS xI (stBytes n (BitVec.ofNat 64 v)) as0 vs0 ev) (hV : V v) (hv : v < 256) :
    WrV n V ev :=
  fun e he t ht => ⟨v, as0, vs0, hV, hv, by rw [PF.qS_writer hQ he ht]⟩

theorem qWW_wrV {v0 v1 : Nat}
    (hQ : qWW xI xI (stBytes n (BitVec.ofNat 64 v0)) (stBytes n (BitVec.ofNat 64 v1)) as0 vs0 as1 vs1 ev)
    (hV0 : V v0) (hV1 : V v1) (h0 : v0 < 256) (h1 : v1 < 256) : WrV n V ev := by
  intro e he t ht
  rcases PF.qWW_writer hQ he ht with h | ⟨h, _⟩ <;> rw [h]
  · exact ⟨v0, _, _, hV0, h0, rfl⟩
  · exact ⟨v1, _, _, hV1, h1, rfl⟩

theorem qWR_wrV {v : Nat} (hQ : qWR M xI xI m (stBytes n (BitVec.ofNat 64 v)) as0 vs0 as1 ev) (hV : V v)
    (hv : v < 256) : WrV n V ev :=
  fun e he t ht => ⟨v, as0, vs0, hV, hv, by rw [PF.qWR_writer hQ he ht]⟩

theorem qLW_wrV {v : Nat} (hQ : qLW M xI xI m (stBytes n (BitVec.ofNat 64 v)) as0 as1 vs1 ev) (hV : V v)
    (hv : v < 256) : WrV n V ev :=
  fun e he t ht => ⟨v, as1, vs1, hV, hv, by rw [(PF.qLW_writer hQ he ht).1]⟩

theorem qRR_wrV (hQ : qRR M xI xI m as0 as1 ev) : WrV n V ev :=
  fun e he t ht => by rw [PF.qRR_nots hQ he] at ht; cases ht

/-- The text-range obligation of the adequacy (`hQT`): the writes are at `x`, below the text. -/
theorem wrOff_wrV {P : SProg} (hn : n ≤ 8) {τ : Trace} (hW : WrV n V (memEvS τ)) :
    ∀ e ∈ τ, e.2.isSome = true → wrOff P.text e.1 := by
  intro e he hs b d hlw j hj
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  have hm : e ∈ memEvS τ := List.mem_filter.2 ⟨he, isMemL_wr (by rw [hlw]; rfl)⟩
  obtain ⟨v, asr, vsr, _, _, he1⟩ := hW e hm t ht
  rw [he1] at hlw
  obtain ⟨rfl, rfl⟩ := PF.lw_st hlw
  rw [stBytes_length] at hj
  exact Prog.text_data _ (by simp only [xI, codeBase, locX]; omega)

/-- No cache-block operation in a run whose every fulfilling memory entry is such a store. -/
theorem noCmo_wrV {P : SProg} {d0 : DevStates} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 P.img d0 P.start M run) (hW : ∀ h, WrV n V (memEvS (run.trace h))) : noCmo M :=
  noCmo_of hv (fun hh e he hs k b len a hcm => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have hm : e ∈ memEvS (run.trace hh) := List.mem_filter.2 ⟨he, by rw [hcm]; rfl⟩
    obtain ⟨_, _, _, _, _, h1⟩ := hW hh e hm t ht
    rw [hcm] at h1; cases h1)

variable {P D : Type} {run : PFRun P D}

/-- **Every message is such a store** (its author's memory entry, `writerS`). -/
theorem msg_wrV (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) {k : Nat} {msg : PMsg}
    (hm : M[k]? = some msg) : ∃ v, V v ∧ v < 256 ∧ msg.pa = xI ∧ msg.data = stBytes n (BitVec.ofNat 64 v) := by
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  obtain ⟨v, _, _, hV, hv, he1⟩ := hW h e he _ het
  rw [he1] at hlw
  obtain ⟨hpa, hd⟩ := PF.lw_st hlw
  exact ⟨v, hV, hv, hpa, hd⟩

/-- Byte 0 of such a message at `x` is its value. -/
theorem msg_b0 {msg : PMsg} {v : Nat} (hpa : msg.pa = xI) (hd : msg.data = stBytes n (BitVec.ofNat 64 v))
    (hv : v < 256) (hn : 0 < n) : msg.byteAt xI = some (BitVec.ofNat 8 v) := by
  have := PF.byteAt_dat hpa 0
  rw [hd, PF.stBytes_small hv hn, if_pos rfl] at this
  simpa using this

/-- **A zero byte 0 read at `x` is the image's** (no message holds 0 there; CoreLitF `src_img0`). -/
theorem src_zero (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hV0 : ∀ v, V v → v ≠ 0) (hn : 0 < n)
    {s : Nat} {b : BitVec 8} (hr : memByte run.cfg.pcImg M s xI = some b) (hb : b.toNat = 0) : s = 0 := by
  cases s with
  | zero => rfl
  | succ k =>
    obtain ⟨msg, hm, hmb⟩ := PF.memByte_succ hr
    obtain ⟨v, hV, hv, hpa, hd⟩ := msg_wrV hpart hwf hW hm
    rw [msg_b0 hpa hd hv hn] at hmb
    cases hmb
    rw [PF.toNat_ofNat8 hv] at hb
    exact absurd hb (hV0 v hV)

/-- A message at `x` covers byte `x`. -/
theorem msg_cov {msg : PMsg} {v : Nat} (hpa : msg.pa = xI) (hd : msg.data = stBytes n (BitVec.ofNat 64 v))
    (hv : v < 256) (hn : 0 < n) : (msg.byteAt xI).isSome = true := by
  rw [msg_b0 hpa hd hv hn]; rfl

/-- **THE VALUE DOMAIN OF `x`**: with no initial bytes, every value read or left at `x` is 0 or a stored value. -/
theorem locDom_wrV {Pg : SProg} (hmem : Pg.mem = []) {run : PFRun HState DevStates} {d0 : DevStates}
    (hv : PF.validRun pstepV2 Pg.img d0 Pg.start M run)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n) (hn8 : n ≤ 8) :
    PF.LocDom run.cfg.pcImg M xI n (fun v => v = 0 ∨ V v) := by
  rw [PF.validRun_img hv.1]
  refine PF.locDom_of (v0 := 0) (fun j hj => ?_) (.inl rfl) (by decide) (fun k msg j hm _ _ => ?_) hn
  · rw [Prog.img_mem _ (Prog.text_data _ (by simp only [xI, codeBase, locX]; omega))]
    simp only [SProg.memByte, hmem, List.find?_nil, Option.map_none, Option.getD_none]
    split <;> rfl
  · obtain ⟨v, hV, hv, hpa, hd⟩ := msg_wrV hpart hwf hW hm
    exact ⟨hpa, v, .inr hV, hv, hd⟩

end wrv


/-- A load's value at `x` lies in the value domain (`PF.obsOf_dom`). -/
theorem ld_dom {P D : Type} {run : PFRun P D} {M : List PMsg} {n : Nat} {V : Nat → Prop} (hwf : run.traceWf M)
    {h : Nat} {tvs : List (Nat × BitVec 8)} {asr : List Dsrc}
    (he : (LLoad false false xI tvs asr, none) ∈ memEvS (run.trace h)) (hl : tvs.length = n) (hn : 0 < n)
    (hD : PF.LocDom run.cfg.pcImg M xI n V) : V (PF.obsOf tvs) :=
  PF.obsOf_dom hD (PF.kit_read hwf (mem_of_memEvS he) rfl) hl hn

/-- The image holds 0 at `x` (no initial bytes). -/
theorem img_x0 {Pg : SProg} (hmem : Pg.mem = []) : Pg.img xI = some 0 := by
  rw [Prog.img_mem _ (Prog.text_data _ (by simp only [xI, codeBase, locX]; omega))]
  simp only [SProg.memByte, hmem, List.find?_nil, Option.map_none, Option.getD_none]

/-- **The final value of `x` is its final byte 0** (the other bytes stay 0, `LocDom`). -/
theorem memVal_x {img : Image} {M : List PMsg} {n : Nat} {V : Nat → Prop} (hD : PF.LocDom img M xI n V)
    (himg : ∀ a, (img a).isSome = true) (hn : 0 < n) :
    Prog.memVal (fun x => PF.lastByte img M x) locX n = PF.lastByte img M xI :=
  Prog.memVal_low (B := fun x => PF.lastByte img M x) hn (fun k hk0 hkn => by
    obtain ⟨b, hb, he⟩ := PF.lastByte_dom (hD.2 k hk0 hkn) (himg _)
    have hb' : b = 0 := hb
    show PF.lastByte img M ((locX + k : Nat) : Int) = 0
    rw [show ((locX + k : Nat) : Int) = (locX : Int) + (k : Int) by omega, he, hb']; rfl)

section src

variable {P D : Type} {run : PFRun P D} {M : List PMsg} {n : Nat} {V : Nat → Prop}

/-- **The final byte 0 of `x`**, once a message wrote it, is a stored value. -/
theorem lastByte_x (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n) {img : Image} {k : Nat}
    {msg : PMsg} (hm : M[k]? = some msg) (hcov : (msg.byteAt xI).isSome = true) :
    ∃ v, V v ∧ PF.lastByte img M xI = v := by
  obtain ⟨k', m', b, hk', hb, hl⟩ := PF.lastByte_of_written (img := img) hm hcov
  obtain ⟨v, hV, hv, hpa, hd⟩ := msg_wrV hpart hwf hW hk'
  rw [msg_b0 hpa hd hv hn] at hb
  cases hb
  exact ⟨v, hV, by rw [hl, PF.toNat_ofNat8 hv]⟩

/-- **The source of a non-zero byte 0 read at `x`**: a message (timestamp `k + 1`) that is the store of that value
by a memory entry of some hart. -/
theorem src_entry (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
    (hwf : run.traceWf M) (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n)
    (himg : run.cfg.pcImg xI = some 0) {s : Nat} {b : BitVec 8} (hr : memByte run.cfg.pcImg M s xI = some b)
    (hb : b ≠ 0) :
    ∃ k msg, s = k + 1 ∧ M[k]? = some msg ∧ (msg.byteAt xI).isSome = true ∧
      ∃ h, ∃ e ∈ memEvS (run.trace h), e.2 = some (k + 1) ∧
        ∃ asr vsr, e.1 = LStore false false xI (stBytes n (BitVec.ofNat 64 b.toNat)) asr vsr := by
  obtain ⟨k, msg, rfl, hm, hbm⟩ := PF.src_of_val hr himg hb
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  obtain ⟨v, asr, vsr, _, hv, he1⟩ := hW h e he _ het
  have hlw' := hlw
  rw [he1] at hlw'
  obtain ⟨hpa, hd⟩ := PF.lw_st hlw'
  rw [msg_b0 hpa hd hv hn] at hbm
  cases hbm
  exact ⟨k, msg, rfl, hm, by rw [msg_b0 hpa hd hv hn]; rfl, h, e, he, het, asr, vsr,
    by rw [he1, PF.toNat_ofNat8 hv]⟩

/-- `src_entry` with the store entry as a membership. -/
theorem src_st (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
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
  have h0 := PF.stBytes_small hv hn
  rw [h, PF.stBytes_small hv' hn] at h0
  have h1 := Option.some.inj h0
  rw [if_pos rfl, if_pos rfl] at h1
  have h2 := congrArg BitVec.toNat h1
  rw [PF.toNat_ofNat8 hv', PF.toNat_ofNat8 hv] at h2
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
theorem final_x {Pg : SProg} (hmem : Pg.mem = []) {M : List PMsg} {run : PFRun HState DevStates} {d0 : DevStates}
    (hv : PF.validRun pstepV2 Pg.img d0 Pg.start M run)
    (hpart : ∀ t, 1 ≤ t → t ≤ M.length → PF.exU (fun h => t ∈ run.fulfils h ∧ PF.tidAt M t = some h))
    (hwf : run.traceWf M) {n : Nat} {V : Nat → Prop} (hW : ∀ h, WrV n V (memEvS (run.trace h))) (hn : 0 < n)
    (hn8 : n ≤ 8) (hM : 0 < M.length) :
    ∃ v, V v ∧ v < 256 ∧ Prog.memVal (fun x => PF.lastByte Pg.img M x) locX n = v ∧
      ∃ h asr vsr, (LStore false false xI (stBytes n (BitVec.ofNat 64 v)) asr vsr, some M.length) ∈
        memEvS (run.trace h) := by
  obtain ⟨m, hm⟩ : ∃ m, M[M.length - 1]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨h, e, he, het, hlw⟩ := writerS hpart hwf hm
  have het' : e.2 = some M.length := by rw [het]; congr 1; omega
  obtain ⟨v, asr, vsr, hV, hv8, he1⟩ := hW h e he _ het'
  rw [he1] at hlw
  obtain ⟨hpa, hd⟩ := PF.lw_st hlw
  have hD := locDom_wrV hmem hv hpart hwf hW hn hn8
  rw [PF.validRun_img hv.1] at hD
  refine ⟨v, hV, hv8, ?_, h, asr, vsr, ?_⟩
  · rw [memVal_x hD (Prog.img_total _) hn, PF.lastByte_eq_of hm (msg_cov hpa hd hv8 hn)
      (fun k m' hk hm' => absurd (List.getElem?_eq_some_iff.1 hm').1 (by omega)), msg_b0 hpa hd hv8 hn]
    exact PF.toNat_ofNat8 hv8
  · have hE : e = (LStore false false xI (stBytes n (BitVec.ofNat 64 v)) asr vsr, some M.length) := Prod.ext he1 het'
    rw [← hE]; exact he

/-- The `k`-th loaded value of a hart is read off its memory entries. -/
theorem obsL_mem {P D : Type} (run : PFRun P D) (h k : Nat) :
    Prog.obsL ((run.trace h).map (·.1)) k = ((PF.loadsOf (memEvS (run.trace h)))[k]?).map PF.obsOf := by
  rw [← Prog.obsLoad_obsL, obsLoad_memEvS]

/-- The whole memory trace of a hart, from its prefixes. -/
theorem qfull {P D : Type} {run : PFRun P D} {R : Nat → Trace → Prop}
    (hQ : ∀ h k, R h (memEvS ((run.trace h).take k))) (h : Nat) : R h (memEvS (run.trace h)) := by
  have := hQ h (run.trace h).length; rwa [List.take_of_length_le (Nat.le_refl _)] at this

end Weak.Prom.SailL.Co

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace PEv PFRun PFRun.trace q2_full qWW qRR qWR qLW qS isSt isLd src0 tsOf noCmo lastByte)
open Weak.Prom.SailK (stBytes noErrF_of_P)
open Weak.Prom.Prog (SProg SailForbidden NoErrF obsL doneL memVal locX start_get doneL_trace)
open Weak.Prom.Prog.Asm (sw sd lw ld addi)
open Weak.Prom.SailL.Co
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-- A two-instruction hart of coherence instructions. -/
theorem coI2 {a b : instruction} (ha : CoI a) (hb : CoI b) : ∀ i ∈ [a, b], CoI i := by
  intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> assumption

/-- A one-instruction hart of coherence instructions. -/
theorem coI1 {a : instruction} (ha : CoI a) : ∀ i ∈ [a], CoI i := by
  intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; exact ha

/-! ## 5. CoWW -/

/-- **`O_coWW`** (plan §1.7; RefTests `coWW`, repo `CO/CoWW` `exists (not (x=2))`): hart 0 made both its memory
accesses, and `x` (4 bytes) is not 2 finally. -/
def O_coWW (T : Nat → List PLabel) (B : Nat → Nat) : Prop := doneL 2 (T 0) ∧ memVal B locX 4 ≠ 2

/-- CoWW's invariants: hart 0 `sw x5,0(x6); sw x7,0(x6)` (`x5 = 1`, `x7 = 2`, `x6 = x`). -/
def RCoWW : Nat → Trace → Prop
  | 0 => qWW xI xI (stBytes 4 (BitVec.ofNat 64 1)) (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 5) dX (dR 7)
  | _ => PF.q0

theorem coWW_wrV : ∀ h τ, RCoWW h τ → WrV 4 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qWW_wrV hq (.inl rfl) (.inr rfl) (by decide) (by decide)
  | _ + 1, _, hq => q0_wrV hq

/-- `Prog.NoErrF coWW` (the cover, §2). -/
theorem coWW_noErrF : NoErrF Prog.Lit.coWW :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coWW_wf
    (fun h hh => match h, hh with
      | 0, _ => coI2 (.st _ _ (by decide)) (.st _ _ (by decide))
      | n + 1, hh => absurd hh (by show ¬ n + 1 < 1; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | n + 1, hh => absurd hh (by show ¬ n + 1 < 1; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoWW's harts in the logic (§3). -/
theorem coWW_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coWW.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coWW.img M h (ΨR Prog.Lit.coWW.txt (RCoWW h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hart_SS Prog.Lit.coWW_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide) (by decide)
  | n + 1, hlt, _ => exact absurd hlt (by show ¬ n + 1 < 1; omega)

end wp

/-- **ROW 22, CoWW: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoWW`, `exists (not (x=2))`):
over every valid run of machine v2 over the Sail emission of `Prog.Lit.coWW`, once hart 0 made both its stores, `x`
is 2 finally (COH: the second store is above the coherence floor the first raised, so it is the last write); and no
hart havocs (`NoErrF`, the cover).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no
devices/CMOs. -/
theorem sail_coWW : SailForbidden Prog.Lit.coWW O_coWW := by
  refine ⟨fun d0 M run hv hO => ?_, coWW_noErrF⟩
  obtain ⟨hd, hne⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv Prog.Lit.coWW.text
    (fun h τ => RCoWW h (memEvS τ)) (fun h => match h with | 0 => trivial | _ + 1 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coWW_wrV h _ hq)) (fun h s hs _ => coWW_wp M h s hs)
  have hQf := qfull (R := RCoWW) hQ
  have hout : ∀ h, 1 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩; exact hQf (k + 1)
  obtain ⟨e0, e1, hev, -, ⟨⟨t1, -, rfl⟩, -⟩⟩ := q2_full (hQf 0) ((doneL_trace 2 _).1 hd)
  have hin1 : (LStore false false xI (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 7), some t1) ∈
      memEvS (run.trace 0) := by rw [hev]; simp
  obtain ⟨m, hm, hpa, hdat⟩ := st_msg hwf hin1
  apply hne
  have hval := memVal_last (img := Prog.Lit.coWW.img) (a := locX) hm hpa (fun k m' hk hm' i _ => by
    exfalso
    obtain ⟨h, hh, e, he, het, _⟩ := writer_cases hpart hwf 1 hout hm'
    match h, hh with
    | 0, _ =>
      have := PF.qWW_ts_le (hQf 0) (by decide) hin1 he het
      omega)
  rw [hdat, stBytes_length] at hval
  rw [hval]
  decide

/-! ## 6. CoWR0 -/

/-- **`O_coWR0`** (plan §1.7, FULL condition, RefTests.lean:213-214; repo `CO/CoWR0`,
`exists (not (0:x7=1 /\ x=1))`): hart 0 made both its memory accesses, and not (its load returned 1 and `x` is 1
finally). -/
def O_coWR0 (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ ¬(obsL (T 0) 0 = some 1 ∧ memVal B locX 4 = 1)

/-- CoWR0's invariants: hart 0 `sw x5,0(x6); lw x7,0(x6)` (`x5 = 1`). -/
def RCoWR0 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWR M xI xI 4 (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5) dX
  | _ => PF.q0

theorem coWR0_wrV (M : List PMsg) : ∀ h τ, RCoWR0 M h τ → WrV 4 (· = 1) τ
  | 0, _, hq => qWR_wrV hq rfl (by decide)
  | _ + 1, _, hq => q0_wrV hq

/-- `Prog.NoErrF coWR0` (the cover, §2). -/
theorem coWR0_noErrF : NoErrF Prog.Lit.coWR0 :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coWR0_wf
    (fun h hh => match h, hh with
      | 0, _ => coI2 (.st _ _ (by decide)) (.ld _ _ (by decide) (fun _ _ => rfl))
      | n + 1, hh => absurd hh (by show ¬ n + 1 < 1; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | n + 1, hh => absurd hh (by show ¬ n + 1 < 1; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoWR0's hart in the logic (§3). -/
theorem coWR0_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coWR0.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coWR0.img M h (ΨR Prog.Lit.coWR0.txt (RCoWR0 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_SL Prog.Lit.coWR0_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide)
  | n + 1, hlt, _ => exact absurd hlt (by show ¬ n + 1 < 1; omega)

end wp

/-- **ROW 22, CoWR0: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoWR0`,
`exists (not (0:x7=1 /\ x=1))`): over every valid run of machine v2 over the Sail emission of `Prog.Lit.coWR0`, once
hart 0 made both its accesses, its load returned 1 (the value domain of `x` is {0, 1}, and 0 would be the image's,
co-before the hart's own po-earlier store: the coherence floor after the store) and `x` is 1 finally (the store is
the only write); and no hart havocs (`NoErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size
(NA-6), no devices/CMOs. -/
theorem sail_coWR0 : SailForbidden Prog.Lit.coWR0 O_coWR0 := by
  refine ⟨fun d0 M run hv hO => ?_, coWR0_noErrF⟩
  obtain ⟨hd, hno⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Prog.Lit.coWR0.text (fun h τ => RCoWR0 M h (memEvS τ)) (fun h => match h with | 0 => trivial | _ + 1 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coWR0_wrV M h _ hq)) (fun h s hs _ => coWR0_wp M h s hs)
  have hQf := qfull (R := RCoWR0 M) hQ
  have hW : ∀ h, WrV 4 (· = 1) (memEvS (run.trace h)) := fun h => coWR0_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have hout : ∀ h, 1 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩; exact hQf (k + 1)
  obtain ⟨e0, e1, hev, ⟨t0, ht0, rfl⟩, ⟨ltvs, rfl, hl⟩, hord⟩ := q2_full (hQf 0) ((doneL_trace 2 _).1 hd)
  have hin0 : (LStore false false xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5), some t0) ∈
      memEvS (run.trace 0) := by rw [hev]; simp
  have hin1 : (LLoad false false xI ltvs dX, none) ∈ memEvS (run.trace 0) := by rw [hev]; simp
  obtain ⟨m, hm, hpa, hdat⟩ := st_msg hwf hin0
  -- the load read 1: the domain is {0, 1}, and 0 is the image's, which the store's write hides
  have hob : PF.obsOf ltvs = 1 := by
    rcases ld_dom hwf hin1 hl (by decide) (locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)) with h0 | h1
    · exfalso
      obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
      have hs := src_zero hpart hwf hW (fun v hv => by omega) (by decide)
        (PF.kit_read0 hwf (mem_of_memEvS hin1) rfl) (by have := PF.obsOf_b0 h0; simpa using this)
      subst hs
      exact hord hnc (show writesIn M xI 0 t0 from
        PF.writesIn_of (k := t0 - 1) hm (msg_cov hpa hdat (by decide) (by decide)) (by omega) (by omega))
    · exact h1
  apply hno
  refine ⟨by rw [obsL_mem, hev]; simp [PF.loadsOf, PF.loadLikeTvs, hob], ?_⟩
  -- `x` is 1 finally: the store is the only write
  have hval := memVal_last (img := Prog.Lit.coWR0.img) (a := locX) hm hpa (fun k m' hk hm' i _ => by
    exfalso
    obtain ⟨h, hh, e, he, het, _⟩ := writer_cases hpart hwf 1 hout hm'
    match h, hh with
    | 0, _ =>
      have := PF.qWR_st_uniq (hQf 0) he het hin0 rfl
      omega)
  rw [hdat, stBytes_length] at hval
  rw [hval]
  decide

/-! ## 7. CoRW1 -/

/-- **`O_coRW1`** (plan §1.7, FULL condition, RefTests.lean:220-221; repo `CO/CoRW1`,
`exists (not (0:x5=0 /\ x=1))`): hart 0 made both its memory accesses, and not (its load returned 0 and `x` is 1
finally). -/
def O_coRW1 (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 2 (T 0) ∧ ¬(obsL (T 0) 0 = some 0 ∧ memVal B locX 4 = 1)

/-- CoRW1's invariants: hart 0 `lw x5,0(x6); sw x7,0(x6)` (`x7 = 1`). -/
def RCoRW1 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qLW M xI xI 4 (stBytes 4 (BitVec.ofNat 64 1)) dX dX (dR 7)
  | _ => PF.q0

theorem coRW1_wrV (M : List PMsg) : ∀ h τ, RCoRW1 M h τ → WrV 4 (· = 1) τ
  | 0, _, hq => qLW_wrV hq rfl (by decide)
  | _ + 1, _, hq => q0_wrV hq

/-- `Prog.NoErrF coRW1` (the cover, §2). -/
theorem coRW1_noErrF : NoErrF Prog.Lit.coRW1 :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coRW1_wf
    (fun h hh => match h, hh with
      | 0, _ => coI2 (.ld _ _ (by decide) (fun _ _ => rfl)) (.st _ _ (by decide))
      | n + 1, hh => absurd hh (by show ¬ n + 1 < 1; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | n + 1, hh => absurd hh (by show ¬ n + 1 < 1; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoRW1's hart in the logic (§3). -/
theorem coRW1_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coRW1.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coRW1.img M h (ΨR Prog.Lit.coRW1.txt (RCoRW1 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hart_LS Prog.Lit.coRW1_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
      (by decide)
  | n + 1, hlt, _ => exact absurd hlt (by show ¬ n + 1 < 1; omega)

end wp

/-- **ROW 22, CoRW1: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoRW1`,
`exists (not (0:x5=0 /\ x=1))`): over every valid run of machine v2 over the Sail emission of `Prog.Lit.coRW1`, once
hart 0 made both its accesses, its load returned 0 (the value domain of `x` is {0, 1}, and 1 would be its own
po-later store, which COH puts above the load's source) and `x` is 1 finally (the store is the only write); and no
hart havocs (`NoErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_coRW1 : SailForbidden Prog.Lit.coRW1 O_coRW1 := by
  refine ⟨fun d0 M run hv hO => ?_, coRW1_noErrF⟩
  obtain ⟨hd, hno⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Prog.Lit.coRW1.text (fun h τ => RCoRW1 M h (memEvS τ)) (fun h => match h with | 0 => trivial | _ + 1 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRW1_wrV M h _ hq)) (fun h s hs _ => coRW1_wp M h s hs)
  have hQf := qfull (R := RCoRW1 M) hQ
  have hW : ∀ h, WrV 4 (· = 1) (memEvS (run.trace h)) := fun h => coRW1_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg xI = some 0 := by rw [PF.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 1 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩; exact hQf (k + 1)
  obtain ⟨e0, e1, hev, ⟨ltvs, rfl, hl⟩, ⟨t, ht, rfl⟩, hord⟩ := q2_full (hQf 0) ((doneL_trace 2 _).1 hd)
  have hin0 : (LLoad false false xI ltvs dX, none) ∈ memEvS (run.trace 0) := by rw [hev]; simp
  have hin1 : (LStore false false xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 7), some t) ∈
      memEvS (run.trace 0) := by rw [hev]; simp
  obtain ⟨m, hm, hpa, hdat⟩ := st_msg hwf hin1
  -- the load read 0: the domain is {0, 1}, and 1 is the hart's own store, above the load's source (COH)
  have hob : PF.obsOf ltvs = 0 := by
    rcases ld_dom hwf hin0 hl (by decide) (locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)) with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
      have hb : b.toNat = 1 := by have := PF.obsOf_b0 h1; simpa using this
      obtain ⟨k, -, rfl, -, -, h, e, he, het, -⟩ := src_entry hpart hwf hW (by decide) himg
        (PF.kit_read0 hwf (mem_of_memEvS hin0) rfl) (fun h0 => by rw [h0] at hb; cases hb)
      match h with
      | 0 =>
        rw [hev] at he
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl
        · cases het
        · cases het
          exact Nat.lt_irrefl _ (hord hnc)
      | n + 1 => rw [hout (n + 1) (by omega)] at he; cases he
  apply hno
  refine ⟨by rw [obsL_mem, hev]; simp [PF.loadsOf, PF.loadLikeTvs, hob], ?_⟩
  -- `x` is 1 finally: the store is the only write
  have hval := memVal_last (img := Prog.Lit.coRW1.img) (a := locX) hm hpa (fun k m' hk hm' i _ => by
    exfalso
    obtain ⟨h, hh, e, he, het, _⟩ := writer_cases hpart hwf 1 hout hm'
    match h, hh with
    | 0, _ =>
      rw [hev] at he
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
      rcases he with rfl | rfl
      · cases het
      · cases het; omega)
  rw [hdat, stBytes_length] at hval
  rw [hval]
  decide

/-! ## 8. CoWR (HAND, doublewords) -/

/-- **`O_coWR`** (plan §1.7; RefTests `coWR`, repo `HAND/CoWR` `~exists (x=1 /\ 0:x7=2)`, doublewords): `x` (8 bytes)
is 1 finally and hart 0's load returned 2. -/
def O_coWR (T : Nat → List PLabel) (B : Nat → Nat) : Prop := memVal B locX 8 = 1 ∧ obsL (T 0) 0 = some 2

/-- CoWR's invariants: hart 0 `sd x5,0(x6); ld x7,0(x6)` (`x5 = 1`), hart 1 `sd x5,0(x6)` (`x5 = 2`). -/
def RCoWR (M : List PMsg) : Nat → Trace → Prop
  | 0 => qWR M xI xI 8 (stBytes 8 (BitVec.ofNat 64 1)) dX (dR 5) dX
  | 1 => qS xI (stBytes 8 (BitVec.ofNat 64 2)) dX (dR 5)
  | _ => PF.q0

theorem coWR_wrV (M : List PMsg) : ∀ h τ, RCoWR M h τ → WrV 8 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qWR_wrV hq (.inl rfl) (by decide)
  | 1, _, hq => qS_wrV hq (.inr rfl) (by decide)
  | _ + 2, _, hq => q0_wrV hq

/-- `Prog.NoErrF coWR` (the cover, §2). -/
theorem coWR_noErrF : NoErrF Prog.Lit.coWR :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coWR_wf
    (fun h hh => match h, hh with
      | 0, _ => coI2 (.st _ _ (by decide)) (.ld _ _ (by decide) (fun _ _ => rfl))
      | 1, _ => coI1 (.st _ _ (by decide))
      | n + 2, hh => absurd hh (by show ¬ n + 2 < 2; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | 1, _ => by decide
      | n + 2, hh => absurd hh (by show ¬ n + 2 < 2; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoWR's harts in the logic (§3). -/
theorem coWR_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coWR.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coWR.img M h (ΨR Prog.Lit.coWR.txt (RCoWR M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_SL Prog.Lit.coWR_wf (by decide) (.inr rfl) rfl hc (by decide) (by decide)
  | 1, _, hc => exact hart_S Prog.Lit.coWR_wf (by decide) (.inr rfl) rfl hc (by decide) (by decide)
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end wp

/-- **ROW 22, CoWR: FORBIDDEN END TO END ON SAIL** (repo `HAND/CoWR`, `~exists (x=1 /\ 0:x7=2)`, doublewords): over
every valid run of machine v2 over the Sail emission of `Prog.Lit.coWR`, not (`x` is 1 finally and hart 0's load
returned hart 1's 2): the load reads above its own po-earlier store (the coherence floor after the store), so hart 1's
store is co-after hart 0's, and the last write is 2; and no hart havocs (`NoErrF`).  Scope (decisions Q2): no
FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_coWR : SailForbidden Prog.Lit.coWR O_coWR := by
  refine ⟨fun d0 M run hv hO => ?_, coWR_noErrF⟩
  obtain ⟨hfin, ho⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Prog.Lit.coWR.text (fun h τ => RCoWR M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coWR_wrV M h _ hq)) (fun h s hs _ => coWR_wp M h s hs)
  have hQf := qfull (R := RCoWR M) hQ
  have hW : ∀ h, WrV 8 (fun v => v = 1 ∨ v = 2) (memEvS (run.trace h)) := fun h => coWR_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg xI = some 0 := by rw [PF.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQf (k + 2)
  -- hart 0's store at `t0`, its load's source `s1` (a 2), and no write to `x` in `(s1, t0]`
  obtain ⟨s1, b1, t0, hr1, hb1, ht0, hin0, hord⟩ := qWR_out hwf (by decide) (hQf 0)
    (show run.obsLoad 0 0 = some 2 by rw [Prog.obsLoad_obsL]; exact ho)
  have hb2 : b1.toNat = 2 := by omega
  obtain ⟨k1, msg1, rfl, hm1, -, h1, a1, w1, hin1⟩ := src_st hpart hwf hW (by decide) himg hr1
    (fun h0 => by subst h0; simp at hb2)
  rw [hb2] at hin1
  have hk1 : k1 + 1 ≠ t0 := ts_ne hwf (by decide) (by decide) (by decide) (by decide) hin1 hin0
  -- the final value 1 is the top store's: hart 0's, so `t0 = |M|`
  obtain ⟨m0, hm0, hpa0, hd0⟩ := st_msg hwf hin0
  have hM : 0 < M.length := by have := (List.getElem?_eq_some_iff.1 hm0).1; omega
  obtain ⟨v, -, hv8, hval, hf, af, wf, hinf⟩ := final_x rfl hv hpart hwf hW (by decide) (by decide) hM
  have hv1 : v = 1 := hval.symm.trans hfin
  subst hv1
  have htop : M.length = t0 := by
    match hf, hinf with
    | 0, hinf => exact PF.qWR_st_uniq (hQf 0) hinf rfl hin0 rfl
    | 1, hinf =>
      exact absurd (st_val (by decide) (by decide) (by decide) (Prod.mk.inj (PF.qS_writer (hQf 1) hinf rfl)).1)
        (by decide)
    | k + 2, hinf => rw [hout (k + 2) (by omega)] at hinf; cases hinf
  have hk1M := (List.getElem?_eq_some_iff.1 hm1).1
  exact hord hnc (PF.writesIn_of (k := t0 - 1) hm0 (msg_cov hpa0 hd0 (by decide) (by decide)) (by omega)
    (by omega))

/-! ## 9. CoRW2 -/

/-- **`O_coRW2`** (plan §1.7, FULL condition, RefTests.lean:223-225; repo `CO/CoRW2`): both harts made all their
memory accesses, and not ((hart 1's load returned 0 and `x` is 2 or 1 finally) or (it returned 1 and `x` is 2)). -/
def O_coRW2 (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 1 (T 0) ∧ doneL 2 (T 1) ∧
    ¬((obsL (T 1) 0 = some 0 ∧ (memVal B locX 4 = 2 ∨ memVal B locX 4 = 1)) ∨
      (obsL (T 1) 0 = some 1 ∧ memVal B locX 4 = 2))

/-- CoRW2's invariants: hart 0 `sw x5,0(x6)` (`x5 = 1`), hart 1 `lw x5,0(x6); sw x7,0(x6)` (`x7 = 2`). -/
def RCoRW2 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5)
  | 1 => qLW M xI xI 4 (stBytes 4 (BitVec.ofNat 64 2)) dX dX (dR 7)
  | _ => PF.q0

theorem coRW2_wrV (M : List PMsg) : ∀ h τ, RCoRW2 M h τ → WrV 4 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qS_wrV hq (.inl rfl) (by decide)
  | 1, _, hq => qLW_wrV hq (.inr rfl) (by decide)
  | _ + 2, _, hq => q0_wrV hq

/-- `Prog.NoErrF coRW2` (the cover, §2). -/
theorem coRW2_noErrF : NoErrF Prog.Lit.coRW2 :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coRW2_wf
    (fun h hh => match h, hh with
      | 0, _ => coI1 (.st _ _ (by decide))
      | 1, _ => coI2 (.ld _ _ (by decide) (fun _ _ => rfl)) (.st _ _ (by decide))
      | n + 2, hh => absurd hh (by show ¬ n + 2 < 2; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | 1, _ => by decide
      | n + 2, hh => absurd hh (by show ¬ n + 2 < 2; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoRW2's harts in the logic (§3). -/
theorem coRW2_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coRW2.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coRW2.img M h (ΨR Prog.Lit.coRW2.txt (RCoRW2 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_S Prog.Lit.coRW2_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide)
  | 1, _, hc =>
    exact hart_LS Prog.Lit.coRW2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
      (by decide)
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end wp

/-- **ROW 22, CoRW2: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoRW2`): over every valid run
of machine v2 over the Sail emission of `Prog.Lit.coRW2`, once both harts made all their accesses, hart 1's load
returned 0 (and `x` is 1 or 2 finally: some store is last) or 1 (and then `x` is 2: hart 1's store is above the source
it read, hart 0's store, by COH) — never 2 (its own po-later store, above its source); and no hart havocs
(`NoErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_coRW2 : SailForbidden Prog.Lit.coRW2 O_coRW2 := by
  refine ⟨fun d0 M run hv hO => ?_, coRW2_noErrF⟩
  obtain ⟨hd0, hd1, hno⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Prog.Lit.coRW2.text (fun h τ => RCoRW2 M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRW2_wrV M h _ hq)) (fun h s hs _ => coRW2_wp M h s hs)
  have hQf := qfull (R := RCoRW2 M) hQ
  have hW : ∀ h, WrV 4 (fun v => v = 1 ∨ v = 2) (memEvS (run.trace h)) := fun h => coRW2_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg xI = some 0 := by rw [PF.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 2 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩; exact hQf (k + 2)
  obtain ⟨e0, hev0, ⟨ta, hta, rfl⟩⟩ := PF.q1_full (hQf 0) ((doneL_trace 1 _).1 hd0)
  obtain ⟨e1, e2, hev1, ⟨ltvs, rfl, hl⟩, ⟨tb, htb, rfl⟩, hord⟩ := q2_full (hQf 1) ((doneL_trace 2 _).1 hd1)
  have hinA : (LStore false false xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5), some ta) ∈
      memEvS (run.trace 0) := by rw [hev0]; simp
  have hinL : (LLoad false false xI ltvs dX, none) ∈ memEvS (run.trace 1) := by rw [hev1]; simp
  have hinB : (LStore false false xI (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 7), some tb) ∈
      memEvS (run.trace 1) := by rw [hev1]; simp
  -- a fulfilled entry of hart 1 is its store
  have h1st : ∀ {v t : Nat} {a s : List Dsrc}, v < 256 →
      (LStore false false xI (stBytes 4 (BitVec.ofNat 64 v)) a s, some t) ∈ memEvS (run.trace 1) → v = 2 ∧ t = tb := by
    intro v t a s hv8 hin
    rw [hev1] at hin
    rcases List.mem_cons.1 hin with h' | h'
    · cases h'
    · rw [List.mem_singleton] at h'
      obtain ⟨hl', ht'⟩ := Prod.mk.inj h'
      exact ⟨st_val (by decide) hv8 (by decide) hl', Option.some.inj ht'⟩
  have hobs : obsL ((run.trace 1).map (·.1)) 0 = some (PF.obsOf ltvs) := by
    rw [obsL_mem, hev1]; simp [PF.loadsOf, PF.loadLikeTvs]
  -- the final value is the top store's, one of the two
  obtain ⟨m0, hm0, -⟩ := st_msg hwf hinA
  have hM : 0 < M.length := by have := (List.getElem?_eq_some_iff.1 hm0).1; omega
  obtain ⟨v, hV, hv8, hval, hf, af, wf, hinf⟩ := final_x rfl hv hpart hwf hW (by decide) (by decide) hM
  apply hno
  rcases ld_dom hwf hinL hl (by decide) (locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)) with h0 | h1 | h2
  · -- the load read the image's 0: `x` is the last store's 1 or 2
    refine .inl ⟨hobs.trans (congrArg some h0), ?_⟩
    rcases hV with rfl | rfl
    · exact .inr hval
    · exact .inl hval
  · -- the load read hart 0's 1, below hart 1's store (COH), which is therefore the last
    obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
    have hb : b.toNat = 1 := by have := PF.obsOf_b0 h1; simpa using this
    obtain ⟨k, -, rfl, -, -, h, a', w', hins⟩ := src_st hpart hwf hW (by decide) himg
      (PF.kit_read0 hwf (mem_of_memEvS hinL) rfl) (fun h0 => by subst h0; simp at hb)
    rw [hb] at hins
    have hka : k + 1 = ta := by
      match h, hins with
      | 0, hins => exact PF.qS_uniq (hQf 0) hins rfl hinA rfl
      | 1, hins => exact absurd (h1st (by decide) hins).1 (by decide)
      | j + 2, hins => rw [hout (j + 2) (by omega)] at hins; cases hins
    have hlt : k + 1 < tb := hord hnc
    obtain ⟨mb, hmb, -⟩ := st_msg hwf hinB
    have hbM := (List.getElem?_eq_some_iff.1 hmb).1
    refine .inr ⟨hobs.trans (congrArg some h1), ?_⟩
    rw [hval]
    match hf, hinf with
    | 0, hinf => have := PF.qS_uniq (hQf 0) hinf rfl hinA rfl; omega
    | 1, hinf => exact (h1st hv8 hinf).1
    | j + 2, hinf => rw [hout (j + 2) (by omega)] at hinf; cases hinf
  · -- the load cannot read its own po-later store's 2 (COH)
    exfalso
    obtain ⟨⟨s, b⟩, r, rfl⟩ := tvs_cons' hl (.inl rfl)
    have hb : b.toNat = 2 := by have := PF.obsOf_b0 h2; simpa using this
    obtain ⟨k, -, rfl, -, -, h, a', w', hins⟩ := src_st hpart hwf hW (by decide) himg
      (PF.kit_read0 hwf (mem_of_memEvS hinL) rfl) (fun h0 => by subst h0; simp at hb)
    rw [hb] at hins
    match h, hins with
    | 0, hins =>
      exact absurd (st_val (by decide) (by decide) (by decide) (Prod.mk.inj (PF.qS_writer (hQf 0) hins rfl)).1)
        (by decide)
    | 1, hins =>
      have := (h1st (by decide) hins).2
      subst this
      exact Nat.lt_irrefl _ (hord hnc)
    | j + 2, hins => rw [hout (j + 2) (by omega)] at hins; cases hins

/-! ## 10. CoRR -/

/-- **`O_coRR`** (plan §1.7, FULL condition, RefTests.lean:227-229; repo `CO/CoRR`): both harts made all their
memory accesses, and not (`x` is 1 finally and hart 1's loads returned (0, 0), (0, 1) or (1, 1)). -/
def O_coRR (T : Nat → List PLabel) (B : Nat → Nat) : Prop :=
  doneL 1 (T 0) ∧ doneL 2 (T 1) ∧
    ¬(memVal B locX 4 = 1 ∧ ((obsL (T 1) 0 = some 0 ∧ (obsL (T 1) 1 = some 0 ∨ obsL (T 1) 1 = some 1)) ∨
      (obsL (T 1) 0 = some 1 ∧ obsL (T 1) 1 = some 1)))

/-- CoRR's invariants: hart 0 `sw x5,0(x6)` (`x5 = 1`), hart 1 `lw x5,0(x6); lw x7,0(x6)`. -/
def RCoRR (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5)
  | 1 => qRR M xI xI 4 dX dX
  | _ => PF.q0

theorem coRR_wrV (M : List PMsg) : ∀ h τ, RCoRR M h τ → WrV 4 (· = 1) τ
  | 0, _, hq => qS_wrV hq rfl (by decide)
  | 1, _, hq => qRR_wrV hq
  | _ + 2, _, hq => q0_wrV hq

/-- `Prog.NoErrF coRR` (the cover, §2). -/
theorem coRR_noErrF : NoErrF Prog.Lit.coRR :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coRR_wf
    (fun h hh => match h, hh with
      | 0, _ => coI1 (.st _ _ (by decide))
      | 1, _ => coI2 (.ld _ _ (by decide) (fun _ _ => rfl)) (.ld _ _ (by decide) (fun _ _ => rfl))
      | n + 2, hh => absurd hh (by show ¬ n + 2 < 2; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | 1, _ => by decide
      | n + 2, hh => absurd hh (by show ¬ n + 2 < 2; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoRR's harts in the logic (§3). -/
theorem coRR_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coRR.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coRR.img M h (ΨR Prog.Lit.coRR.txt (RCoRR M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc => exact hart_S Prog.Lit.coRR_wf (by decide) (.inl rfl) rfl hc (by decide) (by decide)
  | 1, _, hc => exact hart_LL Prog.Lit.coRR_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl)
  | n + 2, hlt, _ => exact absurd hlt (by show ¬ n + 2 < 2; omega)

end wp

/-- **ROW 22, CoRR: FORBIDDEN END TO END ON SAIL, with its FULL condition** (repo `CO/CoRR`): over every valid run of
machine v2 over the Sail emission of `Prog.Lit.coRR`, once both harts made all their accesses, `x` is 1 finally (the
only store) and hart 1's two loads returned (0, 0), (0, 1) or (1, 1) (the value domain of `x` is {0, 1}, and (1, 0)
would read the image's 0 after hart 0's store: the coherence floor the first load raised); and no hart havocs
(`NoErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only, single-size (NA-6), no devices/CMOs. -/
theorem sail_coRR : SailForbidden Prog.Lit.coRR O_coRR := by
  refine ⟨fun d0 M run hv hO => ?_, coRR_noErrF⟩
  obtain ⟨hd0, hd1, hno⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Prog.Lit.coRR.text (fun h τ => RCoRR M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | _ + 2 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRR_wrV M h _ hq)) (fun h s hs _ => coRR_wp M h s hs)
  have hQf := qfull (R := RCoRR M) hQ
  have hW : ∀ h, WrV 4 (· = 1) (memEvS (run.trace h)) := fun h => coRR_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg xI = some 0 := by rw [PF.validRun_img hv.1]; exact img_x0 rfl
  obtain ⟨e0, hev0, ⟨ta, hta, rfl⟩⟩ := PF.q1_full (hQf 0) ((doneL_trace 1 _).1 hd0)
  obtain ⟨e1, e2, hev1, ⟨l0, rfl, hl0⟩, ⟨l1, rfl, hl1⟩, hord⟩ := q2_full (hQf 1) ((doneL_trace 2 _).1 hd1)
  have hinA : (LStore false false xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5), some ta) ∈
      memEvS (run.trace 0) := by rw [hev0]; simp
  have hin0 : (LLoad false false xI l0 dX, none) ∈ memEvS (run.trace 1) := by rw [hev1]; simp
  have hin1 : (LLoad false false xI l1 dX, none) ∈ memEvS (run.trace 1) := by rw [hev1]; simp
  have hob0 : obsL ((run.trace 1).map (·.1)) 0 = some (PF.obsOf l0) := by
    rw [obsL_mem, hev1]; simp [PF.loadsOf, PF.loadLikeTvs]
  have hob1 : obsL ((run.trace 1).map (·.1)) 1 = some (PF.obsOf l1) := by
    rw [obsL_mem, hev1]; simp [PF.loadsOf, PF.loadLikeTvs]
  -- `x` is 1 finally (the only store)
  obtain ⟨m0, hm0, -⟩ := st_msg hwf hinA
  have hM : 0 < M.length := by have := (List.getElem?_eq_some_iff.1 hm0).1; omega
  obtain ⟨v, hV, -, hval, -⟩ := final_x rfl hv hpart hwf hW (by decide) (by decide) hM
  apply hno
  refine ⟨hval.trans hV, ?_⟩
  have hD := locDom_wrV rfl hv hpart hwf hW (by decide) (by decide)
  rcases ld_dom hwf hin0 hl0 (by decide) hD with a0 | a1 <;>
    rcases ld_dom hwf hin1 hl1 (by decide) hD with b0 | b1
  · exact .inl ⟨hob0.trans (congrArg some a0), .inl (hob1.trans (congrArg some b0))⟩
  · exact .inl ⟨hob0.trans (congrArg some a0), .inr (hob1.trans (congrArg some b1))⟩
  · -- (1, 0): the second load read the image's 0, below the first's source (hart 0's store)
    exfalso
    obtain ⟨⟨s0, c0⟩, r0, rfl⟩ := tvs_cons' hl0 (.inl rfl)
    obtain ⟨⟨s1, c1⟩, r1, rfl⟩ := tvs_cons' hl1 (.inl rfl)
    have hc0 : c0.toNat = 1 := by have := PF.obsOf_b0 a1; simpa using this
    have hc1 : c1.toNat = 0 := by have := PF.obsOf_b0 b0; simpa using this
    obtain ⟨k, msg, rfl, hm, hcov, -⟩ := src_st hpart hwf hW (by decide) himg
      (PF.kit_read0 hwf (mem_of_memEvS hin0) rfl) (fun h0 => by subst h0; simp at hc0)
    have hs1 := src_zero hpart hwf hW (fun v hv => by omega) (by decide)
      (PF.kit_read0 hwf (mem_of_memEvS hin1) rfl) hc1
    subst hs1
    exact hord hnc (show writesIn M xI 0 (k + 1) from PF.writesIn_of hm hcov (by omega) (by omega))
  · exact .inr ⟨hob0.trans (congrArg some a1), hob1.trans (congrArg some b1)⟩

/-! ## 11. CoRR2 (SLR §2.3, four harts) -/

/-- **`O_coRR2`** (plan §1.7; RefTests `coRR2`, SLR §2.3): with `x := 1 ‖ x := 2`, reader 2 sees 1 then 2 and reader
3 sees 2 then 1. -/
def O_coRR2 (T : Nat → List PLabel) (_B : Nat → Nat) : Prop :=
  obsL (T 2) 0 = some 1 ∧ obsL (T 2) 1 = some 2 ∧ obsL (T 3) 0 = some 2 ∧ obsL (T 3) 1 = some 1

/-- CoRR2's invariants: harts 0, 1 `li x5,v; sw x5,0(x6)` (`v = 1, 2`), harts 2, 3 `lw x10,0(x6); lw x11,0(x6)`. -/
def RCoRR2 (M : List PMsg) : Nat → Trace → Prop
  | 0 => qS xI (stBytes 4 (BitVec.ofNat 64 1)) dX (dR 5)
  | 1 => qS xI (stBytes 4 (BitVec.ofNat 64 2)) dX (dR 5)
  | 2 => qRR M xI xI 4 dX dX
  | 3 => qRR M xI xI 4 dX dX
  | _ => PF.q0

theorem coRR2_wrV (M : List PMsg) : ∀ h τ, RCoRR2 M h τ → WrV 4 (fun v => v = 1 ∨ v = 2) τ
  | 0, _, hq => qS_wrV hq (.inl rfl) (by decide)
  | 1, _, hq => qS_wrV hq (.inr rfl) (by decide)
  | 2, _, hq => qRR_wrV hq
  | 3, _, hq => qRR_wrV hq
  | _ + 4, _, hq => q0_wrV hq

/-- `Prog.NoErrF coRR2` (the cover, §2). -/
theorem coRR2_noErrF : NoErrF Prog.Lit.coRR2 :=
  noErrF_of_P (noErrFP_co _ Prog.Lit.coRR2_wf
    (fun h hh => match h, hh with
      | 0, _ => coI2 (.li _ _ (fun _ _ => rfl)) (.st _ _ (by decide))
      | 1, _ => coI2 (.li _ _ (fun _ _ => rfl)) (.st _ _ (by decide))
      | 2, _ => coI2 (.ld _ _ (by decide) (fun _ _ => rfl)) (.ld _ _ (by decide) (fun _ _ => rfl))
      | 3, _ => coI2 (.ld _ _ (by decide) (fun _ _ => rfl)) (.ld _ _ (by decide) (fun _ _ => rfl))
      | n + 4, hh => absurd hh (by show ¬ n + 4 < 4; omega))
    (fun h hh => match h, hh with
      | 0, _ => by decide
      | 1, _ => by decide
      | 2, _ => by decide
      | 3, _ => by decide
      | n + 4, hh => absurd hh (by show ¬ n + 4 < 4; omega)))

section wp

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]

/-- CoRR2's harts in the logic (§3). -/
theorem coRR2_wp (M : List PMsg) (h : Nat) (s : HState) (hs : Prog.Lit.coRR2.start[h]? = some s) :
    ⊢@{IProp GF} wp Prog.Lit.coRR2.img M h (ΨR Prog.Lit.coRR2.txt (RCoRR2 M h)) s := by
  obtain ⟨hlt, c, hc, rfl⟩ := start_get hs
  match h, hlt, hc with
  | 0, _, hc =>
    exact hart_LiS Prog.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ => rfl)
  | 1, _, hc =>
    exact hart_LiS Prog.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl) (fun _ => rfl)
  | 2, _, hc => exact hart_LL Prog.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl)
  | 3, _, hc => exact hart_LL Prog.Lit.coRR2_wf (by decide) (.inl rfl) rfl hc (by decide) (fun _ _ => rfl)
  | n + 4, hlt, _ => exact absurd hlt (by show ¬ n + 4 < 4; omega)

end wp

/-- **ROW 22, CoRR2: FORBIDDEN END TO END ON SAIL** (SLR §2.3, four harts; RefTests `coRR2`): over every valid run
of machine v2 over the Sail emission of `Prog.Lit.coRR2`, the two readers cannot see the two stores in opposite
orders (each reader's second source is at or above its first: the coherence floor the first load raised; the stores
have one timestamp each); and no hart havocs (`NoErrF`).  Scope (decisions Q2): no FENCE.I, fetch-image-only,
single-size (NA-6), no devices/CMOs. -/
theorem sail_coRR2 : SailForbidden Prog.Lit.coRR2 O_coRR2 := by
  refine ⟨fun d0 M run hv hO => ?_, coRR2_noErrF⟩
  obtain ⟨ha, hb, hc, hd⟩ := hO
  obtain ⟨hQ, hpart, _, hwf, _⟩ := sail_adequacy_textF (hlc := HasLC.hasLC) (GF := sailGF) hv
    Prog.Lit.coRR2.text (fun h τ => RCoRR2 M h (memEvS τ))
    (fun h => match h with | 0 => trivial | 1 => trivial | 2 => trivial | 3 => trivial | _ + 4 => rfl)
    (fun h τ hq => wrOff_wrV (by decide) (coRR2_wrV M h _ hq)) (fun h s hs _ => coRR2_wp M h s hs)
  have hQf := qfull (R := RCoRR2 M) hQ
  have hW : ∀ h, WrV 4 (fun v => v = 1 ∨ v = 2) (memEvS (run.trace h)) := fun h => coRR2_wrV M h _ (hQf h)
  have hnc := noCmo_wrV hv hW
  have himg : run.cfg.pcImg xI = some 0 := by rw [PF.validRun_img hv.1]; exact img_x0 rfl
  have hout : ∀ h, 4 ≤ h → memEvS (run.trace h) = [] := fun h hh => by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩; exact hQf (k + 4)
  -- the store of the value `v ∈ {1, 2}` is hart `v - 1`'s
  have hwho : ∀ {h v t : Nat} {a s : List Dsrc}, (v = 1 ∨ v = 2) →
      (LStore false false xI (stBytes 4 (BitVec.ofNat 64 v)) a s, some t) ∈ memEvS (run.trace h) → h + 1 = v := by
    intro h v t a s hv12 hin
    have hv8 : v < 256 := by omega
    match h, hin with
    | 0, hin =>
      have := st_val (by decide) hv8 (by decide) (Prod.mk.inj (PF.qS_writer (hQf 0) hin rfl)).1; omega
    | 1, hin =>
      have := st_val (by decide) hv8 (by decide) (Prod.mk.inj (PF.qS_writer (hQf 1) hin rfl)).1; omega
    | 2, hin => exact absurd (PF.qRR_nots (hQf 2) hin) (by simp)
    | 3, hin => exact absurd (PF.qRR_nots (hQf 3) hin) (by simp)
    | k + 4, hin => rw [hout (k + 4) (by omega)] at hin; cases hin
  -- the source of a read `v ∈ {1, 2}`: a message writing `x`, the store of hart `v - 1`
  have hsrc : ∀ {s : Nat} {b : BitVec 8} {v : Nat}, memByte run.cfg.pcImg M s xI = some b → b.toNat = v % 256 →
      (v = 1 ∨ v = 2) → ∃ msg, 0 < s ∧ M[s - 1]? = some msg ∧ (msg.byteAt xI).isSome = true ∧
        ∃ a w, (LStore false false xI (stBytes 4 (BitVec.ofNat 64 v)) a w, some s) ∈ memEvS (run.trace (v - 1)) := by
    intro s b v hr hbv hv12
    have hbv' : b.toNat = v := by omega
    obtain ⟨k, msg, rfl, hm, hcov, h, a, w, hin⟩ := src_st hpart hwf hW (by decide) himg hr
      (fun h0 => by subst h0; rcases hv12 with rfl | rfl <;> simp at hbv')
    rw [hbv'] at hin
    have hh := hwho hv12 hin
    obtain rfl : h = v - 1 := by omega
    exact ⟨msg, by omega, by simpa using hm, hcov, a, w, hin⟩
  obtain ⟨s0, s1, b0, b1, hr0, hv0, hr1, hv1, hord2⟩ := qRR_outS hwf (by decide) (hQf 2)
    (show run.obsLoad 2 0 = some 1 by rw [Prog.obsLoad_obsL]; exact ha)
    (show run.obsLoad 2 1 = some 2 by rw [Prog.obsLoad_obsL]; exact hb)
  obtain ⟨s2, s3, b2, b3, hr2, hv2, hr3, hv3, hord3⟩ := qRR_outS hwf (by decide) (hQf 3)
    (show run.obsLoad 3 0 = some 2 by rw [Prog.obsLoad_obsL]; exact hc)
    (show run.obsLoad 3 1 = some 1 by rw [Prog.obsLoad_obsL]; exact hd)
  obtain ⟨m0, hs0, hm0, hc0, a0, w0, hin0⟩ := hsrc hr0 hv0 (.inl rfl)
  obtain ⟨m1, hs1, hm1, hc1, a1, w1, hin1⟩ := hsrc hr1 hv1 (.inr rfl)
  obtain ⟨m2, hs2, hm2, hc2, a2, w2, hin2⟩ := hsrc hr2 hv2 (.inr rfl)
  obtain ⟨m3, hs3, hm3, hc3, a3, w3, hin3⟩ := hsrc hr3 hv3 (.inl rfl)
  have e03 : s0 = s3 := PF.qS_uniq (hQf 0) hin0 rfl hin3 rfl
  have e12 : s1 = s2 := PF.qS_uniq (hQf 1) hin1 rfl hin2 rfl
  have n01 : s0 ≠ s1 := ts_ne hwf (by decide) (by decide) (by decide) (by decide) hin0 hin1
  -- each reader's second source is at or above its first (no write to `x` in between)
  have l01 : s0 ≤ s1 := by
    refine Nat.le_of_not_lt fun hlt => hord2 hnc ?_
    exact PF.writesIn_of (k := s0 - 1) hm0 hc0 (by omega) (by omega)
  have l23 : s2 ≤ s3 := by
    refine Nat.le_of_not_lt fun hlt => hord3 hnc ?_
    exact PF.writesIn_of (k := s2 - 1) hm2 hc2 (by omega) (by omega)
  omega

end Weak.Prom.SailL
