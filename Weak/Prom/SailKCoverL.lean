/-
Weak/Prom: **THE STRAIGHT-LINE PROGRAM COVER** (plan of record rev 2 §1.2 "Program cover", §2 row lanes: each row's
`NoErrF` from a `ProgCover` per hart; decisions Rev 3 delta 3).  Lane D1a.

One generic cover for the litmus harts built from plain loads and stores, ALU instructions, fences, branches and
jumps whose targets are instructions of the hart's code (`j .` included): `covL Pg h G` is the set of instruction
boundaries of hart `h` of `Pg` at an index `k` of its code, PC there, the pins, and every PINNED register of `G`
(the loads' and stores' base registers) holding its value.  `progCover_line` proves it a `ProgCover` at every
reservation predicate `P` from a KERNEL CHECK of the code (`linesOk`: every instruction is in the fragment, its
access is aligned in RAM at the pinned base, no instruction writes a pinned register, every successor index is in
the code), through THE DISPATCH `kstepI_sound` (SailKStepI.lean) one instruction at a time; `noErrF_lines` turns
one check per hart into `Prog.NoErrF`.
* §1 GPR frame: `uxaXget_wrX_ne` (a GPR write leaves every other GPR), over `gprR` (index → register).
* §2 the check: `pinV`, `kaddrB`, `atIdx`, `lineOk`, `linesOk`.
* §3 `covL`, `progCover_line`, `noErrFP_lines`, `noErrF_lines`.
Scope: the Sail-level statements here are about M-mode programs (the boot pins), and `NoErrF` assumes text-faithful
fetches; no FENCE.I, no devices/CMOs, NA-6 and `amoSrcOk` are the SPEC-LEVEL scope (`Ref.InScope`), proved for every
`ref_<row>` program in CplRows.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKCover
import Weak.Prom.SailKStepI
import Weak.Prom.SailLView

namespace Weak.Prom.SailK.LineCov

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.SailK
open LeanRV64D
open Weak (Image paZ)
open Weak.Prom.Prog (SProg enc codeBase file_pc file_gpr file_agree start_get)
open Weak.Prom.SailL (kpreT uxaXget_frame)
open PLabel

/-! ## 1. The GPR frame of a GPR write -/

/-- GPR number `n` (`1`–`31`) as a register (anything else: `x31`). -/
def gprR : Nat → Register
  | 1 => .x1 | 2 => .x2 | 3 => .x3 | 4 => .x4 | 5 => .x5 | 6 => .x6 | 7 => .x7 | 8 => .x8 | 9 => .x9
  | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13 | 14 => .x14 | 15 => .x15 | 16 => .x16 | 17 => .x17
  | 18 => .x18 | 19 => .x19 | 20 => .x20 | 21 => .x21 | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25
  | 26 => .x26 | 27 => .x27 | 28 => .x28 | 29 => .x29 | 30 => .x30 | _ => .x31

/-- The number of a GPR (`0` for any other register). -/
def gprIdx : Register → Nat
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7 | .x8 => 8 | .x9 => 9
  | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17
  | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25
  | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31 | _ => 0

theorem gprIdx_gprR : ∀ n, n < 32 → n ≠ 0 → gprIdx (gprR n) = n := by decide

theorem gprR_mem (n : Nat) : gprR n ∈ uxaGprs := by
  unfold gprR; split <;> decide

/-- A GPR's value depends on its register only. -/
theorem uxaXget_dep (g g' : RegFile) (r : BitVec 5) (h : r.toNat ≠ 0 → g (gprR r.toNat) = g' (gprR r.toNat)) :
    uxaXget g r = uxaXget g' r := by
  rcases uxa_bv5_cases r with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals exact h (by decide)

/-- Pinning GPR `rd` pins nothing but `gprR rd`. -/
theorem uxaXset_none (rd : BitVec 5) (v : BitVec 64) (reg : Register) (h : rd.toNat = 0 ∨ reg ≠ gprR rd.toNat) :
    uxaXset (fun _ => none) rd v reg = none := by
  rcases uxa_bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    have h' : reg ≠ gprR _ := h.resolve_left (by decide)
    simp only [uxaXset]
    exact dif_neg h'

/-- **A GPR write leaves every other GPR.** -/
theorem uxaXget_wrX_ne (f : RegFile) {rd r : BitVec 5} (v : BitVec 64) (hne : rd ≠ r) :
    uxaXget (wrX f rd v) r = uxaXget f r := by
  refine uxaXget_dep _ _ r (fun hr => ?_)
  unfold wrX
  rw [if_pos (gprR_mem _), pf, uxaXset_none]
  · rfl
  · by_cases h0 : rd.toNat = 0
    · exact .inl h0
    · refine .inr fun he => hne (BitVec.eq_of_toNat_eq ?_)
      have e := congrArg gprIdx he
      rw [gprIdx_gprR _ r.isLt hr, gprIdx_gprR _ rd.isLt h0] at e
      exact e.symm

/-! ## 2. The check -/

/-- The value pinned for register `r` (the first entry). -/
def pinV : List (BitVec 5 × BitVec 64) → BitVec 5 → Option (BitVec 64)
  | [], _ => none
  | p :: G, r => if p.1 = r then some p.2 else pinV G r

theorem pinV_mem : ∀ {G : List (BitVec 5 × BitVec 64)} {r : BitVec 5} {v : BitVec 64}, pinV G r = some v →
    (r, v) ∈ G
  | [], _, _, h => by cases h
  | p :: G, r, v, h => by
    unfold pinV at h
    split at h
    · next he => cases h; subst he; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (pinV_mem h)

theorem pinV_none : ∀ {G : List (BitVec 5 × BitVec 64)} {r : BitVec 5}, pinV G r = none → ∀ p ∈ G, p.1 ≠ r
  | [], _, _, _, hp => by cases hp
  | q :: G, r, h, p, hp => by
    unfold pinV at h
    split at h
    · cases h
    · next hne =>
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hne
      · exact pinV_none h p hp

/-- `KAddr`, decided. -/
def kaddrB (a : BitVec 64) (n : Nat) : Bool :=
  a.toNat % n == 0 && decide (0x80000000 ≤ a.toNat) && decide (a.toNat + n ≤ 0x88000000)

theorem kaddr_of {a : BitVec 64} {n : Nat} (h : kaddrB a n = true) : KAddr a n := by
  simp only [kaddrB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The pinned base `rs1` plus `imm` is an aligned RAM access of `n` bytes. -/
def addrB (G : List (BitVec 5 × BitVec 64)) (rs1 : BitVec 5) (imm : BitVec 12) (n : Nat) : Bool :=
  match pinV G rs1 with
  | some v => kaddrB (v + BitVec.signExtend 64 imm) n
  | none => false

/-- The PC of instruction `k` of hart `h`. -/
abbrev pcAt (h k : Nat) : BitVec 64 := BitVec.ofNat 64 (codeBase h + 4 * k)

theorem pcAt_succ (h k : Nat) : pcAt h k + 4 = pcAt h (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]
  omega

/-- `t` is the PC of an instruction index below `n` of hart `h`. -/
def atIdx (h n : Nat) (t : BitVec 64) : Bool :=
  decide (codeBase h ≤ t.toNat) && (t.toNat - codeBase h) % 4 == 0 && decide ((t.toNat - codeBase h) / 4 < n)

theorem atIdx_of {h n : Nat} {t : BitVec 64} (ht : atIdx h n t = true) : ∃ k, k < n ∧ t = pcAt h k := by
  simp only [atIdx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  refine ⟨(t.toNat - codeBase h) / 4, h3, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_ofNat]
  have := t.isLt
  omega

/-- **THE LINE CHECK** of instruction `i` at index `k` of a code of length `n` of hart `h`, with the pinned
registers `G`: in the cover's fragment (plain loads/stores at a pinned base, aligned in RAM; OP-IMM/OP; a fence;
a branch or `jal x0` to an instruction of the code), no pinned register written, every successor an index. -/
def lineOk (G : List (BitVec 5 × BitVec 64)) (h n k : Nat) : instruction → Bool
  | .STORE (imm, .Regidx _, .Regidx rs1, w) =>
      (w == 1 || w == 2 || w == 4 || w == 8) && addrB G rs1 imm w.toNat && decide (k + 1 < n)
  | .LOAD (imm, .Regidx rs1, .Regidx rd, u, w) =>
      (w == 1 || w == 2 || w == 4 || (w == 8 && !u)) && addrB G rs1 imm w.toNat && (pinV G rd).isNone &&
        decide (k + 1 < n)
  | .ITYPE (_, _, .Regidx rd, _) => (pinV G rd).isNone && decide (k + 1 < n)
  | .RTYPE (_, _, .Regidx rd, _) => (pinV G rd).isNone && decide (k + 1 < n)
  | .FENCE (fm, pred, succ, .Regidx rs1, .Regidx rd) =>
      fm == 0 && rs1 == 0 && rd == 0 && (pred != 1#4 || succ != 0#4) && decide (k + 1 < n)
  | .BTYPE (imm, _, _, _) =>
      !(imm.getLsbD 0) && decide (k + 1 < n) && atIdx h n (bTgt (pcAt h k) (imm.extractLsb' 1 12))
  | .JAL (imm, .Regidx rd) => rd == 0 && !(imm.getLsbD 0) && atIdx h n (jTgt (pcAt h k) (imm.extractLsb' 1 20))
  | _ => false

/-- The line check of every instruction of a code from index `k`. -/
def linesOk (G : List (BitVec 5 × BitVec 64)) (h n : Nat) : Nat → List instruction → Bool
  | _, [] => true
  | k, i :: is => lineOk G h n k i && linesOk G h n (k + 1) is

theorem linesOk_get {G : List (BitVec 5 × BitVec 64)} {h n : Nat} :
    ∀ {k : Nat} {l : List instruction}, linesOk G h n k l = true → ∀ {j : Nat} {i : instruction},
      l[j]? = some i → lineOk G h n (k + j) i = true
  | _, [], _, _, _, hj => by cases hj
  | k, i0 :: l, hl, j, i, hj => by
    simp only [linesOk, Bool.and_eq_true] at hl
    cases j with
    | zero => cases hj; exact hl.1
    | succ j =>
      have := linesOk_get hl.2 (j := j) (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-! ## 3. The cover -/

/-- **THE STRAIGHT-LINE COVER** of hart `h` of `Pg`: its boundaries at an index `k` of its code, the PC there, the
pins, every pinned register of `G` holding its value. -/
def covL (Pg : SProg) (h : Nat) (G : List (BitVec 5 × BitVec 64)) (s : HState) : Prop :=
  ∃ (c : CPU) (k : Nat) (f : RegFile) (ix : Ix) (mt : Bool), c.val = h ∧ s = ⟨c, .pure (), f, none, ix⟩ ∧
    bndClean ix ∧ k < (Pg.code h).length ∧ f .PC = pcAt h k ∧ agree (mPin mt) f ∧
    ∀ p ∈ G, uxaXget f p.1 = p.2

/-- The pinned registers at the end of an instruction (frame `fC`, which writes at most `rd` unpinned). -/
theorem pins_end {G : List (BitVec 5 × BitVec 64)} {f g fC : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2)
    (hfr : ∀ r, r ∉ cycW → g r = fC r) (hC : ∀ p ∈ G, uxaXget fC p.1 = uxaXget f p.1) :
    ∀ p ∈ G, uxaXget g p.1 = p.2 := fun p hp => by rw [uxaXget_frame hfr, hC p hp, hG p hp]

theorem pins_wrX {G : List (BitVec 5 × BitVec 64)} {f : RegFile} {rd : BitVec 5} (v : BitVec 64)
    (hn : (pinV G rd).isNone = true) : ∀ p ∈ G, uxaXget (wrX f rd v) p.1 = uxaXget f p.1 := fun p hp =>
  uxaXget_wrX_ne f v (fun e => pinV_none (Option.isNone_iff_eq_none.1 hn) p hp e.symm)

theorem addr_of {G : List (BitVec 5 × BitVec 64)} {f : RegFile} (hG : ∀ p ∈ G, uxaXget f p.1 = p.2)
    {rs1 : BitVec 5} {imm : BitVec 12} {n : Nat} (h : addrB G rs1 imm n = true) :
    KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) n := by
  unfold addrB at h
  split at h
  · next v hv => rw [hG _ (pinV_mem hv)]; exact kaddr_of h
  · cases h

/-- **THE STRAIGHT-LINE COVER IS A PROGRAM COVER** of hart `h` at every reservation predicate `P`, from the start
file's pinned registers and the line check of the code. -/
theorem progCover_line (P : BitVec 64 → Bool) {Pg : SProg} (hP : Pg.wf) {h : Nat} (hh : h < Pg.harts.length)
    (G : List (BitVec 5 × BitVec 64)) (h0 : G.all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : linesOk G h (Pg.code h).length 0 (Pg.code h) = true) : ProgCover P Pg h (covL Pg h G) := by
  refine ⟨fun s hs => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, c, hc, rfl⟩ := start_get hs
    refine ⟨c, 0, _, _, false, hc, rfl, bndClean_none, by simp [SProg.code], by rw [file_pc, hc]; rfl, file_agree _ _,
      fun p hp => ?_⟩
    rw [file_gpr, hc]
    have := List.all_eq_true.1 h0 p hp
    simpa using this
  · obtain ⟨c, k, f, ix, mt, -, rfl, hcl, -⟩ := hs
    exact ⟨rfl, rfl, Or.inl hcl⟩
  · obtain ⟨c, k, f, ix, mt, hc, rfl, -, hk, hpc, hag, hG⟩ := hs
    have hki : (Pg.code h)[k]? = some (Pg.code h)[k] := List.getElem?_eq_getElem hk
    obtain ⟨w, he⟩ := Option.isSome_iff_exists.1 (hP.enc h _ (List.getElem_mem hk))
    have hp := kpreT hP hh hki he hag hpc
    have hl : lineOk G h (Pg.code h).length k (Pg.code h)[k] = true := by
      have := linesOk_get hok hki; rwa [Nat.zero_add] at this
    -- the end of the step is covered at index `k'` when the frame keeps the pins
    have next : ∀ (k' : Nat) (mt' : Bool) (g fC : RegFile), k' < (Pg.code h).length → bndClean (ixL w) →
        g .PC = pcAt h k' → agree (mPin mt') g → (∀ r, r ∉ cycW → g r = fC r) →
        (∀ p ∈ G, uxaXget fC p.1 = uxaXget f p.1) → covL Pg h G ⟨c, .pure (), g, none, ixL w⟩ :=
      fun k' mt' g fC hk' hcl' hpc' hag' hfr hC => ⟨c, k', g, ixL w, mt', hc, rfl, hcl', hk', hpc', hag',
        pins_end hG hfr hC⟩
    generalize (Pg.code h)[k] = i at he hp hl
    cases i with
    | STORE x =>
      obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, n⟩ := x
      simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
      obtain ⟨⟨hn, ha⟩, hk1⟩ := hl
      have hs : KSide f (.STORE (imm, .Regidx rs2, .Regidx rs1, n)) :=
        ⟨by rcases hn with ((h1 | h1) | h1) | h1 <;> simp [h1], addr_of hG ha⟩
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hs)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (fun _ _ => rfl))
    | LOAD x =>
      obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, u, n⟩ := x
      simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true']
        at hl
      obtain ⟨⟨⟨hn, ha⟩, hrd⟩, hk1⟩ := hl
      have hs : KSide f (.LOAD (imm, .Regidx rs1, .Regidx rd, u, n)) :=
        ⟨by rcases hn with ((h1 | h1) | h1) | ⟨h1, h2⟩ <;> simp [*], addr_of hG ha⟩
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hs)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g _ hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (pins_wrX _ hrd))
    | ITYPE x =>
      obtain ⟨imm, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
      simp only [lineOk, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp trivial)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g _ hl.2 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (pins_wrX _ hl.1))
    | RTYPE x =>
      obtain ⟨⟨rs2⟩, ⟨rs1⟩, ⟨rd⟩, op⟩ := x
      simp only [lineOk, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp trivial)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g _ hl.2 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (pins_wrX _ hl.1))
    | FENCE x =>
      obtain ⟨fm, pred, succ, ⟨rs1⟩, ⟨rd⟩⟩ := x
      simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq]
        at hl
      obtain ⟨⟨⟨⟨hfm, hr1⟩, hrd⟩, hnp⟩, hk1⟩ := hl
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp ⟨hfm, hr1, hrd, hnp⟩)
        (fun tick la g hcl' hpc' hag' hfr => next (k + 1) _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr
          (fun _ _ => rfl))
    | BTYPE x =>
      obtain ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩ := x
      simp only [lineOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
      obtain ⟨⟨hb, hk1⟩, ht⟩ := hl
      obtain ⟨k', hk', hkt⟩ := atIdx_of ht
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp hb)
        (fun tick la g hcl' hpc' hag' hfr => by
          split at hpc'
          · exact next k' _ g f hk' hcl' (by rw [hpc', hpc, hkt]) hag' hfr (fun _ _ => rfl)
          · exact next (k + 1) _ g f hk1 hcl' (by rw [hpc', hpc, pcAt_succ]) hag' hfr (fun _ _ => rfl))
    | JAL x =>
      obtain ⟨imm, ⟨rd⟩⟩ := x
      simp only [lineOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
      obtain ⟨⟨hrd, hb⟩, ht⟩ := hl
      obtain ⟨k', hk', hkt⟩ := atIdx_of ht
      exact walkC_of_KStepP (fun tick la => kstepI_sound P Pg.txt mt tick la f he hp ⟨hrd, hb⟩)
        (fun tick la g hcl' hpc' hag' hfr => next k' _ g f hk' hcl' (by rw [hpc', hpc, hkt]) hag' hfr
          (fun _ _ => rfl))
    | _ => simp [lineOk] at hl

/-- **`NoErrF` AT EVERY PLATFORM FROM THE LINE CHECKS**: one pinned-register list per hart, its start values and
its code's line check, both decided by the kernel. -/
theorem noErrFP_lines (P : BitVec 64 → Bool) {Pg : SProg} (hP : Pg.wf) (Gs : Nat → List (BitVec 5 × BitVec 64))
    (h0 : ∀ h < Pg.harts.length, (Gs h).all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : ∀ h < Pg.harts.length, linesOk (Gs h) h (Pg.code h).length 0 (Pg.code h) = true) : NoErrFP P Pg :=
  noErrFP_of_cover fun h hh => ⟨_, progCover_line P hP hh (Gs h) (h0 h hh) (hok h hh)⟩

/-- **`Prog.NoErrF` FROM THE LINE CHECKS** (the `NoErrF` half of a row's `SailForbidden`). -/
theorem noErrF_lines {Pg : SProg} (hP : Pg.wf) (Gs : Nat → List (BitVec 5 × BitVec 64))
    (h0 : ∀ h < Pg.harts.length, (Gs h).all (fun p => Pg.gpr h p.1 == p.2) = true)
    (hok : ∀ h < Pg.harts.length, linesOk (Gs h) h (Pg.code h).length 0 (Pg.code h) = true) : Prog.NoErrF Pg :=
  noErrF_of_P (noErrFP_lines _ hP Gs h0 hok)

end Weak.Prom.SailK.LineCov
