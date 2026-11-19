/-
Weak/Prom: **spike S-0 run 2, THE TARGET `sail_mpFF`: MP+fence.w.w+fence.r.rw END TO END ON SAIL** (brief
`~/dev/weak-orch/promising/SailS0_prompt.txt` items (5), (6); `SailS0b_prompt.txt`; [OWN.P20]–[OWN.P23]).

The program: `mpPs` — hart 0 and hart 1 of machine v2 over the REAL Sail emission `pstepV2` (Emit.lean), each at
the instruction boundary `hartInit` with its power-on register file, `PC := codeBase h` and the test's GPRs
(`mpRegs`, SailS0Emit.lean); the image `mpImg` = the assembled text, zero elsewhere.  Two agents (the test's harts);
any initial device fabric `d0`.

* `frozen` — THE FROZEN-TEXT INVARIANT (amended item (5)): every message of the final memory is hart 0's store of 1
  to x or to y, by strong induction over timestamps: the fulfil of `t` is a step of its author's solo run; every
  fetch before it has fetch view `< t` (Ziccid, `memStep_fulfil_gt`, monotone `wIfv`), so by the induction
  hypothesis it returns the image's text bytes (`fetch_text`), so that prefix is a run of the program (`run_spec`),
  whose only write labels are hart 0's two stores (`runs_wr`).  No premise.
* `h0_runs` — hart 0: a store to y at `ty` has hart 0's store to x at some `tx < ty` (store post `vwOld ≥ tx`,
  `fence w,w` raises `vwNew ≥ vwOld`, EXT of the second store `vwNew < ty`).
* `h1_runs` — hart 1: its first two loads are of y then of x, and no write to x lies between the second's source
  and the first's (load post `vrOld ≥ s0`, `fence r,rw` raises `vrNew ≥ vrOld`, the second load's `loadOk` at
  `ldPre ≥ vrNew`).
* `sail_mpFF` — the verdict, from CoreLitMP.lean's `mp_core` (program-agnostic).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Solo

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL Weak.Prom.SailLit
open PLabel

/-! ## 1. The program, its labels and messages -/

def cpu0 : CPU := ⟨0, by decide⟩
def cpu1 : CPU := ⟨1, by decide⟩

/-- **THE ASSEMBLED `mpFF`** as machine v2's agents. -/
def mpPs : List HState := [hartInit cpu0 (mpRegs 0), hartInit cpu1 (mpRegs 1)]

def StX : PLabel := LStore false false 0x80001000 [1#8, 0#8, 0#8, 0#8] [.DReg 6] [.DReg 5]
def StY : PLabel := LStore false false 0x80002000 [1#8, 0#8, 0#8, 0#8] [.DReg 7] [.DReg 5]
def FWW : PLabel := LFence false true false true
def FRRW : PLabel := LFence true false true true
def LdY (tvs : List (Nat × BitVec 8)) : PLabel := LLoad false false 0x80002000 tvs [.DReg 6]
def LdX (tvs : List (Nat × BitVec 8)) : PLabel := LLoad false false 0x80001000 tvs [.DReg 8]
def msgX : PMsg := ⟨0x80001000, [1#8, 0#8, 0#8, 0#8], some 0, .plain⟩
def msgY : PMsg := ⟨0x80002000, [1#8, 0#8, 0#8, 0#8], some 0, .plain⟩

/-- A data message: hart 0's store of 1 to x or to y. -/
def dataMsg (m : PMsg) : Prop := m = msgX ∨ m = msgY

theorem dataMsg_text {m : PMsg} (hm : dataMsg m) {a : Int} (ha : (mpText a).isSome = true) : m.byteAt a = none := by
  have hr : (0x80400000 ≤ a ∧ a < 0x80400010) ∨ (0x80410000 ≤ a ∧ a < 0x80410010) := by
    unfold mpText codeBase at ha
    split at ha
    · left; omega
    · split at ha
      · right; omega
      · cases ha
  rcases hm with rfl | rfl <;> simp only [PMsg.byteAt, msgX, msgY] <;> rw [if_pos (by omega)] <;>
    exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)

/-! ## 2. The templates, classified -/

/-- Every instance of every template satisfies `Q`. -/
def allTm (Q : PLabel → Prop) : List Tm → Prop
  | [] => True
  | T :: ts => (∀ l, T.ok l → Q l) ∧ allTm Q ts

theorem allTm_mem {Q : PLabel → Prop} : ∀ {ts : List Tm}, allTm Q ts → ∀ T ∈ ts, ∀ l, T.ok l → Q l
  | [], _, _, hT => by cases hT
  | T :: ts, h, T', hT => by
    rcases List.mem_cons.1 hT with rfl | hT
    · exact h.1
    · exact allTm_mem h.2 T' hT

theorem allTm_append {Q : PLabel → Prop} : ∀ {a b : List Tm}, allTm Q a → allTm Q b → allTm Q (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h1, h2 => ⟨h1.1, allTm_append h1.2 h2⟩

theorem k_cases : ∀ k : Nat, k = 0 ∨ k = 1 ∨ k = 2 ∨ ∃ k', k = k' + 3
  | 0 => .inl rfl
  | 1 => .inr (.inl rfl)
  | 2 => .inr (.inr (.inl rfl))
  | k' + 3 => .inr (.inr (.inr ⟨k', rfl⟩))

theorem tick_cls {Q : PLabel → Prop} (h49 : Q (LRegW 49 [])) (h41 : Q (LRegW 41 [])) (tick : Bool) :
    allTm Q (tickTm tick) := by
  cases tick
  · trivial
  · exact ⟨fun l hl => by cases hl; exact h49, fun l hl => by cases hl; exact h41, trivial⟩

/-- Hart 0's write labels: the store to x at position 0, the store to y at position 2; no load-like label. -/
abbrev Q0 (k : Nat) (l : PLabel) : Prop :=
  (isWr l = true → (k = 0 ∧ l = StX) ∨ (k = 2 ∧ l = StY)) ∧ loadLikeTvs l = none

theorem tm0_cls (k : Nat) (tick : Bool) (la : LAns) : allTm (Q0 k) (.lab LInstr :: tmH 0 k tick la) := by
  have hq : ∀ l, isWr l = false → loadLikeTvs l = none → ∀ l', Tm.ok (.lab l) l' → Q0 k l' := by
    intro l h1 h2 l' e; have e' : l' = l := e; subst e'; exact ⟨fun h' => (by rw [h1] at h'; cases h'), h2⟩
  have hf : ∀ (pc : Int) (w : BitVec 32) l', Tm.ok (fetchTm pc w) l' → Q0 k l' := by
    intro pc w l' ⟨tvs, _, e⟩; subst e; exact ⟨fun h' => (by cases h'), rfl⟩
  refine ⟨hq _ rfl rfl, ?_⟩
  unfold tmH; rw [if_pos rfl]
  refine allTm_append ?_ (tick_cls ⟨fun h => (by cases h), rfl⟩ ⟨fun h => (by cases h), rfl⟩ tick)
  rcases k_cases k with rfl | rfl | rfl | ⟨k', rfl⟩
  · simp only [tm0, List.cons_append, List.nil_append, allTm, and_true]
    refine ⟨hf _ _, hq _ rfl rfl, fun l e => ?_⟩
    have e' : l = StX := e; subst e'; exact ⟨fun _ => .inl ⟨rfl, rfl⟩, rfl⟩
  · simp only [tm0, List.cons_append, List.nil_append, allTm, and_true]
    exact ⟨hf _ _, hq _ rfl rfl, hq _ rfl rfl⟩
  · simp only [tm0, List.cons_append, List.nil_append, allTm, and_true]
    refine ⟨hf _ _, hq _ rfl rfl, fun l e => ?_⟩
    have e' : l = StY := e; subst e'; exact ⟨fun _ => .inr ⟨rfl, rfl⟩, rfl⟩
  · show allTm (Q0 (k' + 3)) ([fetchTm 0x8040000c 0x0000006f#32, .lab (LCtrl [])] ++ [.lab (LCtrl [])])
    simp only [List.cons_append, List.nil_append, allTm, and_true]
    exact ⟨hf _ _, hq _ rfl rfl, hq _ rfl rfl⟩

/-- Hart 1: no write label; its load-like labels are the load of y at position 0 and of x at position 2. -/
abbrev Q1 (k : Nat) (l : PLabel) : Prop :=
  isWr l = false ∧ ∀ tvs, loadLikeTvs l = some tvs → (k = 0 ∧ l = LdY tvs) ∨ (k = 2 ∧ l = LdX tvs)

theorem q1_of {k : Nat} {l : PLabel} (h1 : isWr l = false) (h2 : loadLikeTvs l = none) : Q1 k l :=
  ⟨h1, fun tvs h => by rw [h2] at h; cases h⟩

theorem tm1_cls (k : Nat) (tick : Bool) (la : LAns) : allTm (Q1 k) (.lab LInstr :: tmH 1 k tick la) := by
  have hq : ∀ l, isWr l = false → loadLikeTvs l = none → ∀ l', Tm.ok (.lab l) l' → Q1 k l' := by
    intro l h1 h2 l' e; have e' : l' = l := e; subst e'; exact q1_of h1 h2
  have hf : ∀ (pc : Int) (w : BitVec 32) l', Tm.ok (fetchTm pc w) l' → Q1 k l' := by
    intro pc w l' ⟨tvs, _, e⟩; subst e; exact q1_of rfl rfl
  refine ⟨hq _ rfl rfl, ?_⟩
  unfold tmH; rw [if_neg (by decide)]
  refine allTm_append ?_ (tick_cls (q1_of rfl rfl) (q1_of rfl rfl) tick)
  rcases k_cases k with rfl | rfl | rfl | ⟨k', rfl⟩
  · simp only [tm1, List.cons_append, List.nil_append, allTm, and_true]
    refine ⟨hf _ _, hq _ rfl rfl, fun l ⟨tvs, _, e⟩ => ?_, hq _ rfl rfl⟩
    subst e; exact ⟨rfl, fun tvs' h => by cases h; exact .inl ⟨rfl, rfl⟩⟩
  · simp only [tm1, List.cons_append, List.nil_append, allTm, and_true]
    exact ⟨hf _ _, hq _ rfl rfl, hq _ rfl rfl⟩
  · simp only [tm1, List.cons_append, List.nil_append, allTm, and_true]
    refine ⟨hf _ _, hq _ rfl rfl, fun l ⟨tvs, _, e⟩ => ?_, hq _ rfl rfl⟩
    subst e; exact ⟨rfl, fun tvs' h => by cases h; exact .inr ⟨rfl, rfl⟩⟩
  · show allTm (Q1 (k' + 3)) ([fetchTm 0x8041000c 0x0000006f#32, .lab (LCtrl [])] ++ [.lab (LCtrl [])])
    simp only [List.cons_append, List.nil_append, allTm, and_true]
    exact ⟨hf _ _, hq _ rfl rfl, hq _ rfl rfl⟩

/-- A label of a segment at position `k`: silent, or an instance of a template there. -/
theorem seg_cls {Q : PLabel → Prop} {ts : List Tm} {tr : List (PLabel × Option Nat)} (hp : pfxL ts (nsl tr)) (hQ : allTm Q ts) {e : PLabel × Option Nat}
    (he : e ∈ tr) (hs : isSil e.1 = false) : Q e.1 :=
  pfxL_all hp (allTm_mem hQ) _ (nsl_mem he hs)

/-! ## 3. Every write of a program run is hart 0's store -/

section runs

variable {M : List PMsg}

theorem runs_wr {h : Nat} (hh : h = 0 ∨ h = 1) {k : Nat} {x : HX} {tr : List (PLabel × Option Nat)}
    (hr : Runs (img := mpImg) (M := M) (i := h) h k x tr) :
    ∀ e ∈ tr, ∀ t, e.2 = some t → h = 0 ∧ (e.1 = StX ∨ e.1 = StY) := by
  have seg : ∀ {k : Nat} {x y : HX} {tr : List (PLabel × Option Nat)} (tick : Bool) (la : LAns),
      soloSteps (anyFab pstepV2) mpImg M h x tr y → pfxL (.lab LInstr :: tmH h k tick la) (nsl tr) →
      ∀ e ∈ tr, ∀ t, e.2 = some t → h = 0 ∧ (e.1 = StX ∨ e.1 = StY) := by
    intro k x y tr tick la hs hp e he t ht
    obtain ⟨_, _, ⟨pz, wz, rz⟩, ⟨p', w', r'⟩, _, _, hm, _⟩ := solo_at hs he
    rw [ht] at hm
    have hw := memStep_some_wr hm
    rcases hh with rfl | rfl
    · rcases (seg_cls hp (tm0_cls k tick la) he (isWr_sil hw)).1 hw with ⟨_, e1⟩ | ⟨_, e1⟩
      · exact ⟨rfl, .inl e1⟩
      · exact ⟨rfl, .inr e1⟩
    · have := (seg_cls hp (tm1_cls k tick la) he (isWr_sil hw)).1
      rw [hw] at this; cases this
  induction hr with
  | part tick la hs hp => exact seg tick la hs hp
  | step tick la hs1 hok _ ih =>
    intro e he t ht
    rcases List.mem_append.1 he with he | he
    · exact seg tick la hs1 (okL_pfxL hok) e he t ht
    · exact ih e he t ht

/-! ## 4. Hart 0: the store to y is above the store to x -/

/-- Hart 0's boundary facts at position `k`. -/
def F0 (M : List PMsg) (k : Nat) (ws : PState) : Prop :=
  (k = 1 → ∃ tx, 0 < tx ∧ M[tx - 1]? = some msgX ∧ tx ≤ ws.wVwOld) ∧
  (k = 2 → ∃ tx, 0 < tx ∧ M[tx - 1]? = some msgX ∧ tx ≤ ws.wVwNew)

/-- Hart 0's conclusion. -/
def G0 (M : List PMsg) (tr : List (PLabel × Option Nat)) : Prop :=
  ∀ ty, (StY, some ty) ∈ tr → ∃ tx, 0 < tx ∧ tx < ty ∧ M[tx - 1]? = some msgX

theorem seg0 {k : Nat} {x y : HX} {tr : List (PLabel × Option Nat)} (tick : Bool) (la : LAns)
    (hs : soloSteps (anyFab pstepV2) mpImg M 0 x tr y) (hp : pfxL (.lab LInstr :: tmH 0 k tick la) (nsl tr))
    (hF : F0 M k x.2.1) : G0 M tr ∧ (okL (.lab LInstr :: tmH 0 k tick la) (nsl tr) → F0 M (k + 1) y.2.1) := by
  have hall := tm0_cls k tick la
  refine ⟨fun ty hy => ?_, fun hok => ?_⟩
  · have hc := (seg_cls hp hall hy rfl).1 rfl
    have hk : k = 2 := by
      rcases hc with ⟨_, h⟩ | ⟨h, _⟩
      · simp [StX, StY] at h
      · exact h
    obtain ⟨tx, h0, hm, hle⟩ := hF.2 hk
    obtain ⟨_, _, ⟨pz, wz, rz⟩, ⟨p', w', r'⟩, _, h1, hmS, _⟩ := solo_at hs hy
    have hv := (solo_vle h1).1.2.2.2
    simp only [StY] at hmS hv
    cases hmS with
    | store _ _ _ _ _ _ _ _ _ _ hext =>
      have := (stPreA_ge wz false false (srcsView wz [.DReg 7]) (srcsView wz [.DReg 5])).2.2.2.1
      exact ⟨tx, h0, by omega, hm⟩
  · rcases k_cases k with rfl | rfl | rfl | ⟨k', rfl⟩
    · obtain ⟨l, hl, hok'⟩ := okL_ex hok (.lab StX) (by simp [tmH, tm0, StX])
      cases hok'
      obtain ⟨o, ho⟩ := mem_nsl hl
      obtain ⟨_, _, ⟨pz, wz, rz⟩, ⟨p', w', r'⟩, _, _, hmS, h2⟩ := solo_at hs ho
      have hv := (solo_vle h2).1.2.1
      simp only [StX] at hmS hv
      cases hmS with
      | store _ _ _ _ _ _ ts _ hlog _ hext =>
        refine ⟨fun _ => ⟨ts, by omega, hlog, ?_⟩, fun h => absurd h (by omega)⟩
        simp only [acqPost_false, (storeRun_mono ..).2.2.1] at hv
        omega
    · obtain ⟨tx, h0, hm, hle⟩ := hF.1 rfl
      obtain ⟨l, hl, hok'⟩ := okL_ex hok (.lab FWW) (by simp [tmH, tm0, FWW])
      cases hok'
      obtain ⟨o, ho⟩ := mem_nsl hl
      obtain ⟨_, _, ⟨pz, wz, rz⟩, ⟨p', w', r'⟩, _, h1, hmS, h2⟩ := solo_at hs ho
      have hv1 := (solo_vle h1).1.2.1
      simp only [FWW] at hmS hv1
      cases hmS with
      | fence =>
        have hv2 := (solo_vle h2).1.2.2.2
        have key : wz.wVwOld ≤ (fencePost wz false true false true).wVwNew := by
          simp only [fencePost, if_true, Bool.false_eq_true, if_false]; omega
        simp only at hv2
        refine ⟨fun h => absurd h (by omega), fun _ => ⟨tx, h0, hm, by omega⟩⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

theorem h0_runs {k : Nat} {x : HX} {tr : List (PLabel × Option Nat)}
    (hr : Runs (img := mpImg) (M := M) (i := 0) 0 k x tr) : F0 M k x.2.1 → G0 M tr := by
  induction hr with
  | part tick la hs hp => exact fun hF => (seg0 tick la hs hp hF).1
  | step tick la hs1 hok _ ih =>
    intro hF ty hy
    rcases List.mem_append.1 hy with hy | hy
    · exact (seg0 tick la hs1 (okL_pfxL hok) hF).1 ty hy
    · exact ih ((seg0 tick la hs1 (okL_pfxL hok) hF).2 hok) ty hy

/-! ## 5. Hart 1: the loads of y then x, with no write to x in between -/

/-- Hart 1's conclusion on its load answers. -/
def G1 (M : List PMsg) (L : List (List (Nat × BitVec 8))) : Prop :=
  ∀ tvs0 tvs1 rest, L = tvs0 :: tvs1 :: rest → ∃ s0 b0 r0 s1 b1 r1, tvs0 = (s0, b0) :: r0 ∧ tvs1 = (s1, b1) :: r1 ∧
    memByte mpImg M s0 0x80002000 = some b0 ∧ memByte mpImg M s1 0x80001000 = some b1 ∧
    ¬ writesIn M 0x80001000 s1 s0

/-- Hart 1's boundary facts at position `k` (`L`: the load answers so far). -/
def F1 (M : List PMsg) (k : Nat) (ws : PState) (L : List (List (Nat × BitVec 8))) : Prop :=
  ws.wFwd = ∅ ∧ (k = 0 → L = []) ∧
  (k = 1 → ∃ s0 b0 r0, L = [(s0, b0) :: r0] ∧ memByte mpImg M s0 0x80002000 = some b0 ∧ s0 ≤ ws.wVrOld) ∧
  (k = 2 → ∃ s0 b0 r0, L = [(s0, b0) :: r0] ∧ memByte mpImg M s0 0x80002000 = some b0 ∧ s0 ≤ ws.wVrNew) ∧
  (3 ≤ k → G1 M L)

theorem noInvalM {M : List PMsg} (hnc : noCmo M) : ∀ t a, ¬ cmoAt M isInvalK t a := by
  rintro t a ⟨m, k, len, hm, hcls, _⟩
  have := hnc (t - 1) m hm
  rw [hcls] at this; cases this

/-- **THE RAM LOAD LEAF** (plain load, no forwarding): byte 0's value, the no-write window up to the load floor,
and the post `vrOld ≥` byte 0's source. -/
theorem ld_leaf (hnc : noCmo M) {prom prom' : GSet Nat} {ws ws' : PState} {base : Int} {tvs : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {o : Option Nat} (hm : memStep mpImg M 1 prom ws (LLoad false false base tvs asrc) o ws' prom')
    (hf : ws.wFwd = ∅) (hne : tvs ≠ []) : ∃ s b r, tvs = (s, b) :: r ∧ memByte mpImg M s base = some b ∧
      (∀ v, v ≤ ws.wVrNew → ¬ writesIn M base s v) ∧ s ≤ ws'.wVrOld := by
  obtain ⟨⟨s, b⟩, r, rfl⟩ : ∃ tv r, tvs = tv :: r := by
    cases tvs with
    | nil => exact absurd rfl hne
    | cons tv r => exact ⟨tv, r, rfl⟩
  cases hm with
  | load _ _ _ _ _ hok vi hci =>
    rw [invalCite_vi0 (noInvalM hnc) hci, loadRunV_zero]
    obtain ⟨hb, hw⟩ := loadOk_b0nc hnc hok
    have h2 := (loadRun_b0 ws false false (srcsView ws asrc) base s b r).2.1
    rw [fwdView_empty hf] at h2
    refine ⟨s, b, r, rfl, hb, fun v hv hc => hw (writesIn_mono hc ?_), by omega⟩
    have := (ldPre_ge ws false false (srcsView ws asrc)).2.1
    omega

theorem tvs_ne {n : Nat} {w : BitVec (8 * n)} {tvs : List (Nat × BitVec 8)} (h : answers n w tvs) (hn : 0 < n) :
    tvs ≠ [] := fun e => by rw [e] at h; have := h.1; simp at this; omega

theorem noLd_lab {l : PLabel} (h : loadLikeTvs l = none) : ∀ l', Tm.ok (.lab l) l' → loadLikeTvs l' = none :=
  fun l' e => by have e' : l' = l := e; subst e'; exact h

theorem noLd_fetch (pc : Int) (w : BitVec 32) : ∀ l', Tm.ok (fetchTm pc w) l' → loadLikeTvs l' = none :=
  fun l' ⟨tvs, _, e⟩ => by subst e; rfl

theorem noLd_none {ls : List PLabel} {ts : List Tm} (hp : pfxL ts ls) (h : allTm (fun l => loadLikeTvs l = none) ts) :
    ls.filterMap loadLikeTvs = [] :=
  List.filterMap_eq_nil_iff.2 (fun a ha => by rw [pfxL_all hp (allTm_mem h) a ha])

/-- A segment of hart 1 at position `k`: its load answers (none, or one load of the position's template). -/
theorem seg1_lds {k : Nat} (tick : Bool) (la : LAns) {ls : List PLabel}
    (hp : pfxL (.lab LInstr :: tmH 1 k tick la) ls) :
    ls.filterMap loadLikeTvs = [] ∨ ∃ l ∈ ls, ∃ tvs, ls.filterMap loadLikeTvs = [tvs] ∧ tvs ≠ [] ∧
      ((k = 0 ∧ l = LdY tvs) ∨ (k = 2 ∧ l = LdX tvs)) := by
  have ht := tick_cls (Q := fun l => loadLikeTvs l = none) rfl rfl tick
  rcases k_cases k with rfl | rfl | rfl | ⟨k', rfl⟩
  · have hp' : pfxL ([.lab LInstr, fetchTm 0x80410000 0x00032283#32, .lab (LCtrl [])] ++
        (Tm.rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false 0x80002000 tvs [.DReg 6])) ::
        (.lab (LRegW 5 [.DLdRes, .DReg 6]) :: tickTm tick)) ls := hp
    rcases pfxL_one hp' (allTm_mem ⟨noLd_lab rfl, noLd_fetch _ _, noLd_lab rfl, trivial⟩)
      (allTm_mem ⟨noLd_lab rfl, ht⟩) with e | ⟨l, hl, ⟨tvs, hans, rfl⟩, e⟩
    · exact .inl e
    · exact .inr ⟨_, hl, tvs, e, tvs_ne hans (by decide), .inl ⟨rfl, rfl⟩⟩
  · exact .inl (noLd_none hp ⟨noLd_lab rfl, allTm_append ⟨noLd_fetch _ _, noLd_lab rfl, noLd_lab rfl, trivial⟩ ht⟩)
  · have hp' : pfxL ([.lab LInstr, fetchTm 0x80410008 0x00042383#32, .lab (LCtrl [])] ++
        (Tm.rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false 0x80001000 tvs [.DReg 8])) ::
        (.lab (LRegW 7 [.DLdRes, .DReg 8]) :: tickTm tick)) ls := hp
    rcases pfxL_one hp' (allTm_mem ⟨noLd_lab rfl, noLd_fetch _ _, noLd_lab rfl, trivial⟩)
      (allTm_mem ⟨noLd_lab rfl, ht⟩) with e | ⟨l, hl, ⟨tvs, hans, rfl⟩, e⟩
    · exact .inl e
    · exact .inr ⟨_, hl, tvs, e, tvs_ne hans (by decide), .inr ⟨rfl, rfl⟩⟩
  · exact .inl (noLd_none hp ⟨noLd_lab rfl, allTm_append ⟨noLd_fetch _ _, noLd_lab rfl, noLd_lab rfl, trivial⟩ ht⟩)

theorem g1_short {M : List PMsg} {L : List (List (Nat × BitVec 8))} (h : L.length ≤ 1) : G1 M L := by
  intro _ _ _ e; rw [e] at h; simp at h

/-- **Hart 1, one segment** (complete or not). -/
theorem seg1 (hnc : noCmo M) {k : Nat} {x y : HX} {tr : List (PLabel × Option Nat)} (tick : Bool) (la : LAns)
    (hs : soloSteps (anyFab pstepV2) mpImg M 1 x tr y) (hp : pfxL (.lab LInstr :: tmH 1 k tick la) (nsl tr))
    (hn : ∀ e ∈ tr, e.2 = none) {L : List (List (Nat × BitVec 8))} (hF : F1 M k x.2.1 L) :
    G1 M (L ++ loadsOf tr) ∧ (okL (.lab LInstr :: tmH 1 k tick la) (nsl tr) → F1 M (k + 1) y.2.1 (L ++ loadsOf tr)) := by
  have hfy : y.2.1.wFwd = ∅ := (solo_fwd hs hn).trans hF.1
  have hvxy := (solo_vle hs).1
  have leaf : ∀ {base : Int} {asrc : List Dsrc} {tvs : List (Nat × BitVec 8)} {o : Option Nat},
      (LLoad false false base tvs asrc, o) ∈ tr → tvs ≠ [] → ∃ s b r, tvs = (s, b) :: r ∧
        memByte mpImg M s base = some b ∧ (∀ v, v ≤ x.2.1.wVrNew → ¬ writesIn M base s v) ∧ s ≤ y.2.1.wVrOld := by
    intro base asrc tvs o he hne
    obtain ⟨tr1, _, ⟨pz, wz, rz⟩, ⟨p', w', r'⟩, htr, h1, hm, h2⟩ := solo_at hs he
    have hfz : wz.wFwd = ∅ :=
      (solo_fwd h1 (fun e he' => hn e (by rw [htr]; exact List.mem_append_left _ he'))).trans hF.1
    simp only at hm
    obtain ⟨s, b, r, e, hb, hw, hle⟩ := ld_leaf hnc hm hfz hne
    have v1 := (solo_vle h1).1.2.2.1
    have v2 := (solo_vle h2).1.1
    simp only at v1 v2 hle
    exact ⟨s, b, r, e, hb, fun v hv => hw v (by omega), by omega⟩
  rw [loadsOf_nsl tr]
  rcases seg1_lds tick la hp with hl0 | ⟨l, hl, tvs, hl1, hne, hk⟩
  · rw [hl0, List.append_nil]
    rcases k_cases k with rfl | rfl | rfl | ⟨k', rfl⟩
    · refine ⟨g1_short (by rw [hF.2.1 rfl]; simp), fun hok => ?_⟩
      obtain ⟨l, hl, tvs', _, rfl⟩ := okL_ex hok
        (Tm.rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false 0x80002000 tvs [.DReg 6])) (by simp [tmH, tm1])
      have := List.filterMap_eq_nil_iff.1 hl0 _ hl; cases this
    · obtain ⟨s0, b0, r0, hL, hb0, hle0⟩ := hF.2.2.1 rfl
      refine ⟨g1_short (by rw [hL]; simp), fun hok => ?_⟩
      obtain ⟨l, hl, hok'⟩ := okL_ex hok (.lab FRRW) (by simp [tmH, tm1, FRRW])
      have e' : l = FRRW := hok'
      subst e'
      obtain ⟨o, ho⟩ := mem_nsl hl
      obtain ⟨_, _, ⟨pz, wz, rz⟩, ⟨p', w', r'⟩, _, h1, hmS, h2⟩ := solo_at hs ho
      have v1 := (solo_vle h1).1.1
      simp only [FRRW] at hmS v1
      cases hmS with
      | fence =>
        have v2 := (solo_vle h2).1.2.2.1
        have key : wz.wVrOld ≤ (fencePost wz true false true true).wVrNew := by
          simp only [fencePost, if_true, Bool.false_eq_true, if_false]; omega
        simp only at v2
        exact ⟨hfy, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun _ => ⟨s0, b0, r0, hL, hb0, by omega⟩, fun h => absurd h (by omega)⟩
    · obtain ⟨s0, b0, r0, hL, _, _⟩ := hF.2.2.2.1 rfl
      refine ⟨g1_short (by rw [hL]; simp), fun hok => ?_⟩
      obtain ⟨l, hl, tvs', _, rfl⟩ := okL_ex hok
        (Tm.rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false 0x80001000 tvs [.DReg 8])) (by simp [tmH, tm1])
      have := List.filterMap_eq_nil_iff.1 hl0 _ hl; cases this
    · have hG := hF.2.2.2.2 (by omega)
      exact ⟨hG, fun _ => ⟨hfy, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hG⟩⟩
  · rw [hl1]
    obtain ⟨o, ho⟩ := mem_nsl hl
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hF.2.1 rfl]
      obtain ⟨s0, b0, r0, e, hb, _, hle⟩ := leaf ho hne
      refine ⟨g1_short (by simp), fun _ => ⟨hfy, fun h => absurd h (by omega),
        fun _ => ⟨s0, b0, r0, by rw [e]; rfl, hb, hle⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
    · obtain ⟨s0, b0, r0, hL, hb0, hle0⟩ := hF.2.2.2.1 rfl
      obtain ⟨s1, b1, r1, e, hb1, hw1, _⟩ := leaf ho hne
      have hG : G1 M (L ++ [tvs]) := by
        intro t0 t1 rest h
        rw [hL, e] at h
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨s0, b0, r0, s1, b1, r1, rfl, rfl, hb0, hb1, hw1 s0 hle0⟩
      exact ⟨hG, fun _ => ⟨hfy, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hG⟩⟩

theorem h1_runs (hnc : noCmo M) {k : Nat} {x : HX} {tr : List (PLabel × Option Nat)}
    (hr : Runs (img := mpImg) (M := M) (i := 1) 1 k x tr) :
    (∀ e ∈ tr, e.2 = none) → ∀ L, F1 M k x.2.1 L → G1 M (L ++ loadsOf tr) := by
  induction hr with
  | part tick la hs hp => exact fun hn L hF => (seg1 hnc tick la hs hp hn hF).1
  | @step k x z tr1 tr2 tick la hs1 hok _ ih =>
    intro hn L hF
    have hF' := (seg1 hnc tick la hs1 (okL_pfxL hok) (fun e he => hn e (List.mem_append_left _ he)) hF).2 hok
    have := ih (fun e he => hn e (List.mem_append_right _ he)) _ hF'
    rw [show loadsOf (tr1 ++ tr2) = loadsOf tr1 ++ loadsOf tr2 from List.filterMap_append, ← List.append_assoc]
    exact this

end runs

/-! ## 6. The frozen text -/

section frozen

variable {P : Type} {pst : P → Unit → PLabel → P → Unit → Prop} {img : Image} {M : List PMsg} {i : Nat}

theorem solo_append {x z y : P × PState × GSet Nat} {A B : List (PLabel × Option Nat)}
    (h1 : soloSteps pst img M i x A z) (h2 : soloSteps pst img M i z B y) : soloSteps pst img M i x (A ++ B) y := by
  induction h1 with
  | refl => exact h2
  | step x l o p' ws' prom' tr y' hp hm _ ih => exact .step _ _ _ _ _ _ _ _ hp hm (ih h2)

theorem memStep_some_fetchOk {F : Image} {log : List PMsg} {prom prom' : GSet Nat} {ws ws' : PState} {l : PLabel}
    {t : Nat} (h : memStep img log i prom ws l (some t) ws' prom') : fetchOk F l := by
  cases h <;> trivial

end frozen

/-- **THE FETCH RULE for frozen text**: if every message below the run's final fetch view is a data message, every
fetch of the run returns the text image's bytes wherever the text has one. -/
theorem fetch_text {M : List PMsg} {i : Nat} {x z : HX} {A : List (PLabel × Option Nat)}
    (hA : soloSteps (anyFab pstepV2) mpImg M i x A z)
    (hD : ∀ (t : Nat) (m : PMsg), t < z.2.1.wIfv → M[t]? = some m → dataMsg m) : ∀ e ∈ A, fetchOk mpText e.1 := by
  rintro ⟨l, o⟩ he
  cases l with
  | LIFetch b tvs =>
    have hb := solo_fetch_src hA he
    intro j hj hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hmb, hle⟩ := bytesAll_get hb j hj
    rw [hc]
    cases ht : (tvs[j]).1 with
    | zero =>
      rw [ht] at hmb
      simp only [memByte, mpImg, hc, Option.getD_some, Option.some.injEq] at hmb
      rw [hmb]
    | succ t' =>
      rw [ht] at hmb hle
      obtain ⟨m, hm, hbm⟩ := memByte_succ hmb
      rw [dataMsg_text (hD t' m (by omega) hm) hs] at hbm
      cases hbm
  | _ => trivial

theorem mpPs_get {hh : Nat} {p : HState} (hp : mpPs[hh]? = some p) :
    (hh = 0 ∨ hh = 1) ∧ ∃ c, p = hartInit c (mpRegs hh) := by
  match hh, hp with
  | 0, hp => exact ⟨.inl rfl, cpu0, (Option.some.inj hp).symm⟩
  | 1, hp => exact ⟨.inr rfl, cpu1, (Option.some.inj hp).symm⟩
  | n + 2, hp => simp [mpPs] at hp

theorem start_agree {h : Nat} : agree (pinAt h (pcH h 0) false) (mpRegs h) := by
  have : pcH h 0 = BitVec.ofNat 64 (codeBase h) := by simp [pcH]
  rw [this]; exact agree_pf _ _

section verdict

variable {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}

theorem mp_solo (hv : PF.validRun pstepV2 mpImg d0 mpPs M run) {hh : Nat} {p : HState} (hp : mpPs[hh]? = some p) :
    ∃ P0 y, soloSteps (anyFab pstepV2) mpImg M hh (p, psInit, P0) (run.trace hh) y := by
  obtain ⟨hv1, hM⟩ := hv
  obtain ⟨ag, _, P0, _, hs⟩ := validRun_soloD hv1 hh p hp
  exact ⟨P0, _, by rw [← hM]; exact hs⟩

theorem mp_runs {hh : Nat} {p : HState} {P0 : GSet Nat} {tr : List (PLabel × Option Nat)} {y : HX}
    (hp : mpPs[hh]? = some p) (hs : soloSteps (anyFab pstepV2) mpImg M hh (p, psInit, P0) tr y)
    (hf : ∀ e ∈ tr, fetchOk mpText e.1) : Runs (img := mpImg) (M := M) (i := hh) hh 0 (p, psInit, P0) tr := by
  obtain ⟨hh', c, rfl⟩ := mpPs_get hp
  exact run_spec hh' c tr.length (Nat.le_refl _) hs 0 false (mpRegs hh) ixNone rfl bndClean_none start_agree hf

/-- **THE FROZEN-TEXT INVARIANT** (amended item (5)): every message of the final memory is a data message. -/
theorem frozen (hv : PF.validRun pstepV2 mpImg d0 mpPs M run) : ∀ (t : Nat) (m : PMsg), M[t]? = some m → dataMsg m := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro m hm
  have hlt : t < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨hh, ⟨hful, _⟩, _⟩ := (validRun_partition hv).1 (t + 1) (by omega) (by omega)
  cases hp : mpPs[hh]? with
  | none =>
    have : run.fulfils hh = [] := by unfold PFRun.fulfils fulfilsOf; rw [validRun_traceNone hv.1 hp]; rfl
    rw [this] at hful; cases hful
  | some p =>
  obtain ⟨P0, y, hs⟩ := mp_solo hv hp
  unfold PFRun.fulfils fulfilsOf at hful
  obtain ⟨⟨l0, o0⟩, he, het⟩ := List.mem_filterMap.1 hful
  simp only at het
  subst het
  obtain ⟨A, B, htr⟩ := List.append_of_mem he
  unfold PFRun.trace at hs
  rw [htr] at hs
  obtain ⟨z, hA, hB⟩ := solo_split hs
  cases hB with
  | step _ _ _ p' ws' prom' _ _ hst hm1 _ =>
  have hz := Ziccid.memStep_fulfil_gt hm1
  have hfA := fetch_text hA (fun t' m' h1 h2 => ih t' (by omega) m' h2)
  have hAe := solo_append hA (.step _ _ _ p' ws' prom' _ _ hst hm1 (.refl _))
  have hR := mp_runs hp hAe (fun e' he' => by
    rcases List.mem_append.1 he' with h | h
    · exact hfA e' h
    · rw [List.mem_singleton] at h; subst h; exact memStep_some_fetchOk hm1)
  obtain ⟨rfl, hl⟩ := runs_wr (mpPs_get hp).1 hR _ (List.mem_append_right _ (List.mem_singleton_self _)) _ rfl
  simp only at hl
  rcases hl with rfl | rfl
  · simp only [StX] at hm1
    cases hm1 with
    | store _ _ _ _ _ _ _ _ hlog _ _ =>
      simp only [Nat.add_sub_cancel] at hlog; rw [hm] at hlog; exact .inl (Option.some.inj hlog)
  · simp only [StY] at hm1
    cases hm1 with
    | store _ _ _ _ _ _ _ _ hlog _ _ =>
      simp only [Nat.add_sub_cancel] at hlog; rw [hm] at hlog; exact .inr (Option.some.inj hlog)

theorem mp_full (hv : PF.validRun pstepV2 mpImg d0 mpPs M run) (hD : ∀ (t : Nat) (m : PMsg), M[t]? = some m → dataMsg m)
    {hh : Nat} {p : HState} (hp : mpPs[hh]? = some p) :
    ∃ x : HX, Runs (img := mpImg) (M := M) (i := hh) hh 0 x (run.trace hh) ∧ x.2.1 = psInit := by
  obtain ⟨P0, y, hs⟩ := mp_solo hv hp
  exact ⟨_, mp_runs hp hs (fetch_text hs (fun t m _ h => hD t m h)), rfl⟩

/-- **THE TARGET: MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL** (brief item (6); RefTests.lean `mpFF`,
CoreLitMP.lean `lit_mpFF`).  Over every initial device fabric, every final memory and every valid run of machine v2
over the real Sail emission `pstepV2` of the assembled `mpFF` (two harts at their power-on state, `mpPs`; image
`mpImg`): not (hart 1's flag load returned 1 and its data load returned 0).  No premise. -/
theorem sail_mpFF : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 mpImg d0 mpPs M run → ¬ (run.obsLoad 1 0 = some 1 ∧ run.obsLoad 1 1 = some 0) := by
  rintro d0 M run hv ⟨ho0, ho1⟩
  have hD := frozen hv
  have hnc : noCmo M := fun k m hm => by rcases hD k m hm with rfl | rfl <;> rfl
  obtain ⟨_, hR0, _⟩ := mp_full hv hD (hh := 0) rfl
  obtain ⟨x1, hR1, hx1⟩ := mp_full hv hD (hh := 1) rfl
  have hG0 := h0_runs hR0 ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hn1 : ∀ e ∈ run.trace 1, e.2 = none := fun e he => by
    cases ho : e.2 with
    | none => rfl
    | some t => exact absurd (runs_wr (.inr rfl) hR1 e he t ho).1 (by decide)
  have hG1 := h1_runs hnc hR1 hn1 [] ⟨by rw [hx1]; rfl, fun _ => rfl, fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rw [List.nil_append] at hG1
  obtain ⟨tvs0, h0, e0⟩ := Option.map_eq_some_iff.1 ho0
  obtain ⟨tvs1, h1, e1⟩ := Option.map_eq_some_iff.1 ho1
  obtain ⟨rest, hL⟩ : ∃ rest, loadsOf (run.trace 1) = tvs0 :: tvs1 :: rest := by
    rcases hl : loadsOf (run.trace 1) with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rw [hl] at h0 h1
    · cases h0
    · cases h1
    · cases h0; cases h1; exact ⟨rest, rfl⟩
  obtain ⟨s0, b0, r0, s1, b1, r1, rfl, rfl, hr0, hr1, hord⟩ := hG1 _ _ rest hL
  have hv0 : b0 ≠ 0 := fun h => by have := obsOf_b0 e0; rw [h] at this; cases this
  have hv1 : b1 = 0 := BitVec.eq_of_toNat_eq (by have := obsOf_b0 e1; simpa using this)
  have hwf := validRun_traceWf hv
  refine mp_core (img := mpImg) (x := 0x80001000) (y := 0x80002000) hnc (by decide) (by decide) hr0 hv0 hr1 hv1
    (fun _ => hord) ?_ ?_
  · intro k m hm hb
    have hmY : m = msgY := by
      rcases hD k m hm with rfl | rfl
      · cases hb
      · rfl
    subst hmY
    have hlt : k < M.length := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨hh, ⟨hful, _⟩, _⟩ := (validRun_partition hv).1 (k + 1) (by omega) (by omega)
    cases hp : mpPs[hh]? with
    | none =>
      have : run.fulfils hh = [] := by unfold PFRun.fulfils fulfilsOf; rw [validRun_traceNone hv.1 hp]; rfl
      rw [this] at hful; cases hful
    | some p =>
    obtain ⟨_, hR, _⟩ := mp_full hv hD hp
    unfold PFRun.fulfils fulfilsOf at hful
    obtain ⟨⟨l, o⟩, he, het⟩ := List.mem_filterMap.1 hful
    simp only at het
    subst het
    obtain ⟨rfl, hl⟩ := runs_wr (mpPs_get hp).1 hR _ he _ rfl
    simp only at hl
    rcases hl with rfl | rfl
    · have := (hwf 0 _ he).2
      simp only [StX, labelWrite, Nat.add_sub_cancel] at this
      obtain ⟨m', hm', hpa, _⟩ := this
      rw [hm] at hm'; cases hm'; cases hpa
    · obtain ⟨tx, htx, hlt', hmx⟩ := hG0 (k + 1) he
      exact ⟨tx - 1, msgX, hmx, by decide, by omega⟩
  · intro k m hm
    rcases hD k m hm with rfl | rfl <;> decide

end verdict

end Weak.Prom.SailS0

#print axioms Weak.Prom.SailS0.sail_mpFF
#print axioms Weak.Prom.SailS0.frozen
