/-
Weak/Prom: **spike S-0 run 2, the RAM EVENT LEAVES at machine level and the FROZEN-TEXT fetch rule** (brief
`~/dev/weak-orch/promising/SailS0_prompt.txt` item (5) as amended by `SailS0b_prompt.txt`; SailScope §1 L3 (a), (b)).

Program-agnostic facts about machine v2's memory half along a hart's solo run (MachSolo.lean `soloSteps`):
* `solo_split`, `solo_at` — cut a solo run at a prefix / at one entry (its `memStep`);
* `memStep_vle` — the four ordering views `vrOld`, `vwOld`, `vrNew`, `vwNew` never decrease (EVERY arm);
  `solo_vle` (with the Ziccid fetch view `wIfv`);
* `memStep_none_fwd`, `solo_fwd` — a step without a fulfil leaves the forward bank alone;
* `memStep_some_wr` — a step with a fulfil carries a write label;
* `solo_fetch_src` — the RAM FETCH LEAF in the form the frozen-text induction needs: every fetch of a solo run
  returns, per byte, a byte some message at a timestamp `≤ wIfv` at the run's end (or the image at `0`) holds
  (Ziccid's `fetchByteOk`, Machine.lean `memStep.fetch`).
The RAM load / store / fence leaves are the arms themselves read off with CoreKitV.lean's `loadRun_b0`,
`storeRun_mono`, `stPreA_ge`, `ldPre_ge` at the use sites (SailS0Mp.lean).
* Template lists (SailS0Walk.lean `okL`/`pfxL`): `pfxL_all`, `okL_pfxL`, `okL_ex`, `mem_nsl`, `nsl_mem`,
  `loadsOf_nsl`, `pfxL_one` (a template list with ONE load-like template has at most one load-like instance).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Run
import Weak.Prom.CoreLitMP
import Weak.Prom.MachZiccidCyc
import Weak.Prom.MachInval

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom Weak.Prom.PF
open PLabel

/-! ## 1. Cutting solo runs -/

section solo

variable {P : Type} {pst : P → Unit → PLabel → P → Unit → Prop} {img : Image} {M : List PMsg} {i : Nat}

theorem solo_split {x y : P × PState × GSet Nat} {tr1 tr2 : List (PLabel × Option Nat)}
    (h : soloSteps pst img M i x (tr1 ++ tr2) y) : ∃ z, soloSteps pst img M i x tr1 z ∧ soloSteps pst img M i z tr2 y := by
  obtain ⟨z, h1, h2⟩ := soloSteps_take h tr1.length
  exact ⟨z, by simpa using h1, by simpa using h2⟩

theorem solo_at {x y : P × PState × GSet Nat} {tr : List (PLabel × Option Nat)} {e : PLabel × Option Nat}
    (h : soloSteps pst img M i x tr y) (he : e ∈ tr) : ∃ (tr1 tr2 : List (PLabel × Option Nat)) (z z' : P × PState × GSet Nat),
      tr = tr1 ++ e :: tr2 ∧ soloSteps pst img M i x tr1 z ∧ memStep img M i z.2.2 z.2.1 e.1 e.2 z'.2.1 z'.2.2 ∧
      soloSteps pst img M i z' tr2 y := by
  obtain ⟨tr1, tr2, rfl⟩ := List.append_of_mem he
  obtain ⟨z, h1, h2⟩ := solo_split h
  cases h2 with
  | step _ l o p' ws' prom' _ _ _ hm hr => exact ⟨tr1, tr2, z, (p', ws', prom'), rfl, h1, hm, hr⟩

end solo

/-! ## 2. Views never decrease -/

/-- The four ordering views of `a` are below those of `b`. -/
def vle (a b : PState) : Prop :=
  a.wVrOld ≤ b.wVrOld ∧ a.wVwOld ≤ b.wVwOld ∧ a.wVrNew ≤ b.wVrNew ∧ a.wVwNew ≤ b.wVwNew

theorem vle_refl (a : PState) : vle a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem vle_trans {a b c : PState} (h1 : vle a b) (h2 : vle b c) : vle a c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
    Nat.le_trans h1.2.2.2 h2.2.2.2⟩

theorem loadRunV_vle (ws : PState) (aq rl : Bool) (va vi : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    vle ws (loadRunV ws aq rl va vi base tvs) := by
  obtain ⟨_, _, i3, _, _, _, i7, i8, i9, _⟩ := loadBytes_mono aq (max (ldPre ws aq rl va) vi) ws base tvs
  exact ⟨i7, Nat.le_of_eq i3.symm, i8, i9⟩

theorem storeRun_vle (ws : PState) (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    vle ws (storeRun ws rl va fv base n ts) := by
  obtain ⟨_, i2, i3, i4, i5, _⟩ := storeRun_mono ws rl va fv base n ts
  exact ⟨Nat.le_of_eq i2.symm, by rw [i3]; omega, Nat.le_of_eq i4.symm, Nat.le_of_eq i5.symm⟩

theorem acqPost_vle (ws : PState) (aq : Bool) (ts : Nat) : vle ws (acqPost ws aq ts) := by
  cases aq <;> simp only [vle, acqPost, Bool.false_eq_true, if_false, if_true] <;> omega

theorem amoPost_vle (ws : PState) (aq : Bool) (ts : Nat) : vle ws (amoPost ws aq ts) := by
  cases aq <;> simp only [vle, amoPost, Bool.false_eq_true, if_false, if_true] <;> omega

theorem cohRaise_vle : ∀ (ws : PState) (a : Int) (n ts : Nat), vle ws (cohRaise ws a n ts)
  | ws, _, 0, _ => vle_refl ws
  | ws, a, n + 1, ts => cohRaise_vle { ws with wCoh := insert ws.wCoh a (max (coh ws a) ts) } (a + 1) n ts

section arms

variable {img : Image} {i : Nat}

/-- **THE ORDERING VIEWS NEVER DECREASE** (every arm of `memStep`). -/
theorem memStep_vle {log : List PMsg} {prom : GSet Nat} {ws : PState} {l : PLabel} {ots : Option Nat}
    {ws' : PState} {prom' : GSet Nat} (h : memStep img log i prom ws l ots ws' prom') : vle ws ws' := by
  cases h with
  | load aq rl base tvs asrc _ vi _ => exact loadRunV_vle ..
  | store aq rl base data asrc vsrc ts => exact vle_trans (storeRun_vle ..) (acqPost_vle ..)
  | rmw aq rl base tvs data asrc vsrc ts _ _ _ _ _ _ _ vi =>
    exact vle_trans (loadRunV_vle ..) (vle_trans (storeRun_vle ..) (amoPost_vle ..))
  | amoLd aq base tvs asrc _ vi _ => exact loadRunV_vle ..
  | amoSt rl base data asrc vsrc ts R => exact vle_trans (storeRun_vle ..) (amoPost_vle ..)
  | fence pr pw sr sw =>
    simp only [vle, fencePost]; refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩ <;> split <;> omega
  | lr aq rl base tvs asrc _ vi _ => exact loadRunV_vle ..
  | sc aq rl base data asrc vsrc ts R => exact vle_trans (storeRun_vle ..) (acqPost_vle ..)
  | cmo k base len asrc ts =>
    have := cohRaise_vle ws base len ts
    exact ⟨this.1, Nat.le_trans this.2.1 (Nat.le_max_left _ _), this.2.2.1, this.2.2.2⟩
  | _ => exact vle_refl _

/-- A step without a fulfil leaves the forward bank alone. -/
theorem memStep_none_fwd {log : List PMsg} {prom : GSet Nat} {ws : PState} {l : PLabel} {ws' : PState}
    {prom' : GSet Nat} (h : memStep img log i prom ws l none ws' prom') : ws'.wFwd = ws.wFwd := by
  cases h with
  | load aq rl base tvs asrc _ vi _ => exact (loadBytes_mono aq _ ws base tvs).2.1
  | amoLd aq base tvs asrc _ vi _ => exact (loadBytes_mono aq _ ws base tvs).2.1
  | lr aq rl base tvs asrc _ vi _ => exact (loadBytes_mono aq _ ws base tvs).2.1
  | _ => rfl

/-- Is a label a write (`Machine.lean` `labelWrite`)? -/
def isWr (l : PLabel) : Bool := (labelWrite l).isSome

/-- A step with a fulfil carries a write label. -/
theorem memStep_some_wr {log : List PMsg} {prom : GSet Nat} {ws : PState} {l : PLabel} {t : Nat} {ws' : PState}
    {prom' : GSet Nat} (h : memStep img log i prom ws l (some t) ws' prom') : isWr l = true := by
  cases h <;> rfl

end arms

theorem isWr_sil {l : PLabel} (h : isWr l = true) : isSil l = false := by
  cases l <;> first | rfl | cases h

section solo2

variable {P : Type} {pst : P → Unit → PLabel → P → Unit → Prop} {img : Image} {M : List PMsg} {i : Nat}

theorem solo_vle {x y : P × PState × GSet Nat} {tr : List (PLabel × Option Nat)}
    (h : soloSteps pst img M i x tr y) : vle x.2.1 y.2.1 ∧ x.2.1.wIfv ≤ y.2.1.wIfv := by
  induction h with
  | refl => exact ⟨vle_refl _, Nat.le_refl _⟩
  | step x l o p' ws' prom' tr y _ hm _ ih =>
    exact ⟨vle_trans (memStep_vle hm) ih.1, Nat.le_trans (Ziccid.memStep_ifv_mono hm) ih.2⟩

theorem solo_fwd {x y : P × PState × GSet Nat} {tr : List (PLabel × Option Nat)}
    (h : soloSteps pst img M i x tr y) (hn : ∀ e ∈ tr, e.2 = none) : y.2.1.wFwd = x.2.1.wFwd := by
  induction h with
  | refl => rfl
  | step x l o p' ws' prom' tr y _ hm _ ih =>
    have ho : o = none := hn _ (List.mem_cons_self ..)
    subst ho
    exact (ih (fun e he => hn e (List.mem_cons_of_mem _ he))).trans (memStep_none_fwd hm)

/-- **THE RAM FETCH LEAF** (Ziccid): every fetch of a solo run returns, per byte, what memory holds at a timestamp
at most the fetch view at the run's end. -/
theorem solo_fetch_src {x y : P × PState × GSet Nat} {tr : List (PLabel × Option Nat)}
    (h : soloSteps pst img M i x tr y) {b : Int} {tvs : List (Nat × BitVec 8)} {o : Option Nat}
    (he : (LIFetch b tvs, o) ∈ tr) :
    bytesAll (fun a t v => memByte img M t a = some v ∧ t ≤ y.2.1.wIfv) b tvs := by
  obtain ⟨_, _, z, ⟨p', ws', pr'⟩, _, _, hm, h2⟩ := solo_at h he
  have hle := (solo_vle h2).2
  cases hm with
  | fetch _ _ vf _ _ hok =>
    exact bytesAll_mono (fun a t v hp => ⟨hp.1, Nat.le_trans hp.2.1 hle⟩) b tvs hok

end solo2

/-! ## 3. Template lists -/

theorem okL_pfxL : ∀ {ts : List Tm} {ls : List PLabel}, okL ts ls → pfxL ts ls
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, okL_pfxL h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pfxL_all {Q : PLabel → Prop} : ∀ {ts : List Tm} {ls : List PLabel}, pfxL ts ls →
    (∀ T ∈ ts, ∀ l, T.ok l → Q l) → ∀ l ∈ ls, Q l
  | _, [], _, _, _, hl => by cases hl
  | T :: ts, l :: ls, h, hQ, l', hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hQ T (List.mem_cons_self ..) _ h.1
    · exact pfxL_all h.2 (fun T' hT' => hQ T' (List.mem_cons_of_mem _ hT')) l' hl
  | [], _ :: _, h, _, _, _ => h.elim

theorem okL_ex : ∀ {ts : List Tm} {ls : List PLabel}, okL ts ls → ∀ T ∈ ts, ∃ l ∈ ls, T.ok l
  | [], _, _, _, hT => by cases hT
  | T :: ts, l :: ls, h, T', hT => by
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨l, List.mem_cons_self .., h.1⟩
    · obtain ⟨l', h1, h2⟩ := okL_ex h.2 T' hT
      exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩
  | _ :: _, [], h, _, _ => h.elim

theorem mem_nsl : ∀ {tr : List (PLabel × Option Nat)} {l : PLabel}, l ∈ nsl tr → ∃ o, (l, o) ∈ tr
  | [], _, h => by cases h
  | (l0, o0) :: tr, l, h => by
    simp only [nsl, labL, List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases h
      · rw [List.mem_singleton] at h; subst h; exact ⟨o0, List.mem_cons_self ..⟩
    · obtain ⟨o, ho⟩ := mem_nsl h; exact ⟨o, List.mem_cons_of_mem _ ho⟩

theorem nsl_mem : ∀ {tr : List (PLabel × Option Nat)} {e : PLabel × Option Nat}, e ∈ tr → isSil e.1 = false →
    e.1 ∈ nsl tr
  | [], _, h, _ => by cases h
  | (l0, o0) :: tr, e, h, hs => by
    simp only [nsl, labL, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · left; simp only at hs; rw [hs]; exact List.mem_singleton_self _
    · exact .inr (nsl_mem h hs)

theorem loadLike_sil {l : PLabel} (h : isSil l = true) : loadLikeTvs l = none := by
  cases l <;> first | rfl | cases h

theorem loadsOf_nsl : ∀ tr : List (PLabel × Option Nat), loadsOf tr = (nsl tr).filterMap loadLikeTvs
  | [] => rfl
  | (l, o) :: tr => by
    simp only [loadsOf, List.filterMap_cons, nsl, labL, List.filterMap_append] at *
    rw [← loadsOf_nsl tr]
    unfold loadsOf
    by_cases hs : isSil l = true
    · simp only [hs, if_true, List.filterMap_nil, List.nil_append, loadLike_sil hs]
    · simp only [hs, Bool.false_eq_true, if_false, List.filterMap_cons, List.filterMap_nil]
      cases loadLikeTvs l <;> rfl

/-- A template with no load-like instance. -/
def noLd (T : Tm) : Prop := ∀ l, T.ok l → loadLikeTvs l = none

/-- **At most one load-like instance**: a prefix of `ts1 ++ T :: ts2` (no load-like template in `ts1`, `ts2`)
has no load-like instance, or exactly one, an instance of `T`. -/
theorem pfxL_one {T : Tm} : ∀ {ts1 ts2 : List Tm} {ls : List PLabel}, pfxL (ts1 ++ T :: ts2) ls →
    (∀ T' ∈ ts1, noLd T') → (∀ T' ∈ ts2, noLd T') →
    ls.filterMap loadLikeTvs = [] ∨ ∃ l ∈ ls, T.ok l ∧ ls.filterMap loadLikeTvs = (loadLikeTvs l).toList
  | _, _, [], _, _, _ => .inl rfl
  | [], ts2, l :: ls, h, _, h2 => by
    refine .inr ⟨l, List.mem_cons_self .., h.1, ?_⟩
    have := pfxL_all h.2 (fun T' hT' l' hl' => h2 T' hT' l' hl')
    rw [List.filterMap_cons]
    cases hl : loadLikeTvs l with
    | none => simp only [Option.toList_none]; exact List.filterMap_eq_nil_iff.2 (fun a ha => by rw [this a ha])
    | some tvs =>
      simp only [Option.toList_some]
      rw [List.filterMap_eq_nil_iff.2 (fun a ha => by rw [this a ha])]
  | T0 :: ts1, ts2, l :: ls, h, h1, h2 => by
    have hl : loadLikeTvs l = none := h1 T0 (List.mem_cons_self ..) l h.1
    rw [List.filterMap_cons, hl]
    rcases pfxL_one h.2 (fun T' hT' => h1 T' (List.mem_cons_of_mem _ hT')) h2 with e | ⟨l', h3, h4, h5⟩
    · exact .inl e
    · exact .inr ⟨l', List.mem_cons_of_mem _ h3, h4, h5⟩

/-! ## 4. Words of a byte run -/

theorem bytesAll_get {Q : Int → Nat → BitVec 8 → Prop} : ∀ {a : Int} {tvs : List (Nat × BitVec 8)},
    bytesAll Q a tvs → ∀ j (hj : j < tvs.length), Q (a + j) (tvs[j]).1 (tvs[j]).2
  | _, [], _, j, hj => absurd hj (by simp)
  | a, (t, v) :: r, h, 0, _ => by simpa using h.1
  | a, (t, v) :: r, h, j + 1, hj => by
    have := bytesAll_get h.2 j (by simp at hj; omega)
    rw [show a + ((j + 1 : Nat) : Int) = a + 1 + (j : Int) by omega]
    simpa using this

end Weak.Prom.SailS0
