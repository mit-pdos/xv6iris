/-
Weak/Prom: **the generic completeness kernel, part 3 — machine v2's post-states and the run assembly** (plan of
record rev 2, series U, §2 lane C1; report-5 §3.3, §4.5 step 5).

Moved here with fully qualified names unchanged (namespace `Weak.Prom.Cmp`):
* CmpStep.lean's generic part — byte runs with one timestamp (`uniTvs`, `bytesAll_uni`, `bytesMax_uni_le`,
  `nonFwdMax_uni_le`, `uniTvs_snd`), the store's byte fold (`coh_insert`, `storeBytes_spec`);
* CmpRun.lean's `set_self_of`, `traceOf_st`, and `solo_lift`/`statePhase`, GENERALISED from the litmus program
  half (fabric `Unit`) to ANY program half `pstep : P → D → PLabel → P → D → Prop` run at a FIXED fabric `d0`: a
  hart's solo run is `soloSteps (fun p _ l p' _ => pstep p d0 l p' d0)` (MachSolo.lean), the configuration's fabric
  is `d0` (new hypotheses `cfg.pcDev = d0` of `solo_lift`, `c0.pcDev = d0` of `statePhase`), and `statePhase` also
  returns `cfg.pcDev = d0`.  The litmus instance (deleted at PURGE) was its program half with `d0 := ()` (Unit eta).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.CplRef
import Weak.Prom.Run

namespace Weak.Prom.Cmp

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom
open PLabel

/-! ## 1. Byte runs with one timestamp -/

/-- The answers of a single-size load: every byte from timestamp `t`. -/
def uniTvs (t : Nat) (vs : List (BitVec 8)) : List (Nat × BitVec 8) := vs.map (fun v => (t, v))

theorem bytesAll_uni (P : Int → Nat → BitVec 8 → Prop) (t : Nat) :
    ∀ (vs : List (BitVec 8)) (a : Int), (∀ (k : Nat) v, vs[k]? = some v → P (a + k) t v) →
      bytesAll P a (uniTvs t vs)
  | [], _, _ => trivial
  | v :: vs, a, h => by
    have h0 := h 0 v rfl
    rw [show a + ((0 : Nat) : Int) = a by omega] at h0
    refine ⟨h0, bytesAll_uni P t vs (a + 1) (fun k v' hk => ?_)⟩
    have := h (k + 1) v' (by simpa using hk)
    rw [show a + 1 + (k : Int) = a + ((k + 1 : Nat) : Int) by push_cast; omega]
    exact this

theorem bytesMax_uni_le (f : Int → Nat → Nat) (t B : Nat) :
    ∀ (vs : List (BitVec 8)) (a : Int), (∀ k, k < vs.length → f (a + k) t ≤ B) →
      bytesMax f a (uniTvs t vs) ≤ B
  | [], _, _ => Nat.zero_le _
  | v :: vs, a, h => by
    simp only [uniTvs, List.map_cons, bytesMax]
    have h0 := h 0 (by simp)
    rw [show a + ((0 : Nat) : Int) = a by omega] at h0
    have ih := bytesMax_uni_le f t B vs (a + 1) (fun k hk => by
      have := h (k + 1) (by simp; omega)
      rwa [show a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) by push_cast; omega] at this)
    simp only [uniTvs] at ih
    omega

theorem nonFwdMax_uni_le (ws : PState) (t : Nat) (vs : List (BitVec 8)) (a : Int) :
    nonFwdMax ws a (uniTvs t vs) ≤ t :=
  bytesMax_uni_le _ t t vs a (fun k _ => by split <;> omega)

theorem uniTvs_snd (t : Nat) (vs : List (BitVec 8)) : (uniTvs t vs).map Prod.snd = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [uniTvs, List.map_cons] at ih ⊢; rw [ih]

/-! ## 2. Coherence after an insert -/

theorem coh_insert (ws : PState) (a b : Int) (v : Nat) :
    coh { ws with wCoh := insert ws.wCoh a v } b = if a = b then v else coh ws b := by
  unfold coh
  by_cases h : a = b
  · subst h; simp only [lookupInsert, Option.getD_some, if_true]
  · simp only; rw [lookupInsertNe h, if_neg h]

/-! ## 3. The store's byte fold -/

theorem storeBytes_spec : ∀ (n : Nat) (ws : PState) (a : Int) (ts fv : Nat),
    (∀ b : Int, coh (storeBytes ws a n ts fv) b = if a ≤ b ∧ b < a + n then max (coh ws b) ts else coh ws b) ∧
    (∀ b : Int, get? (storeBytes ws a n ts fv).wFwd b = if a ≤ b ∧ b < a + n then some (ts, fv) else get? ws.wFwd b) ∧
    (storeBytes ws a n ts fv).wRegv = ws.wRegv ∧ (storeBytes ws a n ts fv).wVcap = ws.wVcap ∧
    (storeBytes ws a n ts fv).wVrOld = ws.wVrOld ∧ (storeBytes ws a n ts fv).wVwOld = ws.wVwOld ∧
    (storeBytes ws a n ts fv).wVrNew = ws.wVrNew ∧ (storeBytes ws a n ts fv).wVwNew = ws.wVwNew ∧
    (storeBytes ws a n ts fv).wLdv = ws.wLdv ∧ (storeBytes ws a n ts fv).wIfv = ws.wIfv ∧
    (storeBytes ws a n ts fv).wVRel = ws.wVRel
  | 0, ws, a, ts, fv => ⟨fun b => by simp only [storeBytes]; rw [if_neg (by omega)],
      fun b => by simp only [storeBytes]; rw [if_neg (by omega)], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, ws, a, ts, fv => by
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := storeBytes_spec n
      { ws with wCoh := insert ws.wCoh a (max (coh ws a) ts), wFwd := insert ws.wFwd a (ts, fv) } (a + 1) ts fv
    simp only [storeBytes]
    refine ⟨fun b => ?_, fun b => ?_, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩
    · rw [i1 b]
      have hc : coh { ws with wCoh := insert ws.wCoh a (max (coh ws a) ts), wFwd := insert ws.wFwd a (ts, fv) } b =
          if a = b then max (coh ws a) ts else coh ws b := coh_insert ws a b _
      rw [hc]
      by_cases h2 : a = b
      · subst h2
        rw [if_neg (by omega : ¬ (a + 1 ≤ a ∧ a < a + 1 + (n : Int))), if_pos rfl, if_pos (by omega)]
      · rw [if_neg h2]
        by_cases h1 : a + 1 ≤ b ∧ b < a + 1 + n
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · rw [i2 b]
      by_cases h1 : a + 1 ≤ b ∧ b < a + 1 + n
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : a = b
        · subst h2; simp only; rw [lookupInsert, if_pos (by omega)]
        · simp only; rw [lookupInsertNe h2, if_neg (by omega)]

/-! ## 4. Lifting a solo run into a machine run -/

theorem set_self_of {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : l.set i a = l := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 h
  rw [← he, List.set_getElem_self]

/-- A SOLO RUN AT THE FABRIC `d0` LIFTS to a run of state events of the machine (CmpRun.lean, GENERALISED from
the litmus program half to any program half `pstep`, see the header). -/
theorem solo_lift {P D : Type} {pstep : P → D → PLabel → P → D → Prop} {d0 : D} {img : Image} {M : List PMsg}
    {i : Nat} :
    ∀ {x y : P × PState × GSet Nat} {tr : List (PLabel × Option Nat)},
      soloSteps (fun p _ l p' _ => pstep p d0 l p' d0) img M i x tr y →
    ∀ (cfg : PCfg P D), cfg.pcImg = img → cfg.pcLog = M → cfg.pcDev = d0 →
      cfg.pcAgs[i]? = some ⟨x.1, x.2.1, x.2.2⟩ →
      pmSteps pstep cfg (tr.map (fun e => PEvt.st i e.1 e.2))
        ⟨cfg.pcImg, cfg.pcLog, cfg.pcDev, cfg.pcAgs.set i ⟨y.1, y.2.1, y.2.2⟩⟩ := by
  intro x y tr hs
  induction hs with
  | refl x =>
    intro cfg _ _ _ hag
    rw [set_self_of hag]
    exact .refl _
  | step x l ots p' ws' prom' tr y hp hm _ ih =>
    intro cfg himg hlog hdev hag
    have hp' : pstep x.1 cfg.pcDev l p' d0 := by rw [hdev]; exact hp
    have hstep : pmStep pstep cfg (.st i l ots) ⟨cfg.pcImg, cfg.pcLog, d0, cfg.pcAgs.set i ⟨p', ws', prom'⟩⟩ :=
      .state cfg i ⟨x.1, x.2.1, x.2.2⟩ l ots p' d0 ws' prom' hag hp' (by rw [himg, hlog]; exact hm)
    have ih' := ih ⟨cfg.pcImg, cfg.pcLog, d0, cfg.pcAgs.set i ⟨p', ws', prom'⟩⟩ himg hlog rfl
      (getElem?_set_eq_of hag)
    simp only [List.set_set] at ih'
    rw [hdev]
    exact .step _ _ _ _ _ hstep ih'

theorem traceOf_st (h i : Nat) : ∀ tr : List (PLabel × Option Nat),
    traceOf h (tr.map (fun e => PEvt.st i e.1 e.2)) = if i = h then tr else []
  | [] => by split <;> rfl
  | e :: tr => by
    simp only [List.map_cons, traceOf, traceOf_st h i tr]
    split <;> rfl

/-! ## 5. The state phase, hart after hart -/

/-- THE STATE PHASE (CmpRun.lean, GENERALISED from the litmus program half to any program half `pstep` at the
fabric `d0`, see the header): from a configuration `c0` whose agents `i < H` are `(L0 i, psInit, PS i)`, run each
hart's solo run at `d0` in turn; image, log and fabric are kept, every event is a state event, and the first `k`
harts end with no promise and their goal `G`. -/
theorem statePhase {P D : Type} {pstep : P → D → PLabel → P → D → Prop} {d0 : D} {M : List PMsg} {img : Image}
    {H : Nat} (G : Nat → PF.Trace → P → PState → Prop) (PS : Nat → GSet Nat) (L0 : Nat → P) (c0 : PCfg P D)
    (himg : c0.pcImg = img) (hlog : c0.pcLog = M) (hdev : c0.pcDev = d0) (hlen : c0.pcAgs.length = H)
    (hag : ∀ i, i < H → c0.pcAgs[i]? = some ⟨L0 i, psInit, PS i⟩)
    (hsolo : ∀ i, i < H → ∃ tr p' ws', soloSteps (fun p _ l p' _ => pstep p d0 l p' d0) img M i
      (L0 i, psInit, PS i) tr (p', ws', ∅) ∧ G i tr p' ws') :
    ∀ k, k ≤ H → ∃ evs cfg, pmSteps pstep c0 evs cfg ∧ cfg.pcImg = img ∧ cfg.pcLog = M ∧ cfg.pcDev = d0 ∧
      cfg.pcAgs.length = H ∧
      (∀ i, i < k → ∃ p' ws', cfg.pcAgs[i]? = some ⟨p', ws', ∅⟩ ∧ G i (traceOf i evs) p' ws') ∧
      (∀ i, k ≤ i → cfg.pcAgs[i]? = c0.pcAgs[i]?) ∧ (∀ i, k ≤ i → traceOf i evs = []) ∧
      (∀ e ∈ evs, e.isSt = true)
  | 0, _ => ⟨[], c0, .refl _, himg, hlog, hdev, hlen, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl,
      fun _ _ => rfl, fun e he => absurd he (List.not_mem_nil)⟩
  | k + 1, hk => by
    obtain ⟨evs, cfg, hs, himg', hlog', hdev', hlen', hdone, hrest, htr, hst⟩ := statePhase (pstep := pstep)
      G PS L0 c0 himg hlog hdev hlen hag hsolo k (by omega)
    obtain ⟨tr, p', ws', hsol, hG⟩ := hsolo k (by omega)
    have hagk : cfg.pcAgs[k]? = some ⟨(L0 k, psInit, PS k).1, (L0 k, psInit, PS k).2.1, (L0 k, psInit, PS k).2.2⟩ := by
      rw [hrest k (Nat.le_refl _)]; exact hag k (by omega)
    have hlift := solo_lift (pstep := pstep) (d0 := d0) hsol cfg himg' hlog' hdev' hagk
    refine ⟨evs ++ tr.map (fun e => PEvt.st k e.1 e.2), _, pmSteps_append hs hlift, himg', hlog', hdev',
      by simp [hlen'], fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun e he => ?_⟩
    · rw [traceOf_append, traceOf_st]
      by_cases hik : i = k
      · subst hik
        refine ⟨p', ws', ?_, ?_⟩
        · simp only; rw [List.getElem?_set_self (by rw [hlen']; omega)]
        · rw [htr i (Nat.le_refl _), if_pos rfl, List.nil_append]; exact hG
      · obtain ⟨lq, wq, h1, h2⟩ := hdone i (by omega)
        refine ⟨lq, wq, ?_, ?_⟩
        · simp only; rw [List.getElem?_set_ne (Ne.symm hik)]; exact h1
        · rw [if_neg (Ne.symm hik), List.append_nil]; exact h2
    · simp only; rw [List.getElem?_set_ne (by omega)]; exact hrest i (by omega)
    · rw [traceOf_append, traceOf_st, htr i (by omega), if_neg (by omega)]; rfl
    · rcases List.mem_append.1 he with he | he
      · exact hst e he
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 he; rfl

end Weak.Prom.Cmp
