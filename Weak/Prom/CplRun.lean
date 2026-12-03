/-
Weak/Prom: **the generic completeness kernel, part 3 — machine v2's post-states and the run assembly** (plan of
record rev 2, series U, §2 lane C1; report-5 §3.3, §4.5 step 5).

Moved here with fully qualified names unchanged (namespace `Weak.Prom.Cmp`):
* CmpStep.lean's generic part — byte runs with one timestamp (`uniTvs`, `bytesAll_uni`, `bytesMax_uni_le`,
  `nonFwdMax_uni_le`, `uniTvs_length`, `uniTvs_snd`), the load's and the store's byte folds (`coh_insert`,
  `loadBytes_uni`, `storeBytes_spec`), the answer-free labels `afOk`, `afEff`, `afEff_step`, `afOk_noLoad`;
* CmpMain.lean's `obsLoad_eq`, GENERALISED (its statement named `machRow`/`refRow`/`refObsLoad`, which stay in the
  litmus front end): the hypothesis is that the answered bytes of the load-like entries of `run.trace h` (what
  `machRow` unfolds to) are some byte rows `R`, the conclusion `run.obsLoad h k = (R[k]?).map leVal` (what
  `refObsLoad X h k` unfolded to with `R := refRow X h`: the front end's `bytesVal` was the same fold as `leVal`);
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

theorem uniTvs_length (t : Nat) (vs : List (BitVec 8)) : (uniTvs t vs).length = vs.length := by simp [uniTvs]

theorem uniTvs_snd (t : Nat) (vs : List (BitVec 8)) : (uniTvs t vs).map Prod.snd = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [uniTvs, List.map_cons] at ih ⊢; rw [ih]

/-! ## 2. The load's byte fold -/

theorem coh_insert (ws : PState) (a b : Int) (v : Nat) :
    coh { ws with wCoh := insert ws.wCoh a v } b = if a = b then v else coh ws b := by
  unfold coh
  by_cases h : a = b
  · subst h; simp only [lookupInsert, Option.getD_some, if_true]
  · simp only; rw [lookupInsertNe h, if_neg h]

/-- WHAT A SINGLE-SIZE LOAD'S BYTE FOLD DOES (`aq = false`). -/
theorem loadBytes_uni (vpre t : Nat) :
    ∀ (vs : List (BitVec 8)) (ws : PState) (a : Int),
      (loadBytes false vpre ws a (uniTvs t vs)).wFwd = ws.wFwd ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wRegv = ws.wRegv ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wVcap = ws.wVcap ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wVRel = ws.wVRel ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wVwOld = ws.wVwOld ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wVrNew = ws.wVrNew ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wVwNew = ws.wVwNew ∧
      (loadBytes false vpre ws a (uniTvs t vs)).wIfv = ws.wIfv ∧
      (∀ B, (∀ k, k < vs.length → max vpre (fwdView ws false (a + k) t) ≤ B) →
        (loadBytes false vpre ws a (uniTvs t vs)).wVrOld ≤ max ws.wVrOld B ∧
        (loadBytes false vpre ws a (uniTvs t vs)).wLdv ≤ max ws.wLdv B) ∧
      (∀ b : Int, coh (loadBytes false vpre ws a (uniTvs t vs)) b = coh ws b ∨
        ∃ k, k < vs.length ∧ b = a + k ∧
          coh (loadBytes false vpre ws a (uniTvs t vs)) b = max (coh ws b) (max (max vpre (fwdView ws false b t)) t))
  | [], ws, a => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun B _ => ⟨by simp [uniTvs, loadBytes]; omega,
      by simp [uniTvs, loadBytes]; omega⟩, fun b => .inl rfl⟩
  | v :: vs, ws, a => by
    have hcons : loadBytes false vpre ws a (uniTvs t (v :: vs)) =
        loadBytes false vpre (loadByte ws false vpre a t) (a + 1) (uniTvs t vs) := rfl
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := loadBytes_uni vpre t vs (loadByte ws false vpre a t) (a + 1)
    have hfv : ∀ b, fwdView (loadByte ws false vpre a t) false b t = fwdView ws false b t := fun b => rfl
    rw [hcons]
    refine ⟨i1, i2, i3, i4, i5, i6, i7, i8, fun B hB => ?_, fun b => ?_⟩
    · have h0 := hB 0 (by simp)
      rw [show a + ((0 : Nat) : Int) = a by omega] at h0
      obtain ⟨j1, j2⟩ := i9 B (fun k hk => by
        rw [hfv]
        have := hB (k + 1) (by simp; omega)
        rwa [show a + ((k + 1 : Nat) : Int) = a + 1 + (k : Int) by push_cast; omega] at this)
      have e1 : (loadByte ws false vpre a t).wVrOld = max ws.wVrOld (max vpre (fwdView ws false a t)) := rfl
      have e2 : (loadByte ws false vpre a t).wLdv = max ws.wLdv (max vpre (fwdView ws false a t)) := rfl
      rw [e1] at j1; rw [e2] at j2
      exact ⟨by omega, by omega⟩
    · have hc1 : coh (loadByte ws false vpre a t) b =
          if a = b then max (coh ws a) (max (max vpre (fwdView ws false a t)) t) else coh ws b :=
        coh_insert ws a b _
      rcases i10 b with h | ⟨k, hk, hb, hc⟩
      · rw [h, hc1]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl]
          exact .inr ⟨0, by simp, by simp, rfl⟩
        · rw [if_neg hab]; exact .inl rfl
      · have hab : a ≠ b := by omega
        rw [hc, hc1, if_neg hab, hfv]
        exact .inr ⟨k + 1, by simp; omega, by rw [hb]; push_cast; omega, rfl⟩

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

/-! ## 4. Answer-free labels -/

/-- The labels of S3a that carry no memory answers and fulfil nothing. -/
def afOk : PLabel → Bool
  | LRegW .. | LInstr | LFence .. | LCtrl .. | LFenceI => true
  | _ => false

/-- Their memory half, as a function (Machine.lean `memStep`'s `regW`, `instr`, `fence`, `ctrl`, `fenceI`). -/
def afEff (ws : PState) : PLabel → PState
  | LRegW rd srcs => { ws with wRegv := insert ws.wRegv rd (srcsView ws srcs) }
  | LInstr => { ws with wLdv := 0, wRmw := none }   -- [MachZiccid] keeps `wIfv`
  | LFence pr pw sr sw => fencePost ws pr pw sr sw
  | LCtrl srcs => { ws with wVcap := max (srcsView ws srcs) ws.wVcap }
  | LFenceI => fenceIPost ws
  | _ => ws

theorem afEff_step (img : Image) (log : List PMsg) (i : Nat) (prom : GSet Nat) (ws : PState) (l : PLabel)
    (h : afOk l = true) : memStep img log i prom ws l none (afEff ws l) prom := by
  cases l <;> simp only [afOk] at h <;> first | cases h | skip
  · exact .fence prom ws _ _ _ _
  · exact .fenceI prom ws
  · exact .regW prom ws _ _
  · exact .ctrl prom ws _
  · exact .instr prom ws

theorem afOk_noLoad {l : PLabel} (h : afOk l = true) : PF.loadLikeTvs l = none := by
  cases l <;> simp only [afOk] at h <;> first | rfl | cases h


/-! ## 5. Load observations -/

/-- **THE LOAD OBSERVATIONS ARE THE LOADS' BYTES** (CmpMain.lean, GENERALISED, see the header): when the answered
bytes of the load-like entries of `run.trace h` are the byte rows `R`, the `k`-th observation is the little-endian
value of the `k`-th row. -/
theorem obsLoad_eq {P D : Type} {run : PF.PFRun P D} {h : Nat} {R : List (List Nat)}
    (hrow : (PF.loadsOf (run.trace h)).map (fun tvs => tvs.map (fun tv => tv.2.toNat)) = R) (k : Nat) :
    run.obsLoad h k = (R[k]?).map leVal := by
  unfold PF.PFRun.obsLoad
  rw [← hrow, List.getElem?_map]
  cases (PF.loadsOf (run.trace h))[k]? <;> rfl

/-! ## 6. Lifting a solo run into a machine run -/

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

/-! ## 7. The state phase, hart after hart -/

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
