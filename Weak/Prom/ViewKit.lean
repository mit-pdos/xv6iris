/-
Weak/Prom: **view facts of machine v2's post-states** (plan of record rev 2, series U, §2 lane E).

Moved here unchanged (fully qualified names kept) so that the Sail line no longer imports the Core family:
* CoreKitV.lean §§1–4 view lemmas — load posts (`loadBytes_mono`, `loadRun_b0`, `loadRun_mono`, `coh_insert_*`,
  `fwdView_empty`), pre-views (`ldPre_ge`, `stPreA_ge`), store posts (`storeBytes_mono`, `storeRun_mono`,
  `acqPost_false`), reads (`writesIn_mono`, `writesIn_of`, `loadOk_b0`), `byteAt_eq`;
* CoreFwd.lean `storeBytes_fwd'`; MachNota.lean `Mach.loadBytes_fields`, `Mach.loadRunV_fwd`;
* of CoreKitV.lean §7's `@[simp]` field equations, ONLY those whose head is a machine-v2 function (`fencePost`,
  `storeRun`, `acqPost`, `loadRun`, `amoPost`, `psInit`, `srcsView`, `dsrcView`); the ones about the Core kit's
  own posts (`instrR`, `regWP`, `ctrlP`, `qPost`, `qPosts`) and `Mach.srcR` were not moved (deleted at PURGE).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.Machine

namespace Weak.Prom.PF

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image Dsrc)
open Weak.Prom
open PLabel

/-! ## 1. Load posts -/

theorem coh_insert_ge (ws : PState) (a x : Int) (v : Nat) (hv : coh ws a ≤ v) :
    coh ws x ≤ coh { ws with wCoh := insert ws.wCoh a v } x := by
  unfold coh
  by_cases h : a = x
  · subst h; simp only [lookupInsert, Option.getD_some]; exact hv
  · simp only; rw [lookupInsertNe h]; exact Nat.le_refl _

theorem coh_insert_self (ws : PState) (a : Int) (v : Nat) : coh { ws with wCoh := insert ws.wCoh a v } a = v := by
  unfold coh; simp only [lookupInsert, Option.getD_some]

/-- The fields a load's byte fold leaves alone or raises. -/
theorem loadBytes_mono (aq : Bool) (vpre : Nat) : ∀ (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)),
    (loadBytes aq vpre ws a tvs).wRegv = ws.wRegv ∧ (loadBytes aq vpre ws a tvs).wFwd = ws.wFwd ∧
    (loadBytes aq vpre ws a tvs).wVwOld = ws.wVwOld ∧ (loadBytes aq vpre ws a tvs).wVcap = ws.wVcap ∧
    (loadBytes aq vpre ws a tvs).wVRel = ws.wVRel ∧ (loadBytes aq vpre ws a tvs).wRes = ws.wRes ∧
    ws.wVrOld ≤ (loadBytes aq vpre ws a tvs).wVrOld ∧ ws.wVrNew ≤ (loadBytes aq vpre ws a tvs).wVrNew ∧
    ws.wVwNew ≤ (loadBytes aq vpre ws a tvs).wVwNew ∧ ws.wLdv ≤ (loadBytes aq vpre ws a tvs).wLdv ∧
    (∀ x, coh ws x ≤ coh (loadBytes aq vpre ws a tvs) x) ∧
    (aq = false → (loadBytes aq vpre ws a tvs).wVrNew = ws.wVrNew ∧ (loadBytes aq vpre ws a tvs).wVwNew = ws.wVwNew)
  | ws, _, [] => ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      fun _ => Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | ws, a, (t, _) :: r => by
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := loadBytes_mono aq vpre (loadByte ws aq vpre a t) (a + 1) r
    simp only [loadBytes]
    refine ⟨i1, i2, i3, i4, i5, i6, ?_, ?_, ?_, ?_, fun x => Nat.le_trans ?_ (i11 x), fun haq => ?_⟩
    · exact Nat.le_trans (by simp only [loadByte]; omega) i7
    · exact Nat.le_trans (by simp only [loadByte]; split <;> omega) i8
    · exact Nat.le_trans (by simp only [loadByte]; split <;> omega) i9
    · exact Nat.le_trans (by simp only [loadByte]; omega) i10
    · exact coh_insert_ge ws a x _ (by omega)
    · obtain ⟨j1, j2⟩ := i12 haq
      subst haq
      exact ⟨by rw [j1]; rfl, by rw [j2]; rfl⟩

/-- **(X4) at byte 0**: the post-view `max vpre (fwdView t)` of byte 0 is below `wLdv`, `vrOld` and `coh base` after
the load (and below both new-floors for an acquire, rule 5); the raw timestamp is below `coh base`. -/
theorem loadRun_b0 (ws : PState) (aq rl : Bool) (va : Nat) (base : Int) (t : Nat) (v : BitVec 8)
    (r : List (Nat × BitVec 8)) :
    max (ldPre ws aq rl va) (fwdView ws aq base t) ≤ (loadRun ws aq rl va base ((t, v) :: r)).wLdv ∧
    max (ldPre ws aq rl va) (fwdView ws aq base t) ≤ (loadRun ws aq rl va base ((t, v) :: r)).wVrOld ∧
    max (ldPre ws aq rl va) (fwdView ws aq base t) ≤ coh (loadRun ws aq rl va base ((t, v) :: r)) base ∧
    t ≤ coh (loadRun ws aq rl va base ((t, v) :: r)) base ∧
    (aq = true → max (ldPre ws aq rl va) (fwdView ws aq base t) ≤ (loadRun ws aq rl va base ((t, v) :: r)).wVrNew ∧
      max (ldPre ws aq rl va) (fwdView ws aq base t) ≤ (loadRun ws aq rl va base ((t, v) :: r)).wVwNew) := by
  obtain ⟨_, _, _, _, _, _, i7, i8, i9, i10, i11, _⟩ :=
    loadBytes_mono aq (ldPre ws aq rl va) (loadByte ws aq (ldPre ws aq rl va) base t) (base + 1) r
  have hc := i11 base
  have hcs : coh (loadByte ws aq (ldPre ws aq rl va) base t) base =
      max (coh ws base) (max (max (ldPre ws aq rl va) (fwdView ws aq base t)) t) := coh_insert_self ws base _
  rw [hcs] at hc
  have e1 : (loadRun ws aq rl va base ((t, v) :: r)).wLdv =
      (loadBytes aq (ldPre ws aq rl va) (loadByte ws aq (ldPre ws aq rl va) base t) (base + 1) r).wLdv := rfl
  have e2 : (loadRun ws aq rl va base ((t, v) :: r)).wVrOld =
      (loadBytes aq (ldPre ws aq rl va) (loadByte ws aq (ldPre ws aq rl va) base t) (base + 1) r).wVrOld := rfl
  have e3 : coh (loadRun ws aq rl va base ((t, v) :: r)) base =
      coh (loadBytes aq (ldPre ws aq rl va) (loadByte ws aq (ldPre ws aq rl va) base t) (base + 1) r) base := rfl
  have e4 : (loadRun ws aq rl va base ((t, v) :: r)).wVrNew =
      (loadBytes aq (ldPre ws aq rl va) (loadByte ws aq (ldPre ws aq rl va) base t) (base + 1) r).wVrNew := rfl
  have e5 : (loadRun ws aq rl va base ((t, v) :: r)).wVwNew =
      (loadBytes aq (ldPre ws aq rl va) (loadByte ws aq (ldPre ws aq rl va) base t) (base + 1) r).wVwNew := rfl
  have l7 : (loadByte ws aq (ldPre ws aq rl va) base t).wVrOld =
      max ws.wVrOld (max (ldPre ws aq rl va) (fwdView ws aq base t)) := rfl
  have l10 : (loadByte ws aq (ldPre ws aq rl va) base t).wLdv =
      max ws.wLdv (max (ldPre ws aq rl va) (fwdView ws aq base t)) := rfl
  rw [e1, e2, e3, e4, e5]
  rw [l7] at i7
  rw [l10] at i10
  refine ⟨by omega, by omega, by omega, by omega, fun haq => ?_⟩
  subst haq
  have l8 : (loadByte ws true (ldPre ws true rl va) base t).wVrNew =
      max ws.wVrNew (max (ldPre ws true rl va) (fwdView ws true base t)) := rfl
  have l9 : (loadByte ws true (ldPre ws true rl va) base t).wVwNew =
      max ws.wVwNew (max (ldPre ws true rl va) (fwdView ws true base t)) := rfl
  rw [l8] at i8
  rw [l9] at i9
  exact ⟨by omega, by omega⟩

/-- The fields a run-level load leaves alone or raises. -/
theorem loadRun_mono (ws : PState) (aq rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws aq rl va base tvs).wRegv = ws.wRegv ∧ (loadRun ws aq rl va base tvs).wFwd = ws.wFwd ∧
    (loadRun ws aq rl va base tvs).wVwOld = ws.wVwOld ∧ (loadRun ws aq rl va base tvs).wVcap = max va ws.wVcap ∧
    (rl = false → (loadRun ws aq rl va base tvs).wVRel = ws.wVRel) ∧ (loadRun ws aq rl va base tvs).wRes = ws.wRes ∧
    ws.wVrOld ≤ (loadRun ws aq rl va base tvs).wVrOld ∧ ws.wVrNew ≤ (loadRun ws aq rl va base tvs).wVrNew ∧
    ws.wVwNew ≤ (loadRun ws aq rl va base tvs).wVwNew ∧ ws.wLdv ≤ (loadRun ws aq rl va base tvs).wLdv ∧
    (∀ x, coh ws x ≤ coh (loadRun ws aq rl va base tvs) x) ∧
    (aq = false → (loadRun ws aq rl va base tvs).wVrNew = ws.wVrNew ∧
      (loadRun ws aq rl va base tvs).wVwNew = ws.wVwNew) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := loadBytes_mono aq (ldPre ws aq rl va) ws base tvs
  unfold loadRun
  refine ⟨i1, i2, i3, by simp only; rw [i4], fun hrl => by subst hrl; simp only [Bool.false_eq_true, if_false]; exact i5,
    i6, i7, i8, i9, i10, fun x => i11 x, i12⟩

theorem fwdView_empty {ws : PState} {aq : Bool} {a : Int} {t : Nat} (h : ws.wFwd = ∅) : fwdView ws aq a t = t := by
  unfold fwdView; rw [h, lookupEmpty]

/-! ## 2. Pre-views -/

theorem ldPre_ge (ws : PState) (aq rl : Bool) (va : Nat) :
    va ≤ ldPre ws aq rl va ∧ ws.wVrNew ≤ ldPre ws aq rl va ∧ (aq = true → ws.wVRel ≤ ldPre ws aq rl va) := by
  unfold ldPre
  refine ⟨by omega, by omega, fun h => by subst h; simp only [if_true]; omega⟩

theorem stPreA_ge (ws : PState) (aq rl : Bool) (va vd : Nat) :
    va ≤ stPreA ws aq rl va vd ∧ vd ≤ stPreA ws aq rl va vd ∧ ws.wVcap ≤ stPreA ws aq rl va vd ∧
    ws.wVwNew ≤ stPreA ws aq rl va vd ∧
    (rl = true → ws.wVrOld ≤ stPreA ws aq rl va vd ∧ ws.wVwOld ≤ stPreA ws aq rl va vd) := by
  unfold stPreA stPre
  refine ⟨by omega, by omega, by omega, by omega, fun h => by subst h; simp only [if_true]; omega⟩

/-! ## 3. Store and AMO posts -/

theorem storeBytes_fwd' : ∀ (ws : PState) (a : Int) (n ts fv : Nat) (b : Int),
    get? (storeBytes ws a n ts fv).wFwd b = if a ≤ b ∧ b < a + n then some (ts, fv) else get? ws.wFwd b
  | ws, a, 0, ts, fv, b => by simp only [storeBytes]; rw [if_neg (by omega)]
  | ws, a, n + 1, ts, fv, b => by
    simp only [storeBytes]
    rw [storeBytes_fwd' _ (a + 1) n ts fv b]
    by_cases h1 : a + 1 ≤ b ∧ b < a + 1 + n
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : a = b
      · subst h2; rw [lookupInsert, if_pos (by omega)]
      · rw [lookupInsertNe h2, if_neg (by omega)]

theorem storeBytes_mono : ∀ (ws : PState) (a : Int) (n ts fv : Nat),
    (storeBytes ws a n ts fv).wRegv = ws.wRegv ∧ (storeBytes ws a n ts fv).wVrOld = ws.wVrOld ∧
    (storeBytes ws a n ts fv).wVwOld = ws.wVwOld ∧ (storeBytes ws a n ts fv).wVrNew = ws.wVrNew ∧
    (storeBytes ws a n ts fv).wVwNew = ws.wVwNew ∧ (storeBytes ws a n ts fv).wVcap = ws.wVcap ∧
    (storeBytes ws a n ts fv).wVRel = ws.wVRel ∧ (storeBytes ws a n ts fv).wLdv = ws.wLdv ∧
    (storeBytes ws a n ts fv).wRes = ws.wRes ∧
    (∀ x, coh ws x ≤ coh (storeBytes ws a n ts fv) x) ∧
    (∀ j : Nat, j < n → ts ≤ coh (storeBytes ws a n ts fv) (a + j))
  | ws, _, 0, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _, fun j hj => by omega⟩
  | ws, a, n + 1, ts, fv => by
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ :=
      storeBytes_mono { ws with wCoh := insert ws.wCoh a (max (coh ws a) ts), wFwd := insert ws.wFwd a (ts, fv) }
        (a + 1) n ts fv
    simp only [storeBytes]
    refine ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, fun x => Nat.le_trans ?_ (i10 x), fun j hj => ?_⟩
    · have := coh_insert_ge ws a x (max (coh ws a) ts) (by omega)
      unfold coh at this ⊢; exact this
    · cases j with
      | zero =>
        rw [show a + ((0 : Nat) : Int) = a by omega]
        refine Nat.le_trans ?_ (i10 a)
        unfold coh; simp only [lookupInsert, Option.getD_some]; omega
      | succ j =>
        have := i11 j (by omega)
        rw [show a + 1 + (j : Int) = a + ((j + 1 : Nat) : Int) by omega] at this
        exact this

theorem storeRun_mono (ws : PState) (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wRegv = ws.wRegv ∧ (storeRun ws rl va fv base n ts).wVrOld = ws.wVrOld ∧
    (storeRun ws rl va fv base n ts).wVwOld = max ws.wVwOld ts ∧
    (storeRun ws rl va fv base n ts).wVrNew = ws.wVrNew ∧ (storeRun ws rl va fv base n ts).wVwNew = ws.wVwNew ∧
    (storeRun ws rl va fv base n ts).wVcap = max va ws.wVcap ∧
    (storeRun ws rl va fv base n ts).wVRel = (if rl then max ws.wVRel ts else ws.wVRel) ∧
    (storeRun ws rl va fv base n ts).wLdv = ws.wLdv ∧ (storeRun ws rl va fv base n ts).wRes = ws.wRes ∧
    (∀ x, coh ws x ≤ coh (storeRun ws rl va fv base n ts) x) ∧
    (∀ j : Nat, j < n → ts ≤ coh (storeRun ws rl va fv base n ts) (base + j)) ∧
    (∀ x, get? (storeRun ws rl va fv base n ts).wFwd x =
      if base ≤ x ∧ x < base + n then some (ts, fv) else get? ws.wFwd x) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := storeBytes_mono ws base n ts fv
  unfold storeRun
  refine ⟨i1, i2, by simp only; rw [i3], i4, i5, by simp only; rw [i6], by simp only; rw [i7], i8, i9,
    fun x => i10 x, fun j hj => i11 j hj, fun x => storeBytes_fwd' ws base n ts fv x⟩

theorem acqPost_false (ws : PState) (ts : Nat) : acqPost ws false ts = ws := by
  unfold acqPost; simp

/-! ## 4. Reads -/

theorem writesIn_mono {log : List PMsg} {a : Int} {lo hi hi' : Nat} (h : writesIn log a lo hi) (hle : hi ≤ hi') :
    writesIn log a lo hi' := by
  obtain ⟨t, h1, h2, m, hm, hb⟩ := h
  exact ⟨t, h1, by omega, m, hm, hb⟩

/-- A message at `k + 1` covering `a`, in `(lo, hi]`, is a write to `a` in the window. -/
theorem writesIn_of {log : List PMsg} {a : Int} {lo hi k : Nat} {m : PMsg} (hm : log[k]? = some m)
    (hb : (m.byteAt a).isSome = true) (h1 : lo < k + 1) (h2 : k + 1 ≤ hi) : writesIn log a lo hi :=
  ⟨k + 1, h1, h2, m, by simpa using hm, hb⟩

/-- **The load-value fact of byte 0** (machine v2's `loadOk`, M9): its value is the memory's at its timestamp, and no
write to the byte lies between its timestamp and `max vpre coh` (or the invalidate clause applies). -/
theorem loadOk_b0 {img : Image} {log : List PMsg} {ws : PState} {vpre : Nat} {base : Int} {t : Nat}
    {v : BitVec 8} {r : List (Nat × BitVec 8)} (h : loadOk img log ws vpre base ((t, v) :: r)) :
    memByte img log t base = some v ∧
    (¬ writesIn log base t (max vpre (coh ws base)) ∨ invalRead log base t (max vpre (coh ws base))) := by
  obtain ⟨⟨hm, hw⟩, _⟩ := h
  refine ⟨hm, ?_⟩
  rcases hw with hw | hw
  · left
    intro hc
    apply hw
    refine writesIn_mono hc ?_
    split <;> omega
  · exact .inr hw

/-- The byte a message writes at `a`, from its base and data. -/
theorem byteAt_eq (m : PMsg) (a : Int) : m.byteAt a = if m.pa ≤ a then m.data[(a - m.pa).toNat]? else none := rfl

/-! ## 5. Field equations of the machine-v2 posts (simp) -/

section fields

variable (ws : PState)

@[simp] theorem fence_vrOld (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wVrOld = ws.wVrOld := rfl
@[simp] theorem fence_vwOld (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wVwOld = ws.wVwOld := rfl
@[simp] theorem fence_vrNew (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wVrNew =
    if sr then max ws.wVrNew (max (if pr then ws.wVrOld else 0) (if pw then ws.wVwOld else 0)) else ws.wVrNew := rfl
@[simp] theorem fence_vwNew (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wVwNew =
    if sw then max ws.wVwNew (max (if pr then ws.wVrOld else 0) (if pw then ws.wVwOld else 0)) else ws.wVwNew := rfl
@[simp] theorem fence_vRel (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wVRel = ws.wVRel := rfl
@[simp] theorem fence_fwd (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wFwd = ws.wFwd := rfl
@[simp] theorem fence_vcap (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wVcap = ws.wVcap := rfl
@[simp] theorem fence_ldv (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wLdv = ws.wLdv := rfl
@[simp] theorem fence_coh (pr pw sr sw : Bool) (a : Int) : coh (fencePost ws pr pw sr sw) a = coh ws a := rfl
@[simp] theorem fence_regv (pr pw sr sw : Bool) (r : Nat) : regv (fencePost ws pr pw sr sw) r = regv ws r := rfl
@[simp] theorem fence_ifv (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wIfv = ws.wIfv := rfl
@[simp] theorem fence_res (pr pw sr sw : Bool) : (fencePost ws pr pw sr sw).wRes = ws.wRes := rfl
@[simp] theorem storeRun_vrOld (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wVrOld = ws.wVrOld := (storeRun_mono ws rl va fv base n ts).2.1
@[simp] theorem storeRun_vwOld (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wVwOld = max ws.wVwOld ts := (storeRun_mono ws rl va fv base n ts).2.2.1
@[simp] theorem storeRun_vrNew (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wVrNew = ws.wVrNew := (storeRun_mono ws rl va fv base n ts).2.2.2.1
@[simp] theorem storeRun_vwNew (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wVwNew = ws.wVwNew := (storeRun_mono ws rl va fv base n ts).2.2.2.2.1
@[simp] theorem storeRun_vcap (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wVcap = max va ws.wVcap := (storeRun_mono ws rl va fv base n ts).2.2.2.2.2.1
@[simp] theorem storeRun_vRel (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wVRel = (if rl then max ws.wVRel ts else ws.wVRel) :=
  (storeRun_mono ws rl va fv base n ts).2.2.2.2.2.2.1
@[simp] theorem storeRun_ldv (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wLdv = ws.wLdv := (storeRun_mono ws rl va fv base n ts).2.2.2.2.2.2.2.1
@[simp] theorem storeRun_res (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) :
    (storeRun ws rl va fv base n ts).wRes = ws.wRes := (storeRun_mono ws rl va fv base n ts).2.2.2.2.2.2.2.2.1
@[simp] theorem storeRun_regv (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) (r : Nat) :
    regv (storeRun ws rl va fv base n ts) r = regv ws r := by
  unfold regv; rw [(storeRun_mono ws rl va fv base n ts).1]
@[simp] theorem acqPost_false' (ts : Nat) : acqPost ws false ts = ws := acqPost_false ws ts
@[simp] theorem storeRun_fwd_get (rl : Bool) (va fv : Nat) (base : Int) (n ts : Nat) (x : Int) :
    get? (storeRun ws rl va fv base n ts).wFwd x =
      if base ≤ x ∧ x < base + n then some (ts, fv) else get? ws.wFwd x :=
  (storeRun_mono ws rl va fv base n ts).2.2.2.2.2.2.2.2.2.2.2 x
@[simp] theorem loadRun_regv' (aq rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) (r : Nat) :
    regv (loadRun ws aq rl va base tvs) r = regv ws r := by
  unfold regv; rw [(loadRun_mono ws aq rl va base tvs).1]
@[simp] theorem loadRun_fwd (aq rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws aq rl va base tvs).wFwd = ws.wFwd := (loadRun_mono ws aq rl va base tvs).2.1
@[simp] theorem loadRun_vwOld (aq rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws aq rl va base tvs).wVwOld = ws.wVwOld := (loadRun_mono ws aq rl va base tvs).2.2.1
@[simp] theorem loadRun_vcap (aq rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws aq rl va base tvs).wVcap = max va ws.wVcap := (loadRun_mono ws aq rl va base tvs).2.2.2.1
@[simp] theorem loadRun_res (aq rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws aq rl va base tvs).wRes = ws.wRes := (loadRun_mono ws aq rl va base tvs).2.2.2.2.2.1
@[simp] theorem loadRun_vrNew_pl (rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws false rl va base tvs).wVrNew = ws.wVrNew := ((loadRun_mono ws false rl va base tvs).2.2.2.2.2.2.2.2.2.2.2 rfl).1
@[simp] theorem loadRun_vwNew_pl (rl : Bool) (va : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRun ws false rl va base tvs).wVwNew = ws.wVwNew := ((loadRun_mono ws false rl va base tvs).2.2.2.2.2.2.2.2.2.2.2 rfl).2
@[simp] theorem amoPost_vrOld (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wVrOld = max ws.wVrOld ts := rfl
@[simp] theorem amoPost_vwOld (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wVwOld = ws.wVwOld := rfl
@[simp] theorem amoPost_ldv (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wLdv = max ws.wLdv ts := rfl
@[simp] theorem amoPost_vcap (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wVcap = ws.wVcap := rfl
@[simp] theorem amoPost_fwd (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wFwd = ws.wFwd := rfl
@[simp] theorem amoPost_coh (aq : Bool) (ts : Nat) (a : Int) : coh (amoPost ws aq ts) a = coh ws a := rfl
@[simp] theorem amoPost_regv (aq : Bool) (ts : Nat) (r : Nat) : regv (amoPost ws aq ts) r = regv ws r := rfl
@[simp] theorem amoPost_vrNew (aq : Bool) (ts : Nat) :
    (amoPost ws aq ts).wVrNew = (if aq then max ws.wVrNew ts else ws.wVrNew) := rfl
@[simp] theorem amoPost_vwNew (aq : Bool) (ts : Nat) :
    (amoPost ws aq ts).wVwNew = (if aq then max ws.wVwNew ts else ws.wVwNew) := rfl
@[simp] theorem amoPost_vRel (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wVRel = ws.wVRel := rfl
@[simp] theorem amoPost_res (aq : Bool) (ts : Nat) : (amoPost ws aq ts).wRes = ws.wRes := rfl
@[simp] theorem psInit_fwd : psInit.wFwd = ∅ := rfl
@[simp] theorem psInit_vrOld : psInit.wVrOld = 0 := rfl
@[simp] theorem psInit_vwOld : psInit.wVwOld = 0 := rfl
@[simp] theorem psInit_vrNew : psInit.wVrNew = 0 := rfl
@[simp] theorem psInit_vwNew : psInit.wVwNew = 0 := rfl
@[simp] theorem psInit_vcap : psInit.wVcap = 0 := rfl
@[simp] theorem psInit_vRel : psInit.wVRel = 0 := rfl
@[simp] theorem psInit_ldv : psInit.wLdv = 0 := rfl
@[simp] theorem psInit_ifv : psInit.wIfv = 0 := rfl
@[simp] theorem psInit_regv (r : Nat) : regv psInit r = 0 := by unfold regv; rw [show psInit.wRegv = ∅ from rfl, lookupEmpty]; rfl
@[simp] theorem psInit_coh (a : Int) : coh psInit a = 0 := by unfold coh; rw [show psInit.wCoh = ∅ from rfl, lookupEmpty]; rfl
@[simp] theorem psInit_res : psInit.wRes = none := rfl
@[simp] theorem srcsView_one (d : Dsrc) : srcsView ws [d] = dsrcView ws d := by simp [srcsView]
@[simp] theorem srcsView_app (a b : List Dsrc) : srcsView ws (a ++ b) = max (srcsView ws a) (srcsView ws b) := by
  induction a with
  | nil => simp [srcsView]
  | cons d r ih => simp only [List.cons_append, srcsView, List.foldr_cons] at ih ⊢; rw [ih]; omega
@[simp] theorem dsrcView_reg (r : Nat) : dsrcView ws (.DReg r) = regv ws r := rfl
@[simp] theorem srcsView_cons_s (d : Dsrc) (l : List Dsrc) :
    srcsView ws (d :: l) = max (dsrcView ws d) (srcsView ws l) := rfl
@[simp] theorem srcsView_nil_s : srcsView ws [] = 0 := rfl
@[simp] theorem dsrcView_ld : dsrcView ws .DLdRes = ws.wLdv := rfl

end fields

end Weak.Prom.PF

namespace Weak.Prom.Mach

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.Prom

/-! ## 6. Load-post fields (MachNota.lean §5) -/

theorem loadBytes_fields (aq : Bool) (vpre : Nat) : ∀ (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)),
    (loadBytes aq vpre ws a tvs).wFwd = ws.wFwd ∧ (loadBytes aq vpre ws a tvs).wRegv = ws.wRegv ∧
      (loadBytes aq vpre ws a tvs).wVcap = ws.wVcap
  | _, _, [] => ⟨rfl, rfl, rfl⟩
  | ws, a, (t, _) :: r => by
    have := loadBytes_fields aq vpre (loadByte ws aq vpre a t) (a + 1) r
    simp only [loadBytes]
    exact ⟨this.1, this.2.1, this.2.2⟩

theorem loadRunV_fwd (ws : PState) (aq rl : Bool) (va vi : Nat) (base : Int) (tvs : List (Nat × BitVec 8)) :
    (loadRunV ws aq rl va vi base tvs).wFwd = ws.wFwd :=
  (loadBytes_fields aq (max (ldPre ws aq rl va) vi) ws base tvs).1

end Weak.Prom.Mach
