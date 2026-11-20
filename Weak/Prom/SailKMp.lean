/-
Weak/Prom: **S-1 ACCEPTANCE (b): `sail_mpFF` RE-DERIVED FROM THE CLASS LEMMAS C1/C2/C5/C7** (plan `S1_plan.md`
rev 3, §4 (b)).  The old proof (SailS0Mp.lean:537, through SailS0Emit's 48 per-position kernel checks and
SailS0Run's `em0`/`em1`) is kept as it is; this file proves the same statement beside it, `sail_mpFF_K`, whose
per-position emission lemmas `em0K`/`em1K` are INSTANCES of the symbolic class lemmas: `sw_class` (C2), `fence_ww` /
`fence_r_rw` (C5), `jal_class` (C7), `lw_k` (C1) at the test's operands, plus the pins-to-pins converter `kToPin`.
The run lemma and the verdict (`run_specK`, `mp_runsK`, `frozenK`, `mp_fullK`, `sail_mpFF_K`) are SailS0Run /
SailS0Mp's proofs verbatim with the new emission lemma (they cannot be reused: a proof term fixes its lemmas).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKSt
import Weak.Prom.SailKFence
import Weak.Prom.SailKJal
import Weak.Prom.SailKLd
import Weak.Prom.SailS0Mp

namespace Weak.Prom.SailK

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image Dsrc paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL Weak.Prom.SailLit Weak.Prom.SailS0 Weak.Prom.SailS0b
open PLabel

/-! ## 1. From the class conclusion to S-0's pins (program-agnostic) -/

theorem pinAt_gpr {h : Nat} {pc : BitVec 64} {mt : Bool} {r : Register} (h1 : r ≠ .PC) (h2 : r ≠ .mip) :
    pinAt h pc mt r = gprPin h r := by
  unfold pinAt; rw [RegPin.set_ne _ _ h2, RegPin.set_ne _ _ h1]

theorem gprPin_cfg {h : Nat} (hh : h = 0 ∨ h = 1) {r : Register} (hr : r ∉ uxaGprs) : gprPin h r = cfgPin r := by
  have n5 : r ≠ .x5 := fun e => hr (e ▸ by decide)
  have n6 : r ≠ .x6 := fun e => hr (e ▸ by decide)
  have n7 : r ≠ .x7 := fun e => hr (e ▸ by decide)
  have n8 : r ≠ .x8 := fun e => hr (e ▸ by decide)
  rcases hh with rfl | rfl
  · simp only [gprPin, RegPin.set_ne _ _ n5, RegPin.set_ne _ _ n6, RegPin.set_ne _ _ n7]
  · simp only [gprPin, RegPin.set_ne _ _ n6, RegPin.set_ne _ _ n8]

theorem gpr_cycW {r : Register} (hr : r ∈ uxaGprs) : r ∉ cycW := by
  intro hm
  simp only [cycW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hr (by decide)

/-- S-0's boundary pins give the class lemmas' pins. -/
theorem agree_mPin_of_pinAt {h : Nat} (hh : h = 0 ∨ h = 1) {pc : BitVec 64} {mt : Bool} {f : RegFile}
    (hf : agree (pinAt h pc mt) f) : agree (mPin mt) f := by
  intro r v hv
  by_cases r2 : r = .mip
  · subst r2; simp only [mPin, RegPin.set_same', Option.some.injEq] at hv; subst hv; exact hf _ _ (pinAt_mip _ _ _)
  rw [mPin_other _ _ r2] at hv
  have r1 : r ≠ .PC := by rintro rfl; cases hv
  have r3 : r ∉ uxaGprs := fun hm => by rw [cfgPin_gpr r hm] at hv; cases hv
  exact hf r v (by rw [pinAt_gpr r1 r2, gprPin_cfg hh r3]; exact hv)

/-- **The converter**: a class conclusion from a boundary agreeing with S-0's pins lands at S-0's next pins. -/
theorem kToPin {F : Image} {h : Nat} (hh : h = 0 ∨ h = 1) {pc pc' : BitVec 64} {mt tick : Bool} {la : LAns}
    {f fC : RegFile} {w : BitVec 32} {tm : List Tm} (hf : agree (pinAt h pc mt) f)
    (hK : KStep F mt tick la f w tm pc' fC) (hC : ∀ r, r ∈ uxaGprs → (gprPin h r).isSome → fC r = f r) :
    ∃ g W, wk F la f ixNone (riscvStep tick) = some (tm ++ tickTm tick, g, ixL w, W) ∧
      agree (pinAt h pc' (mt || tick)) g := by
  obtain ⟨g, W, e, hpc, hag, _, hfr⟩ := hK
  refine ⟨g, W, e, fun r v hv => ?_⟩
  by_cases r1 : r = .PC
  · subst r1; rw [pinAt_pc] at hv; cases hv; exact hpc
  by_cases r2 : r = .mip
  · subst r2; rw [pinAt_mip] at hv; cases hv; exact hag .mip _ (by simp [mPin, RegPin.set_same'])
  rw [pinAt_gpr r1 r2] at hv
  by_cases r3 : r ∈ uxaGprs
  · rw [hfr r (gpr_cycW r3), hC r r3 (by rw [hv]; rfl)]
    exact hf r v (by rw [pinAt_gpr r1 r2]; exact hv)
  · rw [gprPin_cfg hh r3] at hv
    exact hag r v (by rw [mPin_other _ _ r2]; exact hv)

/-- The per-position emission lemma from a class conclusion (templates, next pc and channel by equations). -/
theorem emOf {h k : Nat} (hh : h = 0 ∨ h = 1) {mt tick : Bool} {la : LAns} {f fC : RegFile} {w : BitVec 32}
    {tm : List Tm} {pc' : BitVec 64} (hf : agree (pinAt h (pcH h k) mt) f) (hK : KStep mpText mt tick la f w tm pc' fC)
    (hC : ∀ r, r ∈ uxaGprs → (gprPin h r).isSome → fC r = f r) (hpc : pc' = pcH h (k + 1))
    (htm : tm ++ tickTm tick = tmH h k tick la) (hix : ixL w = ixE h k) :
    ∃ g W, wk mpText la f ixNone (riscvStep tick) = some (tmH h k tick la, g, ixE h k, W) ∧
      agree (pinAt h (pcH h (k + 1)) (mt || tick)) g := by
  obtain ⟨g, W, e, hag⟩ := kToPin hh hf hK hC
  exact ⟨g, W, by rw [e, htm, hix], hpc ▸ hag⟩

/-- A load's write-back leaves the hart-1 pins (`x6`, `x8`) alone. -/
theorem wrX_pin1 (f : RegFile) (i : BitVec 5) (hi : i = 5 ∨ i = 7) (v : BitVec 64) :
    ∀ r, r ∈ uxaGprs → (gprPin 1 r).isSome → wrX f i v r = f r := by
  intro r hr hs
  have : r = .x6 ∨ r = .x8 := by
    by_cases h6 : r = .x6
    · exact .inl h6
    by_cases h8 : r = .x8
    · exact .inr h8
    rw [show gprPin 1 r = cfgPin r by simp only [gprPin, RegPin.set_ne _ _ h6, RegPin.set_ne _ _ h8],
      cfgPin_gpr r hr] at hs
    cases hs
  rcases hi with rfl | rfl <;> rcases this with rfl | rfl <;> rfl

/-! ## 2. The per-position emission lemmas, as instances of the class lemmas -/

set_option hygiene false in
/-- The register values of a position's pins. -/
local macro "pins " h:term:max k:term:max : tactic => `(tactic| (
  have hpc : f .PC = pcH $h $k := hf .PC _ (pinAt_pc _ _ _)
  have hm := agree_mPin_of_pinAt (by decide) hf))

theorem pinv {h : Nat} {pc : BitVec 64} {mt : Bool} {f : RegFile} (hf : agree (pinAt h pc mt) f) (r : Register)
    (v : RegisterType r) (h1 : r ≠ .PC) (h2 : r ≠ .mip) (hv : gprPin h r = some v) : f r = v :=
  hf r v (by rw [pinAt_gpr h1 h2]; exact hv)

/-- **Hart 0's emission lemma from C2 / C5 / C7** (SailS0Run `em0`, rederived). -/
theorem em0K (k : Nat) (mt tick : Bool) (la : LAns) (f : RegFile) (hf : agree (pinAt 0 (pcH 0 k) mt) f) :
    ∃ g W, wk mpText la f ixNone (riscvStep tick) = some (tmH 0 k tick la, g, ixE 0 k, W) ∧
      agree (pinAt 0 (pcH 0 (k + 1)) (mt || tick)) g := by
  have hm := agree_mPin_of_pinAt (.inl rfl) hf
  have hpc : f .PC = pcH 0 k := hf .PC _ (pinAt_pc _ _ _)
  have h5 : f .x5 = 1#64 := pinv hf .x5 _ (by decide) (by decide) rfl
  have h6 : f .x6 = BitVec.ofNat 64 aX := pinv hf .x6 _ (by decide) (by decide) rfl
  have h7 : f .x7 = BitVec.ofNat 64 aY := pinv hf .x7 _ (by decide) (by decide) rfl
  match k, hf, hpc with
  | 0, hf, hpc =>
    refine emOf (.inl rfl) hf (sw_class mpText mt tick la f 0 5 6 ⟨hm, ?_, ?_, ?_, ?_⟩ ?_) (fun _ _ _ => rfl)
      (by rw [hpc]; decide) ?_ rfl
    all_goals first
      | (rw [hpc]; decide)
      | (show KAddr (f .x6 + _) 4; rw [h6]; exact ⟨by decide, by decide, by decide⟩)
      | (simp only [stTm, memA, show uxaXget f 6 = f .x6 from rfl, show uxaXget f 5 = f .x5 from rfl, hpc, h5, h6]; rfl)
  | 1, hf, hpc =>
    refine emOf (.inl rfl) hf (fence_ww mpText mt tick la f 0 0 0 0 ⟨hm, ?_, ?_, ?_, ?_⟩) (fun _ _ _ => rfl)
      (by rw [hpc]; decide) ?_ rfl
    all_goals first
      | (rw [hpc]; decide)
      | (simp only [fenceTm, hpc]; rfl)
  | 2, hf, hpc =>
    refine emOf (.inl rfl) hf (sw_class mpText mt tick la f 0 5 7 ⟨hm, ?_, ?_, ?_, ?_⟩ ?_) (fun _ _ _ => rfl)
      (by rw [hpc]; decide) ?_ rfl
    all_goals first
      | (rw [hpc]; decide)
      | (show KAddr (f .x7 + _) 4; rw [h7]; exact ⟨by decide, by decide, by decide⟩)
      | (simp only [stTm, memA, show uxaXget f 7 = f .x7 from rfl, show uxaXget f 5 = f .x5 from rfl, hpc, h5, h7]; rfl)
  | k + 3, hf, hpc =>
    have e1 : pcH 0 (k + 3) = 0x8040000c#64 := by unfold pcH; rw [show min (k + 3) 3 = 3 by omega]; rfl
    have e2 : pcH 0 (k + 3 + 1) = 0x8040000c#64 := by unfold pcH; rw [show min (k + 3 + 1) 3 = 3 by omega]; rfl
    have e3 : ixE 0 (k + 3) = ixAt 0x0000006f#32 := by unfold ixE; rw [show min (k + 3) 3 = 3 by omega]; rfl
    rw [e1] at hpc
    refine emOf (.inl rfl) hf (jal_class mpText mt tick la f 0 ⟨hm, ?_, ?_, ?_, ?_⟩) (fun _ _ _ => rfl)
      (by rw [hpc, e2]; decide) ?_ (by rw [e3]; rfl)
    all_goals first
      | (rw [hpc]; decide)
      | (simp only [jalTm, hpc]; rfl)

/-- **Hart 1's emission lemma from C1 / C5 / C7** (SailS0Run `em1`, rederived). -/
theorem em1K (k : Nat) (mt tick : Bool) (la : LAns) (f : RegFile) (hf : agree (pinAt 1 (pcH 1 k) mt) f) :
    ∃ g W, wk mpText la f ixNone (riscvStep tick) = some (tmH 1 k tick la, g, ixE 1 k, W) ∧
      agree (pinAt 1 (pcH 1 (k + 1)) (mt || tick)) g := by
  have hm := agree_mPin_of_pinAt (.inr rfl) hf
  have hpc : f .PC = pcH 1 k := hf .PC _ (pinAt_pc _ _ _)
  have h6 : f .x6 = BitVec.ofNat 64 aY := pinv hf .x6 _ (by decide) (by decide) rfl
  have h8 : f .x8 = BitVec.ofNat 64 aX := pinv hf .x8 _ (by decide) (by decide) rfl
  match k, hf, hpc with
  | 0, hf, hpc =>
    refine emOf (.inr rfl) hf (lw_k mpText mt tick la f 0 6 5 ⟨hm, ?_, ?_, ?_, ?_⟩ ?_) (wrX_pin1 f 5 (.inl rfl) _)
      (by rw [hpc]; decide) ?_ rfl
    all_goals first
      | (rw [hpc]; decide)
      | (show KAddr (f .x6 + _) 4; rw [h6]; exact ⟨by decide, by decide, by decide⟩)
      | (simp only [ldTm, show uxaXget f 6 = f .x6 from rfl, hpc, h6]; rfl)
  | 1, hf, hpc =>
    refine emOf (.inr rfl) hf (fence_r_rw mpText mt tick la f 0 0 0 0 ⟨hm, ?_, ?_, ?_, ?_⟩) (fun _ _ _ => rfl)
      (by rw [hpc]; decide) ?_ rfl
    all_goals first
      | (rw [hpc]; decide)
      | (simp only [fenceTm, hpc]; rfl)
  | 2, hf, hpc =>
    refine emOf (.inr rfl) hf (lw_k mpText mt tick la f 0 8 7 ⟨hm, ?_, ?_, ?_, ?_⟩ ?_) (wrX_pin1 f 7 (.inr rfl) _)
      (by rw [hpc]; decide) ?_ rfl
    all_goals first
      | (rw [hpc]; decide)
      | (show KAddr (f .x8 + _) 4; rw [h8]; exact ⟨by decide, by decide, by decide⟩)
      | (simp only [ldTm, show uxaXget f 8 = f .x8 from rfl, hpc, h8]; rfl)
  | k + 3, hf, hpc =>
    have e1 : pcH 1 (k + 3) = 0x8041000c#64 := by unfold pcH; rw [show min (k + 3) 3 = 3 by omega]; rfl
    have e2 : pcH 1 (k + 3 + 1) = 0x8041000c#64 := by unfold pcH; rw [show min (k + 3 + 1) 3 = 3 by omega]; rfl
    have e3 : ixE 1 (k + 3) = ixAt 0x0000006f#32 := by unfold ixE; rw [show min (k + 3) 3 = 3 by omega]; rfl
    rw [e1] at hpc
    refine emOf (.inr rfl) hf (jal_class mpText mt tick la f 0 ⟨hm, ?_, ?_, ?_, ?_⟩) (fun _ _ _ => rfl)
      (by rw [hpc, e2]; decide) ?_ (by rw [e3]; rfl)
    all_goals first
      | (rw [hpc]; decide)
      | (simp only [jalTm, hpc]; rfl)

theorem emHK {h : Nat} (hh : h = 0 ∨ h = 1) (k : Nat) (mt tick : Bool) (la : LAns) (f : RegFile)
    (hf : agree (pinAt h (pcH h k) mt) f) :
    ∃ g W, wk mpText la f ixNone (riscvStep tick) = some (tmH h k tick la, g, ixE h k, W) ∧
      agree (pinAt h (pcH h (k + 1)) (mt || tick)) g := by
  rcases hh with rfl | rfl
  · exact em0K k mt tick la f hf
  · exact em1K k mt tick la f hf

/-! ## 3. The run lemma and the verdict (SailS0Run / SailS0Mp, verbatim but for the emission lemma) -/

section runs

variable {img : Image} {M : List PMsg} {i : Nat}

/-- **EVERY SOLO RUN IS A RUN OF THE PROGRAM** (SailS0Run `run_spec`, verbatim but for `emHK`) (from a clean boundary agreeing with the pins, fetches answered by the
text image). -/
theorem run_specK {h : Nat} (hh : h = 0 ∨ h = 1) (cpu : CPU) : ∀ (n : Nat) {x : HX} {tr : List (PLabel × Option Nat)}
    {y : HX}, tr.length ≤ n → soloSteps (anyFab pstepV2) img M i x tr y →
    ∀ (k : Nat) (mt : Bool) (f : RegFile) (ix : Ix), x.1 = ⟨cpu, .pure (), f, none, ix⟩ → bndClean ix →
    agree (pinAt h (pcH h k) mt) f → (∀ e ∈ tr, fetchOk mpText e.1) → Runs (img := img) (M := M) (i := i) h k x tr := by
  intro n
  induction n with
  | zero =>
    intro x tr y hl hs k mt f ix _ _ _ _
    have : tr = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact .part false (fun _ _ => 0) hs (pfxL_nil _)
  | succ n ih =>
    intro x tr y hl hs k mt f ix hx hc hf hft
    cases hs with
    | refl => exact .part false (fun _ _ => 0) (.refl _) (pfxL_nil _)
    | step _ l ots p' ws' prom' tr' _ hst hmem hrest =>
      obtain ⟨d, d', hp⟩ := hst
      have hst : anyFab pstepV2 x.1 () l p' () := ⟨d, d', hp⟩
      rw [hx] at hp
      obtain ⟨rfl, tick, rfl⟩ := pstepV2_bnd hc hp
      have hft' : ∀ e ∈ tr', fetchOk mpText e.1 := fun e he => hft e (List.mem_cons_of_mem _ he)
      obtain ⟨la, res, hres, hbr⟩ := wk_bridge (img := img) (M := M) (i := i) mpText cpu hrest (riscvStep tick) f
        ixNone rfl (fun la => by obtain ⟨g, W, e, _⟩ := emHK hh k mt tick la f hf; exact ⟨_, e⟩) hft'
      obtain ⟨g, W, e, hag⟩ := emHK hh k mt tick la f hf
      rw [hres] at e
      cases e
      rcases hbr with hp | ⟨tr1, tr2, z, rfl, h1, h2, h3, h4⟩
      · exact .part tick la (.step _ LInstr ots _ ws' prom' _ _ hst hmem hrest) ⟨rfl, hp⟩
      · refine .step tick la (.step _ LInstr ots _ ws' prom' _ _ hst hmem h1) ⟨rfl, h4⟩ ?_
        exact ih (by simp at hl; omega) h2 (k + 1) (mt || tick) g (ixE h k) h3 (ixE_clean hh k) hag
          (fun e he => hft' e (List.mem_append_right _ he))

end runs

section verdict

variable {d0 : DevStates} {M : List PMsg} {run : PFRun HState DevStates}

theorem mp_runsK {hh : Nat} {p : HState} {P0 : GSet Nat} {tr : List (PLabel × Option Nat)} {y : HX}
    (hp : mpPs[hh]? = some p) (hs : soloSteps (anyFab pstepV2) mpImg M hh (p, psInit, P0) tr y)
    (hf : ∀ e ∈ tr, fetchOk mpText e.1) : Runs (img := mpImg) (M := M) (i := hh) hh 0 (p, psInit, P0) tr := by
  obtain ⟨hh', c, rfl⟩ := mpPs_get hp
  exact run_specK hh' c tr.length (Nat.le_refl _) hs 0 false (mpRegs hh) ixNone rfl bndClean_none start_agree hf

/-- **THE FROZEN-TEXT INVARIANT** (SailS0Mp `frozen`, verbatim but for `mp_runsK`): every message of the final memory is a data message. -/
theorem frozenK (hv : PF.validRun pstepV2 mpImg d0 mpPs M run) : ∀ (t : Nat) (m : PMsg), M[t]? = some m → dataMsg m := by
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
  have hR := mp_runsK hp hAe (fun e' he' => by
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

theorem mp_fullK (hv : PF.validRun pstepV2 mpImg d0 mpPs M run) (hD : ∀ (t : Nat) (m : PMsg), M[t]? = some m → dataMsg m)
    {hh : Nat} {p : HState} (hp : mpPs[hh]? = some p) :
    ∃ x : HX, Runs (img := mpImg) (M := M) (i := hh) hh 0 x (run.trace hh) ∧ x.2.1 = psInit := by
  obtain ⟨P0, y, hs⟩ := mp_solo hv hp
  exact ⟨_, mp_runsK hp hs (fetch_text hs (fun t m _ h => hD t m h)), rfl⟩

/-- **ACCEPTANCE (b): `sail_mpFF` RE-DERIVED FROM THE CLASS LEMMAS** (SailS0Mp `sail_mpFF`, verbatim but for the
chain `mp_fullK` → `mp_runsK` → `run_specK` → `emHK` → C1/C2/C5/C7).  THE TARGET: MP+fence.w.w+fence.r.rw is FORBIDDEN END TO END ON SAIL (brief item (6); RefTests.lean `mpFF`,
CoreLitMP.lean `lit_mpFF`).  Over every initial device fabric, every final memory and every valid run of machine v2
over the real Sail emission `pstepV2` of the assembled `mpFF` (two harts at their power-on state, `mpPs`; image
`mpImg`): not (hart 1's flag load returned 1 and its data load returned 0).  No premise. -/
theorem sail_mpFF_K : ∀ (d0 : DevStates) (M : List PMsg) (run : PFRun HState DevStates),
    PF.validRun pstepV2 mpImg d0 mpPs M run → ¬ (run.obsLoad 1 0 = some 1 ∧ run.obsLoad 1 1 = some 0) := by
  rintro d0 M run hv ⟨ho0, ho1⟩
  have hD := frozenK hv
  have hnc : noCmo M := fun k m hm => by rcases hD k m hm with rfl | rfl <;> rfl
  obtain ⟨_, hR0, _⟩ := mp_fullK hv hD (hh := 0) rfl
  obtain ⟨x1, hR1, hx1⟩ := mp_fullK hv hD (hh := 1) rfl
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
    obtain ⟨_, hR, _⟩ := mp_fullK hv hD hp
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

end Weak.Prom.SailK

#print axioms Weak.Prom.SailK.sail_mpFF_K
