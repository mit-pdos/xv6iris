/-
Weak/Prom: **S-2, ADEQUACY of the one base logic over Sail, and the FROZEN TEXT** (plan `S2_plan.md` rev 3, P3, P5:
the vetted statements `sail_adequacy` (raw) and `sail_adequacy_text` (the frozen corollary the examples use)).

```
theorem sail_adequacy (hv : PF.validRun pstepV2 img d0 ps M run) (Ψ) (hΨ0 : ∀ h, Ψ h [])
    (hwp : ∀ h s, ps[h]? = some s → ⊢ wp img M h (Ψ h) s) :
    (ii) Ψ at every prefix of every hart's trace ∧ (iii) the partition ∧ (iii') no fulfil twice ∧ (v) traceWf
theorem sail_adequacy_text … (hQT : Q constrains every fulfilling entry to write outside the text)
    (hwp : ∀ h s, ps[h]? = some s → ⊢ wp img M h (guarded (textOf img T) (Q h)) s) :
    (ii) Q (UNGUARDED) at every prefix ∧ (iii) ∧ (iii') ∧ (v)
```
Mini's `mini_adequacy` (Adeq.lean:123) minus (i) (Sail harts never finish), over `PF.validRun pstepV2 img d0 ps M run`
with `ps` the test's harts and `d0` arbitrary (plan P3).  Mini's Run.lean is NOT copied (plan [R1]): the machine
facts are Run.lean's (formerly CoreRun.lean) `validRun_soloD` (:61), `soloSteps_take` (:116), `validRun_traceNone` (:105),
`validRun_partition` (:178), `validRun_traceWf` (:255).

THE FETCH GUARD (plan [R2], [R3]): `Ψ_h := guarded text Q_h`, `guarded F Q τ := fetchesOk F τ → Q τ`, over the TEXT
image `text := textOf img T` (`img` restricted to the text range `T`).  `frozen_of` — the spike's `frozen`
(the deleted spike SailS0Mp.lean) made program-agnostic: by strong induction over timestamps, the fulfil of `t+1` is a step of
its author's solo run whose earlier fetches all read timestamps `≤ t` (Ziccid, `memStep_fulfil_gt`), hence the text
(IH + `fetch_textT`), so export (ii) at that prefix gives `Q`, which puts the write outside the text (`hQT`), and
`traceWf` puts the message's bytes there.  No circularity: `sail_adequacy` (guarded) → `frozen_of` → unguarded (ii).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLLogic
import Iris.ProgramLogic.Adequacy

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image)
open Weak.Prom
open Weak.Prom.PF (Trace anyFab validRun_soloD soloSteps_take validRun_traceNone validRun_partition
  validRun_traceWf exU tidAt PFRun PFRun.trace PFRun.fulfils PFRun.traceWf)
open Weak.Prom.SailS0 (HX fetchOk solo_split solo_fetch_src bytesAll_get)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open Iris.ProgramLogic.Language Iris.ProgramLogic.Language.Notation
open PLabel

/-! ## 1. Solo runs are thread runs -/

theorem solo_nsteps {w : HW} :
    ∀ {x y : HState × PState × GSet Nat} {tr : Trace}, soloSteps (anyFab pstepV2) w.img w.M w.h x tr y →
      ∀ (τ0 : Trace) (n : Nat) (κ : List Unit) (ρ : List HE × HSt),
        NSteps n ([HE.run w y.1], (y.2.1, τ0 ++ tr)) κ ρ → NSteps (tr.length + n) ([HE.run w x.1], (x.2.1, τ0)) κ ρ := by
  intro x y tr h
  induction h with
  | refl x => intro τ0 n κ ρ hn; simpa using hn
  | step x l ots p' ws' prom' tr y hp hm _ ih =>
    intro τ0 n κ ρ hns
    obtain ⟨d, d', hp⟩ := hp
    have hs : hstep (HE.run w x.1, (x.2.1, τ0)) [] (HE.run w p', (ws', τ0 ++ [(l, ots)]), []) :=
      .lab w x.1 x.2.1 τ0 l ots p' ws' x.2.2 prom' d d' hp hm
    have hS : Language.Step ([HE.run w x.1], (x.2.1, τ0)) [] ([HE.run w p'], (ws', τ0 ++ [(l, ots)])) := by
      simpa using Language.Step.atomic (Λ := (inferInstance : Language HE HSt Unit Empty)) hs [] []
    have := ih (τ0 ++ [(l, ots)]) n κ ρ (by simpa using hns)
    have h2 := NSteps.cons hS this
    simp only [List.nil_append] at h2
    rw [show (l, ots) :: tr = [(l, ots)] ++ tr from rfl, List.length_append]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h2

/-! ## 2. Per-hart adequacy -/

section adeq

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]

/-- **PER-HART ADEQUACY**: after any thread run from the hart's initial state, the trace invariant holds of the
reached trace. -/
theorem hart_adequate {img : Image} {M : List PMsg} {h : Nat} {Ψ : Trace → Prop} {s0 : HState} (hΨ0 : Ψ [])
    (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp img M h Ψ s0)
    {n : Nat} {κs : List Unit} {es : List HE} {σ : HSt}
    (hsteps : NSteps n ([HE.run ⟨img, M, h⟩ s0], (psInit, [])) κs (es, σ)) : Ψ σ.2 := by
  refine wp_strong_adequacy_gen (hlc := hlc) (GF := GF) Stuckness.MaybeStuck [HE.run ⟨img, M, h⟩ s0]
    (psInit, []) n κs es σ _ (fun _ => 0) ?_ hsteps
  intro Hinv
  have hw := @hwp Hinv
  iintro
  imod ghost_var_alloc ((psInit, []) : HSt) with ⟨%γ, H⟩
  have hs := ghost_var_split (GF := GF) γ ((psInit, []) : HSt) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave ⟨H1, H2⟩ := hs $$ H
  imodintro
  iexists (fun σ _ _ _ => hartInterp (GF := GF) γ Ψ σ), [fun _ => iprop(True)],
    (fun _ => iprop(True)), (fun _ _ _ _ => fupd_intro)
  dsimp only
  isplitl [H1]
  · unfold hartInterp
    iframe H1
    ipureintro
    exact hΨ0
  isplitl [H2]
  · iapply BigSepL2.bigSepL2_singleton.2
    ihave Hw := hw
    unfold wp
    ihave Hw := Hw $$ %γ
    unfold hartSt
    ihave Hw := Hw $$ H2
    dsimp only [wpH]
    iexact Hw
  iintro %es' %t2' %_ %_ %_ Hσ _ _
  unfold hartInterp
  icases Hσ with ⟨_, %Hf⟩
  iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
  ipureintro
  exact Hf

end adeq

/-! ## 3. `sail_adequacy` -/

/-- **`sail_adequacy`** (VETTED, plan P5; Mini's `mini_adequacy` minus (i)).  Over every valid run of machine v2
over the real Sail emission `pstepV2`, from the image `img`, any initial fabric `d0` and the harts `ps`, with final
memory `M`, given every hart's wp against `M`: (ii) `Ψ h` holds of every prefix of every hart's trace; (iii) every
timestamp of `M` is fulfilled by exactly one hart, its author, and (iii') none twice; (v) every trace is
well-formed against `M` (loads/fetches read what they return, writes fulfil their own message). -/
theorem sail_adequacy {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (Ψ : Nat → Trace → Prop) (hΨ0 : ∀ h, Ψ h [])
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp img M h (Ψ h) s) :
      (∀ h k, Ψ h ((run.trace h).take k))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M := by
  obtain ⟨hpart, hnd⟩ := validRun_partition hv
  refine ⟨fun h k => ?_, hpart, hnd, validRun_traceWf hv⟩
  cases hs : ps[h]? with
  | none =>
    unfold PFRun.trace; rw [validRun_traceNone hv.1 hs]; simpa using hΨ0 h
  | some s =>
    obtain ⟨_, _, P0, _, hsolo⟩ := validRun_soloD hv.1 h s hs
    rw [hv.2] at hsolo
    obtain ⟨z, hk, _⟩ := soloSteps_take hsolo k
    have hn := solo_nsteps (w := ⟨img, M, h⟩) hk [] 0 [] _ (.refl _)
    have := hart_adequate (hlc := hlc) (GF := GF) (hΨ0 h) (fun {_} => hwp h s hs) hn
    unfold PFRun.trace
    simpa using this

/-! ## 4. The fetch guard and the frozen text -/

/-- Every fetch of the trace returns `F`'s bytes wherever `F` has one (SailS0Walk.lean `fetchOk`, per entry). -/
def fetchesOk (F : Image) (τ : Trace) : Prop := ∀ e ∈ τ, fetchOk F e.1

/-- THE GUARDED TRACE INVARIANT (plan [R2]): `Q` of every trace whose fetches are faithful to `F`. -/
def guarded (F : Image) (Q : Trace → Prop) (τ : Trace) : Prop := fetchesOk F τ → Q τ

/-- THE TEXT IMAGE (plan [R3]): `img` restricted to the text range `T`. -/
def textOf (img : Image) (T : Int → Bool) : Image := fun a => if T a then img a else none

/-- A label writes outside the text range (every byte of `labelWrite`). -/
def wrOff (T : Int → Bool) (l : PLabel) : Prop :=
  ∀ base data, labelWrite l = some (base, data) → ∀ j : Nat, j < data.length → T (base + j) = false

/-- A message holds no byte of the text range. -/
def offText (T : Int → Bool) (m : PMsg) : Prop := ∀ a, T a = true → m.byteAt a = none

theorem fetchesOk_append {F : Image} {τ1 τ2 : Trace} : fetchesOk F (τ1 ++ τ2) ↔ fetchesOk F τ1 ∧ fetchesOk F τ2 :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩,
   fun ⟨h1, h2⟩ e he => (List.mem_append.1 he).elim (h1 e) (h2 e)⟩

/-- A fulfilling step is not a fetch. -/
theorem memStep_some_fetchOk {img : Image} {log : List PMsg} {i : Nat} {F : Image} {prom prom' : GSet Nat}
    {ws ws' : PState} {l : PLabel} {t : Nat} (h : memStep img log i prom ws l (some t) ws' prom') : fetchOk F l := by
  cases h <;> trivial

/-- **THE FETCH RULE for a frozen text** (the deleted spike SailS0Mp's `fetch_text`, text-range-parametrised): if no message below the
run's final fetch view holds a text byte, every fetch of the run returns the text image's bytes. -/
theorem fetch_textT {img : Image} {M : List PMsg} {i : Nat} {T : Int → Bool} {x z : HX} {A : Trace}
    (hA : soloSteps (anyFab pstepV2) img M i x A z)
    (hD : ∀ (t : Nat) (m : PMsg), t < z.2.1.wIfv → M[t]? = some m → offText T m) : fetchesOk (textOf img T) A := by
  rintro ⟨l, o⟩ he
  cases l with
  | LIFetch b tvs =>
    have hb := solo_fetch_src hA he
    intro j hj hs
    have hT : T (b + j) = true := by
      unfold textOf at hs; split at hs
      · assumption
      · cases hs
    obtain ⟨hmb, hle⟩ := bytesAll_get hb j hj
    simp only [textOf, hT, if_true] at hs ⊢
    cases ht : (tvs[j]).1 with
    | zero => rw [ht] at hmb; exact hmb
    | succ t' =>
      rw [ht] at hmb hle
      obtain ⟨m, hm, hbm⟩ := PF.memByte_succ hmb
      rw [hD t' m (by omega) hm _ hT] at hbm
      cases hbm
  | _ => trivial

/-- **`frozen_of`** (plan [R2]): if every `Q h` puts every fulfilling entry outside the text, and export (ii) holds
of the guarded invariants, then no message of the final memory holds a text byte. -/
theorem frozen_of {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (T : Int → Bool) (Q : Nat → Trace → Prop)
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hii : ∀ h k, guarded (textOf img T) (Q h) ((run.trace h).take k)) :
    ∀ (t : Nat) (m : PMsg), M[t]? = some m → offText T m := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro m hm
  have hlt : t < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨hh, ⟨hful, _⟩, _⟩ := (validRun_partition hv).1 (t + 1) (by omega) (by omega)
  cases hp : ps[hh]? with
  | none =>
    have : run.fulfils hh = [] := by unfold PFRun.fulfils fulfilsOf; rw [validRun_traceNone hv.1 hp]; rfl
    rw [this] at hful; cases hful
  | some p =>
  obtain ⟨_, _, P0, _, hs⟩ := validRun_soloD hv.1 hh p hp
  rw [hv.2] at hs
  unfold PFRun.fulfils fulfilsOf at hful
  obtain ⟨⟨l0, o0⟩, he, het⟩ := List.mem_filterMap.1 hful
  simp only at het
  subst het
  obtain ⟨A, B, htr⟩ := List.append_of_mem he
  rw [htr] at hs
  obtain ⟨z, hA, hB⟩ := solo_split hs
  cases hB with
  | step _ _ _ p' ws' prom' _ _ _ hm1 _ =>
  have hz := Ziccid.memStep_fulfil_gt hm1
  have hfA := fetch_textT (T := T) hA (fun t' m' h1 h2 => ih t' (by omega) m' h2)
  have htake : (run.trace hh).take (A.length + 1) = A ++ [(l0, some (t + 1))] := by
    unfold PFRun.trace
    rw [htr, show A ++ (l0, some (t + 1)) :: B = (A ++ [(l0, some (t + 1))]) ++ B by simp]
    exact List.take_left' (by simp)
  have hQ := hii hh (A.length + 1)
  rw [htake] at hQ
  have hQ' := hQ (fetchesOk_append.2 ⟨hfA, fun e he => by
    rw [List.mem_singleton] at he; subst he; exact memStep_some_fetchOk hm1⟩)
  have hoff := hQT hh _ hQ' (l0, some (t + 1)) (List.mem_append_right _ (List.mem_singleton_self _)) rfl
  have hwf := (validRun_traceWf hv hh (l0, some (t + 1)) (by unfold PFRun.trace; rw [htr]; simp)).2
  simp only at hwf hoff
  cases hlw : labelWrite l0 with
  | none => rw [hlw] at hwf; exact hwf.elim
  | some bd =>
    obtain ⟨b, d⟩ := bd
    rw [hlw] at hwf
    obtain ⟨m', hm', hpa, hda, _⟩ := hwf
    rw [Nat.add_sub_cancel, hm] at hm'
    cases hm'
    intro a ha
    unfold PMsg.byteAt
    split
    · rename_i hle
      apply List.getElem?_eq_none
      rw [hda]
      apply Nat.le_of_not_lt
      intro hj
      have := hoff b d hlw _ hj
      rw [show b + (((a - m.pa).toNat : Nat) : Int) = a by rw [hpa] at hle ⊢; omega] at this
      rw [ha] at this; cases this
    · rfl

/-- **`sail_adequacy_text`** (VETTED, plan P5: the frozen corollary the examples use).  As `sail_adequacy` with
`Ψ h := guarded (textOf img T) (Q h)`, if every `Q h` constrains every fulfilling entry to write outside the text
range `T` (`hQT`), then `Q h` holds UNGUARDED of every prefix of every hart's trace. -/
theorem sail_adequacy_text {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (T : Int → Bool) (Q : Nat → Trace → Prop) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp img M h (guarded (textOf img T) (Q h)) s) :
      (∀ h k, Q h ((run.trace h).take k))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M := by
  obtain ⟨hii, h3, h4, h5⟩ := sail_adequacy (hlc := hlc) (GF := GF) hv (fun h => guarded (textOf img T) (Q h))
    (fun h _ => hQ0 h) hwp
  have hD := frozen_of hv T Q hQT hii
  refine ⟨fun h k => hii h k ?_, h3, h4, h5⟩
  intro e he
  have he' := List.mem_of_mem_take he
  cases hs : ps[h]? with
  | none => unfold PFRun.trace at he'; rw [validRun_traceNone hv.1 hs] at he'; cases he'
  | some s =>
    obtain ⟨_, _, P0, _, hsolo⟩ := validRun_soloD hv.1 h s hs
    rw [hv.2] at hsolo
    exact fetch_textT hsolo (fun t m _ hm => hD t m hm) e he'

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_adequacy
#print axioms Weak.Prom.SailL.sail_adequacy_text
