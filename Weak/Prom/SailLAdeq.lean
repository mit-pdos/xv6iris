/-
Weak/Prom: **S-2, ADEQUACY of the one base logic over Sail, and the FROZEN TEXT** (plan `S2_plan.md` rev 3, P3, P5:
the vetted statements `sail_adequacy` (raw) and `sail_adequacy_text` (the frozen corollary the examples use)).

```
theorem sail_adequacy (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (Ψ) (hΨ0 : ∀ h, Ψ h [])
    (hwp : ∀ h s, ps[h]? = some s → ⊢ wp Pr img M h (Ψ h) s) :
    (ii) Ψ at every prefix of every hart's trace ∧ (iii) the partition ∧ (iii') no fulfil twice ∧ (v) traceWf
    ∧ (vi) every started hart's final agent state meets the stop condition `notErr` (item 1)
theorem sail_adequacy_text … (hQT : Q constrains every fulfilling entry to write outside the text)
    (hwp : ∀ h s, ps[h]? = some s → ⊢ wp Pr img M h (guarded (textOf img T) (Q h)) s) :
    (ii) Q (UNGUARDED) at every prefix ∧ (iii) ∧ (iii') ∧ (v)
```
Mini's `mini_adequacy` (Adeq.lean:123) minus (i) (Sail harts never finish), over `PF.validRun (pstepV2P Pr) img d0 ps M
run` at every reservation policy `Pr` (item 2; the harts' world carries it, `HW.Pr`), with `ps` the test's harts and
`d0` arbitrary (plan P3).  Mini's Run.lean is NOT copied (plan [R1]): the machine
facts are Run.lean's (formerly CoreRun.lean) `validRun_soloD` (:61), `soloSteps_take` (:116), `validRun_traceNone` (:105),
`validRun_partition` (:178), `validRun_traceWf` (:255).

THE FETCH GUARD (plan [R2], [R3]): `Ψ_h := guarded text Q_h`, `guarded F Q τ := fetchesOk F τ → Q τ`, over the TEXT
image `text := textOf img T` (`img` restricted to the text range `T`).  `frozen_of` — the spike's `frozen`
(the deleted spike SailS0Mp.lean) made program-agnostic: by strong induction over timestamps, the fulfil of `t+1` is a step of
its author's solo run whose earlier fetches all read timestamps `≤ t` (Ziccid, `memStep_fulfil_gt`), hence the text
(IH + `fetch_textT`), so export (ii) at that prefix gives `Q`, which puts the write outside the text (`hQT`), and
`traceWf` puts the message's bytes there.  No circularity: `sail_adequacy` (guarded) → `frozen_of` → unguarded (ii).

§5-§8 (plan of record rev 2, series U, §1.6 and §2 "D2-P"; lanes D0a, D2-P; item 1; item 4): **`sail_adequacy_pi`**,
THE escape adequacy: per-hart PERSISTENT ESCAPE predicates `E h` (a hart proves `guarded text (E h ∨ Q h)`; only `Q`
must keep its writes off the text) and a BYTE PROTOCOL `π` (`BProto`; every fulfilled write meets `π` given `π` of the
bytes its prefix read from smaller timestamps, `hQπ`; the induction `msgs_ok` is the port of `validInduction`,
`CoreDefs.lean:206` at U-base).  Either some hart's whole trace escapes, or `Q h` holds unguarded at every prefix, every
fetch of every trace returns the text's bytes (THE FETCH EXPORT, decisions Rev 3 delta 3), every message and every read
byte meets `π`, AND (item 1) given a text byte (`hT`) and an escape no non-reading entry triggers (`hEw`), no started
hart of the run ends at a Sail error node (`NoHavocRun`, a CONDITIONAL conjunct: export (vi)'s stop condition `notErr`,
whose `doomed` waiver a fulfilled one-byte store into the text falsifies, `not_doomed`).  Proof: `sail_adequacy` at
`guarded text (E h ∨ Q h)`; classically, if no hart's whole trace escapes, no prefix does (persistence), and the old
tail (`frozen_of`, `fetch_textT`) applies; `pi_valid` (the partition and `traceWf`) gives the protocol.  Its instances
(item 4): `sail_adequacy_g` (`π := True`), `sail_adequacy_textF` (`_g` at `E := fun _ _ => False`, with the export
`hT → NoHavocRun`), `sail_adequacy_text` (its statement unchanged since P5).  No row uses a non-trivial `π` (its
client, mpPtr, is a recorded loss).
WHY NO `no_read_own_then_fulfil`: the obligation assumes `π` only of reads from timestamps STRICTLY below the write's,
so a hart's read of its own (outstanding) message is never assumed and the induction needs no machine fact beyond
the partition and `traceWf`.  The fact matters only for refuting an ESCAPE (a hart released by a bad read), which
this theorem does not attempt: an escaped hart's later writes are unconstrained, and machine v2 (uncertified
promises, Machine.lean's header; `vcap` raised only by performed accesses and `LCtrl`, Machine.lean `loadRunV`, §5 and
`memStep.ctrl`) orders no write of a trap handler after the read that caused the trap (RVWMO rule 13 for a faulting
access), so a pointer row cannot refute its escape without walking the trap path (lane D2-P report; plan Q13 (a)).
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
    ∀ {x y : HState × PState × GSet Nat} {tr : Trace}, soloSteps (anyFab (pstepV2P w.Pr)) w.img w.M w.h x tr y →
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
      simpa using Language.Step.atomic (Λ := (inferInstance : Language HE HSt Unit (HState × Trace))) hs [] []
    have := ih (τ0 ++ [(l, ots)]) n κ ρ (by simpa using hns)
    have h2 := NSteps.cons hS this
    simp only [List.nil_append] at h2
    rw [show (l, ots) :: tr = [(l, ots)] ++ tr from rfl, List.length_append]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h2

/-! ## 2. Per-hart adequacy -/

section adeq

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]

omit [InvGpreS GF] [GhostVarG GF HSt] in
/-- The postcondition iris-lean's adequacy hands back for a final thread (`(toVal e).elim True (stopPost Ψ)`), as a
pure fact: a stopped thread meets the stop condition. -/
theorem post_notErr {Ψ : Trace → Prop} (e : HE) :
    ((toVal e).elim iprop(True) (stopPost Ψ) : IProp GF) ⊢ ⌜∀ s τ, e = HE.stop s τ → notErr Ψ τ s⌝ := by
  cases e with
  | run w s => exact pure_intro fun _ _ h => by cases h
  | stop s τ => exact pure_mono fun hne _ _ h => by cases h; exact hne

/-- **PER-HART ADEQUACY, BOTH EXPORTS** (one skeleton): after any thread run from the hart's initial state, the trace
invariant holds of the reached trace, and a run that ends STOPPED at `s` after `τ` meets the stop condition there. -/
theorem hart_adequate_gen {Pr : BitVec 64 → Bool} {img : Image} {M : List PMsg} {h : Nat} {Ψ : Trace → Prop} {s0 : HState}
    (hΨ0 : Ψ []) (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp Pr img M h Ψ s0)
    {n : Nat} {κs : List Unit} {es : List HE} {σ : HSt}
    (hsteps : NSteps n ([HE.run ⟨Pr, img, M, h⟩ s0], (psInit, [])) κs (es, σ)) :
    Ψ σ.2 ∧ ∀ s τ, es = [HE.stop s τ] → notErr Ψ τ s := by
  refine wp_strong_adequacy_gen (hlc := hlc) (GF := GF) Stuckness.MaybeStuck [HE.run ⟨Pr, img, M, h⟩ s0]
    (psInit, []) n κs es σ _ (fun _ => 0) ?_ hsteps
  intro Hinv
  have hw := @hwp Hinv
  iintro
  imod ghost_var_alloc ((psInit, []) : HSt) with ⟨%γ, H⟩
  have hs := ghost_var_split (GF := GF) γ ((psInit, []) : HSt) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave ⟨H1, H2⟩ := hs $$ H
  imodintro
  iexists (fun σ _ _ _ => hartInterp (GF := GF) γ Ψ σ), [stopPost Ψ],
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
  iintro %es' %t2' %Heq %Hlen %_ Hσ Hpost _
  unfold hartInterp
  icases Hσ with ⟨_, %Hf⟩
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 (by simpa using Hlen)
  ihave Hpost := BigSepL2.bigSepL2_singleton.1 $$ Hpost
  ihave %Hne := post_notErr (Ψ := Ψ) e $$ Hpost
  iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
  ipureintro
  refine ⟨Hf, fun s τ hes => Hne s τ ?_⟩
  rw [hes] at Heq
  injection Heq with he
  exact he.symm

/-- **PER-HART ADEQUACY**: after any thread run from the hart's initial state, the trace invariant holds of the
reached trace. -/
theorem hart_adequate {Pr : BitVec 64 → Bool} {img : Image} {M : List PMsg} {h : Nat} {Ψ : Trace → Prop} {s0 : HState}
    (hΨ0 : Ψ []) (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp Pr img M h Ψ s0)
    {n : Nat} {κs : List Unit} {es : List HE} {σ : HSt}
    (hsteps : NSteps n ([HE.run ⟨Pr, img, M, h⟩ s0], (psInit, [])) κs (es, σ)) : Ψ σ.2 :=
  (hart_adequate_gen (hlc := hlc) (GF := GF) hΨ0 (fun {_} => hwp) hsteps).1

/-- **PER-HART ADEQUACY, THE STOP EXPORT** (item 1): a thread run from the hart's start that ends STOPPED at `s` after
`τ` meets the stop condition there. -/
theorem hart_stop {Pr : BitVec 64 → Bool} {img : Image} {M : List PMsg} {h : Nat} {Ψ : Trace → Prop} {s0 : HState}
    (hΨ0 : Ψ []) (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp Pr img M h Ψ s0)
    {n : Nat} {κs : List Unit} {s : HState} {τ : Trace} {σ : HSt}
    (hsteps : NSteps n ([HE.run ⟨Pr, img, M, h⟩ s0], (psInit, [])) κs ([HE.stop s τ], σ)) : notErr Ψ τ s :=
  (hart_adequate_gen (hlc := hlc) (GF := GF) hΨ0 (fun {_} => hwp) hsteps).2 s τ rfl

end adeq

/-! ## 3. `sail_adequacy` -/

/-- **`sail_adequacy`** (VETTED, plan P5; Mini's `mini_adequacy` minus (i)).  At every reservation policy `Pr`, over
every valid run of machine v2 over the real Sail emission `pstepV2P Pr`, from the image `img`, any initial fabric `d0`
and the harts `ps`, with final memory `M`, given every hart's wp against `M`: (ii) `Ψ h` holds of every prefix of
every hart's trace; (iii) every
timestamp of `M` is fulfilled by exactly one hart, its author, and (iii') none twice; (v) every trace is
well-formed against `M` (loads/fetches read what they return, writes fulfil their own message); (vi) every started
hart ends at no Sail error node unless its invariant is vacuous there (`notErr`, item 1: the logic's stop, appended
after the hart's whole solo run, `hart_stop`). -/
theorem sail_adequacy {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates}
    (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (Ψ : Nat → Trace → Prop) (hΨ0 : ∀ h, Ψ h [])
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp Pr img M h (Ψ h) s) :
      (∀ h k, Ψ h ((run.trace h).take k))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M
    ∧ ∀ (h : Nat) (s : HState), ps[h]? = some s →
        ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧ notErr (Ψ h) (run.trace h) ag.paSt := by
  obtain ⟨hpart, hnd⟩ := validRun_partition hv
  refine ⟨fun h k => ?_, hpart, hnd, validRun_traceWf hv, fun h s hs => ?_⟩
  · cases hs : ps[h]? with
    | none =>
      unfold PFRun.trace; rw [validRun_traceNone hv.1 hs]; simpa using hΨ0 h
    | some s =>
      obtain ⟨_, _, P0, _, hsolo⟩ := validRun_soloD hv.1 h s hs
      rw [hv.2] at hsolo
      obtain ⟨z, hk, _⟩ := soloSteps_take hsolo k
      have hn := solo_nsteps (w := ⟨Pr, img, M, h⟩) hk [] 0 [] _ (.refl _)
      have := hart_adequate (hlc := hlc) (GF := GF) (hΨ0 h) (fun {_} => hwp h s hs) hn
      unfold PFRun.trace
      simpa using this
  · obtain ⟨ag, hag, P0, _, hsolo⟩ := validRun_soloD hv.1 h s hs
    rw [hv.2] at hsolo
    refine ⟨ag, hag, ?_⟩
    have hS : Language.Step ([HE.run ⟨Pr, img, M, h⟩ ag.paSt], (ag.paWs, traceOf h run.evs)) []
        ([HE.stop ag.paSt (traceOf h run.evs)], (ag.paWs, traceOf h run.evs)) := by
      simpa using Language.Step.atomic (Λ := (inferInstance : Language HE HSt Unit (HState × Trace)))
        (hstep.stop ⟨Pr, img, M, h⟩ ag.paSt ag.paWs (traceOf h run.evs)) [] []
    have hn := solo_nsteps (w := ⟨Pr, img, M, h⟩) hsolo [] _ _ _ (NSteps.cons hS (.refl _))
    have := hart_stop (hlc := hlc) (GF := GF) (hΨ0 h) (fun {_} => hwp h s hs) hn
    unfold PFRun.trace
    simpa using this

/-! ## 4. The fetch guard and the frozen text -/

/-- Every fetch of the trace returns `F`'s bytes wherever `F` has one (SailS0Walk.lean `fetchOk`, per entry). -/
def fetchesOk (F : Image) (τ : Trace) : Prop := ∀ e ∈ τ, fetchOk F e.1

/-- **NO HAVOC IN A RUN** (item 1): every hart started from `ps` is, at the end of `run`, at no Sail error node.  The
body of `Prog.NoHavoc` at one run. -/
def NoHavocRun (ps : List HState) (run : PFRun HState DevStates) : Prop :=
  ∀ (h : Nat) (s : HState), ps[h]? = some s →
    ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧ ¬ HL.sailErr ag.paSt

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
theorem fetch_textT {Pr : BitVec 64 → Bool} {img : Image} {M : List PMsg} {i : Nat} {T : Int → Bool} {x z : HX}
    {A : Trace} (hA : soloSteps (anyFab (pstepV2P Pr)) img M i x A z)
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
theorem frozen_of {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool)
    (Q : Nat → Trace → Prop)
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

/-- **THE FETCH EXPORT** (decisions Rev 3 delta 3): if every `Q h` keeps the fulfilling entries off the text and
export (ii) holds of the guarded invariants, every fetch of every hart's WHOLE trace returns the text's bytes
(`frozen_of`, then `fetch_textT` over the hart's solo run). -/
theorem frozen_fetches {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool)
    (Q : Nat → Trace → Prop)
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hii : ∀ h k, guarded (textOf img T) (Q h) ((run.trace h).take k)) :
    ∀ h, fetchesOk (textOf img T) (run.trace h) := by
  have hD := frozen_of hv T Q hQT hii
  intro h e he
  cases hs : ps[h]? with
  | none => unfold PFRun.trace at he; rw [validRun_traceNone hv.1 hs] at he; cases he
  | some s =>
    obtain ⟨_, _, P0, _, hsolo⟩ := validRun_soloD hv.1 h s hs
    rw [hv.2] at hsolo
    exact fetch_textT hsolo (fun t m _ hm => hD t m hm) e he

/-- `sail_adequacy_text`'s old tail: the guarded `Q` at every prefix, with `hQT`, gives `Q` UNGUARDED at every
prefix, and the fetch export. -/
theorem unguard_of {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool)
    (Q : Nat → Trace → Prop)
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hii : ∀ h k, guarded (textOf img T) (Q h) ((run.trace h).take k)) :
    (∀ h k, Q h ((run.trace h).take k)) ∧ ∀ h, fetchesOk (textOf img T) (run.trace h) := by
  have hF := frozen_fetches hv T Q hQT hii
  exact ⟨fun h k => hii h k (fun e he => hF h e (List.mem_of_mem_take he)), hF⟩

/-! ## 5. Per-hart persistent escapes (plan rev 2 §1.6): the no-havoc conjunct (item 1) -/

/-- **NOT DOOMED** (item 1): a guarded invariant whose `Q` keeps fulfilled writes off the text, and whose escape no
non-reading entry triggers, is not vacuous after a text-faithful, non-escaped trace: a fulfilled one-byte store into
the text falsifies both disjuncts. -/
theorem not_doomed {img : Image} {T : Int → Bool} {E Q : Trace → Prop} {a : Int} (ha : T a = true)
    (hQT : ∀ τ, Q τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hEw : ∀ τ e, labelReads e.1 = none → E (τ ++ [e]) → E τ)
    {τ : Trace} (hf : fetchesOk (textOf img T) τ) (hE : ¬ E τ) :
    ¬ doomed (guarded (textOf img T) (fun τ => E τ ∨ Q τ)) τ := by
  intro hd
  rcases hd [(LStore false false a [0#8] [] [], some 1)]
      (fetchesOk_append.2 ⟨hf, fun e he => by rw [List.mem_singleton.1 he]; trivial⟩) with hE' | hQ
  · exact hE (hEw τ _ rfl hE')
  · have := hQT _ hQ _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl a [0#8] rfl 0 (by simp)
    simp [ha] at this

/-- `NoHavocRun` from export (vi), once the guard is discharged (item 1). -/
theorem noHavocRun_of {ps : List HState} {run : PFRun HState DevStates} {img : Image} {T : Int → Bool}
    {E Q : Nat → Trace → Prop}
    (hne : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∃ ag : PAgent HState, run.cfg.pcAgs[h]? = some ag ∧
      notErr (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) (run.trace h) ag.paSt)
    (hT : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∃ a, T a = true)
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hEw : ∀ h τ e, labelReads e.1 = none → E h (τ ++ [e]) → E h τ)
    (hF : ∀ h, fetchesOk (textOf img T) (run.trace h)) (hE : ¬ ∃ h, E h (run.trace h)) : NoHavocRun ps run := by
  intro h s hs
  obtain ⟨ag, hag, hn⟩ := hne h s hs
  obtain ⟨a, ha⟩ := hT h s hs
  exact ⟨ag, hag, hn.resolve_right (not_doomed ha (hQT h) (hEw h) (hF h) fun he => hE ⟨h, he⟩)⟩

/-! ## 6. Byte protocols -/

/-- A BYTE PROTOCOL: `π a v` — byte `v` may be held at address `a`. -/
abbrev BProto : Type := Int → BitVec 8 → Prop

/-- Every byte the message holds meets `π`. -/
def msgOk (π : BProto) (m : PMsg) : Prop := ∀ a v, m.byteAt a = some v → π a v

/-- Every byte the image holds meets `π`. -/
def imgOk (π : BProto) (img : Image) : Prop := ∀ a v, img a = some v → π a v

/-- Every byte the label reads (`labelReads`: load-like entries and fetches) meets `π`. -/
def rdOk (π : BProto) (l : PLabel) : Prop :=
  ∀ base tvs, labelReads l = some (base, tvs) → bytesAll (fun a _ v => π a v) base tvs

/-- Every byte the label reads FROM A TIMESTAMP BELOW `t` meets `π`. -/
def rdBelow (π : BProto) (t : Nat) (l : PLabel) : Prop :=
  ∀ base tvs, labelReads l = some (base, tvs) → bytesAll (fun a t' v => t' < t → π a v) base tvs

/-- Every byte the label writes (`labelWrite`) meets `π`. -/
def wrOk (π : BProto) (l : PLabel) : Prop :=
  ∀ base data, labelWrite l = some (base, data) → ∀ (j : Nat) (hj : j < data.length), π (base + j) data[j]

/-- **THE PORT OF `validInduction`** (`CoreDefs.lean:206` at U-base): if every message of the log meets `π` once every
earlier message does, every message does (strong induction on the log index). -/
theorem msgs_ok {π : BProto} {M : List PMsg}
    (hstep : ∀ (t : Nat) (m : PMsg), M[t]? = some m → (∀ t' m', t' < t → M[t']? = some m' → msgOk π m') → msgOk π m) :
    ∀ (t : Nat) (m : PMsg), M[t]? = some m → msgOk π m := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih => exact fun m hm => hstep t m hm fun t' m' hlt hm' => ih t' hlt m' hm'

/-- A byte the memory holds at a timestamp `≤ t` meets `π`, if the image and every message below index `t` do. -/
theorem memByte_ok {π : BProto} {img : Image} {M : List PMsg} (himg : imgOk π img) {t : Nat}
    (hM : ∀ t' m', t' < t → M[t']? = some m' → msgOk π m') {t'' : Nat} {a : Int} {v : BitVec 8}
    (h : memByte img M t'' a = some v) (ht : t'' < t + 1) : π a v := by
  cases t'' with
  | zero => exact himg a v h
  | succ k =>
    obtain ⟨m, hm, hb⟩ := PF.memByte_succ h
    exact hM k m (by omega) hm a v hb

/-- The bytes of a write's message meet `π` when the write's label does. -/
theorem msgOk_of_wrOk {π : BProto} {l : PLabel} {b : Int} {d : List (BitVec 8)} {m : PMsg} (hw : wrOk π l)
    (hl : labelWrite l = some (b, d)) (hpa : m.pa = b) (hd : m.data = d) : msgOk π m := by
  obtain ⟨pa, data, tid, cls⟩ := m
  simp only at hpa hd
  subst hpa hd
  intro a v hb
  unfold PMsg.byteAt at hb
  simp only at hb
  split at hb
  · rename_i hle
    obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.1 hb
    have := hw pa data hl _ hj
    rwa [hv, show pa + (((a - pa).toNat : Nat) : Int) = a by omega] at this
  · cases hb

/-! ## 7. The machine half of the byte protocol -/

/-- **`pi_valid`**: in a valid run whose traces satisfy `Q` at every prefix, if every `Q h` makes its hart's
fulfilled writes meet `π` given `π` of every byte the prefix read from a smaller timestamp (`hQπ`), and the image meets
`π`, then every message of the final memory meets `π`, and so does every byte every hart reads. -/
theorem pi_valid {P D : Type} {pstep : P → D → PLabel → P → D → Prop} {img : Image} {d0 : D} {ps : List P}
    {M : List PMsg} {run : PFRun P D} (hv : PF.validRun pstep img d0 ps M run) (π : BProto) (himg : imgOk π img)
    (Q : Nat → Trace → Prop)
    (hQπ : ∀ h τ l t, Q h (τ ++ [(l, some t)]) → (∀ e ∈ τ, rdBelow π t e.1) → wrOk π l)
    (hQ : ∀ h k, Q h ((run.trace h).take k)) :
    (∀ (t : Nat) (m : PMsg), M[t]? = some m → msgOk π m) ∧ ∀ h, ∀ e ∈ run.trace h, rdOk π e.1 := by
  have hwf := validRun_traceWf hv
  have himg' : run.cfg.pcImg = img := PF.validRun_img hv.1
  -- every byte a trace reads is a byte the memory holds at its timestamp
  have hrd : ∀ h e, e ∈ run.trace h → ∀ base tvs, labelReads e.1 = some (base, tvs) →
      bytesAll (fun a t v => memByte img M t a = some v) base tvs := by
    intro h e he base tvs hl
    have := (hwf h e he).1 base tvs hl
    rwa [himg'] at this
  have hmsg : ∀ (t : Nat) (m : PMsg), M[t]? = some m → msgOk π m := by
    refine msgs_ok fun t m hm ih => ?_
    have hlt : t < M.length := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨hh, ⟨hful, _⟩, _⟩ := (validRun_partition hv).1 (t + 1) (by omega) (by omega)
    unfold PFRun.fulfils fulfilsOf at hful
    obtain ⟨⟨l0, o0⟩, he, het⟩ := List.mem_filterMap.1 hful
    simp only at het
    subst het
    obtain ⟨A, B, htr⟩ := List.append_of_mem he
    have htake : (run.trace hh).take (A.length + 1) = A ++ [(l0, some (t + 1))] := by
      unfold PFRun.trace
      rw [htr, show A ++ (l0, some (t + 1)) :: B = (A ++ [(l0, some (t + 1))]) ++ B by simp]
      exact List.take_left' (by simp)
    have hQ' := hQ hh (A.length + 1)
    rw [htake] at hQ'
    have hmemA : ∀ e ∈ A, e ∈ run.trace hh := fun e he' => by
      unfold PFRun.trace; rw [htr]; exact List.mem_append_left _ he'
    have hw := hQπ hh A l0 (t + 1) hQ' fun e he' base tvs hl =>
      bytesAll_mono (fun a t'' v hb ht => memByte_ok himg ih hb ht) _ _ (hrd hh e (hmemA e he') base tvs hl)
    have hent := (hwf hh (l0, some (t + 1)) (by unfold PFRun.trace; rw [htr]; simp)).2
    simp only at hent
    cases hlw : labelWrite l0 with
    | none => rw [hlw] at hent; exact hent.elim
    | some bd =>
      obtain ⟨b, d⟩ := bd
      rw [hlw] at hent
      obtain ⟨m', hm', hpa, hda, _⟩ := hent
      rw [Nat.add_sub_cancel, hm] at hm'
      cases hm'
      exact msgOk_of_wrOk hw hlw hpa hda
  refine ⟨hmsg, fun h e he base tvs hl => ?_⟩
  exact bytesAll_mono (fun a t v hb => memByte_ok (t := t) himg (fun t' m' _ hm' => hmsg t' m' hm') hb
    (Nat.lt_succ_self t)) _ _ (hrd h e he base tvs hl)

/-! ## 8. THE escape adequacy `sail_adequacy_pi`, and its instances -/

/-- **`sail_adequacy_pi`** (plan rev 2 §2 D2-P; item 4: THE escape adequacy, of which `sail_adequacy_g`,
`_textF` and `_text` are instances): per-hart escapes `E` and a byte protocol `π`.  Each hart proves
`guarded text (E h ∨ Q h)`; `Q` keeps the hart's writes off the text (`hQT`) and makes every fulfilled write meet `π`
given `π` of the bytes its prefix read from smaller timestamps (`hQπ`); the image meets `π` (`himg`).  Then either
some hart's trace escapes, or `Q h` holds UNGUARDED of every prefix of every trace, every fetch returns the text's
bytes, every message of the final memory meets `π`, every byte every hart reads meets `π`, and, given a text byte for
every started hart and an escape no non-reading entry triggers, no started hart ends at a Sail error node
(`NoHavocRun`, item 1); and exports (iii), (iii'), (v) as `sail_adequacy`. -/
theorem sail_adequacy_pi {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool) (π : BProto)
    (E Q : Nat → Trace → Prop)
    (hEp : ∀ h τ e, E h τ → E h (τ ++ [e])) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (himg : imgOk π img) (hQπ : ∀ h τ l t, Q h (τ ++ [(l, some t)]) → (∀ e ∈ τ, rdBelow π t e.1) → wrOk π l)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp Pr img M h (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) s) :
      ((∃ h, E h (run.trace h)) ∨
        ((∀ h k, Q h ((run.trace h).take k)) ∧ (∀ h, fetchesOk (textOf img T) (run.trace h)) ∧
          (∀ (t : Nat) (m : PMsg), M[t]? = some m → msgOk π m) ∧ (∀ h, ∀ e ∈ run.trace h, rdOk π e.1) ∧
          ((∀ (h : Nat) (s : HState), ps[h]? = some s → ∃ a, T a = true) →
           (∀ h τ e, labelReads e.1 = none → E h (τ ++ [e]) → E h τ) → NoHavocRun ps run)))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M := by
  obtain ⟨hii, h3, h4, h5, hne⟩ := sail_adequacy (hlc := hlc) (GF := GF) hv
    (fun h => guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) (fun h _ => .inr (hQ0 h)) hwp
  refine ⟨?_, h3, h4, h5⟩
  by_cases hE : ∃ h, E h (run.trace h)
  · exact .inl hE
  obtain ⟨hQ, hF⟩ := unguard_of hv T Q hQT fun h k hf => (hii h k hf).resolve_left fun hk => hE ⟨h, by
    have := escape_append (hEp h) ((run.trace h).drop k) _ hk
    rwa [List.take_append_drop] at this⟩
  obtain ⟨hm, hr⟩ := pi_valid hv π himg Q hQπ hQ
  exact .inr ⟨hQ, hF, hm, hr, fun hT hEw => noHavocRun_of hne hT hQT hEw hF hE⟩

/-- **`sail_adequacy_g`** (plan rev 2 §1.6, plus the fetch export of decisions Rev 3 delta 3, plus item 1's
conditional no-havoc conjunct; item 4: the `π := True` instance of `sail_adequacy_pi`): `sail_adequacy_text` with
per-hart PERSISTENT escape predicates `E h`.  Each hart proves `guarded text (E h ∨ Q h)`; only `Q` must keep the
hart's writes off the text (`hQT`).  Then either some hart's trace escapes, or `Q h` holds UNGUARDED of every prefix
of every hart's trace, every fetch of every trace returns the text's bytes, and, given a text byte for every started
hart and an escape no non-reading entry triggers, no started hart ends at a Sail error node (`NoHavocRun`); and
exports (iii), (iii'), (v) as `sail_adequacy`. -/
theorem sail_adequacy_g {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool)
    (E Q : Nat → Trace → Prop)
    (hEp : ∀ h τ e, E h τ → E h (τ ++ [e])) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp Pr img M h (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) s) :
      ((∃ h, E h (run.trace h)) ∨
        ((∀ h k, Q h ((run.trace h).take k)) ∧ (∀ h, fetchesOk (textOf img T) (run.trace h)) ∧
          ((∀ (h : Nat) (s : HState), ps[h]? = some s → ∃ a, T a = true) →
           (∀ h τ e, labelReads e.1 = none → E h (τ ++ [e]) → E h τ) → NoHavocRun ps run)))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M :=
  let ⟨hEQ, h3, h4, h5⟩ := sail_adequacy_pi (hlc := hlc) (GF := GF) hv T (fun _ _ => True) E Q hEp hQ0 hQT
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) hwp
  ⟨hEQ.imp_right fun ⟨hQ, hF, _, _, hN⟩ => ⟨hQ, hF, hN⟩, h3, h4, h5⟩

/-- A wp is a wp of any pointwise-equivalent trace invariant. -/
theorem wp_iff {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF] {Pr : BitVec 64 → Bool}
    {img : Image} {M : List PMsg} {h : Nat} {Ψ Ψ' : Trace → Prop} {s : HState} (hw : ⊢@{IProp GF} wp Pr img M h Ψ s)
    (he : ∀ τ, Ψ τ ↔ Ψ' τ) : ⊢@{IProp GF} wp Pr img M h Ψ' s := by
  obtain rfl : Ψ = Ψ' := funext fun τ => propext (he τ)
  exact hw

/-- **`sail_adequacy_textF`**: `sail_adequacy_text` with item 1's NO-HAVOC export (given a text byte for every
started hart, no started hart ends at a Sail error node, `NoHavocRun`); the instance `E := fun _ _ => False` of
`sail_adequacy_g`. -/
theorem sail_adequacy_textF {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool)
    (Q : Nat → Trace → Prop) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp Pr img M h (guarded (textOf img T) (Q h)) s) :
      (∀ h k, Q h ((run.trace h).take k))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M
    ∧ ((∀ (h : Nat) (s : HState), ps[h]? = some s → ∃ a, T a = true) → NoHavocRun ps run) := by
  obtain ⟨hE, h3, h4, h5⟩ := sail_adequacy_g (hlc := hlc) (GF := GF) hv T (fun _ _ => False) Q
    (fun _ _ _ h => h) hQ0 hQT (fun h s hs _ =>
      wp_iff (hwp h s hs) (fun τ => ⟨fun hq hf => .inr (hq hf), fun hq hf => (hq hf).resolve_left id⟩))
  obtain ⟨hQ, -, hN⟩ := hE.resolve_left fun ⟨_, h⟩ => h
  exact ⟨hQ, h3, h4, h5, fun hT => hN hT fun _ _ _ _ h => h⟩

/-- **`sail_adequacy_text`** (VETTED, plan P5: the frozen corollary the examples use).  As `sail_adequacy` with
`Ψ h := guarded (textOf img T) (Q h)`, if every `Q h` constrains every fulfilling entry to write outside the text
range `T` (`hQT`), then `Q h` holds UNGUARDED of every prefix of every hart's trace.  (Plan rev 2 §1.6: the instance
`E := fun _ _ => False` of `sail_adequacy_g`, through `sail_adequacy_textF`; statement unchanged.) -/
theorem sail_adequacy_text {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {Pr : BitVec 64 → Bool} {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg}
    {run : PFRun HState DevStates} (hv : PF.validRun (pstepV2P Pr) img d0 ps M run) (T : Int → Bool)
    (Q : Nat → Trace → Prop) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp Pr img M h (guarded (textOf img T) (Q h)) s) :
      (∀ h k, Q h ((run.trace h).take k))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M :=
  let ⟨hQ, h3, h4, h5, _⟩ := sail_adequacy_textF (hlc := hlc) (GF := GF) hv T Q hQ0 hQT hwp
  ⟨hQ, h3, h4, h5⟩

end Weak.Prom.SailL
