/-
Weak/Logic: **THE ESCAPE HELPERS**: what a row whose hart may ESCAPE (Logic/Wp.lean `doomed`: its guarded invariant
`guarded text (E ∨ Q)` with a persistent escape `E`) needs beyond `sail_adequacy` (Logic/Adequacy.lean), when the
escape is refuted at the run level instead of by `sail_adequacy_g`/`_pi` (whose escape branch keeps only the
escaped hart's `E` and drops every other hart's invariant).
* `frozen_below` — THE FROZEN TEXT BELOW A BOUND, ONE AUTHOR: if every message at a log index `< B` is hart `h0`'s,
  and `h0`'s guarded `Q0` keeps its fulfilled writes off the text, every such message is off the text, and the prefix
  of `h0`'s trace that fulfils it meets `Q0` UNGUARDED (`frozen_of`'s strong induction, restricted to one author and
  to the timestamps below `B`; the fetches before a fulfil read below it, `PromiseMach.Ziccid.memStep_fulfil_gt` and
  `fetch_textT`);
* `not_doomedS`, `noHavocRun_ofS` — `not_doomed`/`noHavocRun_of` with the escape tested only at the one-byte text
  store `not_doomed` appends (their `hEw` quantifies over every non-reading entry, which an escape that completes on a
  control label or a register write does not meet).
Program-agnostic; the first client is the checked message-passing row (Litmus/Proof/MpCheck.lean).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Logic.Adequacy

namespace Weak.Logic

open Weak.Emit Weak.PromiseMach

open MachCSL MachCSL.Stdpp Iris.Std
open Weak.PromiseMach (Image)
open Weak.PromiseMach (Trace anyFab validRun_soloD validRun_traceNone validRun_partition validRun_traceWf PFRun
    PFRun.trace PFRun.fulfils)
open Weak.Walk (solo_split)
open PLabel

/-- **THE FROZEN TEXT BELOW A BOUND, ONE AUTHOR**: if every message at a log index `< B` is hart `h0`'s and `h0`'s
guarded `Q0` keeps its fulfilled writes off the text, every such message is off the text and the prefix of `h0`'s
trace that fulfils it meets `Q0` UNGUARDED.  (`frozen_of`'s strong induction; the fetches before a fulfil read below
it, `PromiseMach.Ziccid.memStep_fulfil_gt` + `fetch_textT`.) -/
theorem frozen_below {Pr : BitVec 64 → Bool} {img : Image} {d0 : MachCSL.DevStates} {ps : List Emit.HState}
    {M : List PMsg} {run : PFRun Emit.HState MachCSL.DevStates}
    (hv : PromiseMach.validRun (Emit.step Pr) img d0 ps M run) (T : Int → Bool) {h0 : Nat} {Q0 : Trace → Prop}
    {B : Nat} (hQT : ∀ τ, Q0 τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hii : ∀ k, guarded (textOf img T) Q0 ((run.trace h0).take k))
    (hauth : ∀ t m, t < B → M[t]? = some m → m.tid = some h0) :
    ∀ t m, t < B → M[t]? = some m → offText T m ∧
      ∃ A l rest, run.trace h0 = A ++ (l, some (t + 1)) :: rest ∧ Q0 (A ++ [(l, some (t + 1))]) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro m htB hm
  have hlt : t < M.length := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨hh, ⟨hful, htid⟩, _⟩ := (validRun_partition hv).1 (t + 1) (by omega) (by omega)
  -- the fulfilling hart is the author, `h0`
  have hh0 : hh = h0 := by
    have e : tidAt M (t + 1) = m.tid := by simp [tidAt, msgAt, hm]
    rw [e, hauth t m htB hm] at htid
    exact (Option.some.inj htid).symm
  rw [hh0] at hful
  cases hp : ps[h0]? with
  | none =>
    have : run.fulfils h0 = [] := by unfold PFRun.fulfils fulfilsOf; rw [validRun_traceNone hv.1 hp]; rfl
    rw [this] at hful; cases hful
  | some p =>
  obtain ⟨_, _, P0, _, hs⟩ := validRun_soloD hv.1 h0 p hp
  rw [hv.2] at hs
  unfold PFRun.fulfils fulfilsOf at hful
  obtain ⟨⟨l0, o0⟩, he, het⟩ := List.mem_filterMap.1 hful
  simp only at het
  subst het
  obtain ⟨A, R, htr⟩ := List.append_of_mem he
  rw [htr] at hs
  obtain ⟨z, hA, hR⟩ := solo_split hs
  cases hR with
  | step _ _ _ p' ws' prom' _ _ _ hm1 _ =>
  have hz := Ziccid.memStep_fulfil_gt hm1
  -- every message below the fetch view is below `t`, hence below `B`: off the text by the induction
  have hfA := fetch_textT (T := T) hA (fun t' m' h1 h2 => (ih t' (by omega) m' (by omega) h2).1)
  have htake : (run.trace h0).take (A.length + 1) = A ++ [(l0, some (t + 1))] := by
    unfold PFRun.trace
    rw [htr, show A ++ (l0, some (t + 1)) :: R = (A ++ [(l0, some (t + 1))]) ++ R by simp]
    exact List.take_left' (by simp)
  have hQ := hii (A.length + 1)
  rw [htake] at hQ
  have hQ' := hQ (fetchesOk_append.2 ⟨hfA, fun e he => by
    rw [List.mem_singleton] at he; subst he; exact memStep_some_fetchOk hm1⟩)
  have hoff := hQT _ hQ' (l0, some (t + 1)) (List.mem_append_right _ (List.mem_singleton_self _)) rfl
  have hwf := (validRun_traceWf hv h0 (l0, some (t + 1)) (by unfold PFRun.trace; rw [htr]; simp)).2
  refine ⟨?_, A, l0, R, by unfold PFRun.trace; exact htr, hQ'⟩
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

/-- `not_doomed` with the escape tested only at the store it appends. -/
theorem not_doomedS {img : Image} {T : Int → Bool} {E Q : Trace → Prop} {a : Int} (ha : T a = true)
    (hQT : ∀ τ, Q τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hEs : ∀ τ, E (τ ++ [(LStore false false a [0#8] [] [], some 1)]) → E τ)
    {τ : Trace} (hf : fetchesOk (textOf img T) τ) (hE : ¬ E τ) :
    ¬ doomed (guarded (textOf img T) (fun τ => E τ ∨ Q τ)) τ := by
  intro hd
  rcases hd [(LStore false false a [0#8] [] [], some 1)]
      (fetchesOk_append.2 ⟨hf, fun e he => by rw [List.mem_singleton.1 he]; trivial⟩) with hE' | hQ
  · exact hE (hEs τ hE')
  · have := hQT _ hQ _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl a [0#8] rfl 0 (by simp)
    simp [ha] at this

/-- `noHavocRun_of` over `not_doomedS`. -/
theorem noHavocRun_ofS {ps : List Emit.HState} {run : PFRun Emit.HState MachCSL.DevStates} {img : Image}
    {T : Int → Bool} {E Q : Nat → Trace → Prop}
    (hne : ∀ h s, ps[h]? = some s → ∃ ag : PAgent Emit.HState, run.cfg.pcAgs[h]? = some ag ∧
      notErr (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) (run.trace h) ag.paSt)
    (hT : ∀ (h : Nat) (s : Emit.HState), ps[h]? = some s → ∃ a, T a = true)
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hEs : ∀ h τ a, E h (τ ++ [(LStore false false a [0#8] [] [], some 1)]) → E h τ)
    (hF : ∀ h, fetchesOk (textOf img T) (run.trace h)) (hE : ¬ ∃ h, E h (run.trace h)) : NoHavocRun ps run := by
  intro h s hs
  obtain ⟨ag, hag, hn⟩ := hne h s hs
  obtain ⟨a, ha⟩ := hT h s hs
  exact ⟨ag, hag, hn.resolve_right (not_doomedS ha (hQT h) (fun τ => hEs h τ a) (hF h) fun he => hE ⟨h, he⟩)⟩

end Weak.Logic
