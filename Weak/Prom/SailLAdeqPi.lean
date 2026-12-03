/-
Weak/Prom: **`sail_adequacy_pi` — `sail_adequacy_g` with a BYTE PROTOCOL `π`** (plan of record rev 2, series U, §2
"D2-P (mpPtr)": "extends `sail_adequacy_g` with a byte-protocol parameter `π`, keeping the *same* theorem with
`sail_adequacy_text` still an instance … The obligation is per fulfilled write: `π` holds of the write's bytes, given
`π` for every read with a smaller timestamp in the same prefix.  The soundness induction is a port of
`validInduction` (`CoreDefs.lean:206`), strong induction on timestamps").  Lane D2-P; SailLAdeq.lean is lane D0a's,
so the generalisation lives here and `sail_adequacy_g` is re-derived as its `π := True` instance
(`sail_adequacy_g_of_pi`, the statement of SailLAdeq.lean's `sail_adequacy_g` verbatim).

* `BProto` — a byte protocol `π a v` ("byte `v` may sit at address `a`"); `msgOk π m` (every byte a message holds),
  `imgOk π img`, `rdOk π l` (every byte a label reads, `labelReads`), `rdBelow π t l` (every byte it reads FROM A
  TIMESTAMP BELOW `t`), `wrOk π l` (every byte it writes, `labelWrite`).
* `msgs_ok` — THE PORT OF `validInduction`: if every message meets `π` once every earlier one does, all do
  (strong induction on the log index).
* `pi_valid` — the machine half: in a valid run in which `Q h` holds of every prefix of every trace, if every `Q`
  makes its hart's fulfilled writes meet `π` given `rdBelow π t` of the prefix (`hQπ`), and the image meets `π`,
  then every message of the final memory and every byte every hart reads meets `π`.  A message `t + 1` is fulfilled by
  exactly one hart (`validRun_partition`) at an entry of its trace; the prefix before it reads, at every timestamp
  `≤ t`, a byte of the image or of a message below `t + 1` (`validRun_traceWf`), which meets `π` by the induction
  hypothesis; `hQπ` then gives the write, and `traceWf` makes the message's bytes the write's.
* `sail_adequacy_pi` — THE THEOREM: `sail_adequacy_g` (escapes `E`, the fetch guard, the fetch export) whose `Q`
  branch also exports `π` of every message and of every read.  Its proof is `sail_adequacy_g`'s (U0.7) plus
  `pi_valid`; `sail_adequacy_g_of_pi` (`π := True`) and `sail_adequacy_textPi` (`E := False`) are instances.
WHY NO `no_read_own_then_fulfil`: the obligation assumes `π` only of reads from timestamps STRICTLY below the write's,
so a hart's read of its own (outstanding) message is never assumed and the induction needs no machine fact beyond
the partition and `traceWf`.  The fact matters only for refuting an ESCAPE (a hart released by a bad read), which
this theorem does not attempt: an escaped hart's later writes are unconstrained, and machine v2 (uncertified
promises, Machine.lean:21; `vcap` raised only by performed accesses and `LCtrl`, Machine.lean:367–453, :638) orders
no write of a trap handler after the read that caused the trap (RVWMO rule 13 for a faulting access), so a pointer
row cannot refute its escape without walking the trap path (lane D2-P report; plan Q13 (a)).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLAdeq
import Weak.Prom.MachWf

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Weak (Image)
open Weak.Prom
open Weak.Prom.PF (Trace validRun_partition validRun_traceWf exU tidAt PFRun PFRun.trace PFRun.fulfils
  PFRun.traceWf)
open Iris Iris.ProgramLogic Iris.BI

/-! ## 1. Byte protocols -/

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

/-! ## 2. The machine half -/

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

/-! ## 3. The theorem -/

/-- **`sail_adequacy_pi`** (plan rev 2 §2 D2-P): `sail_adequacy_g` with a byte protocol `π`.  Each hart proves
`guarded text (E h ∨ Q h)`; `Q` keeps the hart's writes off the text (`hQT`) and makes every fulfilled write meet `π`
given `π` of the bytes its prefix read from smaller timestamps (`hQπ`); the image meets `π` (`himg`).  Then either
some hart's trace escapes, or `Q h` holds UNGUARDED of every prefix of every trace, every fetch returns the text's
bytes, every message of the final memory meets `π` and every byte every hart reads meets `π`; and exports (iii),
(iii'), (v) as `sail_adequacy`. -/
theorem sail_adequacy_pi {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (T : Int → Bool) (π : BProto) (E Q : Nat → Trace → Prop)
    (hEp : ∀ h τ e, E h τ → E h (τ ++ [e])) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (himg : imgOk π img) (hQπ : ∀ h τ l t, Q h (τ ++ [(l, some t)]) → (∀ e ∈ τ, rdBelow π t e.1) → wrOk π l)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp img M h (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) s) :
      ((∃ h, E h (run.trace h)) ∨
        ((∀ h k, Q h ((run.trace h).take k)) ∧ (∀ h, fetchesOk (textOf img T) (run.trace h)) ∧
          (∀ (t : Nat) (m : PMsg), M[t]? = some m → msgOk π m) ∧ ∀ h, ∀ e ∈ run.trace h, rdOk π e.1))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M := by
  obtain ⟨hii, h3, h4, h5⟩ := sail_adequacy (hlc := hlc) (GF := GF) hv
    (fun h => guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) (fun h _ => .inr (hQ0 h)) hwp
  refine ⟨?_, h3, h4, h5⟩
  by_cases hE : ∃ h, E h (run.trace h)
  · exact .inl hE
  obtain ⟨hQ, hF⟩ := unguard_of hv T Q hQT fun h k hf => (hii h k hf).resolve_left fun hk => hE ⟨h, by
    have := escape_append (hEp h) ((run.trace h).drop k) _ hk
    rwa [List.take_append_drop] at this⟩
  exact .inr ⟨hQ, hF, pi_valid hv π himg Q hQπ hQ⟩

/-- **`sail_adequacy_g` IS THE INSTANCE `π := True`** of `sail_adequacy_pi` (its statement verbatim, SailLAdeq.lean). -/
theorem sail_adequacy_g_of_pi {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (T : Int → Bool) (E Q : Nat → Trace → Prop)
    (hEp : ∀ h τ e, E h τ → E h (τ ++ [e])) (hQ0 : ∀ h, Q h [])
    (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp img M h (guarded (textOf img T) (fun τ => E h τ ∨ Q h τ)) s) :
      ((∃ h, E h (run.trace h)) ∨
        ((∀ h k, Q h ((run.trace h).take k)) ∧ ∀ h, fetchesOk (textOf img T) (run.trace h)))
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M := by
  obtain ⟨hb, h3, h4, h5⟩ := sail_adequacy_pi (hlc := hlc) (GF := GF) hv T (fun _ _ => True) E Q hEp hQ0 hQT
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) hwp
  exact ⟨hb.imp id fun ⟨hQ, hF, _⟩ => ⟨hQ, hF⟩, h3, h4, h5⟩

/-- **`sail_adequacy_textPi`**: the instance `E := False` (no escapes) — `sail_adequacy_textF` with the `π` export:
the VALUE-DOMAIN form for rows whose harts never escape. -/
theorem sail_adequacy_textPi {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [GhostVarG GF HSt]
    {img : Image} {d0 : DevStates} {ps : List HState} {M : List PMsg} {run : PFRun HState DevStates}
    (hv : PF.validRun pstepV2 img d0 ps M run) (T : Int → Bool) (π : BProto) (Q : Nat → Trace → Prop)
    (hQ0 : ∀ h, Q h []) (hQT : ∀ h τ, Q h τ → ∀ e ∈ τ, e.2.isSome = true → wrOff T e.1)
    (himg : imgOk π img) (hQπ : ∀ h τ l t, Q h (τ ++ [(l, some t)]) → (∀ e ∈ τ, rdBelow π t e.1) → wrOk π l)
    (hwp : ∀ (h : Nat) (s : HState), ps[h]? = some s → ∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} wp img M h (guarded (textOf img T) (Q h)) s) :
      (∀ h k, Q h ((run.trace h).take k))
    ∧ (∀ h, fetchesOk (textOf img T) (run.trace h))
    ∧ (∀ (t : Nat) (m : PMsg), M[t]? = some m → msgOk π m)
    ∧ (∀ h, ∀ e ∈ run.trace h, rdOk π e.1)
    ∧ (∀ t, 1 ≤ t → t ≤ M.length → exU (fun hh => t ∈ run.fulfils hh ∧ tidAt M t = some hh))
    ∧ (∀ h, (run.fulfils h).Nodup)
    ∧ run.traceWf M := by
  obtain ⟨hE, h3, h4, h5⟩ := sail_adequacy_pi (hlc := hlc) (GF := GF) hv T π (fun _ _ => False) Q
    (fun _ _ _ h => h) hQ0 hQT himg hQπ (fun h s hs _ =>
      wp_iff (hwp h s hs) (fun τ => ⟨fun hq hf => .inr (hq hf), fun hq hf => (hq hf).resolve_left id⟩))
  obtain ⟨hQ, hF, hM, hR⟩ := hE.resolve_left fun ⟨_, h⟩ => h
  exact ⟨hQ, hF, hM, hR, h3, h4, h5⟩

end Weak.Prom.SailL

#print axioms Weak.Prom.SailL.sail_adequacy_pi
#print axioms Weak.Prom.SailL.sail_adequacy_g_of_pi
#print axioms Weak.Prom.SailL.sail_adequacy_textPi
