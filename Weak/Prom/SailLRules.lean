/-
Weak/Prom: **S-2, the generic instruction rules and the QUIET-POST CALCULUS** (plan `S2_plan.md` rev 3, P3: "Leaf rules
… from `wp_walk` + `KStepP` (+ the quiet-post calculus: deterministic posts of LRegW/LCtrl/LInstr/LSilent/tick;
fetch's `wIfv := vf` existential)").

The trace invariant of the rules is `ΨR F R := guarded F (R ∘ memEvS)`: `R` of the MEMORY ENTRIES of the trace (Mini's
`fun τ => Q (memEv τ)`), guarded by faithful fetches.  Every non-memory label keeps it.  The memory labels
(`isMemL`) are every load-like and every write label, and a failed SC (`LExFail`, the machine-visible `scFail`; plan of
record rev 2 §1.6).
Every rule holds at every reservation policy: the world's `w.Pr` (item 2) is the platform of the emission step and of
the class conclusions.
* `wp_bnd` — the instruction boundary (`LInstr`, any `tick`, to `riscvStepP w.Pr tick`; SailS0WalkRun.lean
  `pstepV2P_bndClean`).
* `wp_KG` — ONE CLASS STEP from `KStepXP w.Pr` (SailKKit.lean) at EVERY SC outcome `sc`, its end channel, templates and
  frame following `sc` and the stream (lane D0b: the SC and AMO classes): `wp_bnd` then `wp_walk` (over `wkX`, every
  SC outcome); its end facts `KEndX`.  `wp_KX` is its instance at one end channel `ixE`; `wp_K` is `wp_KX`'s at a
  class conclusion `KStepP w.Pr` (it holds for every SC outcome; the clean channel `ixL w`; end facts `KEnd`, with
  `bndClean`).  The client's obligation is `R` of every walk-consistent prefix; its continuation sees the instance of
  ALL the templates.
* The quiet-post calculus: `qdet`/`qpost`/`qWs` (the deterministic arms), `fpost` (the fetch, `vf` free),
  `mrun_desil` (silent steps change nothing), `mrun_qdet`, the template splits.
* `wp_Kq` (fetch + quiet labels: fence, ALU, branch, jump), `wp_Kst` (fetch, `LCtrl []`, one plain store),
  `wp_Krd` (fetch, `LCtrl []`, one read, any read label, then deterministic labels; lane D0b), `wp_Kld` (its plain
  load instance, with the register write): every label of the instruction turned into exact posts; one `▷` before
  the continuation (Löb loops).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailLWalk
import Weak.Prom.SailKKit

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D
open Weak (Image Dsrc paZ)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Weak.Prom.HL (bndClean)
open Weak.Prom.SailS0 (pstepV2P_bndClean)
open Weak.Prom.SailS0 (Tm LAns wkX nsl okL pfxL labL isSil fetchOk fetchTm tickTm agree mipv answers_nthByte
  pfxL_nil okL_append pfxL_append labL_ns okL_split)
open Weak.Prom.SailS0b (ixL mPin)
open Weak.Prom.SailK (KStepP KStepXP cycW)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

/-! ## 1. Memory entries, the rules' invariant -/

/-- The MEMORY labels (every load-like and every write label, and a failed SC: plan of record rev 2 §1.6). -/
def isMemL : PLabel → Bool
  | LLoad .. => true
  | LStore .. => true
  | LAmoLd .. => true
  | LAmoSt .. => true
  | LExLoad .. => true
  | LExStore .. => true
  | LExFail => true
  | LCmo .. => true
  | _ => false

/-- The memory entries of a trace. -/
def memEvS (τ : Trace) : Trace := τ.filter (fun e => isMemL e.1)

/-- **THE RULES' TRACE INVARIANT**: `R` of the memory entries, guarded by faithful fetches. -/
abbrev ΨR (F : Image) (R : Trace → Prop) : Trace → Prop := guarded F (fun τ => R (memEvS τ))

theorem memEvS_append (τ1 τ2 : Trace) : memEvS (τ1 ++ τ2) = memEvS τ1 ++ memEvS τ2 := List.filter_append ..

theorem memEvS_quiet (τ : Trace) {l : PLabel} (o : Option Nat) (h : isMemL l = false) :
    memEvS (τ ++ [(l, o)]) = memEvS τ := by
  simp [memEvS, List.filter_append, h]

theorem memEvS_mem (τ : Trace) {l : PLabel} (o : Option Nat) (h : isMemL l = true) :
    memEvS (τ ++ [(l, o)]) = memEvS τ ++ [(l, o)] := by
  simp [memEvS, List.filter_append, h]

/-- The end facts of a class step at ANY end channel (`KStepXP`'s): next PC, the pins, the frame. -/
def KEndX (mt tick : Bool) (g : RegFile) (pc' : BitVec 64) (fC : RegFile) : Prop :=
  g .PC = pc' ∧ agree (mPin (mt || tick)) g ∧ ∀ r, r ∉ cycW → g r = fC r

/-- The end facts of a class step at its clean channel `ixL wd` (`KStepP`'s): `KEndX` and a clean boundary. -/
def KEnd (mt tick : Bool) (g : RegFile) (pc' : BitVec 64) (fC : RegFile) (wd : BitVec 32) : Prop :=
  g .PC = pc' ∧ agree (mPin (mt || tick)) g ∧ (∀ r, r ∉ cycW → g r = fC r) ∧ bndClean (ixL wd)

/-! ## 2. The quiet-post calculus -/

/-- The DETERMINISTIC labels (memory half without choice, no fulfil). -/
def qdet : PLabel → Bool
  | LSilent => true
  | LRegW .. => true
  | LCtrl _ => true
  | LInstr => true
  | LFence .. => true
  | _ => false

/-- The post memory state of a deterministic label (`memStep`'s silent, regW, ctrl, instr, fence arms). -/
def qpost (ws : PState) : PLabel → PState
  | LRegW rd srcs => { ws with wRegv := insert ws.wRegv rd (srcsView ws srcs) }
  | LCtrl srcs => { ws with wVcap := max (srcsView ws srcs) ws.wVcap }
  | LInstr => { ws with wLdv := 0, wRmw := none }
  | LFence pr pw sr sw => fencePost ws pr pw sr sw
  | _ => ws

/-- The memory state after the deterministic labels `ls`. -/
def qWs (ws : PState) (ls : List PLabel) : PState := ls.foldl qpost ws

/-- The post of a fetch at the fetch view `vf` (`memStep.fetch`). -/
def fpost (ws : PState) (base : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) : PState :=
  { ws with wIfr := max ws.wIfr (bytesMax (fun _ t => t) base tvs), wIfv := vf }

/-- The tick's labels (SailCyc `tickTm`). -/
def tickL (tick : Bool) : List PLabel := if tick then [LRegW 49 [], LRegW 41 []] else []

theorem tickTm_eq (tick : Bool) : tickTm tick = (tickL tick).map Tm.lab := by cases tick <;> rfl

theorem qdet_tick (tick : Bool) : ∀ l ∈ tickL tick, qdet l = true := by
  cases tick <;> simp [tickL, qdet]

theorem qWs_append (ws : PState) (l1 l2 : List PLabel) : qWs ws (l1 ++ l2) = qWs (qWs ws l1) l2 := List.foldl_append ..

theorem qdet_mem {l : PLabel} (h : qdet l = true) : isMemL l = false := by cases l <;> first | rfl | cases h

theorem memStep_qdet {img : Image} {M : List PMsg} {i : Nat} {pr pr' : GSet Nat} {ws ws' : PState} {l : PLabel}
    {ots : Option Nat} (hq : qdet l = true) (h : memStep img M i pr ws l ots ws' pr') :
    ots = none ∧ ws' = qpost ws l := by
  cases h <;> first | exact ⟨rfl, rfl⟩ | cases hq

theorem memStep_fetch {img : Image} {M : List PMsg} {i : Nat} {pr pr' : GSet Nat} {ws ws' : PState} {b : Int}
    {tvs : List (Nat × BitVec 8)} {ots : Option Nat} (h : memStep img M i pr ws (LIFetch b tvs) ots ws' pr') :
    ots = none ∧ ∃ vf, ws' = fpost ws b tvs vf := by
  cases h with
  | fetch _ _ vf _ _ _ => exact ⟨rfl, vf, rfl⟩

variable {img : Image} {M : List PMsg} {h : Nat}

theorem isSil_iff {l : PLabel} : isSil l = true ↔ l = LSilent := by cases l <;> simp [isSil]

/-- Silent steps change nothing: a run is a run of its non-silent labels. -/
theorem mrun_desil : ∀ {ws ws' : PState} {tr : Trace}, mrun img M h ws tr ws' →
    ∃ tr' : Trace, mrun img M h ws tr' ws' ∧ tr'.map Prod.fst = nsl tr ∧ memEvS tr' = memEvS tr := by
  intro ws ws' tr hr
  induction hr with
  | nil ws => exact ⟨[], .nil _, rfl, rfl⟩
  | cons ws l ots ws1 tr ws2 pr pr' hm _ ih =>
    obtain ⟨tr', h1, h2, h3⟩ := ih
    cases hs : isSil l with
    | true =>
      have e := isSil_iff.1 hs; subst e
      cases hm
      exact ⟨tr', h1, by simp [nsl, labL, isSil, h2], by simpa [memEvS, isMemL] using h3⟩
    | false =>
      refine ⟨(l, ots) :: tr', .cons _ _ _ _ _ _ _ _ hm h1, ?_, ?_⟩
      · simp only [List.map_cons, nsl, labL, hs, Bool.false_eq_true, if_false, h2]; rfl
      · simp only [memEvS, List.filter_cons] at h3 ⊢; rw [h3]

/-- A run of deterministic labels: the post is `qWs`, no memory entry, no fulfil. -/
theorem mrun_qdet : ∀ {ws ws' : PState} {tr : Trace}, mrun img M h ws tr ws' → (∀ e ∈ tr, qdet e.1 = true) →
    ws' = qWs ws (tr.map Prod.fst) ∧ memEvS tr = [] := by
  intro ws ws' tr hr
  induction hr with
  | nil ws => intro _; exact ⟨rfl, rfl⟩
  | cons ws l ots ws1 tr ws2 pr pr' hm _ ih =>
    intro hq
    have hl := hq _ (List.mem_cons_self ..)
    obtain ⟨rfl, rfl⟩ := memStep_qdet hl hm
    obtain ⟨e1, e2⟩ := ih (fun e he => hq e (List.mem_cons_of_mem _ he))
    refine ⟨e1, ?_⟩
    simp only [memEvS, List.filter_cons, qdet_mem hl] at e2 ⊢
    exact e2

theorem mrun_split : ∀ {ws ws' : PState} {tr1 tr2 : Trace}, mrun img M h ws (tr1 ++ tr2) ws' →
    ∃ ws1, mrun img M h ws tr1 ws1 ∧ mrun img M h ws1 tr2 ws' := by
  intro ws ws' tr1 tr2 hr
  induction tr1 generalizing ws with
  | nil => exact ⟨ws, .nil _, hr⟩
  | cons e tr ih =>
    cases hr with
    | cons _ l ots ws1 _ _ pr pr' hm hr =>
      obtain ⟨wsm, h1, h2⟩ := ih hr
      exact ⟨wsm, .cons _ _ _ _ _ _ _ _ hm h1, h2⟩

/-! ## 3. Template lists -/

/-! `okL_split` is SailS0WalkRun.lean's (one statement, one proof). -/

theorem pfxL_split : ∀ {ts1 ts2 : List Tm} {ls : List PLabel}, pfxL (ts1 ++ ts2) ls →
    pfxL ts1 ls ∨ ∃ ls1 ls2, ls = ls1 ++ ls2 ∧ okL ts1 ls1 ∧ pfxL ts2 ls2
  | [], _, ls, h => .inr ⟨[], ls, rfl, trivial, h⟩
  | _ :: _, _, [], _ => .inl trivial
  | _ :: ts1, ts2, l :: ls, h => by
    rcases pfxL_split (ts1 := ts1) (ts2 := ts2) h.2 with h2 | ⟨ls1, ls2, rfl, h1, h2⟩
    · exact .inl ⟨h.1, h2⟩
    · exact .inr ⟨l :: ls1, ls2, rfl, ⟨h.1, h1⟩, h2⟩

theorem okL_labs : ∀ {ls ls' : List PLabel}, okL (ls.map Tm.lab) ls' → ls' = ls
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [okL_labs h.2]; exact congrArg (· :: _) h.1
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pfxL_labs : ∀ {ls ls' : List PLabel}, pfxL (ls.map Tm.lab) ls' → ∀ l ∈ ls', l ∈ ls
  | _, [], _, _, hl => by cases hl
  | _ :: _, l' :: ls', h, l, hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact List.mem_cons.2 (.inl h.1)
    · exact List.mem_cons_of_mem _ (pfxL_labs h.2 l hl)
  | [], _ :: _, h, _, _ => h.elim

theorem okL_len : ∀ {ts : List Tm} {ls : List PLabel}, okL ts ls → ls.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [okL_len h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem nsl_append (tr1 tr2 : Trace) : nsl (tr1 ++ tr2) = nsl tr1 ++ nsl tr2 := SailS0.nsl_append tr1 tr2

/-- Cut a trace at a split of its non-silent labels. -/
theorem nsl_cut : ∀ {tr : Trace} {ls1 ls2 : List PLabel}, nsl tr = ls1 ++ ls2 →
    ∃ tr1 tr2, tr = tr1 ++ tr2 ∧ nsl tr1 = ls1 ∧ nsl tr2 = ls2
  | tr, [], ls2, h => ⟨[], tr, rfl, rfl, h⟩
  | [], _ :: _, _, h => by simp [nsl] at h
  | (l, o) :: tr, l1 :: ls1, ls2, h => by
    simp only [nsl, labL] at h
    split at h
    · obtain ⟨tr1, tr2, rfl, h1, h2⟩ := nsl_cut (tr := tr) (ls1 := l1 :: ls1) (ls2 := ls2) (by simpa using h)
      refine ⟨(l, o) :: tr1, tr2, rfl, ?_, h2⟩
      simp only [nsl, labL]; rw [if_pos (by assumption)]; simpa using h1
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨tr1, tr2, rfl, h1, h2⟩ := nsl_cut (tr := tr) (ls1 := ls1) (ls2 := ls2) h
      refine ⟨(l, o) :: tr1, tr2, rfl, ?_, h2⟩
      simp only [nsl, labL]; rw [if_neg (by assumption)]; simp [h1]

/-- A run whose non-silent labels are given: the run of those labels (silents dropped). -/
theorem mrun_labs {ws ws' : PState} {tr : Trace} {ls : List PLabel} (hr : mrun img M h ws tr ws')
    (hn : nsl tr = ls) : ∃ tr' : Trace, mrun img M h ws tr' ws' ∧ tr'.map Prod.fst = ls ∧ memEvS tr' = memEvS tr := by
  obtain ⟨tr', h1, h2, h3⟩ := mrun_desil hr
  exact ⟨tr', h1, h2.trans hn, h3⟩

/-- A run of deterministic non-silent labels: post `qWs`, no memory entry. -/
theorem mrun_qdetL {ws ws' : PState} {tr : Trace} {ls : List PLabel} (hr : mrun img M h ws tr ws')
    (hn : nsl tr = ls) (hq : ∀ l ∈ ls, qdet l = true) : ws' = qWs ws ls ∧ memEvS tr = [] := by
  obtain ⟨tr', h1, h2, h3⟩ := mrun_labs hr hn
  obtain ⟨e1, e2⟩ := mrun_qdet h1 (fun e he => hq _ (h2 ▸ List.mem_map_of_mem he))
  rw [h2] at e1
  exact ⟨e1, h3 ▸ e2⟩

/-- No memory entry in a run whose labels are not memory labels. -/
theorem memEvS_nil {tr : Trace} (h : ∀ l ∈ nsl tr, isMemL l = false) : memEvS tr = [] := by
  apply List.filter_eq_nil_iff.2
  intro e he hm
  have hs : isSil e.1 = false := by
    cases hs : isSil e.1
    · rfl
    · rw [isSil_iff.1 hs] at hm; cases hm
  rw [SailS0.nsl_mem he hs |> h e.1] at hm
  cases hm

/-- THE FRONT of every class: a fetch of the word `wd` at `pc`, then `LCtrl []`. -/
theorem front_run {ws ws' : PState} {tr : Trace} {pc : Int} {wd : BitVec 32}
    (hok : okL [fetchTm pc wd, .lab (LCtrl [])] (nsl tr)) (hr : mrun img M h ws tr ws') :
    ∃ tvs vf, ws' = qpost (fpost ws pc tvs vf) (LCtrl []) ∧ memEvS tr = [] := by
  obtain ⟨l1, l2, hl⟩ : ∃ l1 l2, nsl tr = [l1, l2] := by
    match e : nsl tr, hok with
    | [l1, l2], _ => exact ⟨l1, l2, rfl⟩
  rw [hl] at hok
  obtain ⟨⟨tvs, _, rfl⟩, rfl, _⟩ := hok
  obtain ⟨tr', h1, h2, h3⟩ := mrun_labs hr hl
  match tr', h1, h2 with
  | [(_, o1), (_, o2)], .cons _ _ _ _ _ _ _ _ hm1 (.cons _ _ _ _ _ _ _ _ hm2 (.nil _)), rfl =>
    obtain ⟨_, vf, rfl⟩ := memStep_fetch hm1
    obtain ⟨_, rfl⟩ := memStep_qdet rfl hm2
    exact ⟨tvs, vf, rfl, by rw [← h3]; rfl⟩

/-- A prefix of the front: no memory entry. -/
theorem front_pfx {tr : Trace} {pc : Int} {wd : BitVec 32} (hp : pfxL [fetchTm pc wd, .lab (LCtrl [])] (nsl tr)) :
    memEvS tr = [] := by
  apply memEvS_nil
  intro l hl
  refine SailS0.pfxL_all (Q := fun l => isMemL l = false) hp ?_ l hl
  intro T hT l' hl'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · obtain ⟨tvs, _, rfl⟩ := hl'; rfl
  · cases hl'; rfl

/-! ## 3b. The memory events -/

/-- The state after `LInstr`, the fetch and `LCtrl []` (the FRONT of every class). -/
def fr (ws : PState) (pc : Int) (tvs : List (Nat × BitVec 8)) (vf : Nat) : PState :=
  qpost (fpost (qpost ws LInstr) pc tvs vf) (LCtrl [])

/-- A plain store's facts at its pre-state (`memStep.store`, aq = rl = false): the message, COH, EXT. -/
def StOk (w : HW) (ws : PState) (a : Int) (dat : List (BitVec 8)) (asrc vsrc : List Dsrc) (ts : Nat) : Prop :=
  w.M[ts - 1]? = some ⟨a, dat, some w.h, .plain⟩ ∧ cohBelow ws a dat.length ts ∧
    stPreA ws false false (srcsView ws asrc) (srcsView ws vsrc) < ts

/-- A plain store's post (`memStep.store`). -/
def stPost (ws : PState) (a : Int) (n : Nat) (asrc vsrc : List Dsrc) (ts : Nat) : PState :=
  acqPost (storeRun ws false (srcsView ws asrc) (max (srcsView ws asrc) (srcsView ws vsrc)) a n ts) false ts

/-- A plain load's facts at its pre-state (`memStep.load`, aq = rl = false). -/
def LdOk (w : HW) (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) : Prop :=
  loadOk w.img w.M ws (ldPre ws false false (srcsView ws asrc)) a tvs ∧
    invalCite w.M ws (ldPre ws false false (srcsView ws asrc)) vi a tvs

/-- A plain load's post (`memStep.load`). -/
def ldPost (ws : PState) (a : Int) (tvs : List (Nat × BitVec 8)) (asrc : List Dsrc) (vi : Nat) : PState :=
  loadRunV ws false false (srcsView ws asrc) vi a tvs

/-- A memory label then deterministic labels: the memory step and `qWs`. -/
theorem mem_cut {ws ws' : PState} {tr : Trace} {l : PLabel} {ls : List PLabel} (hl : isMemL l = true)
    (hn : nsl tr = l :: ls) (hq : ∀ l ∈ ls, qdet l = true) (hr : mrun img M h ws tr ws') :
    ∃ o pr pr' ws1, memStep img M h pr ws l o ws1 pr' ∧ ws' = qWs ws1 ls ∧ memEvS tr = [(l, o)] := by
  obtain ⟨tr', h1, h2, h3⟩ := mrun_labs hr hn
  match tr', h1, h2 with
  | (_, o) :: tr'', .cons _ _ _ ws1 _ _ pr pr' hm hr', e =>
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨e1, e2⟩ := mrun_qdet hr' (fun x hx => hq _ (e ▸ List.mem_map_of_mem hx))
    refine ⟨o, pr, pr', ws1, hm, by rw [e1, e], ?_⟩
    rw [← h3]; simp only [memEvS, List.filter_cons, hl, if_true]
    simp only [memEvS] at e2; rw [e2]

theorem memStep_st {w : HW} {pr pr' : GSet Nat} {ws ws' : PState} {a : Int} {dat : List (BitVec 8)}
    {asrc vsrc : List Dsrc} {o : Option Nat}
    (hm : memStep w.img w.M w.h pr ws (LStore false false a dat asrc vsrc) o ws' pr') :
    ∃ ts, o = some ts ∧ StOk w ws a dat asrc vsrc ts ∧ ws' = stPost ws a dat.length asrc vsrc ts := by
  cases hm with
  | store _ _ _ _ _ _ ts _ hM hc he => exact ⟨ts, rfl, ⟨hM, hc, he⟩, rfl⟩

theorem memStep_ld {w : HW} {pr pr' : GSet Nat} {ws ws' : PState} {a : Int} {tvs : List (Nat × BitVec 8)}
    {asrc : List Dsrc} {o : Option Nat} (hm : memStep w.img w.M w.h pr ws (LLoad false false a tvs asrc) o ws' pr') :
    o = none ∧ ∃ vi, LdOk w ws a tvs asrc vi ∧ ws' = ldPost ws a tvs asrc vi := by
  cases hm with
  | load _ _ _ _ _ hl vi hci => exact ⟨rfl, vi, ⟨hl, hci⟩, rfl⟩

/-- THE CUT of a class with one memory template `T` after the front: no memory entry yet, or the front's state, `T`'s
instance and `qWs` after it. -/
theorem cls_cut {ws ws' : PState} {tr : Trace} {pc : Int} {wd : BitVec 32} {T : Tm} {Lq : List PLabel}
    (hT : ∀ l, T.ok l → isMemL l = true) (hLq : ∀ l ∈ Lq, qdet l = true)
    (hp : pfxL ([fetchTm pc wd, .lab (LCtrl [])] ++ T :: Lq.map Tm.lab) (nsl tr))
    (hr : mrun img M h (qpost ws LInstr) tr ws') :
    memEvS tr = [] ∨ ∃ tvs vf l o pr pr' ws1 ls, T.ok l ∧ memStep img M h pr (fr ws pc tvs vf) l o ws1 pr' ∧
      ws' = qWs ws1 ls ∧ memEvS tr = [(l, o)] ∧
      (okL ([fetchTm pc wd, .lab (LCtrl [])] ++ T :: Lq.map Tm.lab) (nsl tr) → ls = Lq) := by
  rcases pfxL_split hp with h1 | ⟨ls1, ls2, hn, hok1, hp2⟩
  · exact .inl (front_pfx h1)
  obtain ⟨tr1, tr2, rfl, e1, e2⟩ := nsl_cut hn
  obtain ⟨wsm, hr1, hr2⟩ := mrun_split hr
  rw [← e1] at hok1
  obtain ⟨tvs, vf, rfl, hev1⟩ := front_run hok1 hr1
  match ls2, hp2, e2 with
  | [], _, e2 =>
    exact .inl (by rw [memEvS_append, hev1, memEvS_nil (by rw [e2]; intro l hl; cases hl)]; rfl)
  | l :: ls, hp2, e2 =>
    have hq : ∀ x ∈ ls, qdet x = true := fun x hx => hLq _ (pfxL_labs hp2.2 x hx)
    obtain ⟨o, pr, pr', ws1, hm, hws, hev2⟩ := mem_cut (hT l hp2.1) e2 hq hr2
    refine .inr ⟨tvs, vf, l, o, pr, pr', ws1, ls, hp2.1, hm, hws, by rw [memEvS_append, hev1, hev2]; rfl, ?_⟩
    intro hok
    obtain ⟨a, b, he, h1, h2⟩ := okL_split hok
    rw [e1] at hok1
    have := List.append_inj (he.symm.trans (by rw [nsl_append, e1, e2])) (by rw [okL_len h1, okL_len hok1])
    rw [this.2] at h2
    exact okL_labs h2.2

/-! ## 4. The boundary and ONE class step -/

section rules

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}

theorem ΨR_quiet {τ : Trace} {l : PLabel} (o : Option Nat) (hq : isMemL l = false) (hΨ : ΨR F R τ) :
    ΨR F R (τ ++ [(l, o)]) := by
  intro hf
  rw [memEvS_quiet _ _ hq]
  exact hΨ (fetchesOk_append.1 hf).1

/-- **THE BOUNDARY**: at a clean boundary the only step is `LInstr` to the cycle at the world's policy,
`riscvStepP w.Pr tick` (any `tick`). -/
theorem wp_bnd {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} (hc : bndClean ix) :
    hartSt γ ws τ ∗ ▷ (∀ tick, hartSt γ (qpost ws LInstr) (τ ++ [(LInstr, none)]) -∗
        wpH γ w (ΨR F R) ⟨cpu, riscvStepP w.Pr tick, f, none, ixNone⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wpH_lift (s := ⟨cpu, .pure (), f, none, ix⟩) HL.sailErr_pure)
  iframe Hst
  inext
  iintro %l %ots %s' %ws1 %pr %pr' %d %d' %hp %hm %hΨ
  obtain ⟨rfl, tick, rfl⟩ := pstepV2P_bndClean hc hp
  obtain ⟨rfl, rfl⟩ := memStep_qdet rfl hm
  imodintro
  isplitr
  · ipureintro; exact ΨR_quiet _ rfl hΨ
  iintro Hst
  iapply Hk
  iexact Hst

/-- **ONE CLASS STEP, IN GENERAL** (lane D0b): the boundary, then the walk (`wp_walk`, every SC outcome), with the
end channel `ixE`, the templates `tm` and the frame `fC` depending on the SC outcome `sc` and the answer stream `la`
(the SC class: its channel, templates and `rd` follow `sc`; the AMO class: its channel's read slot follows `la`); the
continuation is told `sc` and `la`. -/
theorem wp_KG {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32}
    {ixE : Bool → LAns → Ix} {tm : Bool → LAns → List Tm} {pc' : BitVec 64} {fC : Bool → LAns → RegFile}
    (hc : bndClean ix) (hK : ∀ tick la sc, KStepXP w.Pr F mt tick la sc f wd (ixE sc la) (tm sc la) pc' (fC sc la))
    (hob : ∀ tick sc la tr ws', pfxL (tm sc la ++ tickTm tick) (nsl tr) →
      mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) → R (memEvS τ ++ memEvS tr)) :
    hartSt γ ws τ ∗ ▷ (∀ tick sc la g tr ws', ⌜KEndX mt tick g pc' (fC sc la)⌝ -∗
        ⌜okL (tm sc la ++ tickTm tick) (nsl tr)⌝ -∗ ⌜mrun w.img w.M w.h (qpost ws LInstr) tr ws'⌝ -∗
        hartSt γ ws' (τ ++ (LInstr, none) :: tr) -∗ wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixE sc la⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply wp_bnd hc
  iframe Hst
  inext
  iintro %tick Hst
  have hw0 : ∀ sc la, ∃ res, wkX F la sc f ixNone [] (riscvStepP w.Pr tick) = some res := fun sc la => by
    obtain ⟨g, W, wd', la', e, _⟩ := hK tick la sc; exact ⟨_, e⟩
  have hob' : WObl F w (fun τ => R (memEvS τ)) f ixNone [] (riscvStepP w.Pr tick) (qpost ws LInstr)
      (τ ++ [(LInstr, none)]) := by
    intro sc la res tr ws' he hp hmr _ hQ
    obtain ⟨g, W, wd', la', e, _⟩ := hK tick la sc
    rw [e] at he; cases he
    rw [memEvS_quiet _ _ rfl] at hQ
    simp only [memEvS_append, memEvS_quiet _ _ (show isMemL LInstr = false from rfl)]
    exact hob tick sc la tr ws' hp hmr hQ
  iapply (wp_walk cpu γ w F (fun τ => R (memEvS τ)) (riscvStepP w.Pr tick) f ixNone [] (qpost ws LInstr)
    (τ ++ [(LInstr, none)]) hw0 hob')
  iframe Hst
  unfold WK
  iintro %sc %la %res %tr %ws' %he %hok %hmr Hst
  obtain ⟨g, W, wd', la', e, hpc, hag, hfr⟩ := hK tick la sc
  rw [e] at he; cases he
  ihave H := Hk $$ %tick %sc %la %g %tr %ws' %⟨hpc, hag, hfr⟩ %hok %hmr
  iapply H
  rw [show τ ++ (LInstr, none) :: tr = τ ++ [(LInstr, none)] ++ tr by simp]
  iexact Hst

/-- **ONE CLASS STEP AT ANY END CHANNEL** from `KStepXP w.Pr` at every SC outcome `sc`: `wp_KG` at a fixed end channel
`ixE` (templates and frame following the stream only). -/
theorem wp_KX {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {ixE : Ix}
    {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile} (hc : bndClean ix)
    (hK : ∀ tick la sc, KStepXP w.Pr F mt tick la sc f wd ixE (tm la) pc' (fC la))
    (hob : ∀ tick la tr ws', pfxL (tm la ++ tickTm tick) (nsl tr) → mrun w.img w.M w.h (qpost ws LInstr) tr ws' →
      R (memEvS τ) → R (memEvS τ ++ memEvS tr)) :
    hartSt γ ws τ ∗ ▷ (∀ tick la g tr ws', ⌜KEndX mt tick g pc' (fC la)⌝ -∗ ⌜okL (tm la ++ tickTm tick) (nsl tr)⌝ -∗
        ⌜mrun w.img w.M w.h (qpost ws LInstr) tr ws'⌝ -∗ hartSt γ ws' (τ ++ (LInstr, none) :: tr) -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixE⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wp_KG (ixE := fun _ _ => ixE) (tm := fun _ la => tm la) (fC := fun _ la => fC la) hc
    (fun tick la sc => hK tick la sc) (fun tick _ la => hob tick la))
  iframe Hst
  inext
  iintro %tick %sc %la %g %tr %ws' %hend %hok %hmr Hst
  ihave H := Hk $$ %tick %la %g %tr %ws' %hend %hok %hmr
  iapply H
  iexact Hst

/-- **ONE CLASS STEP** from a class conclusion `KStepP w.Pr`: `wp_KX` (it holds for every SC outcome) at the clean
end channel `ixL wd`. -/
theorem wp_K {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32}
    {tm : LAns → List Tm} {pc' : BitVec 64} {fC : LAns → RegFile} (hc : bndClean ix)
    (hK : ∀ tick la, KStepP w.Pr F mt tick la f wd (tm la) pc' (fC la))
    (hob : ∀ tick la tr ws', pfxL (tm la ++ tickTm tick) (nsl tr) → mrun w.img w.M w.h (qpost ws LInstr) tr ws' →
      R (memEvS τ) → R (memEvS τ ++ memEvS tr)) :
    hartSt γ ws τ ∗ ▷ (∀ tick la g tr ws', ⌜KEnd mt tick g pc' (fC la) wd⌝ -∗ ⌜okL (tm la ++ tickTm tick) (nsl tr)⌝ -∗
        ⌜mrun w.img w.M w.h (qpost ws LInstr) tr ws'⌝ -∗ hartSt γ ws' (τ ++ (LInstr, none) :: tr) -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wp_KX hc (fun tick la sc => (hK tick la).1 sc) hob)
  iframe Hst
  inext
  iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
  ihave H := Hk $$ %tick %la %g %tr %ws' %⟨hend.1, hend.2.1, hend.2.2, (hK tick la).2⟩ %hok %hmr
  iapply H
  iexact Hst

/-! ## 5. The three instruction shapes -/

/-- **A QUIET INSTRUCTION** (fetch, then deterministic labels `L`: fence, ALU, branch, jump): no obligation; the
post is `qWs` of the fetch post. -/
theorem wp_Kq {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {L : List PLabel}
    {pc' : BitVec 64} {fC : RegFile} (hc : bndClean ix)
    (hK : ∀ tick la, KStepP w.Pr F mt tick la f wd (fetchTm (paZ (f .PC)) wd :: L.map Tm.lab) pc' fC)
    (hL : ∀ l ∈ L, qdet l = true) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g pc' fC wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) (L ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hnm : ∀ (ls : List PLabel) (tick : Bool),
      pfxL (fetchTm (paZ (f .PC)) wd :: (L ++ tickL tick).map Tm.lab) ls → ∀ l ∈ ls, isMemL l = false := by
    intro ls tick hp l hl
    refine SailS0.pfxL_all (Q := fun l => isMemL l = false) hp ?_ l hl
    intro T hT l' hl'
    rcases List.mem_cons.1 hT with rfl | hT
    · obtain ⟨tvs, _, rfl⟩ := hl'; rfl
    · obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hT
      cases hl'
      rcases List.mem_append.1 h0 with h0 | h0
      · exact qdet_mem (hL _ h0)
      · exact qdet_mem (qdet_tick tick _ h0)
  have hob : ∀ (tick : Bool) (la : LAns) (tr : Trace) (ws' : PState), pfxL ((fetchTm (paZ (f .PC)) wd :: L.map Tm.lab) ++ tickTm tick) (nsl tr) →
      mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) → R (memEvS τ ++ memEvS tr) := by
    intro tick la tr ws' hp _ hR
    rw [tickTm_eq, List.cons_append, ← List.map_append] at hp
    rw [memEvS_nil (hnm _ tick hp), List.append_nil]; exact hR
  iintro ⟨Hst, Hk⟩
  iapply (wp_K hc hK hob)
  · iframe Hst
    inext
    iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
    rw [tickTm_eq, List.cons_append, ← List.map_append] at hok
    obtain ⟨l1, ls, hl, ⟨tvs, _, rfl⟩, hls⟩ : ∃ l1 ls, nsl tr = l1 :: ls ∧ (fetchTm (paZ (f .PC)) wd).ok l1 ∧
        okL ((L ++ tickL tick).map Tm.lab) ls := by
      match e : nsl tr, hok with
      | l1 :: ls, hok => exact ⟨l1, ls, rfl, hok.1, hok.2⟩
    have hls' := okL_labs hls
    obtain ⟨tr1, tr2, rfl, h1, h2⟩ := nsl_cut (ls1 := [LIFetch (paZ (f .PC)) tvs]) (ls2 := ls) (by rw [hl]; rfl)
    obtain ⟨wsm, hr1, hr2⟩ := mrun_split hmr
    obtain ⟨tr1', hr1', hm1, he1⟩ := mrun_labs hr1 h1
    match tr1', hr1', hm1 with
    | [(_, o1)], .cons _ _ _ _ _ _ _ _ hf (.nil _), rfl =>
    obtain ⟨_, vf, rfl⟩ := memStep_fetch hf
    obtain ⟨hws, hev⟩ := mrun_qdetL hr2 (h2.trans hls') (fun l hl => by
      rcases List.mem_append.1 hl with h | h
      · exact hL _ h
      · exact qdet_tick tick _ h)
    have hmem : memEvS (τ ++ (LInstr, none) :: (tr1 ++ tr2)) = memEvS τ := by
      rw [memEvS_append, ← List.cons_append, memEvS_append, hev,
        show memEvS ((LInstr, none) :: tr1) = memEvS tr1 from rfl, ← he1]
      simp [memEvS, isMemL]
    ihave H := Hk $$ %tick %tvs %vf %g %(τ ++ (LInstr, none) :: (tr1 ++ tr2)) %ws' %hend %hmem %hws
    iapply H
    iexact Hst

/-- **A PLAIN STORE** (fetch, `LCtrl []`, the store; sw/sd): the client's obligation is `R` with the store entry
for every fulfil `ts` meeting the store's facts at the front's state; the post is `stPost` then the tick. -/
theorem wp_Kst {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {a : Int}
    {dat : List (BitVec 8)} {asrc vsrc : List Dsrc} {pc' : BitVec 64} (hc : bndClean ix)
    (hK : ∀ tick la, KStepP w.Pr F mt tick la f wd
      [fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)] pc' f)
    (hob : ∀ tvs vf ts, StOk w (fr ws (paZ (f .PC)) tvs vf) a dat asrc vsrc ts → R (memEvS τ) →
      R (memEvS τ ++ [(LStore false false a dat asrc vsrc, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) a dat asrc vsrc ts⌝ -∗
        ⌜KEnd mt tick g pc' f wd⌝ -∗ ⌜memEvS tr = memEvS τ ++ [(LStore false false a dat asrc vsrc, some ts)]⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) a dat.length asrc vsrc ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hshape : ∀ tick, [fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)] ++
      tickTm tick = [fetchTm (paZ (f .PC)) wd, .lab (LCtrl [])] ++
        .lab (LStore false false a dat asrc vsrc) :: (tickL tick).map Tm.lab := fun tick => by rw [tickTm_eq]; rfl
  have hT : ∀ l, Tm.ok (.lab (LStore false false a dat asrc vsrc)) l → isMemL l = true := fun l hl => by
    cases hl; rfl
  have hob' : ∀ (tick : Bool) (la : LAns) (tr : Trace) (ws' : PState),
      pfxL ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .lab (LStore false false a dat asrc vsrc)] ++ tickTm tick)
        (nsl tr) → mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) → R (memEvS τ ++ memEvS tr) := by
    intro tick la tr ws' hp hmr hR
    rw [hshape] at hp
    rcases cls_cut hT (qdet_tick tick) hp hmr with h0 | ⟨tvs, vf, l, o, pr, pr', ws1, ls, hTl, hm, _, hev, _⟩
    · rw [h0, List.append_nil]; exact hR
    · cases hTl
      obtain ⟨ts, rfl, hst, _⟩ := memStep_st hm
      rw [hev]; exact hob tvs vf ts hst hR
  iintro ⟨Hst, Hk⟩
  iapply (wp_K hc hK hob')
  iframe Hst
  inext
  iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
  rw [hshape] at hok
  rcases cls_cut hT (qdet_tick tick) (SailS0.okL_pfxL hok) hmr with h0 |
    ⟨tvs, vf, l, o, pr, pr', ws1, ls, hTl, hm, hws, hev, hls⟩
  · exfalso
    obtain ⟨l, hl, hTl⟩ := SailS0.okL_ex hok (.lab (LStore false false a dat asrc vsrc)) (by simp)
    cases hTl
    obtain ⟨o, ho⟩ := SailS0.mem_nsl hl
    have : (LStore false false a dat asrc vsrc, o) ∈ memEvS tr := List.mem_filter.2 ⟨ho, rfl⟩
    rw [h0] at this; cases this
  · cases hTl
    obtain ⟨ts, rfl, hst, rfl⟩ := memStep_st hm
    rw [hls hok] at hws
    have hmem : memEvS (τ ++ (LInstr, none) :: tr) = memEvS τ ++ [(LStore false false a dat asrc vsrc, some ts)] := by
      rw [memEvS_append, show memEvS ((LInstr, none) :: tr) = memEvS tr from rfl, hev]
    ihave H := Hk $$ %tick %tvs %vf %ts %g %(τ ++ (LInstr, none) :: tr) %ws' %hst %hend %hmem %hws
    iapply H
    iexact Hst

/-- **ONE READ** (fetch, `LCtrl []`, a read of `n` bytes answered by the stream's head, labelled `mk`, then the
deterministic labels `Lw`): the obligation and the continuation see the read's memory step from the front's state;
the post is its post, then `Lw` and the tick.  `wp_Kld` (a plain load) and SailLExcl's `wp_Klr` (an LR) are its
instances. -/
theorem wp_Krd {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {n : Nat}
    {mk : List (Nat × BitVec 8) → PLabel} {Lw : List PLabel} {pc' : BitVec 64} {fC : LAns → RegFile}
    (hc : bndClean ix) (hK : ∀ tick la, KStepP w.Pr F mt tick la f wd
      ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (SailS0.wordOf (la 0) n) mk] ++ Lw.map Tm.lab) pc' (fC la))
    (hmk : ∀ tvs, isMemL (mk tvs) = true) (hLw : ∀ l ∈ Lw, qdet l = true)
    (hob : ∀ tvs vf ltvs o pr pr' ws1, ltvs.length = n →
      memStep w.img w.M w.h pr (fr ws (paZ (f .PC)) tvs vf) (mk ltvs) o ws1 pr' → R (memEvS τ) →
        R (memEvS τ ++ [(mk ltvs, o)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick la tvs vf ltvs o pr pr' ws1 g tr ws',
        ⌜Weak.Prom.answers n (SailS0.wordOf (la 0) n) ltvs⌝ -∗
        ⌜memStep w.img w.M w.h pr (fr ws (paZ (f .PC)) tvs vf) (mk ltvs) o ws1 pr'⌝ -∗
        ⌜KEnd mt tick g pc' (fC la) wd⌝ -∗ ⌜memEvS tr = memEvS τ ++ [(mk ltvs, o)]⌝ -∗
        ⌜ws' = qWs ws1 (Lw ++ tickL tick)⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  have hshape : ∀ tick (la : LAns), ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (SailS0.wordOf (la 0) n) mk] ++
      Lw.map Tm.lab) ++ tickTm tick = [fetchTm (paZ (f .PC)) wd, .lab (LCtrl [])] ++
        .rd n (SailS0.wordOf (la 0) n) mk :: (Lw ++ tickL tick).map Tm.lab := fun tick la => by
    rw [tickTm_eq, List.map_append]; simp
  have hT : ∀ (la : LAns) l, Tm.ok (.rd n (SailS0.wordOf (la 0) n) mk) l → isMemL l = true :=
    fun la l ⟨_, _, e⟩ => by subst e; exact hmk _
  have hq : ∀ tick, ∀ l ∈ Lw ++ tickL tick, qdet l = true := fun tick l hl => by
    rcases List.mem_append.1 hl with h | h
    · exact hLw _ h
    · exact qdet_tick tick _ h
  have hob' : ∀ (tick : Bool) (la : LAns) (tr : Trace) (ws' : PState),
      pfxL (([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (SailS0.wordOf (la 0) n) mk] ++ Lw.map Tm.lab) ++
        tickTm tick) (nsl tr) → mrun w.img w.M w.h (qpost ws LInstr) tr ws' → R (memEvS τ) →
        R (memEvS τ ++ memEvS tr) := by
    intro tick la tr ws' hp hmr hR
    rw [hshape] at hp
    rcases cls_cut (hT la) (hq tick) hp hmr with h0 |
      ⟨tvs, vf, l, o, pr, pr', ws1, ls, ⟨ltvs, hans, hl⟩, hm, _, hev, _⟩
    · rw [h0, List.append_nil]; exact hR
    · subst hl; rw [hev]; exact hob tvs vf ltvs o pr pr' ws1 hans.1 hm hR
  iintro ⟨Hst, Hk⟩
  iapply (wp_K hc hK hob')
  iframe Hst
  inext
  iintro %tick %la %g %tr %ws' %hend %hok %hmr Hst
  rw [hshape] at hok
  rcases cls_cut (hT la) (hq tick) (SailS0.okL_pfxL hok) hmr with h0 |
    ⟨tvs, vf, l, o, pr, pr', ws1, ls, ⟨ltvs, hans, hl⟩, hm, hws, hev, hls⟩
  · exfalso
    obtain ⟨l, hl, ⟨ltvs, _, rfl⟩⟩ := SailS0.okL_ex hok (.rd n (SailS0.wordOf (la 0) n) mk) (by simp)
    obtain ⟨o, ho⟩ := SailS0.mem_nsl hl
    have : (mk ltvs, o) ∈ memEvS tr := List.mem_filter.2 ⟨ho, hmk _⟩
    rw [h0] at this; cases this
  · subst hl
    rw [hls hok] at hws
    have hmem : memEvS (τ ++ (LInstr, none) :: tr) = memEvS τ ++ [(mk ltvs, o)] := by
      rw [memEvS_append, show memEvS ((LInstr, none) :: tr) = memEvS tr from rfl, hev]
    ihave H := Hk $$ %tick %la %tvs %vf %ltvs %o %pr %pr' %ws1 %g %(τ ++ (LInstr, none) :: tr) %ws' %hans %hm %hend
      %hmem %hws
    iapply H
    iexact Hst

/-- **A PLAIN LOAD** (fetch, `LCtrl []`, the load of `n` bytes answered by the word of the stream's head, then the
deterministic labels `Lw` — its register write): the client's obligation is `R` with the load entry for every answer
meeting the load's facts at the front's state; the post is `ldPost` then `Lw` and the tick. -/
theorem wp_Kld {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace} {wd : BitVec 32} {n : Nat} {a : Int}
    {asrc : List Dsrc} {Lw : List PLabel} {pc' : BitVec 64} {fC : LAns → RegFile} (hc : bndClean ix)
    (hK : ∀ tick la, KStepP w.Pr F mt tick la f wd
      ([fetchTm (paZ (f .PC)) wd, .lab (LCtrl []), .rd n (SailS0.wordOf (la 0) n)
        (fun tvs => LLoad false false a tvs asrc)] ++ Lw.map Tm.lab) pc' (fC la))
    (hLw : ∀ l ∈ Lw, qdet l = true)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = n → LdOk w (fr ws (paZ (f .PC)) tvs vf) a ltvs asrc vi → R (memEvS τ) →
      R (memEvS τ ++ [(LLoad false false a ltvs asrc, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick la tvs vf ltvs vi g tr ws', ⌜Weak.Prom.answers n (SailS0.wordOf (la 0) n) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) a ltvs asrc vi⌝ -∗ ⌜KEnd mt tick g pc' (fC la) wd⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(LLoad false false a ltvs asrc, none)]⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) a ltvs asrc vi) (Lw ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ := by
  iintro ⟨Hst, Hk⟩
  iapply (wp_Krd (mk := fun tvs => LLoad false false a tvs asrc) hc hK (fun _ => rfl) hLw
    (fun tvs vf ltvs o pr pr' ws1 hl hm hR => by
      obtain ⟨rfl, vi, hld, _⟩ := memStep_ld hm; exact hob tvs vf ltvs vi hl hld hR))
  iframe Hst
  inext
  iintro %tick %la %tvs %vf %ltvs %o %pr %pr' %ws1 %g %tr %ws' %hans %hm %hend %hmem %hws Hst
  obtain ⟨rfl, vi, hld, rfl⟩ := memStep_ld hm
  ihave H := Hk $$ %tick %la %tvs %vf %ltvs %vi %g %tr %ws' %hans %hld %hend %hmem %hws
  iapply H
  iexact Hst

end rules

end Weak.Prom.SailL
