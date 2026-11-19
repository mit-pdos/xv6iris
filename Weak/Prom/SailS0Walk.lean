/-
Weak/Prom: **spike S-0 run 2, the TRACE-RECORDING SAIL WALKER and its ONE BRIDGE LEMMA** (brief
`~/dev/weak-orch/promising/SailS0_prompt.txt` item (2), `SailS0b_prompt.txt`; `~/dev/weak-orch/promising/SailScope.md`
§1 L3 (c); owner rulings [OWN.P20], [OWN.P21], [OWN.P22]).

`wk F la rs ix m` walks the residual Sail computation `m` of ONE hart exactly as emission v2's node dispatch
(Emit.lean `hnodeStep`, :390–443) steps it, and records, per non-silent event, a LABEL TEMPLATE (`Tm`), plus the
registers it writes:
* a register read / write: the label of HartLift.lean's `rdLab` / `wrLab` (= Emit's `hnodeStep` / `regWriteStep`
  labels), recorded only when it is not `LSilent`;
* a FETCH: answered by the image `F` (Ziccid's frozen text, SailS0Fetch.lean), template `rd n w (LIFetch pa)`;
* a plain RAM LOAD: answered by the load-answer stream `la` (head consumed; SYMBOLIC data in every use), template
  `rd n w (LLoad …)`;
* a plain RAM STORE: the `ramWrite` label (undecomposed); a barrier without a parked half: `barLabel b`;
* every silent event (announce, cache/TLB ops, messages, exception markers): nothing.
Anything outside the spike's classes (MMIO, exclusive/AMO accesses, decomposable accesses, FENCE.TSO's parked half,
`choose`, `getCycleCount`, a Sail error) makes the walk FAIL (`none`): it is never silently accepted.  The kernel
evaluates `wk` on the model's own `riscvStep` (SailS0Emit.lean), as MachCSL's U-tier `runRW` (URunRW.lean header).

THE BRIDGE (`wk_bridge`): if the walk from a hart state succeeds for EVERY load-answer stream, then every solo-run
segment of that hart (machine v2 over `pstepV2`, MachSolo.lean `soloSteps`) either stays inside the walk (its
non-silent labels are instances of a PREFIX of the templates, `pfxL`) or performs ALL of them (`okL`, pointwise
`Tm.ok`) and reaches the walk's end state (`.pure ()`, the walk's register file and channel) — provided every fetch
of the segment returns `F`'s bytes where `F` has one (`fetchOk F`).  `wk_frame`: the walk changes no register
outside its write list.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.HartLift
import Weak.Prom.CoreRun
import MachCSL.URunRW

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image Dsrc depsCtrl depsAddr depsVsrc eregNum ebarPark ibOfBvn paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL
open PLabel

/-! ## 1. Words from bytes -/

/-- The little-endian word of the bytes `f 0 … f (n-1)`. -/
def wordOf (f : Nat → BitVec 8) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => ((f n) ++ wordOf f n).cast (by omega)

/-- The little-endian word of the image bytes at `a … a+n-1`, if all are present. -/
def imgWord (F : Image) (a : Int) : (n : Nat) → Option (BitVec (8 * n))
  | 0 => some 0#0
  | n + 1 =>
    match imgWord F a n, F (a + n) with
    | some w, some b => some ((b ++ w).cast (by omega))
    | _, _ => none

theorem nthByte_wordOf (f : Nat → BitVec 8) : ∀ (n j : Nat), j < n → nthByte (wordOf f n) j = f j
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
    unfold wordOf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [bm_nthByte_cast_append_lt _ _ _ _ hj]; exact nthByte_wordOf f n j hj
    · rw [bm_nthByte_cast_append_eq]

theorem nthByte_imgWord (F : Image) (a : Int) : ∀ (n : Nat) (w : BitVec (8 * n)), imgWord F a n = some w →
    ∀ j, j < n → F (a + j) = some (nthByte w j)
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, w, h, j, hj => by
    unfold imgWord at h
    split at h
    · rename_i w₀ b h1 h2
      obtain rfl := Option.some.inj h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [bm_nthByte_cast_append_lt _ _ _ _ hj]; exact nthByte_imgWord F a n w₀ h1 j hj
      · rw [bm_nthByte_cast_append_eq]; exact h2
    · exact absurd h (by simp)

/-- A word is determined by its bytes. -/
theorem bv_eq_of_nthByte {n : Nat} {w w' : BitVec (8 * n)} (h : ∀ j, j < n → nthByte w j = nthByte w' j) :
    w = w' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by omega)
  have := congrArg (fun b => BitVec.getLsbD b (i % 8)) (h (i / 8) hj)
  simp only [nthByte, BitVec.getLsbD_extractLsb', h8, decide_true, Bool.true_and] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  rw [e] at this
  exact this

theorem wordOf_nthByte {n : Nat} (w : BitVec (8 * n)) : wordOf (fun j => nthByte w j) n = w :=
  bv_eq_of_nthByte (fun j hj => nthByte_wordOf _ n j hj)

/-- `answers` determines the word (its bytes are the answered values). -/
theorem answers_nthByte {n : Nat} {w : BitVec (8 * n)} {tvs : List (Nat × BitVec 8)} (h : answers n w tvs)
    (j : Nat) (hj : j < n) : (tvs[j]'(by rw [h.1]; exact hj)).2 = nthByte w j := by
  have := h.2 j hj
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [h.1]; exact hj)] at this
  exact Option.some.inj this

/-! ## 2. Templates and the walker -/

/-- A label template: a fixed label, or a read whose answers carry the word `w` (`Emit.answers`). -/
inductive Tm where
  | lab (l : PLabel)
  | rd (n : Nat) (w : BitVec (8 * n)) (mk : List (Nat × BitVec 8) → PLabel)

/-- A label is an instance of a template. -/
def Tm.ok : Tm → PLabel → Prop
  | .lab l, l' => l' = l
  | .rd n w mk, l' => ∃ tvs, answers n w tvs ∧ l' = mk tvs

/-- `LSilent`. -/
def isSil : PLabel → Bool
  | LSilent => true
  | _ => false

/-- The template of a label, nothing for `LSilent`. -/
def labTm (l : PLabel) : List Tm := if isSil l then [] else [.lab l]

/-- The load-answer stream: answer `k`, byte `j`. -/
abbrev LAns := Nat → Nat → BitVec 8

/-- The stream after its head. -/
def LAns.tl (la : LAns) : LAns := fun k => la (k + 1)

/-- A stream with `f` at its head. -/
def LAns.cons (f : Nat → BitVec 8) (la : LAns) : LAns
  | 0 => f
  | k + 1 => la k

@[simp] theorem LAns.tl_cons (f : Nat → BitVec 8) (la : LAns) : (LAns.cons f la).tl = la := rfl
@[simp] theorem LAns.cons_zero (f : Nat → BitVec 8) (la : LAns) : LAns.cons f la 0 = f := rfl

/-- A walk result: templates, final register file, final channel, written registers. -/
abbrev WRes := List Tm × RegFile × Ix × List Register

/-- Prepend templates (and a written register) to a walk result. -/
def wrap (ts : List Tm) (wr : List Register) (r : WRes) : WRes := (ts ++ r.1, r.2.1, r.2.2.1, wr ++ r.2.2.2)

/-- `wrap` lifted to a walk result (irreducible to the elaborator, so that `split` keeps it folded; the kernel
evaluates it). -/
@[irreducible] def wmap (ts : List Tm) (wr : List Register) : Option WRes → Option WRes
  | some r => some (wrap ts wr r)
  | none => none

theorem wmap_eq_some {ts : List Tm} {wr : List Register} {o : Option WRes} {r : WRes}
    (h : wmap ts wr o = some r) : ∃ r', o = some r' ∧ r = wrap ts wr r' := by
  cases o with
  | none => unfold wmap at h; cases h
  | some r' => unfold wmap at h; exact ⟨r', rfl, (Option.some.inj h).symm⟩

theorem wmap_some (ts : List Tm) (wr : List Register) (r : WRes) : wmap ts wr (some r) = some (wrap ts wr r) := by
  unfold wmap; rfl

/-- **THE TRACE-RECORDING WALKER** (see the header). -/
def wk (F : Image) : LAns → RegFile → Ix → SailM Unit → Option WRes
  | _, rs, ix, .pure _ => some ([], rs, ix, [])
  | _, _, _, .impure (.error _) _ => none
  | la, rs, ix, .impure (.ok o) k =>
    match o, k with
    | .regRead r, k => wmap (labTm (rdLab ix r)) [] (wk F la rs (rdIx ix r) (k (rs r)))
    | .regWrite r v, k => wmap (labTm (wrLab ix r)) [r] (wk F la (rs.set r v) (wrIx ix r) (k PUnit.unit))
    | .memRead n _ req, k =>
      if devAddr req.pa then none
      else if isTtw req.access_kind then none
      else if akIfetch req.access_kind then
        match imgWord F (paZ req.pa) n with
        | some w => wmap [.rd n w (fun tvs => LIFetch (paZ req.pa) tvs)] [] (wk F la rs ix (k (.Ok (w, none))))
        | none => none
      else if akExcl req.access_kind then none
      else if splittable ix.bits n then none
      else if ix.racc.isEmpty then
        wmap [.rd n (wordOf (la 0) n) (fun tvs => LLoad (akAcq req.access_kind) (akStrong req.access_kind)
            (paZ req.pa + ix.racc.length) tvs (depsAddr (v2Roles ix.bits)))] []
          (wk F la.tl rs { ix with racc := [] } (k (.Ok (wordOf (la 0) n, none))))
      else none
    | .memWrite n _ req, k =>
      match req.value with
      | none => none
      | some v =>
        if devAddr req.pa then none
        else if n = 0 then none
        else if akExcl req.access_kind then none
        else if splittable ix.bits n then none
        else if ix.woff = 0 then
          wmap [.lab (LStore (akStrong req.access_kind) (akRel req.access_kind) (paZ req.pa + ix.woff)
              (((Weak.WeakInterpProj.wbytes n v).drop ix.woff).take n) (depsAddr (v2Roles ix.bits))
              (depsVsrc (v2Roles ix.bits)))] []
            (wk F la rs { ix with woff := 0 } (k (.Ok (some true))))
        else none
    | .barrier b, k =>
      match ebarPark b with
      | none => wmap (labTm (barLabel b)) [] (wk F la rs ix (k ()))
      | some _ => none
    | .instrAnnounce _ w, k => wk F la rs { ix with bits := some (ibOfBvn w) } (k ())
    | .branchAnnounce _ _, k => wk F la rs ix (k ())
    | .cacheOp _, k => wk F la rs ix (k ())
    | .tlbi _, k => wk F la rs ix (k ())
    | .takeException _, k => wk F la rs { ix with trapped := true } (k ())
    | .returnException _, k => wk F la rs ix (k ())
    | .translationStart _, k => wk F la rs ix (k ())
    | .translationEnd _, k => wk F la rs ix (k ())
    | .cycleCount, k => wk F la rs ix (k ())
    | .message _, k => wk F la rs ix (k ())
    | .getCycleCount, _ => none
    | .choose _, _ => none
    | .readRam .., _ => none
    | .writeRam .., _ => none

/-! ## 3. The frame: registers outside the write list are untouched -/

theorem wrap_frame {ts : List Tm} {wr : List Register} {r' : WRes} {rs0 : RegFile} {r : Register}
    (e : r ∉ r'.2.2.2 → r'.2.1 r = rs0 r) (hr : r ∉ (wrap ts wr r').2.2.2) : (wrap ts wr r').2.1 r = rs0 r :=
  e (fun h => hr (List.mem_append_right _ h))

theorem wk_frame (F : Image) : ∀ (m : SailM Unit) (la : LAns) (rs : RegFile) (ix : Ix) (res : WRes),
    wk F la rs ix m = some res → ∀ r, r ∉ res.2.2.2 → res.2.1 r = rs r := by
  intro m
  induction m with
  | pure x => intro la rs ix res h r _; simp only [wk, Option.some.injEq] at h; subst h; rfl
  | impure call k ih =>
    intro la rs ix res h r hr
    cases call with
    | error e => simp [wk] at h
    | ok o =>
      cases o <;> simp only [wk] at h
      all_goals
        repeat' (split at h)
        all_goals first
          | (obtain ⟨res', h1, rfl⟩ := wmap_eq_some h
             first
               | exact wrap_frame (ih _ _ _ _ _ h1 r) hr
               | (rename_i r0 _
                  have hne : r ≠ r0 := fun e => hr (by simp [wrap, e])
                  exact (wrap_frame (ih _ _ _ _ _ h1 r) hr).trans (RegFile.set_other _ _ _ _ hne)))
          | exact ih _ _ _ _ _ h r hr
          | cases h

/-! ## 4. Inversions of the arms the walker takes (Emit.lean `hnodeStep`; HartLift.lean has the register arms) -/

section inv

variable {cpu : CPU} {rs : RegFile} {ix : Ix} {d d' : DevStates} {l : PLabel} {h' : HState}

theorem inv_memRead {n va : Nat} {req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak}
    {k : Result ((BitVec (8 * n)) × Option Bool) Unit → SailM Unit} (hd : devAddr req.pa = false)
    (h : pstepV2 ⟨cpu, .impure (.ok (.memRead n va req)) k, rs, none, ix⟩ d l h' d') :
    h'.cpu = cpu ∧ ramRead ⟨cpu, .impure (.ok (.memRead n va req)) k, rs, none, ix⟩ n req.pa req.access_kind k l h' := by
  obtain ⟨h1, h2⟩ := pstepV2_node h
  simp only [hnodeStep, hd, Bool.false_eq_true, ↓reduceIte] at h2
  exact ⟨h1, h2.2⟩

theorem inv_memWrite {n va : Nat} {req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak}
    {k : Result (Option Bool) Unit → SailM Unit} {v : BitVec (8 * n)} (hv : req.value = some v)
    (hd : devAddr req.pa = false)
    (h : pstepV2 ⟨cpu, .impure (.ok (.memWrite n va req)) k, rs, none, ix⟩ d l h' d') :
    h'.cpu = cpu ∧ ramWrite ⟨cpu, .impure (.ok (.memWrite n va req)) k, rs, none, ix⟩ n req.pa req.access_kind v k
      l h' := by
  obtain ⟨h1, h2⟩ := pstepV2_node h
  simp only [hnodeStep, hv, hd, Bool.false_eq_true, ↓reduceIte] at h2
  exact ⟨h1, h2.2⟩

/-- The silent arms with an unchanged channel. -/
theorem inv_sil {o : Outcome Register RegisterType} {k : o.ret → SailM Unit} (u : o.ret)
    (hs : hnodeStep ⟨cpu, .impure (.ok o) k, rs, none, ix⟩ d l h' d' → l = LSilent ∧ h' = ⟨cpu, k u, rs, none, ix⟩)
    (h : pstepV2 ⟨cpu, .impure (.ok o) k, rs, none, ix⟩ d l h' d') : l = LSilent ∧ h' = ⟨cpu, k u, rs, none, ix⟩ :=
  hs (pstepV2_node h).2

end inv

/-! ## 5. Label lists -/

/-- A fetch label returns `F`'s bytes wherever `F` has one. -/
def fetchOk (F : Image) : PLabel → Prop
  | LIFetch base tvs => ∀ j (hj : j < tvs.length), (F (base + j)).isSome = true → F (base + j) = some (tvs[j]).2
  | _ => True

/-- The label as a list, nothing for `LSilent`. -/
def labL (l : PLabel) : List PLabel := if isSil l then [] else [l]

/-- The non-silent labels of a trace. -/
def nsl : List (PLabel × Option Nat) → List PLabel
  | [] => []
  | (l, _) :: tr => labL l ++ nsl tr

theorem nsl_append (tr1 tr2 : List (PLabel × Option Nat)) : nsl (tr1 ++ tr2) = nsl tr1 ++ nsl tr2 := by
  induction tr1 with
  | nil => rfl
  | cons e tr ih => obtain ⟨l, o⟩ := e; simp only [List.cons_append, nsl, ih, List.append_assoc]

/-- Pointwise instances. -/
def okL : List Tm → List PLabel → Prop
  | [], [] => True
  | t :: ts, l :: ls => t.ok l ∧ okL ts ls
  | _, _ => False

/-- Pointwise instances of a prefix. -/
def pfxL : List Tm → List PLabel → Prop
  | _, [] => True
  | t :: ts, l :: ls => t.ok l ∧ pfxL ts ls
  | [], _ :: _ => False

theorem pfxL_nil : ∀ (ts : List Tm), pfxL ts []
  | [] => trivial
  | _ :: _ => trivial

theorem okL_append : ∀ {ts1 ts2 : List Tm} {ls1 ls2 : List PLabel}, okL ts1 ls1 → okL ts2 ls2 →
    okL (ts1 ++ ts2) (ls1 ++ ls2)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h1, h2 => ⟨h1.1, okL_append h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem pfxL_append : ∀ {ts1 ts2 : List Tm} {ls1 ls2 : List PLabel}, okL ts1 ls1 → pfxL ts2 ls2 →
    pfxL (ts1 ++ ts2) (ls1 ++ ls2)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h1, h2 => ⟨h1.1, pfxL_append h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem okL_labTm (l : PLabel) : okL (labTm l) (labL l) := by
  unfold labTm labL; split
  · trivial
  · exact ⟨rfl, trivial⟩

/-! ## 6. THE BRIDGE -/

section bridge

variable {img : Image} {M : List PMsg} {i : Nat} (F : Image) (cpu : CPU)

/-- A hart's solo-run state: program state, `PState`, promises. -/
abbrev HX := HState × PState × GSet Nat

/-- The bridge's conclusion at a walked state. -/
def BrC (la : LAns) (res : WRes) (x : HX) (tr : List (PLabel × Option Nat)) (y : HX) : Prop :=
  pfxL res.1 (nsl tr) ∨
    ∃ tr1 tr2 z, tr = tr1 ++ tr2 ∧ soloSteps (anyFab pstepV2) img M i x tr1 z ∧
      soloSteps (anyFab pstepV2) img M i z tr2 y ∧ z.1 = ⟨cpu, .pure (), res.2.1, none, res.2.2.1⟩ ∧
      okL res.1 (nsl tr1)

/-- One step and the rest: the walk at the node is `wrap ts wr` of the walk at the successor (with the load-answer
stream moved by `g`), the step's label is an instance of `ts`. -/
theorem bridge_cont {x : HX} {l : PLabel} {ots : Option Nat} {p' : HState} {ws' : PState} {prom' : GSet Nat}
    {tr : List (PLabel × Option Nat)} {y : HX} {m m' : SailM Unit} {rs rs' : RegFile} {ix ix' : Ix}
    (hst : anyFab pstepV2 x.1 () l p' ()) (hmem : memStep img M i x.2.2 x.2.1 l ots ws' prom')
    (hrest : soloSteps (anyFab pstepV2) img M i (p', ws', prom') tr y)
    (hp' : p' = ⟨cpu, m', rs', none, ix'⟩) (ts : List Tm) (wr : List Register) (hok : okL ts (labL l))
    (g : LAns → LAns) (hw : ∀ la, wk F (g la) rs ix m = wmap ts wr (wk F la rs' ix' m'))
    (hw0 : ∀ la, ∃ res, wk F la rs ix m = some res)
    (ih : (∀ la, ∃ res, wk F la rs' ix' m' = some res) →
      ∃ la res, wk F la rs' ix' m' = some res ∧ BrC (img := img) (M := M) (i := i) cpu la res (p', ws', prom') tr y) :
    ∃ la res, wk F la rs ix m = some res ∧ BrC (img := img) (M := M) (i := i) cpu la res x ((l, ots) :: tr) y := by
  have hw' : ∀ la, ∃ res, wk F la rs' ix' m' = some res := by
    intro la
    obtain ⟨res, e⟩ := hw0 (g la)
    rw [hw] at e
    obtain ⟨r', h1, _⟩ := wmap_eq_some e
    exact ⟨r', h1⟩
  obtain ⟨la, res, e, hc⟩ := ih hw'
  refine ⟨g la, wrap ts wr res, by rw [hw, e, wmap_some], ?_⟩
  rcases hc with hc | ⟨tr1, tr2, z, rfl, h1, h2, h3, h4⟩
  · exact .inl (by show pfxL (ts ++ res.1) (labL l ++ nsl tr); exact pfxL_append hok hc)
  · refine .inr ⟨(l, ots) :: tr1, tr2, z, rfl, .step _ l ots p' ws' prom' _ _ hst hmem h1, h2, h3, ?_⟩
    show okL (ts ++ res.1) (labL l ++ nsl tr1)
    exact okL_append hok h4

theorem labL_ns {l : PLabel} (h : isSil l = false) : labL l = [l] := by unfold labL; rw [h]; rfl

/-- One SILENT step and the rest: the walk at the node is the walk at the successor. -/
theorem bridge_sil {x : HX} {ots : Option Nat} {p' : HState} {ws' : PState} {prom' : GSet Nat}
    {tr : List (PLabel × Option Nat)} {y : HX} {m m' : SailM Unit} {rs rs' : RegFile} {ix ix' : Ix}
    (hst : anyFab pstepV2 x.1 () LSilent p' ()) (hmem : memStep img M i x.2.2 x.2.1 LSilent ots ws' prom')
    (hp' : p' = ⟨cpu, m', rs', none, ix'⟩) (hw : ∀ la, wk F la rs ix m = wk F la rs' ix' m')
    (hw0 : ∀ la, ∃ res, wk F la rs ix m = some res)
    (ih : (∀ la, ∃ res, wk F la rs' ix' m' = some res) →
      ∃ la res, wk F la rs' ix' m' = some res ∧ BrC (img := img) (M := M) (i := i) cpu la res (p', ws', prom') tr y) :
    ∃ la res, wk F la rs ix m = some res ∧ BrC (img := img) (M := M) (i := i) cpu la res x ((LSilent, ots) :: tr) y := by
  obtain ⟨la, res, e, hc⟩ := ih (fun la => by rw [← hw]; exact hw0 la)
  refine ⟨la, res, by rw [hw]; exact e, ?_⟩
  rcases hc with hc | ⟨tr1, tr2, z, rfl, h1, h2, h3, h4⟩
  · exact .inl hc
  · exact .inr ⟨(LSilent, ots) :: tr1, tr2, z, rfl, .step _ LSilent ots p' ws' prom' _ _ hst hmem h1, h2, h3, h4⟩

/-- **THE BRIDGE** (see the header). -/
theorem wk_bridge : ∀ {x : HX} {tr : List (PLabel × Option Nat)} {y : HX},
    soloSteps (anyFab pstepV2) img M i x tr y →
    ∀ (m : SailM Unit) (rs : RegFile) (ix : Ix), x.1 = ⟨cpu, m, rs, none, ix⟩ →
    (∀ la, ∃ res, wk F la rs ix m = some res) → (∀ e ∈ tr, fetchOk F e.1) →
    ∃ la res, wk F la rs ix m = some res ∧ BrC (img := img) (M := M) (i := i) cpu la res x tr y := by
  intro x tr y hs
  induction hs with
  | refl x =>
    intro m rs ix _ hw _
    obtain ⟨res, h⟩ := hw (fun _ _ => 0)
    exact ⟨_, res, h, .inl (pfxL_nil _)⟩
  | step x l ots p' ws' prom' tr y hst hmem hrest ih =>
    intro m rs ix hx hw0 hf
    have hfl : fetchOk F l := hf _ (List.mem_cons_self ..)
    have hft : ∀ e ∈ tr, fetchOk F e.1 := fun e he => hf e (List.mem_cons_of_mem _ he)
    have ih' := fun m' rs' ix' (hp' : p' = ⟨cpu, m', rs', none, ix'⟩) hw' => ih m' rs' ix' hp' hw' hft
    obtain ⟨d, d', hp⟩ := hst
    have hst : anyFab pstepV2 x.1 () l p' () := ⟨d, d', hp⟩
    rw [hx] at hp
    have nope : ∀ {X : Prop}, (∀ la, wk F la rs ix m = none) → X := fun hn => by
      obtain ⟨res, h⟩ := hw0 (fun _ _ => 0); rw [hn] at h; cases h
    cases m with
    | pure u =>
      obtain ⟨res, e⟩ := hw0 (fun _ _ => 0)
      simp only [wk, Option.some.injEq] at e
      subst e
      refine ⟨fun _ _ => 0, _, rfl, .inr ⟨[], (l, ots) :: tr, x, rfl, .refl _, ?_, ?_, trivial⟩⟩
      · exact .step _ l ots p' ws' prom' _ _ hst hmem hrest
      · rw [hx]
    | impure call k =>
      cases call with
      | error e => exact nope (fun la => rfl)
      | ok o =>
        cases o with
        | regRead r =>
          obtain ⟨hl, hp'⟩ := pstepV2_regRead hp
          subst hl
          exact bridge_cont F cpu hst hmem hrest hp' _ [] (okL_labTm _) id (fun la => rfl) hw0 (ih' _ _ _ hp')
        | regWrite r v =>
          obtain ⟨hl, hp'⟩ := pstepV2_regWrite hp
          subst hl
          exact bridge_cont F cpu hst hmem hrest hp' _ [r] (okL_labTm _) id (fun la => rfl) hw0 (ih' _ _ _ hp')
        | instrAnnounce n w =>
          obtain ⟨hl, hp'⟩ := pstepV2_instrAnnounce hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | branchAnnounce n a =>
          obtain ⟨hl, hp'⟩ := pstepV2_branchAnnounce hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | cycleCount =>
          obtain ⟨hl, hp'⟩ := pstepV2_cycleCount hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | message str =>
          obtain ⟨hl, hp'⟩ := pstepV2_message hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | cacheOp c =>
          obtain ⟨hl, hp'⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | tlbi c =>
          obtain ⟨hl, hp'⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | translationStart c =>
          obtain ⟨hl, hp'⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | translationEnd c =>
          obtain ⟨hl, hp'⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | returnException c =>
          obtain ⟨hl, hp'⟩ := inv_sil () (fun h => by simp only [hnodeStep] at h; exact ⟨h.1, h.2.2⟩) hp
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | takeException c =>
          obtain ⟨_, h⟩ := pstepV2_node hp
          simp only [hnodeStep] at h
          obtain ⟨hl, _, hp'⟩ := h
          subst hl
          exact bridge_sil F cpu hst hmem hp' (fun la => rfl) hw0 (ih' _ _ _ hp')
        | getCycleCount => exact nope (fun la => rfl)
        | choose c => exact nope (fun la => rfl)
        | readRam a b c => exact nope (fun la => rfl)
        | writeRam a b c v => exact nope (fun la => rfl)
        | barrier b =>
          cases hb : ebarPark b with
          | some f => exact nope (fun la => by simp only [wk, hb])
          | none =>
            obtain ⟨hl, hp'⟩ := pstepV2_barrier hp
            rw [hb] at hp'
            subst hl
            exact bridge_cont F cpu hst hmem hrest hp' _ [] (okL_labTm _) id (fun la => by simp only [wk, hb]; try rfl)
              hw0 (ih' _ _ _ hp')
        | memRead n va req =>
          cases hdev : devAddr req.pa with
          | true => exact nope (fun la => by simp only [wk, hdev, ↓reduceIte])
          | false =>
          obtain ⟨_, hr⟩ := inv_memRead hdev hp
          unfold ramRead at hr
          obtain ⟨httw, hr⟩ := hr
          cases hif : akIfetch req.access_kind with
          | true =>
            rw [if_pos hif] at hr
            obtain ⟨w, tvs, hans, hl, hp'⟩ := hr
            cases hiw : imgWord F (paZ req.pa) n with
            | none => exact nope (fun la => by simp only [wk, hdev, httw, hif, hiw, Bool.false_eq_true, ↓reduceIte])
            | some wF =>
              have hww : w = wF := by
                apply bv_eq_of_nthByte
                intro j hj
                have hFj := nthByte_imgWord F _ n wF hiw j hj
                rw [hl] at hfl
                have hjl : j < tvs.length := by rw [hans.1]; exact hj
                have := hfl j hjl (by rw [hFj]; rfl)
                rw [hFj] at this
                rw [← answers_nthByte hans j hj]
                exact (Option.some.inj this).symm
              subst hww
              exact bridge_cont F cpu hst hmem hrest hp' [.rd n w (fun tvs => LIFetch (paZ req.pa) tvs)] []
                (by rw [labL_ns (by rw [hl]; rfl)]; exact ⟨⟨tvs, hans, hl⟩, trivial⟩) id
                (fun la => by simp only [wk, hdev, httw, hif, hiw, Bool.false_eq_true, ↓reduceIte]; try rfl) hw0
                (ih' _ _ _ hp')
          | false =>
            rw [if_neg (by rw [hif]; simp)] at hr
            cases hex : akExcl req.access_kind with
            | true => exact nope (fun la => by simp only [wk, hdev, httw, hif, hex, Bool.false_eq_true, ↓reduceIte])
            | false =>
            rw [if_neg (by rw [hex]; simp)] at hr
            cases hspl : splittable ix.bits n with
            | true => exact nope (fun la => by
                simp only [wk, hdev, httw, hif, hex, hspl, Bool.false_eq_true, ↓reduceIte])
            | false =>
            cases hra : ix.racc.isEmpty with
            | false => exact nope (fun la => by
                simp only [wk, hdev, httw, hif, hex, hspl, hra, Bool.false_eq_true, ↓reduceIte])
            | true =>
            have hrn : ix.racc = [] := List.isEmpty_iff.1 hra
            obtain ⟨tvs, _, _, hsp, hl, hr2⟩ := hr
            have htl : tvs.length = n := hsp.resolve_left (by rw [hspl]; simp)
            rw [hrn, List.length_nil, Nat.zero_add, if_pos htl] at hr2
            obtain ⟨w, hans, hp'⟩ := hr2
            rw [List.nil_append] at hans
            refine bridge_cont F cpu hst hmem hrest hp'
              [.rd n w (fun tvs => LLoad (akAcq req.access_kind) (akStrong req.access_kind)
                (paZ req.pa + ix.racc.length) tvs (depsAddr (v2Roles ix.bits)))] []
              (by rw [labL_ns (by rw [hl]; rfl)]; exact ⟨⟨tvs, hans, hl⟩, trivial⟩)
              (LAns.cons (fun j => nthByte w j))
              (fun la => by
                simp only [wk, hdev, httw, hif, hex, hspl, hra, Bool.false_eq_true, ↓reduceIte, LAns.cons_zero,
                  LAns.tl_cons, wordOf_nthByte]
                try rfl) hw0 (ih' _ _ _ hp')
        | memWrite n va req =>
          cases hv : req.value with
          | none => exact nope (fun la => by simp only [wk, hv])
          | some v =>
          cases hdev : devAddr req.pa with
          | true => exact nope (fun la => by simp only [wk, hv, hdev, ↓reduceIte])
          | false =>
          obtain ⟨_, hr⟩ := inv_memWrite hv hdev hp
          simp only [ramWrite] at hr
          obtain ⟨hn0, hr⟩ := hr
          cases hex : akExcl req.access_kind with
          | true => exact nope (fun la => by simp only [wk, hv, hdev, hn0, hex, Bool.false_eq_true, ↓reduceIte])
          | false =>
          rw [if_neg (by rw [hex]; simp)] at hr
          cases hspl : splittable ix.bits n with
          | true => exact nope (fun la => by
              simp only [wk, hv, hdev, hn0, hex, hspl, Bool.false_eq_true, ↓reduceIte])
          | false =>
          by_cases hwo : ix.woff = 0
          · obtain ⟨c, _, _, hsp, hl, hr2⟩ := hr
            have hc : c = n := hsp.resolve_left (by rw [hspl]; simp)
            rw [hc] at hl hr2
            rw [if_pos (by omega)] at hr2
            refine bridge_cont F cpu hst hmem hrest hr2 [.lab (LStore (akStrong req.access_kind)
                (akRel req.access_kind) (paZ req.pa + ix.woff) (((Weak.WeakInterpProj.wbytes n v).drop ix.woff).take n)
                (depsAddr (v2Roles ix.bits)) (depsVsrc (v2Roles ix.bits)))] []
              (by rw [labL_ns (by rw [hl]; rfl), hl]; exact ⟨rfl, trivial⟩) id
              (fun la => by simp only [wk, hv, hdev, hn0, hex, hspl, hwo, Bool.false_eq_true, ↓reduceIte]; try rfl)
              hw0 (ih' _ _ _ hr2)
          · exact nope (fun la => by simp only [wk, hv, hdev, hn0, hex, hspl, hwo, Bool.false_eq_true, ↓reduceIte])

end bridge

end Weak.Prom.SailS0
