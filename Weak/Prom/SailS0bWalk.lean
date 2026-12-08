/-
Weak/Prom: **spike S-0b, `xk_walk` — MachCSL's symbolic stepper `uwk_run` (MachCSL/UWalkRun.lean) retargeted at
the TRACE-RECORDING walker `wkX`** (SailS0WalkX.lean; brief `~/dev/weak-orch/promising/SailS0c_prompt.txt`, review
`SailGate-review.md` §2 (A′): "a trace-recording variant of the symbolic walk").

`uwk_run` builds the proof of a walk equation `runRW D orc s m = r` step by step and decides every branch with a
proof (closed evaluation, a hypothesis, `simp`, `bv_omega`/`bv_decide`).  `runRW` refuses fetches and records no
labels, so it cannot state an emission fact.  `xk_walk [l₁, …] h : wkX F la sc rs ix wd m` does the same walk over
`wkX`, i.e. over emission v2's own label templates, and adds `h : wkX F la sc rs ix wd m = some (x, t, g, i, w, r, l)`
(`sc`, the SC outcome, is carried along unchanged: the configuration's footprint holds `(F, sc)`, `fS`).
REUSED from `MachCSL.UWalkRun` unchanged: the configuration `Cfg`, the side-condition machinery (`decideProp`,
`prove`, `evalTo`, `simpProp`, `byHyp`, `byLemma`, `mkCtx`), the closed-value evaluator `urwEvalClosed`.  NEW here:
the step lemmas of `wkX` (§1), the register-file reader `fileVal` (a symbolic file is `pf P rs` under `RegFile.set`s,
SailCyc.lean), and the walk itself (§2), a transcription of `UWalkRun.walk` with `wkX`'s events: register read
/ write (with their labels and channel moves), FETCH (answered by the image), plain RAM LOAD (answered by the stream
`la`), an EXCLUSIVE read (an LR's `LExLoad`, an AMO's `LAmoLd`; lane A1b), the silent events and the two
channel-moving ones (`instrAnnounce`, `takeException`).  Writes and barriers are met through sub-facts (SailKKit:
`kxStore`, `kxScOk`/`kxScFail`, `kxAmoSt`, `kxBarO`).  Anything else (a Sail error, `choose`) is a tactic failure: a
walk only ever proves `= some …`.
Every step is a lemma application or a definitional replacement the kernel re-checks.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailCyc
import Weak.Prom.SailS0WalkX
import MachCSL.UWalkRun

namespace Weak.Prom.SailS0b

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open Weak (Image paZ ebarPark ibOfBvn depsAddr)

/-! ## 1. The step lemmas of `wkX` (all binders explicit, for the stepper's `mkAppN`) -/

theorem xk_pure (F : Image) (X : Type) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (x : X) :
    wkX F la sc rs ix wd (FreeM.pure x : SailM X) = some (x, [], rs, ix, [], [], la) := rfl

theorem xk_bind (F : Image) (X Y : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (m : SailM Y)
    (f : Y → SailM X) (y : Y) (t : List Tm) (rs1 : RegFile) (ix1 : Ix) (w r : List Register) (la1 : LAns)
    (x : X) (t2 : List Tm) (rs2 : RegFile) (ix2 : Ix) (w2 r2 : List Register) (la2 : LAns)
    (h1 : wkX F la sc rs ix wd m = some (y, t, rs1, ix1, w, r, la1))
    (h2 : wkX F la1 sc rs1 ix1 (w.reverse ++ wd) (f y) = some (x, t2, rs2, ix2, w2, r2, la2)) :
    wkX F la sc rs ix wd (FreeM.bind m f) = some (x, t ++ t2, rs2, ix2, w ++ w2, r ++ r2, la2) := by
  have e := wkX_bind F f m la sc rs ix wd
  rw [h1] at e
  simp only [xcont, h2, xwrap_some] at e
  exact e

theorem xk_congr (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (m m' : SailM X)
    (r : Option (XRes X)) (hm : m = m') (h : wkX F la sc rs ix wd m' = r) : wkX F la sc rs ix wd m = r := by
  rw [hm]; exact h

theorem xk_ite_pos (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (c : Prop)
    (inst : Decidable c) (a b : SailM X) (r : Option (XRes X)) (hc : c) (h : wkX F la sc rs ix wd a = r) :
    wkX F la sc rs ix wd (@ite _ c inst a b) = r := by
  rw [if_pos hc]; exact h

theorem xk_ite_neg (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (c : Prop)
    (inst : Decidable c) (a b : SailM X) (r : Option (XRes X)) (hc : ¬ c) (h : wkX F la sc rs ix wd b = r) :
    wkX F la sc rs ix wd (@ite _ c inst a b) = r := by
  rw [if_neg hc]; exact h

theorem xk_dite_pos (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (c : Prop)
    (inst : Decidable c) (a : c → SailM X) (b : ¬ c → SailM X) (r : Option (XRes X)) (hc : c)
    (h : wkX F la sc rs ix wd (a hc) = r) : wkX F la sc rs ix wd (@dite _ c inst a b) = r := by
  rw [dif_pos hc]; exact h

theorem xk_dite_neg (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (c : Prop)
    (inst : Decidable c) (a : c → SailM X) (b : ¬ c → SailM X) (r : Option (XRes X)) (hc : ¬ c)
    (h : wkX F la sc rs ix wd (b hc) = r) : wkX F la sc rs ix wd (@dite _ c inst a b) = r := by
  rw [dif_neg hc]; exact h

/-- A register read: its label template, its channel move, its read record (`rdRec`), the read value. -/
theorem xk_rr (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (r : Register)
    (k : RegisterType r → SailM X) (v : RegisterType r) (L : List Tm) (ix' : Ix) (R : List Register)
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns)
    (hv : rs r = v) (hL : labTm (rdLab ix r) = L) (hI : rdIx ix r = ix') (hR : rdRec wd r = R)
    (h : wkX F la sc rs ix' wd (k v) = some (x, t, g, i, w, rd, l)) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.regRead r)) k) = some (x, L ++ t, g, i, w, R ++ rd, l) := by
  subst hv hL hI hR
  show xwrap _ [] _ (wkX F la sc rs (rdIx ix r) wd (k (rs r))) = _
  rw [h, xwrap_some]; rfl

/-- A register write: its label template and channel move; the file takes the value. -/
theorem xk_rw (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (r : Register)
    (v : RegisterType r) (k : PUnit → SailM X) (L : List Tm) (ix' : Ix)
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns)
    (hL : labTm (wrLab ix r) = L) (hI : wrIx ix r = ix')
    (h : wkX F la sc (rs.set r v) ix' (r :: wd) (k PUnit.unit) = some (x, t, g, i, w, rd, l)) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.regWrite r v)) k) = some (x, L ++ t, g, i, r :: w, rd, l) := by
  subst hL hI
  show xwrap _ [r] [] (wkX F la sc (rs.set r v) (wrIx ix r) (r :: wd) (k PUnit.unit)) = _
  rw [h, xwrap_some]; rfl

/-- A FETCH, answered by the image `F` (Ziccid's frozen text). -/
theorem xk_fetch (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak)
    (k : Result ((BitVec (8 * n)) × (Option Bool)) Arch.abort → SailM X) (wF : BitVec (8 * n))
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns)
    (hd : devAddr req.pa = false) (htt : isTtw req.access_kind = false) (hq : amoBusy ix = false)
    (hif : akIfetch req.access_kind = true) (himg : imgWord F (paZ req.pa) n = some wF)
    (h : wkX F la sc rs ix wd (k (.Ok (wF, none))) = some (x, t, g, i, w, rd, l)) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.memRead n va req)) k) =
      some (x, .rd n wF (fun tvs => PLabel.LIFetch (paZ req.pa) tvs) :: t, g, i, w, rd, l) := by
  simp only [wkX, hd, htt, hq, hif, himg, Bool.false_eq_true, ↓reduceIte]
  rw [h, xwrap_some]; rfl

/-- A plain RAM LOAD (not decomposed), answered by the head of the stream `la`. -/
theorem xk_load (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak)
    (k : Result ((BitVec (8 * n)) × (Option Bool)) Arch.abort → SailM X)
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns)
    (hd : devAddr req.pa = false) (htt : isTtw req.access_kind = false) (hq : amoBusy ix = false)
    (hif : akIfetch req.access_kind = false)
    (hex : akExcl req.access_kind = false) (hsp : splittable ix.bits n = false) (hn : n ≠ 0)
    (hra : ix.racc.isEmpty = true)
    (h : wkX F la.tl sc rs { ix with racc := [] } wd (k (.Ok (wordOf (la 0) n, none))) = some (x, t, g, i, w, rd, l)) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.memRead n va req)) k) =
      some (x, .rd n (wordOf (la 0) n) (fun tvs => PLabel.LLoad (akAcq req.access_kind) (akStrong req.access_kind)
        (paZ req.pa + ix.racc.length) tvs (depsAddr (v2Roles ix.bits))) :: t, g, i, w, rd, l) := by
  simp only [wkX, hd, htt, hq, hif, hex, hsp, hn, hra, Bool.false_eq_true, ↓reduceIte]
  rw [h, xwrap_some]; rfl

/-- An LR's EXCLUSIVE READ (`LExLoad`; Emit's A-EXAL guard `lrscGuard`: aligned, `hal`, before the instruction's
exclusive write, `hw`), answered by the head of the stream `la` (plan rev 2 §2 lane A1b). -/
theorem xk_exload (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak)
    (k : Result ((BitVec (8 * n)) × (Option Bool)) Arch.abort → SailM X)
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns)
    (hd : devAddr req.pa = false) (htt : isTtw req.access_kind = false) (hq : amoBusy ix = false)
    (hif : akIfetch req.access_kind = false) (hex : akExcl req.access_kind = true) (hlr : isLR ix.bits = true)
    (hal : req.pa.toNat % n = 0) (hw : ix.amoWr = false)
    (h : wkX F la.tl sc rs ix wd (k (.Ok (wordOf (la 0) n, none))) = some (x, t, g, i, w, rd, l)) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.memRead n va req)) k) =
      some (x, .rd n (wordOf (la 0) n) (fun tvs => PLabel.LExLoad (akAcq req.access_kind)
        (akStrong req.access_kind) (paZ req.pa) tvs (depsAddr (v2Roles ix.bits))) :: t, g, i, w, rd, l) := by
  have hg : lrscGuard ix req.pa n = true := by simp [lrscGuard, Weak.paZ, hal, hw]
  simp only [wkX, hd, htt, hq, hif, hex, hlr, hg, Bool.false_eq_true, ↓reduceIte]
  rw [h, xwrap_some]; rfl

/-- An AMO's READ HALF (`LAmoLd`, A-AMO-rd: the slot is fresh), answered by the head of the stream `la`; the slot banks
the base and the answered bytes. -/
theorem xk_amold (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_read_request n va Arch.pa Arch.translation Arch.arch_ak)
    (k : Result ((BitVec (8 * n)) × (Option Bool)) Arch.abort → SailM X)
    (x : X) (t : List Tm) (g : RegFile) (i : Ix) (w rd : List Register) (l : LAns)
    (hd : devAddr req.pa = false) (htt : isTtw req.access_kind = false) (hq : amoBusy ix = false)
    (hif : akIfetch req.access_kind = false) (hex : akExcl req.access_kind = true) (hlr : isLR ix.bits = false)
    (hfr : (ix.amoRd.isNone && !ix.amoWr) = true)
    (h : wkX F la.tl sc rs { ix with amoRd := some (paZ req.pa, (List.range n).map (la 0)) } wd
      (k (.Ok (wordOf (la 0) n, none))) = some (x, t, g, i, w, rd, l)) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.memRead n va req)) k) =
      some (x, .rd n (wordOf (la 0) n) (fun tvs => PLabel.LAmoLd (akAcq req.access_kind) (paZ req.pa) tvs
        (depsAddr (v2Roles ix.bits))) :: t, g, i, w, rd, l) := by
  have hg : amoRdGuard ix = true := hfr
  simp only [wkX, hd, htt, hq, hif, hex, hlr, hg, Bool.false_eq_true, ↓reduceIte]
  rw [h, xwrap_some]; rfl

/-- A walk's value replaced by an equal one (the fetched word in `simp` normal form). -/
theorem xk_val (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix : Ix) (wd : List Register) (m : SailM X)
    (y y' : X) (t : List Tm) (g : RegFile) (i : Ix) (w r : List Register) (l : LAns)
    (h : wkX F la sc rs ix wd m = some (y, t, g, i, w, r, l)) (hy : y = y') :
    wkX F la sc rs ix wd m = some (y', t, g, i, w, r, l) := by
  rw [h, hy]

/-- The announce: the channel banks the announced bits, in `simp` normal form `w'`. -/
theorem xk_announce (F : Image) (X : Type) (la : LAns) (sc : Bool)
    (rs : RegFile) (ix ix' : Ix) (wd : List Register) (n : Nat)
    (w : BitVec n) (k : Unit → SailM X) (w' : BitVec 32) (r : Option (XRes X)) (hw : ibOfBvn w = w')
    (hi : { ix with bits := some w' } = ix') (h : wkX F la sc rs ix' wd (k ()) = r) :
    wkX F la sc rs ix wd (FreeM.impure (.ok (.instrAnnounce n w)) k) = r := by
  subst hw hi; exact h

/-- A silent event (or a channel move): one step, by definition. -/
theorem xk_silent (F : Image) (X : Type) (la : LAns) (sc : Bool) (rs : RegFile) (ix ix' : Ix) (wd : List Register)
    (m m' : SailM X) (r : Option (XRes X)) (hdef : wkX F la sc rs ix wd m = wkX F la sc rs ix' wd m')
    (h : wkX F la sc rs ix' wd m' = r) : wkX F la sc rs ix wd m = r := hdef.trans h

/-- The file after writing GPR `i` (`x0` discards; MachCSL `uxaXset`); a non-GPR reads through by definition. -/
def wrX (rs : RegFile) (i : BitVec 5) (v : BitVec 64) : RegFile :=
  fun r => if r ∈ uxaGprs then pf (uxaXset (fun _ => none) i v) rs r else rs r

/-! ## 2. The stepper -/

namespace XWalk
open Lean Meta Elab Tactic
open MachCSL.UWalkRun (Cfg trace prove decideProp evalTo isValue byHyp byLemma defEqI simpProp mkCtx)

/-- `XRes X` and `some (x, t, g, i, w, r, l)`. -/
def tyTm : Lean.Expr := mkConst ``Tm
def tyLR : Lean.Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``Register)
def prod (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a b
def mkP (a b x y : Lean.Expr) : Lean.Expr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) a b x y

def mkRes (X x t g i w r l : Lean.Expr) : Lean.Expr :=
  let tL := mkApp (mkConst ``List [Level.zero]) tyTm
  let tF := mkConst ``RegFile; let tI := mkConst ``Ix; let tA := mkConst ``LAns
  let T6 := prod tyLR tA; let T5 := prod tyLR T6; let T4 := prod tI T5; let T3 := prod tF T4; let T2 := prod tL T3
  let T1 := prod X T2
  mkApp2 (mkConst ``Option.some [Level.zero]) T1
    (mkP X T2 x (mkP tL T3 t (mkP tF T4 g (mkP tI T5 i (mkP tyLR T6 w (mkP tyLR tA r l))))))

/-- The walk's image `F` and SC outcome `sc`, carried in the configuration's footprint `D` as the pair `(F, sc)`
(`run`). -/
def fS (cx : Cfg) : Lean.Expr × Lean.Expr := (cx.D.appFn!.appArg!, cx.D.appArg!)

/-- `a ++ b`, or `b` when `a` is `[]` (definitionally). -/
def app (a b : Lean.Expr) : MetaM Lean.Expr := do
  if (← whnfR a).isAppOfArity ``List.nil 1 then return b
  mkAppM ``HAppend.hAppend #[a, b]

/-- Read `some (x, t, g, i, w, r, l)` back. -/
def parseRes (r : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let r ← if r.isAppOfArity ``Option.some 2 then pure r else whnfR r
  unless r.isAppOfArity ``Option.some 2 do return none
  let mut p := r.appArg!
  let mut out := #[]
  for _ in [0:6] do
    p ← whnfR p
    unless p.isAppOfArity ``Prod.mk 4 do return none
    out := out.push (p.getArg! 2)
    p := p.getArg! 3
  return some (out.push p)

/-- The value of register `r` in the file `rs`: through the `RegFile.set`s, then the pins of `pf P f` (a closed
pin evaluated), then `f r` itself.  The equation `rs r = v` holds by definition. -/
partial def fileVal (rs r : Lean.Expr) : MetaM Lean.Expr := do
  let rs' ← whnfR rs
  if rs'.isAppOfArity ``BootRegs.set 3 then
    let r' ← whnfR (rs'.getArg! 1)
    let rr ← whnfR r
    if r'.isConst && rr.isConst then
      if r'.constName! == rr.constName! then return rs'.getArg! 2
      return ← fileVal (rs'.getArg! 0) r
  if rs'.isAppOfArity ``wrX 3 then
    let rr ← whnfR r
    -- a GPR constructor is `x1` … `x31`
    let isGpr := match rr with
      | .const (.str _ s) _ => s.startsWith "x" && s.length ≥ 2 && (s.drop 1).all Char.isDigit
      | _ => false
    if rr.isConst && !isGpr then
      return ← fileVal (rs'.getArg! 0) r
  if rs'.isAppOfArity ``Weak.Prom.SailS0.pf 2 then
    let pv ← withTransparency .default <| whnf (mkApp (rs'.getArg! 0) r)
    if pv.isAppOfArity ``Option.some 2 then return ← urwEvalClosed pv.appArg!
    if pv.isAppOfArity ``Option.none 1 then return mkApp (rs'.getArg! 1) r
  return mkApp rs r

/-- Beta-reduce and evaluate every closed `Nat` subterm, TYPES INCLUDED (the width indices the model builds as
`(fun x y => x * y) 8 4`); definitional. -/
def normNat (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← Core.betaReduce e
  Meta.transform e (post := fun t => do
    if t.hasLooseBVars || t.hasFVar || t.hasMVar || t.isLit then return .done t
    let ty ← (try some <$> inferType t catch _ => pure none)
    match ty with
    | some ty =>
      if ty.isConstOf ``Nat then
        if let some l ← (try urwLit? t catch _ => pure none) then return .done l
      return .done t
    | none => return .done t)

/-- A channel in normal form: `Ix.mk` with each field reduced (closed ones evaluated). -/
def normIx (ix : Lean.Expr) : MetaM Lean.Expr := do
  let e ← withTransparency .default <| whnf ix
  unless e.isAppOfArity ``Ix.mk 11 do return ix
  let args ← e.getAppArgs.mapM fun a => do
    let a' ← withTransparency .default <| whnf a
    let ty ← whnfR (← inferType a)
    if ty.isConstOf ``Bool || ty.isConstOf ``Nat then urwEvalClosed a' else pure a'
  return mkAppN e.getAppFn args

/-- Evaluate `e` (a label list, a channel, a read record) with a proof of `e = v`; `e` itself when it does not
evaluate (a quantified channel or write list of a sub-fact). -/
def evalE (cx : Cfg) (e : Lean.Expr) (what : String) : TacticM (Lean.Expr × Lean.Expr) := do
  match ← evalTo cx e with
  | some vp => return vp
  | none => trace m!"xk_walk: the {what} stays{indentExpr e}"; return (e, ← mkEqRefl e)

/-- Discharge a lemma's `Prop` arguments (all but the last): equations `lhs = ?v` by evaluation, the rest by
`prove`. -/
def discharge (cx : Cfg) (args : Array Lean.Expr) : TacticM Bool := do
  for i in [0:args.size - 1] do
    let a := args[i]!
    if ← a.mvarId!.isAssigned then continue
    let aty ← instantiateMVars (← inferType a)
    unless ← isProp aty do continue
    if !aty.hasMVar then
      match ← prove cx aty with
      | some p => a.mvarId!.assign p
      | none =>
        -- an equation whose left side EVALUATES to its right side (a channel guard such as `amoBusy ix = false`
        -- at a channel `Ix.mk` with a symbolic word: closed in the fields it reads, not closed as a term)
        match aty.eq? with
        | none => trace m!"xk discharge failed:{indentExpr aty}"; return false
        | some (_, lhs, rhs) =>
          match ← evalTo cx lhs with
          | some (v, p) =>
            unless ← isDefEq rhs v do
              trace m!"xk discharge failed:{indentExpr aty}"
              return false
            a.mvarId!.assign p
          | none => trace m!"xk discharge failed:{indentExpr aty}"; return false
    else
      match aty.eq? with
      | some (_, lhs, rhs) =>
        match ← evalTo cx lhs with
        | some (v, p) =>
          unless ← isDefEq rhs v do return false
          a.mvarId!.assign p
        | none =>
          -- a hypothesis about the `simp` normal form of `lhs`
          let r ← simpProp cx lhs
          let some ph ← byHyp (← mkEq r.expr rhs) | return false
          a.mvarId!.assign (← match r.proof? with
            | some pf => mkEqTrans pf ph
            | none => pure ph)
      | none => return false
  return true

mutual

/-- Walk `m` from `(la, rs, ix, wd)`: the result `some (…)` and a proof of `wkX F la sc rs ix wd m = r`. -/
partial def walk (cx : Cfg) (X la rs ix wd m : Lean.Expr) : TacticM (Lean.Expr × Lean.Expr) := do
  let n ← cx.steps.modifyGet fun n => (n + 1, n + 1)
  if n > cx.limit then throwError "xk_walk: step limit reached at{indentExpr m}"
  if n % 200 == 0 || n > 1990 then trace m!"xk step {n}: {m.getAppFn}"
  if let some rp ← bySubFact cx X la rs ix wd m then return rp
  let m ← UWalkRun.whnfI m
  if let some rp ← bySubFact cx X la rs ix wd m then return rp
  let (F, S) := fS cx
  let fn := m.getAppFn
  if fn.isConstOf ``FreeM.pure then
    let x := m.appArg!
    let nil := mkApp (mkConst ``List.nil [Level.zero])
    return (mkRes X x (nil tyTm) rs ix (nil (mkConst ``Register)) (nil (mkConst ``Register)) la, mkAppN (mkConst ``xk_pure) #[F, X, la, S, rs, ix, wd, x])
  if fn.isConstOf ``FreeM.bind then
    let margs := m.getAppArgs
    let h := margs[margs.size - 2]!
    let f := margs[margs.size - 1]!
    let h' ← UWalkRun.whnfI h
    if h'.getAppFn.isConstOf ``FreeM.pure then return ← walk cx X la rs ix wd (f.beta #[h'.appArg!])
    let Y := (← whnf (← inferType f)).bindingDomain!
    let (r1, p1) ← walk cx Y la rs ix wd h
    let some a1 ← parseRes r1 | throwError "xk_walk: sub-walk result{indentExpr r1}"
    -- the fetch's result (the fetched word is assembled by the model's split-access loop): `simp` normal form
    let (r1, p1, a1) ← if (← whnfR Y).isConstOf ``FetchResult then do
        let stx1 ← `(tactic| simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
          LeanRV64D.Functions.zeros, BitVec.zero, LeanRV64D.Functions.misaligned_order, Nat.reduceMul, Nat.reduceAdd,
          Nat.reduceSub, LeanRV64D.Functions.sys_misaligned_order_decreasing])
        let stx2 ← `(tactic| simp [BitVec.zero_or, BitVec.shiftLeft_zero])
        let c1 ← Lean.Elab.Tactic.mkSimpContext stx1 (eraseLocal := false)
        let c2 ← Lean.Elab.Tactic.mkSimpContext stx2 (eraseLocal := false)
        let (s1, _) ← Lean.Meta.simp (← normNat a1[0]!) c1.ctx c1.simprocs
        let (s2, _) ← Lean.Meta.simp s1.expr c2.ctx c2.simprocs
        let sr ← s1.mkEqTrans s2
        let hy ← match sr.proof? with | some q => pure q | none => mkEqRefl a1[0]!
        let a1' := a1.set! 0 sr.expr
        pure (mkRes Y sr.expr a1[1]! a1[2]! a1[3]! a1[4]! a1[5]! a1[6]!,
          mkAppN (mkConst ``xk_val) (#[F, Y, la, S, rs, ix, wd, h, a1[0]!, sr.expr] ++ a1[1:].toArray ++ #[p1, hy]),
          a1')
      else if (← whnfR Y).isConstOf ``instruction then do
        -- the decoded instruction: its fields in `simp` normal form (the class's field lemmas)
        let sr ← simpProp cx a1[0]!
        let hy ← match sr.proof? with | some q => pure q | none => mkEqRefl a1[0]!
        pure (mkRes Y sr.expr a1[1]! a1[2]! a1[3]! a1[4]! a1[5]! a1[6]!,
          mkAppN (mkConst ``xk_val) (#[F, Y, la, S, rs, ix, wd, h, a1[0]!, sr.expr] ++ a1[1:].toArray ++ #[p1, hy]),
          a1.set! 0 sr.expr)
      else pure (r1, p1, a1)
    let (y, t, rs1, ix1, w, r, la1) := (a1[0]!, a1[1]!, a1[2]!, a1[3]!, a1[4]!, a1[5]!, a1[6]!)
    let wd' ← app (← mkAppM ``List.reverse #[w]) wd
    let (r2, p2) ← walk cx X la1 rs1 ix1 wd' (f.beta #[y])
    let some a2 ← parseRes r2 | throwError "xk_walk: sub-walk result{indentExpr r2}"
    let tt ← app t a2[1]!
    let ww ← app w a2[4]!
    let rr ← app r a2[5]!
    return (mkRes X a2[0]! tt a2[2]! a2[3]! ww rr a2[6]!,
      mkAppN (mkConst ``xk_bind) (#[F, X, Y, la, S, rs, ix, wd, h, f, y, t, rs1, ix1, w, r, la1] ++ a2 ++ #[p1, p2]))
  if fn.isConstOf ``FreeM.impure then return ← walkEvent cx X la rs ix wd m
  if fn.isConstOf ``ite || fn.isConstOf ``dite then
    let a := m.getAppArgs
    let c := a[1]!; let inst := a[2]!; let tb := a[3]!; let eb := a[4]!
    let d := fn.isConstOf ``dite
    match ← decideProp cx c with
    | some (hc, true) =>
      let (r, p) ← walk cx X la rs ix wd (if d then tb.beta #[hc] else tb)
      return (r, mkAppN (mkConst (if d then ``xk_dite_pos else ``xk_ite_pos))
        #[F, X, la, S, rs, ix, wd, c, inst, tb, eb, r, hc, p])
    | some (hc, false) =>
      let (r, p) ← walk cx X la rs ix wd (if d then eb.beta #[hc] else eb)
      return (r, mkAppN (mkConst (if d then ``xk_dite_neg else ``xk_ite_neg))
        #[F, X, la, S, rs, ix, wd, c, inst, tb, eb, r, hc, p])
    | none =>
      let r ← simpProp cx c
      throwError "xk_walk: cannot decide{indentExpr c}\nsimp normal form:{indentExpr r.expr}"
  let congr (m' hm : Lean.Expr) : TacticM (Lean.Expr × Lean.Expr) := do
    let (r, p) ← walk cx X la rs ix wd m'
    return (r, mkAppN (mkConst ``xk_congr) #[F, X, la, S, rs, ix, wd, m, m', r, hm, p])
  if let some mi ← matchMatcherApp? m then
    for i in [0:mi.discrs.size] do
      let d := mi.discrs[i]!
      if ← isValue d then continue
      let ev ← match ← evalTo cx d with
        | some vp => pure (some vp)
        | none => do
          -- `simp`, then the constructor by unfolding (e.g. `bootPMA[2]?`)
          let r ← simpProp cx d
          let v ← withTransparency .default <| whnf r.expr
          if ← UWalkRun.isCtorLike v then
            pure (some (v, ← match r.proof? with | some q => pure q | none => mkEqRefl d))
          else pure none
      match ev with
      | some (v, pd) =>
        let m' := { mi with discrs := mi.discrs.set! i v }.toExpr
        let motive ← withLocalDeclD `x (← inferType d) fun x =>
          mkLambdaFVars #[x] ({ mi with discrs := mi.discrs.set! i x }.toExpr)
        return ← congr m' (← mkCongrArg motive pd)
      | none =>
        let r ← simpProp cx d
        throwError "xk_walk: cannot evaluate the discriminant{indentExpr d}\nsimp normal form:{indentExpr r.expr}"
    let m' ← withTransparency .default <| whnf m
    if m' == m then throwError "xk_walk: stuck match{indentExpr m}"
    return ← walk cx X la rs ix wd m'
  if let .const n _ := fn then
    if let some (m', hm) ← byProgEq cx m then return ← congr m' hm
    if ← isIrreducible n then
      if let some eqn ← getUnfoldEqnFor? n (nonRec := true) then
        let c ← mkConstWithFreshMVarLevels eqn
        let (args, _, ty) ← forallMetaTelescopeReducing (← inferType c)
        let some (_, lhs, rhs) := ty.eq? | throwError "xk_walk: bad equation {eqn}"
        if ← isDefEq lhs m then return ← congr (← instantiateMVars rhs) (← instantiateMVars (mkAppN c args))
    match ← withTransparency .all <| unfoldDefinition? m with
    | some m' => return ← walk cx X la rs ix wd m'.headBeta
    | none =>
      let m' ← withTransparency .all <| whnf m
      if m' == m then throwError "xk_walk: cannot unfold {n}{indentExpr m}"
      return ← walk cx X la rs ix wd m'
  throwError "xk_walk: stuck at{indentExpr m}"

/-- A hypothesis or given lemma `wkX F la sc rs ix wd m' = r` for this `m` (Prop arguments discharged). -/
partial def bySubFact (cx : Cfg) (X la rs ix wd m : Lean.Expr) : TacticM (Option (Lean.Expr × Lean.Expr)) := do
  let mfn := m.getAppFn
  unless mfn.isConst do return none
  let (F, S) := fS cx
  let target := mkAppN (mkConst ``wkX) #[F, X, la, S, rs, ix, wd, m]
  let cands : Array Lean.Expr := (← getLCtx).foldl (init := #[]) fun acc ld =>
    if ld.isImplementationDetail then acc else acc.push ld.toExpr
  for l in cands ++ cx.lemmas do
    let lt ← instantiateMVars (← inferType l)
    let some (_, lhs, _) := lt.getForallBody.eq? | continue
    unless lhs.isAppOfArity ``wkX 8 do continue
    let lm := lhs.appArg!
    unless lm.getAppFn.isConst && lm.getAppFn.constName! == mfn.constName! do continue
    let saved ← saveState
    let (args, _, concl) ← forallMetaTelescopeReducing lt
    let some (_, lhs, rhs) := concl.eq? | restoreState saved; continue
    if ← defEqI lhs target then
      if ← discharge cx (args.push (mkConst ``True)) then
        let rhs ← instantiateMVars rhs
        let pf ← instantiateMVars (mkAppN l args)
        -- a read value in `simp` normal form
        let some a ← parseRes rhs | return some (rhs, pf)
        unless (← whnfR (← inferType a[0]!)).isAppOfArity ``BitVec 1 do return some (rhs, pf)
        let sr ← simpProp cx a[0]!
        let some hy := sr.proof? | return some (rhs, pf)
        return some (mkRes X sr.expr a[1]! a[2]! a[3]! a[4]! a[5]! a[6]!,
          mkAppN (mkConst ``xk_val) (#[F, X, la, S, rs, ix, wd, m, a[0]!, sr.expr] ++ a[1:].toArray ++ #[pf, hy]))
    restoreState saved
  return none

/-- A hypothesis or given lemma `f args = body` rewriting this call. -/
partial def byProgEq (cx : Cfg) (m : Lean.Expr) : TacticM (Option (Lean.Expr × Lean.Expr)) := do
  let mfn := m.getAppFn
  let cands : Array Lean.Expr := (← getLCtx).foldl (init := #[]) fun acc ld =>
    if ld.isImplementationDetail then acc else acc.push ld.toExpr
  for l in cands ++ cx.lemmas do
    let lt ← instantiateMVars (← inferType l)
    let some (_, lhs, _) := lt.getForallBody.eq? | continue
    unless lhs.getAppFn.isConst && lhs.getAppFn.constName! == mfn.constName! do continue
    let saved ← saveState
    let (args, _, concl) ← forallMetaTelescopeReducing lt
    let some (_, lhs, rhs) := concl.eq? | restoreState saved; continue
    if ← defEqI lhs m then
      if ← discharge cx (args.push (mkConst ``True)) then
        return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN l args))
    restoreState saved
  return none

/-- One event node of `wkX`. -/
partial def walkEvent (cx : Cfg) (X la rs ix wd m : Lean.Expr) : TacticM (Lean.Expr × Lean.Expr) := do
  let (F, S) := fS cx
  let margs := m.getAppArgs
  let call ← whnf margs[margs.size - 2]!
  let k := margs[margs.size - 1]!
  unless call.isAppOfArity ``Except.ok 3 do throwError "xk_walk: a Sail error is reached{indentExpr call}"
  let o ← whnf call.appArg!
  let ofn := o.getAppFn
  if ofn.isConstOf ``Outcome.regRead then
    let r := o.appArg!
    let v ← fileVal rs r
    let (L, pL) ← evalE cx (← mkAppM ``labTm #[← mkAppM ``rdLab #[ix, r]]) "read label"
    let (ix', pI) ← evalE cx (← mkAppM ``rdIx #[ix, r]) "read channel"
    let ix' ← normIx ix'
    let (R, pR) ← evalE cx (← mkAppM ``rdRec #[wd, r]) "read record"
    let (res, p) ← walk cx X la rs ix' wd (k.beta #[v])
    let some a ← parseRes res | throwError "xk_walk: result{indentExpr res}"
    return (mkRes X a[0]! (← app L a[1]!) a[2]! a[3]! a[4]!
        (← app R a[5]!) a[6]!,
      mkAppN (mkConst ``xk_rr) (#[F, X, la, S, rs, ix, wd, r, k, v, L, ix', R] ++ a ++
        #[← mkEqRefl v, pL, pI, pR, p]))
  if ofn.isConstOf ``Outcome.regWrite then
    let oa := o.getAppArgs
    let r := oa[oa.size - 2]!; let v := oa[oa.size - 1]!
    let (L, pL) ← evalE cx (← mkAppM ``labTm #[← mkAppM ``wrLab #[ix, r]]) "write label"
    let (ix', pI) ← evalE cx (← mkAppM ``wrIx #[ix, r]) "write channel"
    let ix' ← normIx ix'
    let rs' ← mkAppM ``RegFile.set #[rs, r, v]
    let wd' ← mkAppM ``List.cons #[r, wd]
    let (res, p) ← walk cx X la rs' ix' wd' (k.beta #[mkConst ``PUnit.unit [Level.one]])
    let some a ← parseRes res | throwError "xk_walk: result{indentExpr res}"
    return (mkRes X a[0]! (← app L a[1]!) a[2]! a[3]! (← mkAppM ``List.cons #[r, a[4]!])
        a[5]! a[6]!,
      mkAppN (mkConst ``xk_rw) (#[F, X, la, S, rs, ix, wd, r, v, k, L, ix'] ++ a ++ #[pL, pI, p]))
  let target := mkAppN (mkConst ``wkX) #[F, X, la, S, rs, ix, wd, m]
  if ofn.isConstOf ``Outcome.memRead then
    for lem in [``xk_fetch, ``xk_load, ``xk_exload, ``xk_amold] do
      let saved ← saveState
      let (args, _, concl) ← forallMetaTelescopeReducing (← inferType (mkConst lem))
      let some (_, lhs, rhs) := concl.eq? | restoreState saved; continue
      unless ← isDefEq lhs target do restoreState saved; continue
      unless ← discharge cx args do restoreState saved; continue
      let hlast := args[args.size - 1]!
      let some (_, l2, _) := (← instantiateMVars (← inferType hlast)).eq? | restoreState saved; continue
      let a2 := (← instantiateMVars l2).getAppArgs
      let some (_, _, r2) := (← instantiateMVars (← inferType hlast)).eq? | restoreState saved; continue
      let ix2 ← normIx a2[5]!
      unless ← isDefEq a2[5]! ix2 do throwError "xk_walk: channel normal form"
      let (res, p) ← walk cx X a2[2]! a2[4]! ix2 a2[6]! a2[7]!.headBeta
      unless ← isDefEq r2 res do throwError "xk_walk: result mismatch"
      hlast.mvarId!.assign p
      return (← instantiateMVars rhs, ← instantiateMVars (mkAppN (mkConst lem) args))
    throwError "xk_walk: cannot step the memory read{indentExpr o}"
  -- the silent events and the channel moves
  let silent : List (Name × Lean.Expr) :=
    [(``Outcome.barrier, mkConst ``Unit.unit), (``Outcome.cacheOp, mkConst ``Unit.unit),
     (``Outcome.tlbi, mkConst ``Unit.unit), (``Outcome.translationStart, mkConst ``Unit.unit),
     (``Outcome.translationEnd, mkConst ``Unit.unit), (``Outcome.takeException, mkConst ``Unit.unit),
     (``Outcome.returnException, mkConst ``Unit.unit), (``Outcome.cycleCount, mkConst ``Unit.unit),
     (``Outcome.message, mkConst ``Unit.unit), (``Outcome.instrAnnounce, mkConst ``Unit.unit),
     (``Outcome.branchAnnounce, mkConst ``Unit.unit)]
  for (c, u) in silent do
    if ofn.isConstOf c then
      if c == ``Outcome.barrier then
        let b := o.appArg!
        let pk ← withTransparency .default <| whnf (← mkAppM ``ebarPark #[b])
        unless pk.isAppOfArity ``Option.none 1 do throwError "xk_walk: a parked barrier{indentExpr b}"
        throwError "xk_walk: barriers are not in this spike's classes{indentExpr b}"
      if c == ``Outcome.instrAnnounce then
        let w := o.appArg!
        let ib ← mkAppOptM ``ibOfBvn #[none, w]
        let rw ← simpProp cx ib
        let pw ← match rw.proof? with | some p => pure p | none => mkEqRefl ib
        let ix0 ← mkAppM ``Ix.mk #[← mkAppOptM ``Option.some #[mkApp (mkConst ``BitVec) (mkNatLit 32), rw.expr],
            ← mkAppM ``Ix.trapped #[ix], ← mkAppM ``Ix.scOk #[ix], ← mkAppM ``Ix.scEnd #[ix], ← mkAppM ``Ix.amoRd #[ix],
            ← mkAppM ``Ix.amoWr #[ix], ← mkAppM ``Ix.wbDone #[ix], ← mkAppM ``Ix.racc #[ix], ← mkAppM ``Ix.woff #[ix],
            ← mkAppM ``Ix.cmoDone #[ix], ← mkAppM ``Ix.csrOld #[ix]]
        let ix' ← normIx ix0
        let (r, p) ← walk cx X la rs ix' wd (k.beta #[u])
        return (r, mkAppN (mkConst ``xk_announce) #[F, X, la, S, rs, ix, ix', wd, o.getArg! (o.getAppNumArgs - 2), w,
          k, rw.expr, r, pw,
          ← mkEqRefl ix', p])
      let ix' ← if false then
          normIx (← mkAppM ``Ix.mk #[← mkAppOptM ``Option.some #[mkApp (mkConst ``BitVec) (mkNatLit 32),
            ← mkAppOptM ``ibOfBvn #[none, o.appArg!]],
            ← mkAppM ``Ix.trapped #[ix], ← mkAppM ``Ix.scOk #[ix], ← mkAppM ``Ix.scEnd #[ix], ← mkAppM ``Ix.amoRd #[ix],
            ← mkAppM ``Ix.amoWr #[ix], ← mkAppM ``Ix.wbDone #[ix], ← mkAppM ``Ix.racc #[ix], ← mkAppM ``Ix.woff #[ix],
            ← mkAppM ``Ix.cmoDone #[ix], ← mkAppM ``Ix.csrOld #[ix]])
        else if c == ``Outcome.takeException then
          normIx (← mkAppM ``Ix.mk #[← mkAppM ``Ix.bits #[ix], mkConst ``Bool.true,
            ← mkAppM ``Ix.scOk #[ix], ← mkAppM ``Ix.scEnd #[ix], ← mkAppM ``Ix.amoRd #[ix],
            ← mkAppM ``Ix.amoWr #[ix], ← mkAppM ``Ix.wbDone #[ix], ← mkAppM ``Ix.racc #[ix], ← mkAppM ``Ix.woff #[ix],
            ← mkAppM ``Ix.cmoDone #[ix], ← mkAppM ``Ix.csrOld #[ix]])
        else pure ix
      let m' := k.beta #[u]
      let (r, p) ← walk cx X la rs ix' wd m'
      let hdef ← mkEqRefl target
      return (r, mkAppN (mkConst ``xk_silent) #[F, X, la, S, rs, ix, ix', wd, m, m', r, hdef, p])
  throwError "xk_walk: cannot step the event{indentExpr o}"

end

/-- Run the walker on `wkX F la sc rs ix wd m`. -/
def run (lemmas : Array Syntax.Term) (e : Lean.Expr) (bv : Bool) (limit : Nat) (simpOnly : Array Syntax.Term := #[]) :
    TacticM (Lean.Expr × Lean.Expr) := do
  let e ← instantiateMVars e
  unless e.isAppOfArity ``wkX 8 do throwError "xk_walk: not a walk{indentExpr e}"
  let a := e.getAppArgs
  let (ctx, simprocs) ← mkCtx (lemmas ++ simpOnly)
  -- a simp set name (e.g. `simp_sail`) is a `simp` argument only
  let ls ← lemmas.filterMapM fun l => do
    let saved ← saveState
    try
      let e ← Term.withoutErrToSorry <| Term.elabTerm l none
      Term.synthesizeSyntheticMVarsNoPostponing
      some <$> instantiateMVars e
    catch _ => restoreState saved; pure none
  let steps ← IO.mkRef 0
  let fs := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (← inferType a[0]!) (mkConst ``Bool) a[0]! a[3]!
  let cx0 : Cfg := { D := fs, lemmas := ls, simpCtx := ctx, simprocs := simprocs, steps := steps, bv := bv }
  let cx := { cx0 with limit := limit }
  let (r, p) ← walk cx a[1]! a[2]! a[4]! (← normIx a[5]!) a[6]! a[7]!
  logInfo m!"xk_walk: {← steps.get} steps"
  let r ← instantiateMVars r
  let p ← instantiateMVars p
  if r.hasExprMVar || p.hasExprMVar then
    let ms := (← getMVars p).toList.take 3
    let tys ← ms.mapM fun m => do return m!"{mkMVar m} : {← inferType (mkMVar m)}"
    throwError "xk_walk: unassigned metavariables in the walk's proof: {tys}"
  return (← urwEvalClosed r, p)

end XWalk

syntax (name := xkWalk) "xk_walk" ("-bv")? (" [" term,* "]")? (" simp" " [" term,* "]")? ident " : " term : tactic

open Lean Elab Tactic Meta in
/-- `xk_walk [l₁, …] h : wkX F la sc rs ix wd m` adds `h : wkX F la sc rs ix wd m = some (…)`. -/
@[tactic xkWalk] def evalXkWalk : Tactic := fun stx => do
  let bv := stx[1].isNone
  let h := stx[4]
  let lemmas : Array Syntax.Term :=
    if stx[2].isNone then #[] else (stx[2][1].getSepArgs.map fun s => ⟨s⟩)
  let simpOnly : Array Syntax.Term :=
    if stx[3].isNone then #[] else (stx[3][2].getSepArgs.map fun s => ⟨s⟩)
  withMainContext do
    let e ← Term.elabTerm stx[6] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let (r, p) ← XWalk.run lemmas e bv 200000 simpOnly
    let ty ← mkEq e r
    liftMetaTactic fun g => do
      let (_, g') ← (← g.assert h.getId ty p).intro1P
      return [g']

syntax (name := xkRun) "xk_run" ("-bv")? (" [" term,* "]")? : tactic

open Lean Elab Tactic Meta in
/-- `xk_run [l₁, …]` on `wkX F la sc rs ix wd m = rhs`: walk `m`, leave `r = rhs` (closed by `rfl` when it can). -/
@[tactic xkRun] def evalXkRun : Tactic := fun stx => do
  let bv := stx[1].isNone
  let lemmas : Array Syntax.Term :=
    if stx[2].isNone then #[] else (stx[2][1].getSepArgs.map fun s => ⟨s⟩)
  withMainContext do
    let g ← getMainGoal
    let some (_, lhs, rhs) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "xk_run: not an equation"
    let (r, p) ← XWalk.run lemmas lhs bv 200000
    let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEq r rhs)
    g.assign (← mkEqTrans p g')
    let saved ← saveState
    if ← (try isDefEq r rhs catch _ => pure false) then
      g'.mvarId!.assign (← mkEqRefl r); replaceMainGoal []
    else
      restoreState saved; replaceMainGoal [g'.mvarId!]

end Weak.Prom.SailS0b
