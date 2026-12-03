/-
Weak/Prom: **THE SHARED KIT of the Sail class lemmas** (S-1 plan `~/dev/weak-orch/promising/S1_plan.md` rev 3, §3,
§5; plan of record rev 2 §1.2; [OWN.P24] "minimize and simplify the promising machine (machine v2) … needs to be
built on sail"; [OWN.P25]).

* §1 THE STATEMENT SHAPE: `cycW`, the premises `KPre`/`KAddr`, and the class conclusion.  `KStepX F mt tick la sc f w
  ixE tm pc' fC`: for the SC outcome `sc`, the Sail cycle `riscvStep tick` walks (`wkX`, THE walker) from the
  boundary channel `ixNone` to the templates `tm ++ tickTm tick`, ends at the channel `ixE`, at `g .PC = pc'`, with the
  pins re-established (`agree (mPin (mt || tick)) g`, DERIVED ONCE here, `kCompose`) and the frame
  `∀ r ∉ cycW, g r = fC r`.  `KStep` is its clean-boundary instance: every SC outcome, end channel `ixL w`, and
  `bndClean (ixL w)`.  Every class lemma is stated over the MODEL'S OWN instruction through the encoder:
  `(he : enc i = some w) (hp : KPre F mt f w) … : KStep F mt tick la f w …` (SEnc.lean; the decoder's fields of `w`
  are SEnc's word-form field lemmas, passed to the walk as lemma TERMS, decisions Rev 3 delta 1).
* §2 THE WALKER'S SUB-FACTS: the STORE (`sail_mem_write`) and the BARRIER (`sail_barrier`, `kBarO`) as sub-facts
  (the stepper walks neither event; stated once here, used through the stepper's sub-fact hook).  The GPR leaves
  `kxRX`/`kxWX` are in SailKGpr.lean.
* §3 THE CUT (S-1 plan §5, MANDATORY): `riscvStepP P tick = cyHeadP P >>= cyTail tick` (SailKCut `riscvStepP_split`);
  ONE shared tail lemma `kTail` at a symbolic file and at any channel of the family `ixG w s a b` (2 × 2 closed cases
  inside); heads are walked at SYMBOLIC `mt` (the file agrees with `cfgPin` only, `mip` free: `mstatus.MIE = 0`
  makes `getPendingSet` return `none` for any `mip`).
* THE RESERVATION PREDICATE IS A PARAMETER (decisions Rev 3 delta 2, lane A1b): `KStepXP P`/`KStepP P` walk the
  model's cycle at platform `P`, `riscvStepP P` (SailExec.lean); the fixed-hook `KStepX`/`KStep` are their instances
  at the model's own opaque predicate (`KStepXP_opaque`, `KStepP_opaque`, by `riscvStepP_opaque`, `rfl` underneath),
  and every class lemma is proved at a free `P` (`<class>_classP`) with its fixed-hook statement `<class>_class`
  derived without a second walk (`kfix%`, `KStepP.fix`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKGpr
import Weak.Prom.SailKCut
import Weak.Prom.SEnc

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ dsrcOfNum)
open PLabel

/-! ## 1. The statement shape (plan §3) -/

/-- **3 (e)**: the registers every class's cycle may change besides `rd`. -/
def cycW : List Register := [.PC, .nextPC, .minstret, .minstret_increment, .mcycle, .mtime, .mip]

/-- **The premises of every class** (plan §3): the M-mode boot pins, PC 4-aligned in RAM, the encoding at PC. -/
def KPre (F : Image) (mt : Bool) (f : RegFile) (w : BitVec 32) : Prop :=
  agree (mPin mt) f ∧ (f .PC).toNat % 4 = 0 ∧ 0x80000000 ≤ (f .PC).toNat ∧ (f .PC).toNat + 4 ≤ 0x88000000 ∧
    imgWord F (paZ (f .PC)) 4 = some w

/-- **The access premise of C1/C2**: the address `n`-aligned and in RAM. -/
def KAddr (a : BitVec 64) (n : Nat) : Prop := a.toNat % n = 0 ∧ 0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x88000000

/-- **THE STEP PREDICATE** (plan rev 2 §1.2): for the SC outcome `sc`, the cycle walks to the templates `tm` then
the tick's, ends at the channel `ixE`, next PC `pc'`, the pins, the frame `fC` off `cycW`. -/
def KStepX (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile) (w : BitVec 32) (ixE : Ix)
    (tm : List Tm) (pc' : BitVec 64) (fC : RegFile) : Prop :=
  ∃ g W wd la', wkX F la sc f ixNone [] (riscvStep tick) = some ((), tm ++ tickTm tick, g, ixE, W, wd, la') ∧
    g .PC = pc' ∧ agree (mPin (mt || tick)) g ∧ ∀ r, r ∉ cycW → g r = fC r

/-- **THE CLASS CONCLUSION** (plan rev 2 §1.2): `KStepX` for every SC outcome at the instruction's channel `ixL w`,
which is a clean boundary. -/
def KStep (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (tm : List Tm) (pc' : BitVec 64)
    (fC : RegFile) : Prop :=
  (∀ sc, KStepX F mt tick la sc f w (ixL w) tm pc' fC) ∧ bndClean (ixL w)

/-- **THE STEP PREDICATE AT PLATFORM `P`** (decisions Rev 3 delta 2): `KStepX` over the model's cycle at the
reservation predicate `P`. -/
def KStepXP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (sc : Bool) (f : RegFile) (w : BitVec 32)
    (ixE : Ix) (tm : List Tm) (pc' : BitVec 64) (fC : RegFile) : Prop :=
  ∃ g W wd la', wkX F la sc f ixNone [] (riscvStepP P tick) = some ((), tm ++ tickTm tick, g, ixE, W, wd, la') ∧
    g .PC = pc' ∧ agree (mPin (mt || tick)) g ∧ ∀ r, r ∉ cycW → g r = fC r

/-- **THE CLASS CONCLUSION AT PLATFORM `P`**. -/
def KStepP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32)
    (tm : List Tm) (pc' : BitVec 64) (fC : RegFile) : Prop :=
  (∀ sc, KStepXP P F mt tick la sc f w (ixL w) tm pc' fC) ∧ bndClean (ixL w)

/-- At the model's own predicate the step predicate is the fixed hook's (`riscvStepP_opaque`). -/
theorem KStepXP_opaque : KStepXP LeanRV64D.Functions.xv6_resv_matches = KStepX := by
  funext F mt tick la sc f w ixE tm pc' fC
  simp only [KStepXP, KStepX, riscvStepP_opaque]

theorem KStepP_opaque : KStepP LeanRV64D.Functions.xv6_resv_matches = KStep := by
  funext F mt tick la f w tm pc' fC
  simp only [KStepP, KStep, KStepXP_opaque]

/-- The fixed-hook class conclusion from the one at the model's own predicate. -/
theorem KStepP.fix {F : Image} {mt tick : Bool} {la : LAns} {f : RegFile} {w : BitVec 32} {tm : List Tm}
    {pc' : BitVec 64} {fC : RegFile} (h : KStepP LeanRV64D.Functions.xv6_resv_matches F mt tick la f w tm pc' fC) :
    KStep F mt tick la f w tm pc' fC := by
  rw [← KStepP_opaque]; exact h

/-- The fixed-hook step predicate as the one at the model's own predicate. -/
theorem KStepX.toP {F : Image} {mt tick : Bool} {la : LAns} {sc : Bool} {f : RegFile} {w : BitVec 32} {ixE : Ix}
    {tm : List Tm} {pc' : BitVec 64} {fC : RegFile} (h : KStepX F mt tick la sc f w ixE tm pc' fC) :
    KStepXP LeanRV64D.Functions.xv6_resv_matches F mt tick la sc f w ixE tm pc' fC := by
  rw [KStepXP_opaque]; exact h

open Lean Elab Command Meta in
/-- `kfix% src dst`: the class lemma `dst` is `src` (stated at a free platform `P`, its first argument) at the model's
own reservation predicate, its conclusion `KStepP xv6_resv_matches …` stated as the fixed-hook `KStep …`
(`KStepP.fix`; no second walk). -/
elab "kfix% " src:ident dst:ident : command => do
  let dstN := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do
    let srcN ← realizeGlobalConstNoOverloadWithInfo src
    let ci ← getConstInfo srcN
    let opq := mkConst ``LeanRV64D.Functions.xv6_resv_matches
    let .forallE _ _ body _ := ci.type | throwError "kfix%: {srcN} does not start with the platform"
    let (ty, pf) ← forallTelescope (body.instantiate1 opq) fun xs concl => do
      let c ← whnfR concl
      unless c.isAppOfArity ``KStepP 10 do throwError "kfix%: not a `KStepP` conclusion{indentExpr c}"
      let args := c.getAppArgs
      let concl' := mkAppN (mkConst ``KStep) args[1:].toArray
      let proof := mkAppN (mkConst ``KStepP.fix) (args[1:].toArray.push (mkAppN (mkConst srcN) (#[opq] ++ xs)))
      return (← mkForallFVars xs concl', ← mkLambdaFVars xs proof)
    addDecl (.thmDecl { name := dstN, levelParams := [], type := ty, value := pf })

/-- `wrX f 0 v = f` (plan §3: `fC = f` for C2/C5/C6/C7). -/
theorem wrX_zero (f : RegFile) (v : BitVec 64) : wrX f 0#5 v = f := by
  funext r; unfold wrX; split
  · simp [uxaXset, pf]
  · rfl

theorem wrX_zero0 (f : RegFile) (v : BitVec 64) : wrX f (0 : BitVec 5) v = f := wrX_zero f v

/-- The pins never pin a GPR. -/
theorem cfgPin_gpr : ∀ r ∈ uxaGprs, cfgPin r = none := by
  intro r hr; simp only [uxaGprs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The pins pin nothing of `cycW` (`cycW ∩ dom cfgPin = ∅`). -/
theorem cfgPin_cycW : ∀ r ∈ cycW, cfgPin r = none := by
  intro r hr; simp only [cycW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mPin_other (mt : Bool) (r : Register) (h : r ≠ .mip) : mPin mt r = cfgPin r := by
  unfold mPin; rw [RegPin.set_ne _ _ h]

theorem agree_cfg {mt : Bool} {f : RegFile} (hf : agree (mPin mt) f) : agree cfgPin f := by
  intro r v hv
  have hr : r ≠ .mip := by rintro rfl; cases hv
  exact hf r v (by rw [mPin_other _ _ hr]; exact hv)

/-- **3 (c), DERIVED ONCE**: the pins at the end of a cycle, from the frame, the boundary pins and `mip`. -/
theorem agree_of_frame {mt m' : Bool} {f g fC : RegFile} (hf : agree (mPin mt) f) (hmip : g .mip = mipv m')
    (hfr : ∀ r, r ∉ cycW → g r = fC r) (hC : ∀ r, r ∉ cycW → r ∉ uxaGprs → fC r = f r) : agree (mPin m') g := by
  intro r v hv
  by_cases hr : r = .mip
  · subst hr; simp only [mPin, RegPin.set_same', Option.some.injEq] at hv; subst hv; exact hmip
  rw [mPin_other _ _ hr] at hv
  have h1 : r ∉ cycW := fun hm => by rw [cfgPin_cycW r hm] at hv; cases hv
  have h2 : r ∉ uxaGprs := fun hm => by rw [cfgPin_gpr r hm] at hv; cases hv
  rw [hfr r h1, hC r h1 h2]; exact hf r v (by rw [mPin_other _ _ hr]; exact hv)

theorem wrX_other (f : RegFile) (i : BitVec 5) (v : BitVec 64) (r : Register) (h : r ∉ uxaGprs) : wrX f i v r = f r := by
  simp [wrX, h]

/-! ## 2. The walker's sub-facts -/

/-- **THE STORE** (`sail_mem_write`, a plain RAM write, not decomposed): its `LStore` template (Emit's memWrite arm,
read off `wkX`), the channel's write offset reset.  The stepper uses it as a sub-fact (the request's value and kind
are read off by evaluation: `hv`, `hak`). -/
theorem kxStore (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak) (v : BitVec (8 * n)) (ak : AK)
    (hv : req.value = some v) (hak : req.access_kind = ak) (hd : devAddr req.pa = false) (hn : n ≠ 0)
    (hex : akExcl ak = false) (hq : amoBusy ix = false) (hsp : splittable ix.bits n = false) (hwo : ix.woff = 0) :
    wkX F la sc rs ix wd (LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write req) =
      some (.Ok (some true), [.lab (LStore (akStrong ak) (akRel ak) (paZ req.pa)
        (Weak.WeakInterpProj.wbytes n v) (Weak.depsAddr (v2Roles ix.bits))
        (Weak.depsVsrc (v2Roles ix.bits)))], rs, { ix with woff := 0 }, [], [], la) := by
  subst hak
  have hlen : (Weak.WeakInterpProj.wbytes n v).length = n := Weak.wbytesLength n v
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, PreSail.emit, wkX, hv, hd,
    hn, hex, hq, hsp, hwo, Bool.false_eq_true, ↓reduceIte, List.drop_zero, xwrap_some]
  rw [List.take_of_length_le (by omega)]
  simp

/-- **THE SC WRITE, SUCCESS** (`sail_mem_write` of an SC at the SC outcome `sc = true`, A-SC: the instruction's one
exclusive write): `LExStore`, the answer `.Ok (some true)`, the channel's `scOk` and `amoWr` set. -/
theorem kxScOk (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak) (v : BitVec (8 * n)) (ak : AK)
    (hv : req.value = some v) (hak : req.access_kind = ak) (hd : devAddr req.pa = false) (hn : n ≠ 0)
    (hex : akExcl ak = true) (hsc : isSC ix.bits = true) (hfr : (ix.amoWr || amoBusy ix) = false) (hs : sc = true) :
    wkX F la sc rs ix wd (LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write req) =
      some (.Ok (some true), [.lab (LExStore (akStrong ak) (akRel ak) (paZ req.pa) (Weak.WeakInterpProj.wbytes n v)
        (Weak.depsAddr (v2Roles ix.bits)) (Weak.depsVsrc (v2Roles ix.bits)))], rs,
        { ix with scOk := true, amoWr := true }, [], [], la) := by
  subst hak hs
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, PreSail.emit, wkX, hv, hd,
    hn, hex, hsc, hfr, Bool.false_eq_true, ↓reduceIte, xwrap_some]
  simp

/-- **THE SC WRITE, FAILURE** (at the SC outcome `sc = false`): `LExFail`, the answer `.Err ()`, `amoWr` set. -/
theorem kxScFail (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak) (v : BitVec (8 * n))
    (hv : req.value = some v) (hd : devAddr req.pa = false) (hn : n ≠ 0)
    (hex : akExcl req.access_kind = true) (hsc : isSC ix.bits = true) (hfr : (ix.amoWr || amoBusy ix) = false)
    (hs : sc = false) :
    wkX F la sc rs ix wd (LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write req) =
      some (.Err (), [.lab LExFail], rs, { ix with amoWr := true }, [], [], la) := by
  subst hs
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, PreSail.emit, wkX, hv, hd,
    hn, hex, hsc, hfr, Bool.false_eq_true, ↓reduceIte, xwrap_some]
  simp

/-- **THE AMO WRITE HALF** (`sail_mem_write` of an AMO, A-AMO: the pending read's base `b` and width): `LAmoSt`, the
answer `.Ok (some true)`, `amoWr` set.  (`b` is its own argument, `hb`, so that the stepper unifies the slot first.) -/
theorem kxAmoSt (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak) (v : BitVec (8 * n)) (ak : AK)
    (b : Int) (old : List (BitVec 8))
    (hv : req.value = some v) (hak : req.access_kind = ak) (hd : devAddr req.pa = false) (hn : n ≠ 0)
    (hex : akExcl ak = true) (hsc : isSC ix.bits = false) (ho : ix.amoRd = some (b, old)) (hb : b = paZ req.pa)
    (hl : old.length = n) (hw : ix.amoWr = false) :
    wkX F la sc rs ix wd (LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write req) =
      some (.Ok (some true), [.lab (LAmoSt (akAcq ak) (paZ req.pa) (Weak.WeakInterpProj.wbytes n v)
        (Weak.depsAddr (v2Roles ix.bits)) (Weak.depsVsrc (v2Roles ix.bits)))], rs, { ix with amoWr := true }, [], [],
        la) := by
  subst hak hb
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, PreSail.emit, wkX, hv, hd,
    hn, hex, hsc, ho, hl, hw, and_self, Bool.false_eq_true, ↓reduceIte, xwrap_some]
  simp

/-- A barrier as an opaque step (`execute_FENCE`'s arms, SailKFence `exFence_eq`): irreducible, so the stepper meets it
as a sub-fact, never as a bare event. -/
@[irreducible] def kBarO (o : Option barrier_kind) : SailM Unit :=
  match o with
  | some b => LeanRV64D.ConcurrencyInterfaceV1.sail_barrier b
  | none => pure ()

/-- **THE BARRIER** (`sail_barrier`, not parked): its fence template (Emit's `barLabel`). -/
theorem kxBarO (F : Image) (la : LAns) (sc : Bool) (rs : RegFile) (ix : Ix) (wd : List Register)
    (o : Option barrier_kind) (b : barrier_kind) (ho : o = some b) (hb : ebarPark b = none)
    (hq : amoBusy ix = false) :
    wkX F la sc rs ix wd (kBarO o) = some ((), labTm (barLabel b), rs, ix, [], [], la) := by
  subst ho
  unfold kBarO
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_barrier, PreSail.sail_barrier, PreSail.emit, wkX, hb, hq,
    Bool.false_eq_true, ↓reduceIte, xwrap_some]
  simp

/-- A store's data: the low `n` bytes of `v`, little-endian (plan §3 (d) `bytes w (x rs2)`). -/
def stBytes (n : Nat) (v : BitVec 64) : List (BitVec 8) := Weak.WeakInterpProj.wbytes n v

/-- The model's data truncation `extractLsb v (8n-1) 0` does not change the low `n` bytes. -/
theorem wbytes_trunc (n : Nat) (v : BitVec 64) (m : Nat) (hm : 8 * n ≤ m) :
    Weak.WeakInterpProj.wbytes n (v.extractLsb' 0 m) = stBytes n v := by
  unfold stBytes Weak.WeakInterpProj.wbytes
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range'_1] at hj
  apply BitVec.eq_of_getLsbD_eq
  intro k
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hk : k < 8
  · have : 8 * j + k < m := by omega
    simp [hk, this]
  · simp [hk]

/-- Any truncation `extractLsb hi 0` keeping the low `n` bytes leaves them unchanged. -/
theorem wbytes_ext (n : Nat) {w : Nat} (v : BitVec w) (hi : Nat) (h : 8 * n ≤ hi + 1) :
    Weak.WeakInterpProj.wbytes n (v.extractLsb hi 0) = Weak.WeakInterpProj.wbytes n v := by
  unfold Weak.WeakInterpProj.wbytes
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range'_1] at hj
  apply BitVec.eq_of_getLsbD_eq
  intro k
  simp only [BitVec.extractLsb, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hk : k < 8
  · have : 8 * j + k < hi + 1 := by omega
    simp [hk, this]
  · simp [hk]

/-! ## 3. The 8-byte memory path (C1 `ld`, C2 `sd`) -/

theorem pmaRam8 (x : BitVec 64) (h1 : 0x80000000 ≤ x.toNat) (h2 : x.toNat + 8 ≤ 0x88000000) :
    matching_pma_region bootPMA (.Physaddr x) 8 = bootPMA[2]? := by
  have hz : zero_extend (m := 64) (bits_of_physaddr (.Physaddr x)) = x := by
    simp [zero_extend, bits_of_physaddr, Sail.BitVec.zeroExtend]
  unfold matching_pma_region
  rw [hz]; clear hz
  simp only [bootPMA, matching_pma_region_bits_range]
  rw [if_neg, if_neg, if_pos]
  · rfl
  all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
    Int.ofNat_eq_natCast, Int.ofNat_le]
  all_goals (have e : to_bits (l := 64) (8 : Nat) = 8#64 := by decide); rw [e]
  all_goals bv_omega

/-- An aligned 8-byte access stays inside its page. -/
theorem pageIn8 (x : BitVec 64) (h : x.toNat % 8 = 0) : split_on_page_boundary x 8 = pure (8, 0) := by
  have hx : x % 8#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have key : (x &&& 0xFFFFFFFFFFFFF000#64) = (x + 8#64 - 1#64 &&& 0xFFFFFFFFFFFFF000#64) := by bv_decide
  unfold split_on_page_boundary
  rw [if_pos]
  · rfl
  have gen : ∀ M : BitVec 64, M = 0xFFFFFFFFFFFFF000#64 →
      (x &&& M == BitVec.subInt (BitVec.addInt x ((8 : Nat) : Int)) 1 &&& M) = true := by
    intro M hM
    rw [hM, Sail.BitVec.subInt, Sail.BitVec.addInt, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, ← key]
    exact beq_self_eq_true _
  simp only [Sail.BitVec.length]
  exact gen _ (by decide +kernel)

/-! The 1- and 2-byte memory path (C1/C2 narrow widths). -/

theorem pmaRam1 (x : BitVec 64) (h1 : 0x80000000 ≤ x.toNat) (h2 : x.toNat + 1 ≤ 0x88000000) :
    matching_pma_region bootPMA (.Physaddr x) 1 = bootPMA[2]? := by
  have hz : zero_extend (m := 64) (bits_of_physaddr (.Physaddr x)) = x := by
    simp [zero_extend, bits_of_physaddr, Sail.BitVec.zeroExtend]
  unfold matching_pma_region
  rw [hz]; clear hz
  simp only [bootPMA, matching_pma_region_bits_range]
  rw [if_neg, if_neg, if_pos]
  · rfl
  all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
    Int.ofNat_eq_natCast, Int.ofNat_le]
  all_goals (have e : to_bits (l := 64) (1 : Nat) = 1#64 := by decide); rw [e]
  all_goals bv_omega

theorem pmaRam2 (x : BitVec 64) (h1 : 0x80000000 ≤ x.toNat) (h2 : x.toNat + 2 ≤ 0x88000000) :
    matching_pma_region bootPMA (.Physaddr x) 2 = bootPMA[2]? := by
  have hz : zero_extend (m := 64) (bits_of_physaddr (.Physaddr x)) = x := by
    simp [zero_extend, bits_of_physaddr, Sail.BitVec.zeroExtend]
  unfold matching_pma_region
  rw [hz]; clear hz
  simp only [bootPMA, matching_pma_region_bits_range]
  rw [if_neg, if_neg, if_pos]
  · rfl
  all_goals simp only [range_subset, zopz0zIzJ_u, Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.toNatInt,
    Int.ofNat_eq_natCast, Int.ofNat_le]
  all_goals (have e : to_bits (l := 64) (2 : Nat) = 2#64 := by decide); rw [e]
  all_goals bv_omega

theorem pageIn1 (x : BitVec 64) (h : x.toNat % 1 = 0) : split_on_page_boundary x 1 = pure (1, 0) := by
  have hx : x % 1#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have key : (x &&& 0xFFFFFFFFFFFFF000#64) = (x + 1#64 - 1#64 &&& 0xFFFFFFFFFFFFF000#64) := by bv_decide
  unfold split_on_page_boundary
  rw [if_pos]
  · rfl
  have gen : ∀ M : BitVec 64, M = 0xFFFFFFFFFFFFF000#64 →
      (x &&& M == BitVec.subInt (BitVec.addInt x ((1 : Nat) : Int)) 1 &&& M) = true := by
    intro M hM
    rw [hM, Sail.BitVec.subInt, Sail.BitVec.addInt, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, ← key]
    exact beq_self_eq_true _
  simp only [Sail.BitVec.length]
  exact gen _ (by decide +kernel)

theorem pageIn2 (x : BitVec 64) (h : x.toNat % 2 = 0) : split_on_page_boundary x 2 = pure (2, 0) := by
  have hx : x % 2#64 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using h
  have key : (x &&& 0xFFFFFFFFFFFFF000#64) = (x + 2#64 - 1#64 &&& 0xFFFFFFFFFFFFF000#64) := by bv_decide
  unfold split_on_page_boundary
  rw [if_pos]
  · rfl
  have gen : ∀ M : BitVec 64, M = 0xFFFFFFFFFFFFF000#64 →
      (x &&& M == BitVec.subInt (BitVec.addInt x ((2 : Nat) : Int)) 1 &&& M) = true := by
    intro M hM
    rw [hM, Sail.BitVec.subInt, Sail.BitVec.addInt, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, ← key]
    exact beq_self_eq_true _
  simp only [Sail.BitVec.length]
  exact gen _ (by decide +kernel)

/-- The tick's two labels (`mtime`, `mip`: tracked CSRs 49, 41, no sources) at a channel whose roles give no CSR
destination. -/
theorem kTickLab {w : BitVec 32} {R : Weak.OpRoles} (hR : v2Roles (some w) = R) (hsc : isSC (some w) = false)
    (h1 : ∀ p, Weak.depsRd R = some p → p.1 < 32) (h2 : v2Rd2 (some w) = none) :
    wrLab (ixL w) .mtime = .LRegW 49 [] ∧ wrLab (ixL w) .mip = .LRegW 41 [] := by
  have key : ∀ n : Nat, 32 ≤ n → regSrcs (some w) false n = [] := by
    intro n hn
    simp only [regSrcs, hsc, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hR]
    split
    · next rd srcs he =>
      have := h1 _ he
      simp only at this
      rw [if_neg (by omega)]
    · rfl
  have e49 : Weak.eregNum .mtime = some 49 := rfl
  have e41 : Weak.eregNum .mip = some 41 := rfl
  constructor
  · simp only [wrLab, e49, ixL]; rw [key 49 (by omega)]; rfl
  · simp only [wrLab, e41, ixL]; rw [key 41 (by omega)]; rfl


/-- `kTickLab` over the channel family `ixG` (a successful SC's `scOk` does not change the tick's labels). -/
theorem kTickLabG {w : BitVec 32} {R : Weak.OpRoles} (hR : v2Roles (some w) = R) (s : Bool)
    (a : Option (Int × List (BitVec 8))) (b : Bool)
    (h1 : ∀ p, Weak.depsRd R = some p → p.1 < 32) (h2 : v2Rd2 (some w) = none) :
    wrLab (ixG w s a b) .mtime = .LRegW 49 [] ∧ wrLab (ixG w s a b) .mip = .LRegW 41 [] := by
  have key : ∀ n : Nat, 32 ≤ n → regSrcs (some w) s n = [] := by
    intro n hn
    simp only [regSrcs, h2]
    split
    · rfl
    rw [hR]
    split
    · next rd srcs he =>
      have := h1 _ he
      simp only at this
      rw [if_neg (by omega)]
    · rfl
  have e49 : Weak.eregNum .mtime = some 49 := rfl
  have e41 : Weak.eregNum .mip = some 41 := rfl
  constructor
  · simp only [wrLab, e49, ixG]; rw [key 49 (by omega)]; rfl
  · simp only [wrLab, e41, ixG]; rw [key 41 (by omega)]; rfl

/-! ## 4. The cut: the shared tail, the composition -/

/-- The tail's pins: the boundary pins and `minstret_increment` (written by the head). -/
def tPin (mt : Bool) : RegPin := (mPin mt).set .minstret_increment true

/-- The walk of a tail. -/
local macro "k_tail " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [ule0, kRdLabG, kRdIxG]
    simp [ule0, bool_to_bit, bool_bit_forwards, Sail.BitVec.addInt, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', BitVec.ofInt_ofNat] $h:ident : $t)

set_option hygiene false in
/-- The end of each tail case. -/
local macro "k_tfin" : tactic => `(tactic| (
  rw [e] at h
  refine ⟨_, _, _, h.trans (congrArg some (Prod.ext rfl (Prod.ext ?_ rfl))), ?_, ?_, ?_⟩
  · simp [tickTm, h49, h41, labTm, isSil]
  · simp [RegFile.set_other]
  · simp [RegFile.set_other, hmip, mipv, ule0, bool_to_bit, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
    try decide
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    simp [RegFile.set_other _ _ _ _ h1, RegFile.set_other _ _ _ _ h3, RegFile.set_other _ _ _ _ h5,
      RegFile.set_other _ _ _ _ h6, RegFile.set_other _ _ _ _ h7]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **THE SHARED TAIL** (plan §5): `tick_pc`, the `minstret` bump, the optional clock tick, at a SYMBOLIC file and
any channel of the family `ixG w s a b` (`ixL w` is `ixG w false none false`; the tick's two labels by hypothesis:
they read the roles of `w`). -/
theorem kTail (F : Image) (la : LAns) (sc : Bool) (w : BitVec 32) (hc : capFree w = true) (s : Bool)
    (a : Option (Int × List (BitVec 8))) (b : Bool) (g : RegFile)
    (wd : List Register) (mt tick : Bool) (hg : agree (tPin mt) g) (h49 : wrLab (ixG w s a b) .mtime = .LRegW 49 [])
    (h41 : wrLab (ixG w s a b) .mip = .LRegW 41 []) :
    ∃ g' W R, wkX F la sc g (ixG w s a b) wd (cyTail true tick) = some ((), tickTm tick, g', ixG w s a b, W, R, la) ∧
      g' .PC = g .nextPC ∧ g' .mip = mipv (mt || tick) ∧ ∀ r, r ∉ cycW → g' r = g r := by
  have e := pf_eq hg
  have hmip : g .mip = mipv mt := hg .mip _ (by
    simp [tPin, mPin, RegPin.set_ne _ _ (show Register.mip ≠ .minstret_increment by decide), RegPin.set_same'])
  cases mt <;> cases tick
  · k_tail h : wkX F la sc (pf (tPin false) g) (ixG w s a b) wd (cyTail true false)
    k_tfin
  · k_tail h : wkX F la sc (pf (tPin false) g) (ixG w s a b) wd (cyTail true true)
    k_tfin
  · k_tail h : wkX F la sc (pf (tPin true) g) (ixG w s a b) wd (cyTail true false)
    k_tfin
  · k_tail h : wkX F la sc (pf (tPin true) g) (ixG w s a b) wd (cyTail true true)
    k_tfin

/-- **THE COMPOSITION** of a head walked at symbolic `mt` and platform `P`, and the shared tail: the class conclusion
up to the templates and the frame (the pins DERIVED, plan §3 (c)), at the head's end channel `ixG w s a b`. -/
theorem kCompose {P : BitVec 64 → Bool} {F : Image} {la la1 : LAns} {sc : Bool} {f g1 : RegFile} {w : BitVec 32}
    {s : Bool} {a : Option (Int × List (BitVec 8))} {b : Bool} {T : List Tm}
    {W1 R1 : List Register} {mt : Bool} (tick : Bool) (hf : agree (mPin mt) f) (hc : capFree w = true)
    (hH : wkX F la sc f ixNone [] (cyHeadP P) = some (true, T, g1, ixG w s a b, W1, R1, la1))
    (hW1 : W1.all okW = true)
    (hmi : g1 .minstret_increment = true)
    (h49 : wrLab (ixG w s a b) .mtime = .LRegW 49 []) (h41 : wrLab (ixG w s a b) .mip = .LRegW 41 []) :
    ∃ g W R, wkX F la sc f ixNone [] (riscvStepP P tick) = some ((), T ++ tickTm tick, g, ixG w s a b, W, R, la1) ∧
      g .PC = g1 .nextPC ∧ agree (mPin (mt || tick)) g ∧ ∀ r, r ∉ cycW → g r = g1 r := by
  have hW1 : ∀ r ∈ W1, r = .minstret_increment ∨ r = .nextPC ∨ r ∈ uxaGprs := fun r hr => by
    have := List.all_eq_true.1 hW1 r hr
    simp only [okW, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hfr1 := wkX_frame F (cyHeadP P) la sc f ixNone [] _ _ _ _ _ _ _ hH
  have hn1 : ∀ r, r ∉ cycW → r ∉ uxaGprs → r ∉ W1 := fun r h1 h2 hm => by
    rcases hW1 r hm with h | h | h
    · exact h1 (by subst h; decide)
    · exact h1 (by subst h; decide)
    · exact h2 h
  have hag1 : agree (tPin mt) g1 := by
    intro r v hv
    by_cases r1 : r = .minstret_increment
    · subst r1; simp only [tPin, RegPin.set_same', Option.some.injEq] at hv; subst hv; exact hmi
    rw [tPin, RegPin.set_ne _ _ r1] at hv
    by_cases r2 : r = .mip
    · subst r2; rw [hfr1 _ (fun hm => by rcases hW1 _ hm with h | h | h <;> exact absurd h (by decide))]
      exact hf _ _ hv
    rw [mPin_other _ _ r2] at hv
    have h1 : r ∉ cycW := fun hm => by rw [cfgPin_cycW r hm] at hv; cases hv
    have h2 : r ∉ uxaGprs := fun hm => by rw [cfgPin_gpr r hm] at hv; cases hv
    rw [hfr1 r (hn1 r h1 h2)]; exact hf r v (by rw [mPin_other _ _ r2]; exact hv)
  obtain ⟨g, W, R, e, hpc, hmip, hfr⟩ := kTail F la1 sc w hc s a b g1 (W1.reverse ++ []) mt tick hag1 h49 h41
  refine ⟨g, W1 ++ W, R1 ++ R, ?_, hpc, ?_, hfr⟩
  · rw [riscvStepP_split, wkX_bind, hH]
    simp only [xcont, e, xwrap_some]
  · exact agree_of_frame (fC := g1) hf hmip hfr (fun r h1 h2 => hfr1 r (hn1 r h1 h2))

/-- **From a head walk to the step predicate** (platform `P`, end channel `ixG w s a b`): the templates and the frame
read off the head. -/
theorem kStep_of {P : BitVec 64 → Bool} {F : Image} {la la1 : LAns} {sc : Bool} {f g1 fC : RegFile} {w : BitVec 32}
    {s : Bool} {a : Option (Int × List (BitVec 8))} {b : Bool} {T tm : List Tm}
    {W1 R1 : List Register} {mt : Bool} {pc' : BitVec 64} (tick : Bool) (hf : agree (mPin mt) f)
    (hc : capFree w = true) (hH : wkX F la sc f ixNone [] (cyHeadP P) = some (true, T, g1, ixG w s a b, W1, R1, la1))
    (hW1 : W1.all okW = true)
    (hmi : g1 .minstret_increment = true)
    (h49 : wrLab (ixG w s a b) .mtime = .LRegW 49 []) (h41 : wrLab (ixG w s a b) .mip = .LRegW 41 [])
    (hT : T = tm) (hpc : g1 .nextPC = pc') (hfr : ∀ r, r ∉ cycW → g1 r = fC r) :
    KStepXP P F mt tick la sc f w (ixG w s a b) tm pc' fC := by
  obtain ⟨g, W, R, e, hp, hag, hg⟩ := kCompose tick hf hc hH hW1 hmi h49 h41
  exact ⟨g, W, R, la1, hT ▸ e, hp.trans hpc, hag, fun r hr => (hg r hr).trans (hfr r hr)⟩

/-- `bndClean` of a channel whose word is no SC, no CBO, no AMOCAS (one opcode field). -/
theorem kClean {w : BitVec 32} (h : opc w ≠ 47 ∧ opc w ≠ 15) : bndClean (ixL w) := by
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · simp [isSC, h.1]
  · simp [cboKind, h.2]
  · simp [isAmocas, h.1]

/-- `bndClean` of the post-exclusive channels of an AMO-opcode word that is no SC and no AMOCAS (an LR, an AMO;
`funct5`). -/
theorem kCleanX {w : BitVec 32} (h : opc w = 47 ∧ fn5 w ≠ 3 ∧ fn5 w ≠ 5) (s : Bool)
    (a : Option (Int × List (BitVec 8))) (b : Bool) : bndClean (ixG w s a b) := by
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · simp [isSC, h.2.1]
  · simp [cboKind, h.1]
  · simp [isAmocas, h.2.2]

/-- An SC's channels (`funct5 = 00011`): only the end-of-SC `LExFail` is pending (`bndOk`, M16 (c1)). -/
theorem kCleanSC {w : BitVec 32} (h : opc w = 47 ∧ fn5 w = 3) (s : Bool) (a : Option (Int × List (BitVec 8)))
    (b : Bool) : bndOk (ixG w s a b) := by
  refine .inr ⟨by simp [isSC, h.1, h.2], rfl, rfl, Or.inr (Or.inr rfl), Or.inl ?_, Or.inl ?_⟩
  · simp [cboKind, h.1]
  · simp [isAmocas, h.1, h.2]

end Weak.Prom.SailK
