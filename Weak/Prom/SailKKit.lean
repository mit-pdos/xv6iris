/-
Weak/Prom: **S-1, the SHARED KIT of the Sail class lemmas** (plan `~/dev/weak-orch/promising/S1_plan.md` rev 3, §3, §5;
[OWN.P24] "minimize and simplify the promising machine (machine v2) … needs to be built on sail"; [OWN.P25]).

* §1 THE STATEMENT SHAPE (plan §3): `cycW` (3 (e)), the premises `KPre`/`KAddr`, the class conclusion `KStep` (a
  predicate, no new structure): the Sail cycle `riscvStep tick` walks (`wk`) to `tm ++ tickTm tick`, ends at the
  instruction's channel `ixL w`, at `g .PC = pc'`, with the pins re-established (`agree (mPin (mt || tick)) g`, 3 (c),
  DERIVED ONCE here, `kCompose`), a clean boundary channel, and the frame `∀ r ∉ cycW, g r = fC r`.
* §2 THE WALKER'S SUB-FACTS (plan §5 shared kit): the GPR leaves `kxRX`/`kxWX` at `ixL w` under the roles hypothesis
  `capFree w` (S-0b's `xk_rX`/`xk_wX` were stated at `lwEnc`'s channel only), the STORE (`sail_mem_write`) and the
  BARRIER (`sail_barrier`) as sub-facts (S-0b's stepper walks neither event; stated once here, used through the
  stepper's sub-fact hook, so no stepper is copied).
* §3 THE CUT (plan §5, MANDATORY): `riscvStep tick = cyHead >>= cyTail tick` (SailS0Emit `riscvStep_split`); ONE
  shared tail lemma `kTail` at a symbolic file (2 × 2 closed cases inside); heads are walked at SYMBOLIC `mt` (the file
  agrees with `cfgPin` only, `mip` free: `mstatus.MIE = 0` makes `getPendingSet` return `none` for any `mip`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailKGpr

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

/-- **THE CLASS CONCLUSION** (plan §3): templates `tm` then the tick's, the channel `ixL w`, next PC `pc'`, the pins,
a clean boundary, the frame `fC` off `cycW`. -/
def KStep (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (tm : List Tm) (pc' : BitVec 64)
    (fC : RegFile) : Prop :=
  ∃ g W, wk F la f ixNone (riscvStep tick) = some (tm ++ tickTm tick, g, ixL w, W) ∧ g .PC = pc' ∧
    agree (mPin (mt || tick)) g ∧ bndClean (ixL w) ∧ ∀ r, r ∉ cycW → g r = fC r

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
theorem kxStore (F : Image) (la : LAns) (rs : RegFile) (ix : Ix) (wd : List Register) (n va : Nat)
    (req : Mem_write_request n va Arch.pa Arch.translation Arch.arch_ak) (v : BitVec (8 * n)) (ak : AK)
    (hv : req.value = some v) (hak : req.access_kind = ak) (hd : devAddr req.pa = false) (hn : n ≠ 0)
    (hex : akExcl ak = false) (hsp : splittable ix.bits n = false) (hwo : ix.woff = 0) :
    wkX F la rs ix wd (LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write req) =
      some (.Ok (some true), [.lab (LStore (akStrong ak) (akRel ak) (paZ req.pa)
        (Weak.WeakInterpProj.wbytes n v) (Weak.depsAddr (v2Roles ix.bits))
        (Weak.depsVsrc (v2Roles ix.bits)))], rs, { ix with woff := 0 }, [], [], la) := by
  subst hak
  have hlen : (Weak.WeakInterpProj.wbytes n v).length = n := Weak.wbytesLength n v
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, PreSail.emit, wkX, hv, hd,
    hn, hex, hsp, hwo, Bool.false_eq_true, ↓reduceIte, List.drop_zero, xwrap_some]
  rw [List.take_of_length_le (by omega)]
  simp

/-- A barrier as an opaque step (`execute_FENCE`'s arms, SailKFence `exFence_eq`): irreducible, so the stepper meets it
as a sub-fact, never as a bare event. -/
@[irreducible] def kBarO (o : Option barrier_kind) : SailM Unit :=
  match o with
  | some b => LeanRV64D.ConcurrencyInterfaceV1.sail_barrier b
  | none => pure ()

/-- **THE BARRIER** (`sail_barrier`, not parked): its fence template (Emit's `barLabel`). -/
theorem kxBarO (F : Image) (la : LAns) (rs : RegFile) (ix : Ix) (wd : List Register) (o : Option barrier_kind)
    (b : barrier_kind) (ho : o = some b) (hb : ebarPark b = none) :
    wkX F la rs ix wd (kBarO o) = some ((), labTm (barLabel b), rs, ix, [], [], la) := by
  subst ho
  unfold kBarO
  simp only [LeanRV64D.ConcurrencyInterfaceV1.sail_barrier, PreSail.sail_barrier, PreSail.emit, wkX, hb, xwrap_some]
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

/-! ## 3. Instruction fields: the decoder's extractions of the three encoding shapes (`bv_decide`, one per field;
the census of the decoder `encdec_backwards`, InstsEnd.lean:238–6170, gives the ranges) -/

section fields
variable (a : BitVec 7) (b c : BitVec 5) (d : BitVec 3) (e : BitVec 5) (op : BitVec 7)

/-! R-shape `a[31:25] b[24:20] c[19:15] d[14:12] e[11:7] op[6:0]` (R-, S-, B-type). -/
theorem rF_6_0 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 6 0 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem rF_11_7 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 11 7 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem rF_14_12 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 14 12 : BitVec 3) = (d : BitVec 3) := by bv_decide
theorem rF_19_15 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 19 15 : BitVec 5) = (c : BitVec 5) := by bv_decide
theorem rF_24_20 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 24 20 : BitVec 5) = (b : BitVec 5) := by bv_decide
theorem rF_31_25 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 31 25 : BitVec 7) = (a : BitVec 7) := by bv_decide
theorem rF_31_20 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 31 20 : BitVec 12) = (a ++ b : BitVec 12) := by bv_decide
theorem rF_31_12 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 31 12 : BitVec 20) = (a ++ b ++ c ++ d : BitVec 20) := by bv_decide
theorem rF_31_31 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 31 31 : BitVec 1) = (a.extractLsb' 6 1 : BitVec 1) := by bv_decide
theorem rF_25_20 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 25 20 : BitVec 6) = (a.extractLsb' 0 1 ++ b : BitVec 6) := by bv_decide
theorem rF_31_26 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 31 26 : BitVec 6) = (a.extractLsb' 1 6 : BitVec 6) := by bv_decide
theorem rF_7_7 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 7 7 : BitVec 1) = (e.extractLsb' 0 1 : BitVec 1) := by bv_decide
theorem rF_30_25 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 30 25 : BitVec 6) = (a.extractLsb' 0 6 : BitVec 6) := by bv_decide
theorem rF_30_21 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 30 21 : BitVec 10) = (a.extractLsb' 0 6 ++ b.extractLsb' 1 4 : BitVec 10) := by
  bv_decide
theorem rF_20_20 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 20 20 : BitVec 1) = (b.extractLsb' 0 1 : BitVec 1) := by bv_decide
theorem rF_19_12 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 19 12 : BitVec 8) = (c ++ d : BitVec 8) := by bv_decide
theorem rF_14_0 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by bv_decide
theorem rF_11_8 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 11 8 : BitVec 4) = (e.extractLsb' 1 4 : BitVec 4) := by bv_decide
theorem rF_13_12 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 13 12 : BitVec 2) = (d.extractLsb' 0 2 : BitVec 2) := by
  bv_decide
theorem rF_14_14 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 14 14 : BitVec 1) = (d.extractLsb' 2 1 : BitVec 1) := by
  bv_decide
theorem rF_19_0 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by
  bv_decide
theorem rF_11_0 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by bv_decide

/-! The roles decoder's fields of the R-shape (Emit.lean `ibits`, `extractLsb'`). -/
theorem rG_0_2 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 0 2 : BitVec 2) = (op.extractLsb' 0 2 : BitVec 2) := by bv_decide
theorem rG_0_7 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 0 7 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem rG_7_5 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 7 5 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem rG_12_3 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 12 3 : BitVec 3) = (d : BitVec 3) := by bv_decide
theorem rG_15_5 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 15 5 : BitVec 5) = (c : BitVec 5) := by bv_decide
theorem rG_20_5 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 20 5 : BitVec 5) = (b : BitVec 5) := by bv_decide
theorem rG_27_5 : ((a ++ b ++ c ++ d ++ e ++ op).extractLsb' 27 5 : BitVec 5) = (a.extractLsb' 2 5 : BitVec 5) := by bv_decide

end fields

/-! I-shape `imm[31:20] c[19:15] d[14:12] e[11:7] op[6:0]` (I-type: loads, OP-IMM, OP-IMM-32). -/
section ifields
variable (imm : BitVec 12) (c : BitVec 5) (d : BitVec 3) (e : BitVec 5) (op : BitVec 7)
theorem iF_6_0 : ((imm ++ c ++ d ++ e ++ op).extractLsb 6 0 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem iF_11_7 : ((imm ++ c ++ d ++ e ++ op).extractLsb 11 7 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem iF_14_12 : ((imm ++ c ++ d ++ e ++ op).extractLsb 14 12 : BitVec 3) = (d : BitVec 3) := by bv_decide
theorem iF_19_15 : ((imm ++ c ++ d ++ e ++ op).extractLsb 19 15 : BitVec 5) = (c : BitVec 5) := by bv_decide
theorem iF_24_20 : ((imm ++ c ++ d ++ e ++ op).extractLsb 24 20 : BitVec 5) = (imm.extractLsb' 0 5 : BitVec 5) := by
  bv_decide
theorem iF_31_25 : ((imm ++ c ++ d ++ e ++ op).extractLsb 31 25 : BitVec 7) = (imm.extractLsb' 5 7 : BitVec 7) := by
  bv_decide
theorem iF_31_20 : ((imm ++ c ++ d ++ e ++ op).extractLsb 31 20 : BitVec 12) = (imm : BitVec 12) := by bv_decide
theorem iF_31_12 : ((imm ++ c ++ d ++ e ++ op).extractLsb 31 12 : BitVec 20) = (imm ++ c ++ d : BitVec 20) := by
  bv_decide
theorem iF_31_31 : ((imm ++ c ++ d ++ e ++ op).extractLsb 31 31 : BitVec 1) = (imm.extractLsb' 11 1 : BitVec 1) := by
  bv_decide
theorem iF_25_20 : ((imm ++ c ++ d ++ e ++ op).extractLsb 25 20 : BitVec 6) = (imm.extractLsb' 0 6 : BitVec 6) := by
  bv_decide
theorem iF_31_26 : ((imm ++ c ++ d ++ e ++ op).extractLsb 31 26 : BitVec 6) = (imm.extractLsb' 6 6 : BitVec 6) := by
  bv_decide
theorem iF_7_7 : ((imm ++ c ++ d ++ e ++ op).extractLsb 7 7 : BitVec 1) = (e.extractLsb' 0 1 : BitVec 1) := by bv_decide
theorem iF_30_25 : ((imm ++ c ++ d ++ e ++ op).extractLsb 30 25 : BitVec 6) = (imm.extractLsb' 5 6 : BitVec 6) := by
  bv_decide
theorem iF_30_21 : ((imm ++ c ++ d ++ e ++ op).extractLsb 30 21 : BitVec 10) = (imm.extractLsb' 1 10 : BitVec 10) := by
  bv_decide
theorem iF_20_20 : ((imm ++ c ++ d ++ e ++ op).extractLsb 20 20 : BitVec 1) = (imm.extractLsb' 0 1 : BitVec 1) := by
  bv_decide
theorem iF_19_12 : ((imm ++ c ++ d ++ e ++ op).extractLsb 19 12 : BitVec 8) = (c ++ d : BitVec 8) := by bv_decide
theorem iF_14_0 : ((imm ++ c ++ d ++ e ++ op).extractLsb 14 0 : BitVec 15) = (d ++ e ++ op : BitVec 15) := by bv_decide
theorem iF_11_8 : ((imm ++ c ++ d ++ e ++ op).extractLsb 11 8 : BitVec 4) = (e.extractLsb' 1 4 : BitVec 4) := by
  bv_decide
theorem iF_11_0 : ((imm ++ c ++ d ++ e ++ op).extractLsb 11 0 : BitVec 12) = (e ++ op : BitVec 12) := by bv_decide
theorem iF_13_12 : ((imm ++ c ++ d ++ e ++ op).extractLsb 13 12 : BitVec 2) = (d.extractLsb' 0 2 : BitVec 2) := by
  bv_decide
theorem iF_14_14 : ((imm ++ c ++ d ++ e ++ op).extractLsb 14 14 : BitVec 1) = (d.extractLsb' 2 1 : BitVec 1) := by
  bv_decide
theorem iF_19_0 : ((imm ++ c ++ d ++ e ++ op).extractLsb 19 0 : BitVec 20) = (c ++ d ++ e ++ op : BitVec 20) := by
  bv_decide
theorem iG_0_2 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 0 2 : BitVec 2) = (op.extractLsb' 0 2 : BitVec 2) := by
  bv_decide
theorem iG_0_7 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 0 7 : BitVec 7) = (op : BitVec 7) := by bv_decide
theorem iG_7_5 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 7 5 : BitVec 5) = (e : BitVec 5) := by bv_decide
theorem iG_12_3 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 12 3 : BitVec 3) = (d : BitVec 3) := by bv_decide
theorem iG_15_5 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 15 5 : BitVec 5) = (c : BitVec 5) := by bv_decide
theorem iG_20_5 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 20 5 : BitVec 5) = (imm.extractLsb' 0 5 : BitVec 5) := by
  bv_decide
theorem iG_27_5 : ((imm ++ c ++ d ++ e ++ op).extractLsb' 27 5 : BitVec 5) = (imm.extractLsb' 7 5 : BitVec 5) := by
  bv_decide
end ifields

/-! ## 3b. The 8-byte memory path (C1 `ld`, C2 `sd`) -/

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


/-! ## 4. The cut: the shared tail, the composition -/

/-- The tail's pins: the boundary pins and `minstret_increment` (written by the head). -/
def tPin (mt : Bool) : RegPin := (mPin mt).set .minstret_increment true

/-- The walk of a tail. -/
local macro "k_tail " h:ident " : " t:term : tactic =>
  `(tactic| xk_walk [ule0, kRdLab, kRdIx]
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
channel `ixL w` (the tick's two labels by hypothesis: they read the roles of `w`). -/
theorem kTail (F : Image) (la : LAns) (w : BitVec 32) (hc : capFree w = true) (g : RegFile) (wd : List Register)
    (mt tick : Bool) (hg : agree (tPin mt) g) (h49 : wrLab (ixL w) .mtime = .LRegW 49 []) (h41 : wrLab (ixL w) .mip = .LRegW 41 []) :
    ∃ g' W R, wkX F la g (ixL w) wd (cyTail true tick) = some ((), tickTm tick, g', ixL w, W, R, la) ∧
      g' .PC = g .nextPC ∧ g' .mip = mipv (mt || tick) ∧ ∀ r, r ∉ cycW → g' r = g r := by
  have e := pf_eq hg
  have hmip : g .mip = mipv mt := hg .mip _ (by
    simp [tPin, mPin, RegPin.set_ne _ _ (show Register.mip ≠ .minstret_increment by decide), RegPin.set_same'])
  cases mt <;> cases tick
  · k_tail h : wkX F la (pf (tPin false) g) (ixL w) wd (cyTail true false)
    k_tfin
  · k_tail h : wkX F la (pf (tPin false) g) (ixL w) wd (cyTail true true)
    k_tfin
  · k_tail h : wkX F la (pf (tPin true) g) (ixL w) wd (cyTail true false)
    k_tfin
  · k_tail h : wkX F la (pf (tPin true) g) (ixL w) wd (cyTail true true)
    k_tfin

/-- **THE COMPOSITION** of a head walked at symbolic `mt` and the shared tail: the class conclusion up to the
templates and the frame (the pins DERIVED, plan §3 (c)). -/
theorem kCompose {F : Image} {la la1 : LAns} {f g1 : RegFile} {w : BitVec 32} {T : List Tm} {W1 R1 : List Register}
    {mt : Bool} (tick : Bool) (hf : agree (mPin mt) f) (hc : capFree w = true)
    (hH : wkX F la f ixNone [] cyHead = some (true, T, g1, ixL w, W1, R1, la1))
    (hW1 : W1.all okW = true)
    (hmi : g1 .minstret_increment = true)
    (h49 : wrLab (ixL w) .mtime = .LRegW 49 []) (h41 : wrLab (ixL w) .mip = .LRegW 41 []) :
    ∃ g W, wk F la f ixNone (riscvStep tick) = some (T ++ tickTm tick, g, ixL w, W) ∧ g .PC = g1 .nextPC ∧
      agree (mPin (mt || tick)) g ∧ ∀ r, r ∉ cycW → g r = g1 r := by
  have hW1 : ∀ r ∈ W1, r = .minstret_increment ∨ r = .nextPC ∨ r ∈ uxaGprs := fun r hr => by
    have := List.all_eq_true.1 hW1 r hr
    simp only [okW, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hfr1 := wkX_frame F cyHead la f ixNone [] _ _ _ _ _ _ _ hH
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
  obtain ⟨g, W, R, e, hpc, hmip, hfr⟩ := kTail F la1 w hc g1 (W1.reverse ++ []) mt tick hag1 h49 h41
  refine ⟨g, W1 ++ W, ?_, hpc, ?_, hfr⟩
  · rw [wk_eq_wkX F _ la f ixNone [], riscvStep_split, wkX_bind, hH]
    simp only [xcont, e, xwrap_some]
    rfl
  · exact agree_of_frame (fC := g1) hf hmip hfr (fun r h1 h2 => hfr1 r (hn1 r h1 h2))

/-- **From a head walk to the class conclusion**: the templates and the frame read off the head. -/
theorem kStep_of {F : Image} {la la1 : LAns} {f g1 fC : RegFile} {w : BitVec 32} {T tm : List Tm}
    {W1 R1 : List Register} {mt : Bool} {pc' : BitVec 64} (tick : Bool) (hf : agree (mPin mt) f)
    (hc : capFree w = true) (hH : wkX F la f ixNone [] cyHead = some (true, T, g1, ixL w, W1, R1, la1))
    (hW1 : W1.all okW = true)
    (hmi : g1 .minstret_increment = true)
    (h49 : wrLab (ixL w) .mtime = .LRegW 49 []) (h41 : wrLab (ixL w) .mip = .LRegW 41 [])
    (hT : T = tm) (hpc : g1 .nextPC = pc') (hcl : bndClean (ixL w)) (hfr : ∀ r, r ∉ cycW → g1 r = fC r) :
    KStep F mt tick la f w tm pc' fC := by
  obtain ⟨g, W, e, hp, hag, hg⟩ := kCompose tick hf hc hH hW1 hmi h49 h41
  exact ⟨g, W, hT ▸ e, hp.trans hpc, hag, hcl, fun r hr => (hg r hr).trans (hfr r hr)⟩

/-- `bndClean` of a channel whose word is no SC, no CBO, no AMOCAS (one opcode field). -/
theorem kClean {w : BitVec 32} (h : opc w ≠ 47 ∧ opc w ≠ 15) : bndClean (ixL w) := by
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · simp [isSC, h.1]
  · simp [cboKind, h.2]
  · simp [isAmocas, h.1]

end Weak.Prom.SailK
