/-
Weak/Prom: **lane A3, the AMO CLASS over the Sail model** (plan of record rev 2 §1.2 "Class inventory", §2 "Lanes A2,
A3, A4, A6"; decisions Rev 3 deltas 1, 2, 6; spike U0.2b): `amo<op>.w`/`amo<op>.d` (`AMO`) for every operation but
`amocas` (`amoswap`, `amoadd`, `amoxor`, `amoand`, `amoor`, `amomin`, `amomax`, `amominu`, `amomaxu`), stated over
the MODEL'S OWN instruction through the encoder, at a free reservation predicate `P` (`amo_classP`) with the fixed-hook
statement `amo_class` derived without a second walk (`KAmoP.fix`, by `KStepXP_opaque`).

* ONE walk per width and annotation pair, with the operation SYMBOLIC (`op ≠ AMOCAS`, spike U0.2b): the walk passes
  the model's `execute_AMO` (InstsEnd.lean:18664): `mem_write_ea`, the read `mem_read … aq (aq && rl) true`
  (the walker's exclusive-read arm: `LAmoLd`, the slot `amoRd` banked), `rs2`, the write
  `mem_write_value … (aq && rl) rl true` (the walker's AMO-write arm: `LAmoSt`), `rd := sign_extend loaded`.
* THE VALUE IS THE MODEL'S OWN: the walk leaves `execute_AMO`'s `result` match, which IS `amoVal op` (`exAmo_eq`,
  `cases op <;> rfl`); the written bytes are `amoData op n rs2 (la 0)` (`amoW_data`/`amoD_data` close the model's
  load-data assembly).
* THE EMIT AMO GUARDS ARE RE-CONFIRMED along each walk: the walker (SailS0WalkX `wkX`) refuses every event that Emit's
  A-AMO-rd (the read finds the slot fresh), A-AMO (the write at the read's base and width, once) or A-AMO-adj (no
  other memory label while the read is pending) would refuse, so a walk that reaches the end is a run under them.
  `amocas` (A-AMO-wb, its failed-compare write-back) is NOT covered (`hop`).
* The end channel `ixA` is the instruction's `ixG` with the read half's slot and the exclusive-write mark (`amoWr`);
  it is a clean boundary (`am_clean`).  The labels' annotations are Sail's (`akAcq` of the read's and the write's
  access kinds): `LAmoLd aq`, `LAmoSt rl`.
* Coverage: both widths (`.w`, `.d`) and all four annotation pairs (eight head walks `amo_{w,d}{aq}{rl}P` of
  ≈7.5k steps each, A1b's shared tail); the access aligned in RAM (`KAddr`), M-mode (`KPre`).
No `sorry`, no axiom, no `native_decide` (`bv_decide` certificates only, the audit's allowed kind).
-/
import Weak.Prom.SailKLd

namespace Weak.Prom.SailK

open MachCSL Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b Weak.Prom.HL Weak.Prom.Prog
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image paZ ibOfBvn dsrcOfNum)
open PLabel

/-! ## The decode facts of an AMO word -/

section amo
variable {f5 : BitVec 5} {q r : BitVec 1} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {rd : BitVec 5} {w : BitVec 32}
  (he : @Eq (BitVec 32) (f5 +++ q +++ r +++ rs2 +++ rs1 +++ f3 +++ rd +++ 47#7) w)
include he

theorem am_roles (h2 : f5 ≠ 2#5) : v2Roles (some w) = .ORamo rd.toNat rs1.toNat rs2.toNat := by
  have : ¬ ((f5.toNat : Int) = 2) := fun h => h2 (BitVec.eq_of_toNat_eq (by simp; omega))
  simp only [v2Roles, Weak.depsOfIb, Weak.depsOfBits, Weak.depsOfBase, ibits_ext, Nat.reduceSub, Nat.reduceAdd,
    aWG_0_2 he, aWG_0_7 he, aWG_7_5 he, aWG_15_5 he, aWG_20_5 he, aWG_27_5 he]
  simp [this]

theorem am_isSC (h3 : f5 ≠ 3#5) : isSC (some w) = false := by
  have : ¬ ((f5.toNat : Int) = 3) := fun h => h3 (BitVec.eq_of_toNat_eq (by simp; omega))
  simp [isSC, opc, fn5, ibits_ext, aWG_0_7 he, aWG_27_5 he, this]

theorem am_isLR (h2 : f5 ≠ 2#5) : isLR (some w) = false := by
  have : ¬ ((f5.toNat : Int) = 2) := fun h => h2 (BitVec.eq_of_toNat_eq (by simp; omega))
  simp [isLR, opc, fn5, ibits_ext, aWG_0_7 he, aWG_27_5 he, this]

theorem am_cap (h2 : f5 ≠ 2#5) : capFree w = true := by simp [capFree, am_roles he h2]

end amo

theorem amoF_ne2 (op : amoop) : encdec_amoop_forwards op ≠ 2#5 := by cases op <;> decide
theorem amoF_ne3 (op : amoop) : encdec_amoop_forwards op ≠ 3#5 := by cases op <;> decide

section acc
variable (x : amoop × Bool × Bool × mem_payload × mem_payload)
theorem atm_bne_if : (MemoryAccessType.Atomic x != MemoryAccessType.InstructionFetch ()) = true := rfl
theorem atm_beq_if : (MemoryAccessType.Atomic x == MemoryAccessType.InstructionFetch ()) = false := rfl
theorem atm_beq_ld (y : mem_payload) : (MemoryAccessType.Atomic x == MemoryAccessType.Load y) = false := rfl
theorem atm_beq_st (y : mem_payload) : (MemoryAccessType.Atomic x == MemoryAccessType.Store y) = false := rfl
theorem atm_beq_lr (y : Bool × Bool × mem_payload) :
    (MemoryAccessType.Atomic x == MemoryAccessType.LoadReserved y) = false := rfl
theorem atm_beq_sc (y : Bool × Bool × mem_payload) :
    (MemoryAccessType.Atomic x == MemoryAccessType.StoreConditional y) = false := rfl
theorem atm_bne_ld (y : mem_payload) : (MemoryAccessType.Atomic x != MemoryAccessType.Load y) = true := rfl
theorem atm_bne_st (y : mem_payload) : (MemoryAccessType.Atomic x != MemoryAccessType.Store y) = true := rfl
end acc

theorem amoB_eq (x : BitVec 5) (op : amoop) (h : x = encdec_amoop_forwards op) :
    encdec_amoop_backwards x = pure op := by
  subst h; cases op <;> rfl

theorem amoB_matches (op : amoop) : encdec_amoop_backwards_matches (encdec_amoop_forwards op) = true := by
  cases op <;> rfl

theorem am_clean {f5 : BitVec 5} {q r : BitVec 1} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {rd : BitVec 5}
    {w : BitVec 32} (he : @Eq (BitVec 32) (f5 +++ q +++ r +++ rs2 +++ rs1 +++ f3 +++ rd +++ 47#7) w)
    (h3 : f5 ≠ 3#5) (h5 : f5 ≠ 5#5) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) :
    bndClean (ixG w s a b) := by
  have n3 : ¬ ((f5.toNat : Int) = 3) := fun h => h3 (BitVec.eq_of_toNat_eq (by simp; omega))
  have n5 : ¬ ((f5.toNat : Int) = 5) := fun h => h5 (BitVec.eq_of_toNat_eq (by simp; omega))
  exact kCleanX ⟨by simp [opc, ibits_ext, aWG_0_7 he], by simp [fn5, ibits_ext, aWG_27_5 he, n3],
    by simp [fn5, ibits_ext, aWG_27_5 he, n5]⟩ s a b

theorem am_tick {f5 : BitVec 5} {q r : BitVec 1} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {rd : BitVec 5}
    {w : BitVec 32} (he : @Eq (BitVec 32) (f5 +++ q +++ r +++ rs2 +++ rs1 +++ f3 +++ rd +++ 47#7) w)
    (h2 : f5 ≠ 2#5) (s : Bool) (a : Option (Int × List (BitVec 8))) (b : Bool) :
    wrLab (ixG w s a b) .mtime = .LRegW 49 [] ∧ wrLab (ixG w s a b) .mip = .LRegW 41 [] := by
  have hrd : rd.toNat < 32 := rd.isLt
  refine kTickLabG (am_roles he h2) s a b ?_ (by simp [v2Rd2, am_roles he h2, Weak.depsRd2])
  intro p h
  simp only [Weak.depsRd, Weak.wregOfNum] at h
  by_cases h0 : rd.toNat = 0
  · simp [h0] at h
  · simp [h0] at h; subst h; simpa using hrd

theorem am_srcs {f5 : BitVec 5} {q r : BitVec 1} {rs2 rs1 : BitVec 5} {f3 : BitVec 3} {rd : BitVec 5}
    {w : BitVec 32} (he : @Eq (BitVec 32) (f5 +++ q +++ r +++ rs2 +++ rs1 +++ f3 +++ rd +++ 47#7) w)
    (h2 : f5 ≠ 2#5) (h3 : f5 ≠ 3#5) (s : Bool) (h : rd ≠ 0) : regSrcs (some w) s rd.toNat = [.DLdRes] := by
  have h0n : rd.toNat ≠ 0 := by
    intro e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  have h0 : (rd.toNat : Int) ≠ 0 := by omega
  simp [regSrcs, am_isSC he h3, am_roles he h2, Weak.depsRd, Weak.wregOfNum, h0, h0n]

/-- **The value an AMO writes**: `execute_AMO`'s `result` (InstsEnd.lean:18734-18756), the model's own expression,
over `k` bits (`x` the truncated `rs2` value, `y` the loaded one). -/
def amoVal (op : amoop) {k : Nat} (x y : BitVec k) : BitVec k :=
  match op with
  | .AMOSWAP => x
  | .AMOADD => x + y
  | .AMOXOR => x ^^^ y
  | .AMOAND => x &&& y
  | .AMOOR => x ||| y
  | .AMOMIN => if zopz0zI_s x y then x else y
  | .AMOMAX => if zopz0zK_s x y then x else y
  | .AMOMINU => if zopz0zI_u x y then x else y
  | .AMOMAXU => if zopz0zK_u x y then x else y
  | .AMOCAS => x

/-- **`exAmo_eq`**: the model's `result` match (`execute_AMO.match_1`) IS `amoVal`. -/
theorem exAmo_eq {k : Nat} (op : amoop) (x y : BitVec k) :
    execute_AMO.match_1 (fun _ => BitVec k) op (fun _ => x) (fun _ => x + y) (fun _ => x ^^^ y) (fun _ => x &&& y)
      (fun _ => x ||| y) (fun _ => if zopz0zI_s x y then x else y) (fun _ => if zopz0zK_s x y then x else y)
      (fun _ => if zopz0zI_u x y then x else y) (fun _ => if zopz0zK_u x y then x else y) (fun _ => x) =
    amoVal op x y := by
  cases op <;> rfl

/-- The bytes an AMO of `n` bytes writes: `amoVal` of the low `n` bytes of `rs2` and the answered word. -/
def amoData (op : amoop) (n : Nat) (x : BitVec 64) (b : Nat → BitVec 8) : List (BitVec 8) :=
  Weak.WeakInterpProj.wbytes n (amoVal op (x.setWidth (8 * n)) (wordOf b n))

/-- The data of a `.w` AMO as the walk leaves it (the model's load assembly, the widths in the walker's closed
form, defeq to `32`) is `amoData`'s. -/
theorem amoW_data (op : amoop) (x : BitVec 64) (b : Nat → BitVec 8) :
    Weak.WeakInterpProj.wbytes 4 (amoVal op (x.setWidth 32)
      (((Sail.BitVec.updateSubrange (0#32) 31 0 ((wordOf b 4).setWidth 32)).setWidth 32).setWidth 32)) =
    Weak.WeakInterpProj.wbytes 4 (amoVal op (x.setWidth 32) (wordOf b 4)) := by
  simp only [updFull, BitVec.setWidth_eq]

/-- The same for a `.d` AMO (widths defeq to `64`). -/
theorem amoD_data (op : amoop) (x : BitVec 64) (b : Nat → BitVec 8) :
    Weak.WeakInterpProj.wbytes 8 (amoVal op (x.setWidth 64)
      (((Sail.BitVec.updateSubrange (0#64) 63 0 ((wordOf b 8).setWidth 64)).setWidth 64).setWidth 64)) =
    Weak.WeakInterpProj.wbytes 8 (amoVal op x (wordOf b 8)) := by
  simp only [updFull64, BitVec.setWidth_eq]

/-- **The AMO's templates**: the fetch, `LCtrl []`, the read half `LAmoLd aq` at `a` (answered by `la 0`, address source
`rs1`), the write half `LAmoSt rl` at `a` with the data `d` (address source `rs1`, data source `rs2`), then
`LRegW rd [DLdRes]` unless `rd = x0`. -/
def amoTm (pc a : BitVec 64) (w : BitVec 32) (n : Nat) (aq rl : Bool) (rs2 rs1 rd : BitVec 5) (d : List (BitVec 8))
    (la : LAns) : List Tm :=
  [fetchTm (paZ pc) w, .lab (LCtrl []),
    .rd n (wordOf (la 0) n) (fun tvs => LAmoLd aq (paZ a) tvs (dsrcOfNum rs1.toNat)),
    .lab (LAmoSt rl (paZ a) d (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat))] ++
  (if rd = 0 then [] else [.lab (LRegW rd.toNat [.DLdRes])])

/-- **The AMO's end channel**: the instruction's, with the read half's slot (the base and the answered bytes) and
the exclusive-write mark. -/
abbrev ixA (w : BitVec 32) (a : BitVec 64) (n : Nat) (la : LAns) : Ix :=
  ixG w false (some (paZ a, (List.range n).map (la 0))) true

/-- **THE AMO CLASS CONCLUSION** at platform `P`. -/
def KAmoP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (n : Nat)
    (op : amoop) (aq rl : Bool) (rs2 rs1 rd : BitVec 5) : Prop :=
  (∀ sc, KStepXP P F mt tick la sc f w (ixA w (uxaXget f rs1) n la)
    (amoTm (f .PC) (uxaXget f rs1) w n aq rl rs2 rs1 rd (amoData op n (uxaXget f rs2) (la 0)) la) (f .PC + 4)
    (wrX f rd (ldVal true n (la 0)))) ∧ bndClean (ixA w (uxaXget f rs1) n la)

/-- The step predicate at an equal end channel. -/
theorem KStepXP.chan {P : BitVec 64 → Bool} {F : Image} {mt tick : Bool} {la : LAns} {sc : Bool} {f : RegFile}
    {w : BitVec 32} {ixE ixE' : Ix} {tm : List Tm} {pc' : BitVec 64} {fC : RegFile} (he : ixE = ixE')
    (h : KStepXP P F mt tick la sc f w ixE tm pc' fC) : KStepXP P F mt tick la sc f w ixE' tm pc' fC := he ▸ h

set_option hygiene false in
/-- The proof of an AMO class lemma (`he` is the word's field equation, `enc_amoU`; `dl` closes the write's data:
`amoW_data`/`amoD_data`). -/
macro "amo_proof " dl:term:max : tactic => `(tactic| (
  obtain ⟨hf, hal, hlo, hhi, himg⟩ := hp
  obtain ⟨haal, halo, hahi⟩ := ha
  have hcf := am_cap he (amoF_ne2 op)
  have hsc := am_isSC he (amoF_ne3 op)
  have hlr := am_isLR he (amoF_ne2 op)
  -- in context for the walk: the decoder's `funct5` step (`amoB_eq`'s side condition, by hypothesis)
  have hrefl : encdec_amoop_forwards op = encdec_amoop_forwards op := rfl
  have hcas : (op == amoop.AMOCAS) = false := by cases op <;> first | rfl | exact absurd rfl hop
  have e := pf_eq (agree_cfg hf)
  have hb0 := accAl _ 0 (by omega) hal
  have hb1 := accAl _ 1 (by omega) hal
  have h5 : encdec_amoop_forwards op ≠ 5#5 := by cases op <;> first | decide | exact absurd rfl hop
  refine ⟨fun sc => ?_, am_clean he (amoF_ne3 op) h5 _ _ _⟩
  xk_walk [alV, alP, pmaRam, pmaRam8, clintRam, kRdLab, kRdIx, kRdLabG, kRdIxG, kxRX, kxRXG, kxWX, kxWXG, kxAmoSt,
      uc_runHartActive_eqP, SailS0b.pageIn, pageIn8, hsc, hlr, amoB_eq]
    simp [regM, ule0, bool_to_bit, bool_bit_forwards, ucRetired, devAddr, devBound, Sail.BitVec.addInt,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zero_eq, BitVec.zero_or,
      BitVec.shiftLeft_zero, isRVC, Functions.not, aW_6_0 he, aW_11_7 he, aW_14_12 he, aW_19_15 he, aW_24_20 he,
      aW_25_25 he, aW_26_26 he, aW_31_27 he, aW_31_25 he, aW_31_20 he, aW_31_12 he, aW_31_31 he, aW_31_28 he,
      aW_27_24 he, aW_23_20 he, aW_25_20 he, aW_31_26 he, aW_7_7 he, aW_30_25 he, aW_30_21 he, aW_20_20 he,
      aW_19_12 he, aW_14_0 he, aW_11_8 he, aW_13_12 he, aW_14_14 he, aW_19_0 he, aW_11_0 he,
      ibOfBvn, BitVec.ofNat_toNat, uxaXget_set, uxaXget_mPin,
      uxaGprs, pm_transform_PA, width_enc_backwards, sign_extend, Sail.BitVec.signExtend, ex63, ex4,
      Sail.BitVec.length, Sail.BitVec.subInt, ones, sail_ones, Functions.pagesize_bits, BitVec.reduceAllOnes,
      BitVec.ofInt_ofNat, misaligned_order, sys_misaligned_order_decreasing, List.length_map, List.length_range,
      amoB_matches, hop, hcas, atm_bne_if, atm_beq_if, atm_beq_ld, atm_beq_st,
      atm_beq_lr, atm_beq_sc, atm_bne_ld, atm_bne_st, override_PMA, pma_allows_atomic_op, bne]
    h : wkX F la sc (pf cfgPin f) ixNone [] (cyHeadP P)
  rw [e] at h
  refine KStepXP.chan ?_ (kStep_of tick hf hcf h (by simp [gprR_okW, okW])
    (by simp [wrX_other _ _ _ _ (show Register.minstret_increment ∉ uxaGprs by decide), RegFile.set_other])
    (am_tick he (amoF_ne2 op) _ _ _).1 (am_tick he (amoF_ne2 op) _ _ _).2 ?_ ?_ ?_)
  all_goals clear h
  · simp [ixA, pm_transform_PA, bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend,
      Sail.BitVec.addInt, BitVec.ofInt_ofNat, Functions.xlen, Sail.BitVec.extractLsb, ex63]
  · simp only [exAmo_eq]
    simp only [amoTm, amoData, fetchTm, Sail.BitVec.addInt, misaligned_order, sys_misaligned_order_decreasing,
      bits_of_physaddr, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend, BitVec.setWidth_eq, pm_transform_PA,
      Sail.BitVec.extractLsb, Functions.xlen, sign_extend, Sail.BitVec.signExtend, kWrTmG]
    by_cases h0 : rd = 0
    · simp [ex63, wrLab, am_roles he (amoF_ne2 op), Weak.depsCtrl, Weak.depsAddr, Weak.depsVsrc, akAcq, akStrong, h0,
        wbytes_ext, trunc, Sail.BitVec.truncate, zeros, updFull, extend_value]
      exact $dl op (uxaXget f rs2) (la 0)
    · simp [ex63, wrLab, am_roles he (amoF_ne2 op), Weak.depsCtrl, Weak.depsAddr, Weak.depsVsrc, akAcq, akStrong, h0,
        am_srcs he (amoF_ne2 op) (amoF_ne3 op) _ h0, wbytes_ext, trunc, Sail.BitVec.truncate, zeros, updFull,
        extend_value]
      exact $dl op (uxaXget f rs2) (la 0)
  · simp [RegFile.set_other, wrX, uxaGprs, Sail.BitVec.addInt, BitVec.ofInt_ofNat]
  · intro r hr
    simp only [cycW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
    rw [wrX_cong _ f _ _ _ (by simp [RegFile.set_other _ _ _ _ h2, RegFile.set_other _ _ _ _ h4])]
    simp [ldVal, extend_value, sign_extend, Sail.BitVec.signExtend, zero_extend, Sail.BitVec.zeroExtend, updFull8,
      updFull16, updFull, updFull64]))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.w` at (aq, rl) = (false, false)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_w00P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, false, false, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 4) :
    KAmoP P F mt tick la f w 4 op false false rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op false false 4 hop (by decide) _ rfl 2#3 rfl, Option.some.injEq] at he
  amo_proof amoW_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.w` at (aq, rl) = (false, true)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_w01P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, false, true, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 4) :
    KAmoP P F mt tick la f w 4 op false true rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op false true 4 hop (by decide) _ rfl 2#3 rfl, Option.some.injEq] at he
  amo_proof amoW_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.w` at (aq, rl) = (true, false)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_w10P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, true, false, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 4) :
    KAmoP P F mt tick la f w 4 op true false rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op true false 4 hop (by decide) _ rfl 2#3 rfl, Option.some.injEq] at he
  amo_proof amoW_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.w` at (aq, rl) = (true, true)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_w11P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, true, true, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 4) :
    KAmoP P F mt tick la f w 4 op true true rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op true true 4 hop (by decide) _ rfl 2#3 rfl, Option.some.injEq] at he
  amo_proof amoW_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.d` at (aq, rl) = (false, false)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_d00P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, false, false, .Regidx rs2, .Regidx rs1, 8, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 8) :
    KAmoP P F mt tick la f w 8 op false false rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op false false 8 hop (by decide) _ rfl 3#3 rfl, Option.some.injEq] at he
  amo_proof amoD_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.d` at (aq, rl) = (false, true)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_d01P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, false, true, .Regidx rs2, .Regidx rs1, 8, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 8) :
    KAmoP P F mt tick la f w 8 op false true rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op false true 8 hop (by decide) _ rfl 3#3 rfl, Option.some.injEq] at he
  amo_proof amoD_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.d` at (aq, rl) = (true, false)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_d10P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, true, false, .Regidx rs2, .Regidx rs1, 8, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 8) :
    KAmoP P F mt tick la f w 8 op true false rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op true false 8 hop (by decide) _ rfl 3#3 rfl, Option.some.injEq] at he
  amo_proof amoD_data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **AMO `.d` at (aq, rl) = (true, true)**: one head walk, the operation symbolic (`op ≠ AMOCAS`). -/
theorem amo_d11P (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (he : enc (.AMO (op, true, true, .Regidx rs2, .Regidx rs1, 8, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) 8) :
    KAmoP P F mt tick la f w 8 op true true rs2 rs1 rd := by
  rw [enc_amoU rs1 rs2 rd op true true 8 hop (by decide) _ rfl 3#3 rfl, Option.some.injEq] at he
  amo_proof amoD_data

/-- **THE AMO CLASS CONCLUSION** at the model's own reservation predicate (the fixed hook): `KAmoP` with `KStepX`. -/
def KAmo (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile) (w : BitVec 32) (n : Nat)
    (op : amoop) (aq rl : Bool) (rs2 rs1 rd : BitVec 5) : Prop :=
  (∀ sc, KStepX F mt tick la sc f w (ixA w (uxaXget f rs1) n la)
    (amoTm (f .PC) (uxaXget f rs1) w n aq rl rs2 rs1 rd (amoData op n (uxaXget f rs2) (la 0)) la) (f .PC + 4)
    (wrX f rd (ldVal true n (la 0)))) ∧ bndClean (ixA w (uxaXget f rs1) n la)

/-- The fixed-hook AMO conclusion from the one at the model's own predicate (`KStepXP_opaque`; no second walk). -/
theorem KAmoP.fix {F : Image} {mt tick : Bool} {la : LAns} {f : RegFile} {w : BitVec 32} {n : Nat} {op : amoop}
    {aq rl : Bool} {rs2 rs1 rd : BitVec 5}
    (h : KAmoP LeanRV64D.Functions.xv6_resv_matches F mt tick la f w n op aq rl rs2 rs1 rd) :
    KAmo F mt tick la f w n op aq rl rs2 rs1 rd := by
  unfold KAmo; rw [← KStepXP_opaque]; exact h

/-- **THE AMO CLASS at platform `P`** (`amoswap`/`amoadd`/`amoxor`/`amoand`/`amoor`/`amomin`/`amomax`/`amominu`/`amomaxu`,
`.w`/`.d`, every annotation pair `aq`, `rl`): the dispatch of the eight head walks. -/
theorem amo_classP (P : BitVec 64 → Bool) (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) (aq rl : Bool) {n : Int} {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (hn : n = 4 ∨ n = 8) (he : enc (.AMO (op, aq, rl, .Regidx rs2, .Regidx rs1, n, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n.toNat) :
    KAmoP P F mt tick la f w n.toNat op aq rl rs2 rs1 rd := by
  rcases hn with rfl | rfl <;> cases aq <;> cases rl
  · exact amo_w00P P F mt tick la f op hop he hp ha
  · exact amo_w01P P F mt tick la f op hop he hp ha
  · exact amo_w10P P F mt tick la f op hop he hp ha
  · exact amo_w11P P F mt tick la f op hop he hp ha
  · exact amo_d00P P F mt tick la f op hop he hp ha
  · exact amo_d01P P F mt tick la f op hop he hp ha
  · exact amo_d10P P F mt tick la f op hop he hp ha
  · exact amo_d11P P F mt tick la f op hop he hp ha

/-- **THE AMO CLASS** at the model's own reservation predicate (the fixed hook; no second walk). -/
theorem amo_class (F : Image) (mt tick : Bool) (la : LAns) (f : RegFile)
    (op : amoop) (hop : op ≠ .AMOCAS) (aq rl : Bool) {n : Int} {rs2 rs1 rd : BitVec 5} {w : BitVec 32}
    (hn : n = 4 ∨ n = 8) (he : enc (.AMO (op, aq, rl, .Regidx rs2, .Regidx rs1, n, .Regidx rd)) = some w)
    (hp : KPre F mt f w) (ha : KAddr (uxaXget f rs1) n.toNat) :
    KAmo F mt tick la f w n.toNat op aq rl rs2 rs1 rd :=
  KAmoP.fix (amo_classP _ F mt tick la f op hop aq rl hn he hp ha)

#print axioms amo_class

end Weak.Prom.SailK
