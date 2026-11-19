/-
Weak/Prom: **spike S-0 run 2, the emission lemmas per position and the INSTRUCTION-LEVEL RUN LEMMA** (brief items
(2), (3); SailScope §1 L3 (c)).

* `em0`/`em1`: the emission lemma of hart 0/1 at position `k` (SailS0Emit.lean header), for every `mt`, tick,
  load-answer stream and file agreeing with the pins.
* `Spec` (a hart's program as positions with templates, pins and end channel), `Runs` (a solo run cut into
  instructions: complete ones `LInstr :: templates`, then a prefix of one), and `run_spec`: EVERY solo run of a
  hart from an instruction boundary whose file agrees with the pins, whose fetches return the text image, is a
  `Runs` (by `wk_bridge` per instruction).  This is the "walk equation ⇒ `pstepV2` iterates with the labels" bridge
  at instruction granularity.
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0Emit

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open Weak (Image Dsrc paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL Weak.Prom.SailLit
open PLabel

theorem pinAt_other (h : Nat) (pc pc' : BitVec 64) (mt mt' : Bool) (r : Register) (h1 : r ≠ .PC) (h2 : r ≠ .mip) :
    pinAt h pc' mt' r = pinAt h pc mt r := by
  unfold pinAt; rw [RegPin.set_ne _ _ h2, RegPin.set_ne _ _ h1, RegPin.set_ne _ _ h2, RegPin.set_ne _ _ h1]

theorem pinAt_pc (h : Nat) (pc : BitVec 64) (mt : Bool) : pinAt h pc mt .PC = some pc := by
  unfold pinAt; rw [RegPin.set_ne _ _ (by decide), RegPin.set_same']

theorem pinAt_mip (h : Nat) (pc : BitVec 64) (mt : Bool) : pinAt h pc mt .mip = some (mipv mt) := by
  unfold pinAt; rw [RegPin.set_same']

/-- The end channel of hart `h` at position `k`. -/
def ixE (h k : Nat) : Ix := ixAt (BitVec.ofNat 32 (((mpCode h)[min k 3]?).getD 0))

/-- The templates of hart `h` at position `k`. -/
def tmH (h k : Nat) (tick : Bool) (la : LAns) : List Tm := (if h = 0 then tm0 k la else tm1 k la) ++ tickTm tick

/-- The writes of hart `h` at position `k`. -/
def whH (h k : Nat) (tick : Bool) : List Register := (if h = 0 then wh0 k else wh1 k) ++ ([.PC, .minstret] ++ tickW tick)

/-- The pc of hart `h` at position `k`. -/
def pcH (h k : Nat) : BitVec 64 := BitVec.ofNat 64 (codeBase h + 4 * min k 3)

/-- **THE EMISSION LEMMA of hart 0** at every position. -/
theorem em0 (k : Nat) (mt tick : Bool) (la : LAns) (f : RegFile) (hf : agree (pinAt 0 (pcH 0 k) mt) f) :
    ∃ g, wk mpText la f ixNone (riscvStep tick) = some (tmH 0 k tick la, g, ixE 0 k, whH 0 k tick) ∧
      agree (pinAt 0 (pcH 0 (k + 1)) (mt || tick)) g := by
  match k, hf with
  | 0, hf =>
    change agree (pinAt 0 0x80400000#64 mt) f at hf
    show ∃ g, _ = some (tm0 0 la ++ tickTm tick, g, ixAt 0x00532023#32, wh0 0 ++ ([.PC, .minstret] ++ tickW tick)) ∧ agree (pinAt 0 0x80400004#64 (mt || tick)) g
    cases mt <;> cases tick
    · exact em_compose (hd0_0_false la) (tl0_0_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_0_false la) (tl0_0_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_0_true la) (tl0_0_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_0_true la) (tl0_0_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
  | 1, hf =>
    change agree (pinAt 0 0x80400004#64 mt) f at hf
    show ∃ g, _ = some (tm0 1 la ++ tickTm tick, g, ixAt 0x0110000f#32, wh0 1 ++ ([.PC, .minstret] ++ tickW tick)) ∧ agree (pinAt 0 0x80400008#64 (mt || tick)) g
    cases mt <;> cases tick
    · exact em_compose (hd0_1_false la) (tl0_1_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_1_false la) (tl0_1_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_1_true la) (tl0_1_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_1_true la) (tl0_1_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
  | 2, hf =>
    change agree (pinAt 0 0x80400008#64 mt) f at hf
    show ∃ g, _ = some (tm0 2 la ++ tickTm tick, g, ixAt 0x0053a023#32, wh0 2 ++ ([.PC, .minstret] ++ tickW tick)) ∧ agree (pinAt 0 0x8040000c#64 (mt || tick)) g
    cases mt <;> cases tick
    · exact em_compose (hd0_2_false la) (tl0_2_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_2_false la) (tl0_2_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_2_true la) (tl0_2_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_2_true la) (tl0_2_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
  | k + 3, hf =>
    have e1 : pcH 0 (k + 3) = 0x8040000c#64 := by unfold pcH; rw [show min (k + 3) 3 = 3 by omega]; rfl
    have e2 : pcH 0 (k + 3 + 1) = 0x8040000c#64 := by unfold pcH; rw [show min (k + 3 + 1) 3 = 3 by omega]; rfl
    have e3 : ixE 0 (k + 3) = ixAt 0x0000006f#32 := by unfold ixE; rw [show min (k + 3) 3 = 3 by omega]; rfl
    have e4 : tmH 0 (k + 3) tick la = tm0 3 la ++ tickTm tick := rfl
    have e5 : whH 0 (k + 3) tick = wh0 3 ++ ([.PC, .minstret] ++ tickW tick) := rfl
    rw [e1] at hf; rw [e2, e3, e4, e5]
    cases mt <;> cases tick
    · exact em_compose (hd0_3_false la) (tl0_3_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_3_false la) (tl0_3_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_3_true la) (tl0_3_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd0_3_true la) (tl0_3_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf

/-- **THE EMISSION LEMMA of hart 1** at every position. -/
theorem em1 (k : Nat) (mt tick : Bool) (la : LAns) (f : RegFile) (hf : agree (pinAt 1 (pcH 1 k) mt) f) :
    ∃ g, wk mpText la f ixNone (riscvStep tick) = some (tmH 1 k tick la, g, ixE 1 k, whH 1 k tick) ∧
      agree (pinAt 1 (pcH 1 (k + 1)) (mt || tick)) g := by
  match k, hf with
  | 0, hf =>
    change agree (pinAt 1 0x80410000#64 mt) f at hf
    show ∃ g, _ = some (tm1 0 la ++ tickTm tick, g, ixAt 0x00032283#32, wh1 0 ++ ([.PC, .minstret] ++ tickW tick)) ∧ agree (pinAt 1 0x80410004#64 (mt || tick)) g
    cases mt <;> cases tick
    · exact em_compose (hd1_0_false la) (tl1_0_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_0_false la) (tl1_0_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_0_true la) (tl1_0_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_0_true la) (tl1_0_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
  | 1, hf =>
    change agree (pinAt 1 0x80410004#64 mt) f at hf
    show ∃ g, _ = some (tm1 1 la ++ tickTm tick, g, ixAt 0x0230000f#32, wh1 1 ++ ([.PC, .minstret] ++ tickW tick)) ∧ agree (pinAt 1 0x80410008#64 (mt || tick)) g
    cases mt <;> cases tick
    · exact em_compose (hd1_1_false la) (tl1_1_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_1_false la) (tl1_1_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_1_true la) (tl1_1_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_1_true la) (tl1_1_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
  | 2, hf =>
    change agree (pinAt 1 0x80410008#64 mt) f at hf
    show ∃ g, _ = some (tm1 2 la ++ tickTm tick, g, ixAt 0x00042383#32, wh1 2 ++ ([.PC, .minstret] ++ tickW tick)) ∧ agree (pinAt 1 0x8041000c#64 (mt || tick)) g
    cases mt <;> cases tick
    · exact em_compose (hd1_2_false la) (tl1_2_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_2_false la) (tl1_2_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_2_true la) (tl1_2_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_2_true la) (tl1_2_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
  | k + 3, hf =>
    have e1 : pcH 1 (k + 3) = 0x8041000c#64 := by unfold pcH; rw [show min (k + 3) 3 = 3 by omega]; rfl
    have e2 : pcH 1 (k + 3 + 1) = 0x8041000c#64 := by unfold pcH; rw [show min (k + 3 + 1) 3 = 3 by omega]; rfl
    have e3 : ixE 1 (k + 3) = ixAt 0x0000006f#32 := by unfold ixE; rw [show min (k + 3) 3 = 3 by omega]; rfl
    have e4 : tmH 1 (k + 3) tick la = tm1 3 la ++ tickTm tick := rfl
    have e5 : whH 1 (k + 3) tick = wh1 3 ++ ([.PC, .minstret] ++ tickW tick) := rfl
    rw [e1] at hf; rw [e2, e3, e4, e5]
    cases mt <;> cases tick
    · exact em_compose (hd1_3_false la) (tl1_3_false_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_3_false la) (tl1_3_false_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_3_true la) (tl1_3_true_false _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf
    · exact em_compose (hd1_3_true la) (tl1_3_true_true _) (by decide) (by decide) (by decide)
        (pinAt_other _ _ _ _ _) (pinAt_pc _ _ _) (pinAt_mip _ _ _) f hf

theorem emH {h : Nat} (hh : h = 0 ∨ h = 1) (k : Nat) (mt tick : Bool) (la : LAns) (f : RegFile)
    (hf : agree (pinAt h (pcH h k) mt) f) :
    ∃ g, wk mpText la f ixNone (riscvStep tick) = some (tmH h k tick la, g, ixE h k, whH h k tick) ∧
      agree (pinAt h (pcH h (k + 1)) (mt || tick)) g := by
  rcases hh with rfl | rfl
  · exact em0 k mt tick la f hf
  · exact em1 k mt tick la f hf

theorem ixE_clean {h : Nat} (hh : h = 0 ∨ h = 1) (k : Nat) : bndClean (ixE h k) := by
  unfold ixE
  have : min k 3 = 0 ∨ min k 3 = 1 ∨ min k 3 = 2 ∨ min k 3 = 3 := by omega
  rcases hh with rfl | rfl <;> rcases this with e | e | e | e <;> rw [e] <;>
    exact ⟨Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

/-! ## The instruction-level run lemma -/

section runs

variable {img : Image} {M : List PMsg} {i : Nat}

/-- A solo run of hart `h` from position `k`, cut into instructions. -/
inductive Runs (h : Nat) : Nat → HX → List (PLabel × Option Nat) → Prop
  | part {k : Nat} {x y : HX} {tr : List (PLabel × Option Nat)} (tick : Bool) (la : LAns) :
      soloSteps (anyFab pstepV2) img M i x tr y → pfxL (.lab LInstr :: tmH h k tick la) (nsl tr) → Runs h k x tr
  | step {k : Nat} {x z : HX} {tr1 tr2 : List (PLabel × Option Nat)} (tick : Bool) (la : LAns) :
      soloSteps (anyFab pstepV2) img M i x tr1 z → okL (.lab LInstr :: tmH h k tick la) (nsl tr1) →
      Runs h (k + 1) z tr2 → Runs h k x (tr1 ++ tr2)

/-- **EVERY SOLO RUN IS A RUN OF THE PROGRAM** (from a clean boundary agreeing with the pins, fetches answered by the
text image). -/
theorem run_spec {h : Nat} (hh : h = 0 ∨ h = 1) (cpu : CPU) : ∀ (n : Nat) {x : HX} {tr : List (PLabel × Option Nat)}
    {y : HX}, tr.length ≤ n → soloSteps (anyFab pstepV2) img M i x tr y →
    ∀ (k : Nat) (mt : Bool) (f : RegFile) (ix : Ix), x.1 = ⟨cpu, .pure (), f, none, ix⟩ → bndClean ix →
    agree (pinAt h (pcH h k) mt) f → (∀ e ∈ tr, fetchOk mpText e.1) → Runs (img := img) (M := M) (i := i) h k x tr := by
  intro n
  induction n with
  | zero =>
    intro x tr y hl hs k mt f ix _ _ _ _
    have : tr = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact .part false (fun _ _ => 0) hs (pfxL_nil _)
  | succ n ih =>
    intro x tr y hl hs k mt f ix hx hc hf hft
    cases hs with
    | refl => exact .part false (fun _ _ => 0) (.refl _) (pfxL_nil _)
    | step _ l ots p' ws' prom' tr' _ hst hmem hrest =>
      obtain ⟨d, d', hp⟩ := hst
      have hst : anyFab pstepV2 x.1 () l p' () := ⟨d, d', hp⟩
      rw [hx] at hp
      obtain ⟨rfl, tick, rfl⟩ := pstepV2_bnd hc hp
      have hft' : ∀ e ∈ tr', fetchOk mpText e.1 := fun e he => hft e (List.mem_cons_of_mem _ he)
      obtain ⟨la, res, hres, hbr⟩ := wk_bridge (img := img) (M := M) (i := i) mpText cpu hrest (riscvStep tick) f
        ixNone rfl (fun la => by obtain ⟨g, e, _⟩ := emH hh k mt tick la f hf; exact ⟨_, e⟩) hft'
      obtain ⟨g, e, hag⟩ := emH hh k mt tick la f hf
      rw [hres] at e
      cases e
      rcases hbr with hp | ⟨tr1, tr2, z, rfl, h1, h2, h3, h4⟩
      · exact .part tick la (.step _ LInstr ots _ ws' prom' _ _ hst hmem hrest) ⟨rfl, hp⟩
      · refine .step tick la (.step _ LInstr ots _ ws' prom' _ _ hst hmem h1) ⟨rfl, h4⟩ ?_
        exact ih (by simp at hl; omega) h2 (k + 1) (mt || tick) g (ixE h k) h3 (ixE_clean hh k) hag
          (fun e he => hft' e (List.mem_append_right _ he))

end runs

end Weak.Prom.SailS0
