/-
MachToy: the invariant of the toy's flag, and the steps of the flag's load and store.

The flag is the 8-byte word at `flagAddr`.  Hart 0, the primary, stores 1 there once, at
`pcStore`.  Every other hart, a secondary, loads it in a loop at `pcSpin`.  No hart owns the
word, so an invariant holds its byte histories, after xv6's `started` (`Xv6/StartedInv.lean`).
The invariant has two states.  Before the store the flag's bytes hold only the boot image's
zero.  After it they hold one more entry: hart 0's, with the value 1, at a position `t` of the
store order.  A persistent record, `flagStored γ t`, names that position.  It is a ghost
counter frozen at `t + 1`, and the receipt that the store order has reached `t`.  The primary
holds half of the counter's authority at 0 until it stores.  The invariant holds the other half
while the flag is not stored, so a record of the store refutes the first state.

A secondary's load reads every byte at one view `tvn`.  It reads 1 if the store is at or below
`tvn`, and 0 otherwise.  The step at `pcSpin` returns the value, what it says about the store
(`flagSeen`), and the receipts of the hart's floors of the flag's bytes at `tvn`.

The rules the steps use are `wp_m_ld_auv` and `wp_m_sd_au` (`MachCSL/WpMmodeShared.lean`).
-/
import MachToy.Kernel
import MachCSL.WordHist
import MachCSL.WpMmodeShared

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions

/-! ## The flag's facts -/

/-- The hart that stores the flag: hart 0, the primary. -/
def flagPrimary : CPU := ⟨0, by decide⟩

/-- The value the primary stores. -/
def flagSet : BitVec 64 := 1#64

/-- The flag lies in RAM. -/
theorem flagAddr_inRam : inRam flagAddr 8 := by
  unfold inRam ramBase ramEnd flagAddr
  decide

/-- The flag is 8-aligned. -/
theorem flagAddr_aligned : flagAddr.toNat % 8 = 0 := by decide

/-- A secondary's load of the flag while it is stored at `t`: it reads 1 if `t` is at or below
the view, and 0 otherwise. -/
theorem flag_read_stored (Hold : Nat → Hist) (h : Agent) (t tvn : Nat) (w : BitVec (8 * 8))
    (htail : tailOk 8 0 0 Hold) (hh : h ≠ hartAgent flagPrimary)
    (hrd : readsAre h tvn
      (WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold) 8 w) :
    (w = 1 ∧ t ≤ tvn) ∨ (w = 0 ∧ tvn < t) := by
  rcases WordHist.read_cases_floor _ Hold h tvn 0 0 w (by decide) htail (Nat.zero_le _) hrd
    with ⟨W1, e, W2, hW, hvis, -, rfl⟩ | ⟨hnone, rfl⟩
  · left
    cases W1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hW
      obtain ⟨rfl, -⟩ := hW
      refine ⟨rfl, ?_⟩
      simp only [WEnt.visible, Bool.or_eq_true, decide_eq_true_eq] at hvis
      rcases hvis with h1 | h1
      · exact h1
      · exact absurd h1.symm hh
    | cons x W1 => simp at hW
  · right
    refine ⟨rfl, ?_⟩
    have h1 := hnone _ (List.mem_singleton_self _)
    simp only [WEnt.visible, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
    omega

/-- A load of the flag while it is not stored reads 0. -/
theorem flag_read_unstored (Hold : Nat → Hist) (h : Agent) (tvn : Nat) (w : BitVec (8 * 8))
    (htail : tailOk 8 0 0 Hold) (hrd : readsAre h tvn (WordHist.hist ([] : WordHist 8) Hold) 8 w) :
    w = 0 := by
  rcases WordHist.read_cases_floor _ Hold h tvn 0 0 w (by decide) htail (Nat.zero_le _) hrd
    with ⟨W1, e, W2, hW, -, -, -⟩ | ⟨-, h⟩
  · simp at hW
  · exact h

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The invariant -/

/-- The flag's namespace. -/
def flagN : Namespace := ndot nroot "flag"

/-- The primary's token: half of the authority of the ghost counter `γ`, at 0.  The invariant
holds the other half while the flag is not stored. -/
def flagPrim (γ : GName) : IProp GF := MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 0)

instance flagPrim_timeless (γ : GName) : Timeless (flagPrim (GF := GF) γ) := by
  unfold flagPrim; infer_instance

/-- The record of the flag's store at position `t`: the ghost counter `γ` frozen at `t + 1`,
and the receipt that the store order has reached `t`.  It is persistent. -/
def flagStored (γ : GName) (t : Nat) : IProp GF :=
  iprop(MonoNat.auth_own γ .discard (MaxNat.ofNat (t + 1)) ∗ topLb t)

instance flagStored_persistent (γ : GName) (t : Nat) : Persistent (flagStored (GF := GF) γ t) := by
  unfold flagStored; infer_instance

instance flagStored_timeless (γ : GName) (t : Nat) : Timeless (flagStored (GF := GF) γ t) := by
  unfold flagStored; infer_instance

/-- The invariant's body: the flag's bytes hold only the boot image's zero and the invariant
holds the counter's other half, or they hold one more entry, hart 0's store of 1 at a position
`t` that `flagStored γ t` names. -/
def flagBody (γ : GName) : IProp GF := iprop%
  (wordCell flagAddr 8 0 0 [] ∗ flagPrim γ) ∨
  (∃ t : Nat, wordCell flagAddr 8 0 0 [⟨t, hartAgent flagPrimary, flagSet⟩] ∗ flagStored γ t)

/-- **The invariant of the toy's flag.** -/
def flagInv (γ : GName) : IProp GF := inv flagN (flagBody γ)

instance flagInv_persistent (γ : GName) : Persistent (flagInv (GF := GF) γ) := by
  unfold flagInv; infer_instance

/-- The counter's whole authority is the primary's token and the invariant's half. -/
theorem flagPrim_halves (γ : GName) :
    MonoNat.auth_own (GF := GF) γ (.own 1) (MaxNat.ofNat 0) ⊣⊢ flagPrim γ ∗ flagPrim γ := by
  unfold flagPrim
  have h := (inferInstance : Fractional (PROP := IProp GF)
    (fun q : Qp => MonoNat.auth_own γ (.own q) (MaxNat.ofNat 0))).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- A record of the store refutes the counter at 0. -/
theorem flagPrim_stored (γ : GName) (t : Nat) : flagPrim (GF := GF) γ ∗ flagStored γ t ⊢ False := by
  unfold flagPrim flagStored
  iintro ⟨Hp, Ha, -⟩
  ihave %h := MonoNat.auth_own_agree γ _ _ _ _ $$ Hp Ha
  have h2 := congrArg MaxNat.toNat h.2
  simp at h2

/-- Two records of the store name one position. -/
theorem flagStored_agree (γ : GName) (t t' : Nat) :
    flagStored (GF := GF) γ t ∗ flagStored γ t' ⊢ ⌜t = t'⌝ := by
  unfold flagStored
  iintro ⟨⟨Ha, -⟩, ⟨Hb, -⟩⟩
  ihave %h := MonoNat.auth_own_agree γ _ _ _ _ $$ Ha Hb
  have h2 := congrArg MaxNat.toNat h.2
  ipureintro
  simp at h2
  exact h2

/-- Both halves of the counter at 0 and the receipt of `t` make the record of the store at
`t`. -/
theorem flagPrim_arm (γ : GName) (t : Nat) :
    flagPrim (GF := GF) γ ∗ flagPrim γ ∗ topLb t ⊢ |==> flagStored γ t := by
  iintro ⟨Hp1, Hp2, #Ht⟩
  ihave Ha := (flagPrim_halves γ).2 $$ [Hp1 Hp2]
  · iframe
  imod MonoNat.own_update γ (MaxNat.ofNat 0) (MaxNat.ofNat (t + 1))
    (by simp only [MaxNat.le_toNat]; omega) $$ Ha with ⟨Ha, -⟩
  imod MonoNat.own_persist γ _ _ $$ Ha with #Ha
  imodintro
  unfold flagStored
  iframe Ha Ht

/-- **The setup**: the invariant from the flag's bytes as a power-on hands them.  Each byte's
history is the boot image's byte at position 0, and the image holds zero there
(`flag_bootByte`).  The primary keeps its token. -/
theorem flag_alloc (E : CoPset) :
    ([∗list] j ∈ List.range 8,
        (flagAddr + BitVec.ofNat 64 j) ↦ₕ [⟨0, 0, bootByte (flagAddr.toNat + j)⟩]) ⊢
      |={E}=> ∃ γ : GName, flagInv (GF := GF) γ ∗ flagPrim γ := by
  have hcell : ([∗list] j ∈ List.range 8,
      (flagAddr + BitVec.ofNat 64 j) ↦ₕ [⟨0, 0, bootByte (flagAddr.toNat + j)⟩]) ⊢
        wordCell (GF := GF) flagAddr 8 0 0 [] := by
    refine .trans ?_ (wordCell_of_fresh flagAddr 8 0 (fun _ => 0))
    unfold histBytes
    apply BigSepL.bigSepL_mono
    intro k j hj
    have hj8 : j < 8 := List.mem_range.1 (List.mem_of_getElem? hj)
    have e : nthByte (0 : BitVec (8 * 8)) j = 0#8 := by simp [nthByte]
    simp only [flag_bootByte j hj8, e]
    exact .rfl
  iintro Hb
  ihave Hw := hcell $$ Hb
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γ, Ha, -⟩
  icases (flagPrim_halves γ).1 $$ Ha with ⟨Hp1, Hp2⟩
  imod inv_alloc flagN E (flagBody γ) $$ [Hw Hp1] with #Hinv
  · inext
    unfold flagBody
    ileft
    iframe Hw Hp1
  imodintro
  iexists γ
  iframe Hp2
  unfold flagInv
  iexact Hinv

/-! ## The secondaries' load -/

/-- What the caller of the load knows of the store: nothing, or its position `t`. -/
def flagKnown (γ : GName) : Option Nat → IProp GF
  | none => iprop(emp)
  | some t => flagStored γ t

instance flagKnown_persistent (γ : GName) (ot : Option Nat) :
    Persistent (flagKnown (GF := GF) γ ot) := by
  cases ot <;> unfold flagKnown <;> infer_instance

/-- What a secondary's load of the flag at view `tvn` learns, if its caller knew `ot` of the
store: it read 0 or 1; if the caller knew the store's position `t` and `t` is at or below the
view, it read 1; and if it read 1, the store is recorded at a position at or below the view. -/
def flagSeen (γ : GName) (ot : Option Nat) (w : BitVec 64) (tvn : Nat) : IProp GF := iprop%
  ⌜w = 0 ∨ w = 1⌝ ∗ ⌜∀ t, ot = some t → t ≤ tvn → w = 1⌝ ∗
    (⌜w = 0⌝ ∨ ∃ t : Nat, flagStored γ t ∗ ⌜t ≤ tvn⌝)

/-- **The load's accessor**: a secondary's load of the flag, at a view at least `K`, opens the
invariant and learns `flagSeen`. -/
theorem flag_readAUv (γ : GName) (cpu : CPU) (hcpu : cpu ≠ flagPrimary) (K : Nat)
    (ot : Option Nat) :
    flagInv (GF := GF) γ ∗ flagKnown γ ot ⊢ readAUv cpu flagAddr 8 K [] (flagSeen γ ot) := by
  have hh : hartAgent cpu ≠ hartAgent flagPrimary := fun h => hcpu (Fin.ext h)
  iintro ⟨#Hinv, #Hk⟩
  unfold readAUv
  isplitl []
  · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; iempintro
  unfold flagInv
  imod (inv_acc (E := ⊤) (N := flagN) (P := flagBody γ) CoPset.subseteq_top) $$ Hinv
    with ⟨Hbody, Hclose⟩
  unfold flagBody
  icases Hbody with (⟨>Hw, >Hp⟩ | ⟨%t, >Hw, >#Hs⟩)
  · -- not stored: the caller cannot know a position
    cases ot with
    | some t =>
      unfold flagKnown
      iexfalso
      iapply flagPrim_stored γ t $$ [Hp Hk]
      iframe Hp Hk
    | none =>
      icases wordCell_cases _ 8 0 0 [] $$ Hw with ⟨%Hold, Hb, %htail⟩
      iapply fupd_mask_intro LawfulSet.empty_subset
      iintro Hmask
      iexists (fun _ => DFrac.own 1), WordHist.hist ([] : WordHist 8) Hold
      iframe Hb
      isplit
      · ipureintro; exact fun j hj => WordHist.hist_ne_nil _ Hold htail j hj
      inext
      iintro %w %tvn %hKt %hrd %hauth Hb
      imod Hmask
      ihave Hw := wordCell_intro _ 8 0 0 [] Hold htail $$ Hb
      imod Hclose $$ [Hw Hp]
      · inext
        ileft
        iframe Hw Hp
      imodintro
      have hw := flag_read_unstored Hold (hartAgent cpu) tvn w htail hrd
      unfold flagSeen
      isplit
      · ipureintro; exact Or.inl hw
      isplit
      · ipureintro; intro t h; cases h
      · ileft; ipureintro; exact hw
  · -- stored at `t`: a position the caller knows is `t`
    ihave %hot : ⌜∀ t', ot = some t' → t' = t⌝ $$ [Hk Hs]
    · cases ot with
      | none => ipureintro; intro t' h; cases h
      | some t' =>
        unfold flagKnown
        ihave %h := flagStored_agree γ t' t $$ [Hk Hs]
        · iframe Hk Hs
        ipureintro
        intro t'' h'
        cases h'
        exact h
    icases wordCell_cases _ 8 0 0 _ $$ Hw with ⟨%Hold, Hb, %htail⟩
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    iexists (fun _ => DFrac.own 1),
      WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold
    iframe Hb
    isplit
    · ipureintro; exact fun j hj => WordHist.hist_ne_nil _ Hold htail j hj
    inext
    iintro %w %tvn %hKt %hrd %hauth Hb
    imod Hmask
    ihave Hw := wordCell_intro _ 8 0 0 _ Hold htail $$ Hb
    imod Hclose $$ [Hw]
    · inext
      iright
      iexists t
      iframe Hw Hs
    imodintro
    unfold flagSeen
    rcases flag_read_stored Hold (hartAgent cpu) t tvn w htail hh hrd with ⟨hw, htv⟩ | ⟨hw, htv⟩
    · isplit
      · ipureintro; exact Or.inr hw
      isplit
      · ipureintro; intro _ _ _; exact hw
      · iright
        iexists t
        iframe Hs
        ipureintro; exact htv
    · isplit
      · ipureintro; exact Or.inl hw
      isplit
      · ipureintro
        intro t' h' ht'
        have := hot t' h'
        omega
      · ileft; ipureintro; exact hw

/-- **The step at `pcSpin`**, `ld t2, 0(t1)` by a secondary: it reads `w` at a view `tvn`, learns
`flagSeen` (it read 0 or 1; if the caller knew the store at `t` and `t ≤ tvn`, it read 1), and
gets the receipts of its floors of the flag's bytes at `tvn`. -/
theorem flag_spin [CurCtx] (γ : GName) (cpu : CPU) (hcpu : cpu ≠ flagPrimary) (dq : DFrac)
    (c : MConf) (hok : MConf.ok (GF := GF) c) (v : BitVec 64) (K : Nat) (ot : Option Nat) :
    toyText (GF := GF) ∗ flagInv γ ∗ flagKnown γ ot ∗ mConf cpu dq c ∗ clockCells cpu ∗
    pcIs cpu pcSpin ∗ ctxTok cpu curCtx ∗ gpr cpu 7#5 (DFrac.own 1) v ∗
    gpr cpu 6#5 (DFrac.own 1) flagAddr ∗ viewLb cpu K ∗
    ▷ (∀ (w : BitVec 64) (tvn : Nat), mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu pcSpinBr -∗
        ctxTok cpu curCtx -∗ gpr cpu 7#5 (DFrac.own 1) w -∗ gpr cpu 6#5 (DFrac.own 1) flagAddr -∗
        flagSeen γ ot w tvn -∗ floorLbs cpu flagAddr 8 tvn -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  have e := wp_m_ld_auv (GF := GF) cpu dq c hok pcSpin false 0#12 7#5 6#5 (by decide) (by decide)
    v flagAddr flagAddr (by decide) flagAddr_inRam flagAddr_aligned K [] (flagSeen γ ot)
  rw [show pcSpin + instrLen false = pcSpinBr by decide] at e
  iintro ⟨#Ht, #Hinv, #Hk, HmConf, Hclock, Hpc, Htok, Hrd, Hrs1, #HK, HΦ⟩
  iapply e
  iframe HmConf Hclock Hpc Htok Hrd Hrs1 HΦ
  isplitl []
  · iapply (text_instr (GF := GF) pcSpin _ (by rfl)) $$ Ht
  isplitl []
  · iexact HK
  iapply flag_readAUv γ cpu hcpu K ot
  iframe Hinv Hk

/-! ## The primary's store -/

/-- **The store's accessor**: the primary's store of 1 opens the invariant, moves it to its
second state, and returns the record of the store's position. -/
theorem flag_writeAU (γ : GName) :
    flagInv (GF := GF) γ ∗ flagPrim γ ⊢
      writeAU flagPrimary flagAddr 8 flagSet iprop(∃ t : Nat, flagStored γ t) := by
  iintro ⟨#Hinv, Hprim⟩
  unfold writeAU flagInv
  imod (inv_acc (E := ⊤) (N := flagN) (P := flagBody γ) CoPset.subseteq_top) $$ Hinv
    with ⟨Hbody, Hclose⟩
  unfold flagBody
  icases Hbody with (⟨>Hw, >Hp⟩ | ⟨%t, >Hw, >#Hs⟩)
  · icases wordCell_cases _ 8 0 0 [] $$ Hw with ⟨%Hold, Hb, %htail⟩
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    iexists WordHist.hist ([] : WordHist 8) Hold
    iframe Hb
    inext
    iintro %t Hb _ #Htop
    rw [WordHist.hist_push]
    imod Hmask
    ihave Hw := wordCell_intro _ 8 0 0 _ Hold htail $$ Hb
    imod flagPrim_arm γ t $$ [Hprim Hp] with #Hs
    · iframe Hprim Hp Htop
    imod Hclose $$ [Hw]
    · inext
      iright
      iexists t
      iframe Hw Hs
    imodintro
    iexists t
    iexact Hs
  · iexfalso
    iapply flagPrim_stored γ t $$ [Hprim Hs]
    iframe Hprim Hs

/-- **The step at `pcStore`**, `sd t2, 0(t1)` by the primary with `t2 = 1`: it moves the
invariant to its second state and returns the record of the store's position `t`. -/
theorem flag_store [CurCtx] (γ : GName) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) :
    toyText (GF := GF) ∗ flagInv γ ∗ flagPrim γ ∗ mConf flagPrimary dq c ∗ clockCells flagPrimary ∗
    pcIs flagPrimary pcStore ∗ ctxTok flagPrimary curCtx ∗
    gpr flagPrimary 6#5 (DFrac.own 1) flagAddr ∗ gpr flagPrimary 7#5 (DFrac.own 1) flagSet ∗
    ▷ (∀ t : Nat, mConf flagPrimary dq c -∗ clockCells flagPrimary -∗ pcIs flagPrimary pcHalt -∗
        ctxTok flagPrimary curCtx -∗ gpr flagPrimary 6#5 (DFrac.own 1) flagAddr -∗
        gpr flagPrimary 7#5 (DFrac.own 1) flagSet -∗ flagStored γ t -∗ wpLoop flagPrimary)
    ⊢ wpLoop flagPrimary := by
  have e := wp_m_sd_au (GF := GF) flagPrimary dq c hok pcStore false 0#12 6#5 7#5 (by decide)
    (by decide) flagAddr flagSet flagAddr (by decide) flagAddr_inRam flagAddr_aligned
    iprop(∃ t : Nat, flagStored γ t)
  rw [show pcStore + instrLen false = pcHalt by decide] at e
  iintro ⟨#Ht, #Hinv, Hprim, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, HΦ⟩
  iapply e
  iframe HmConf Hclock Hpc Htok Hrs1 Hrs2
  isplitl []
  · iapply (text_instr (GF := GF) pcStore _ (by rfl)) $$ Ht
  isplitl [Hprim]
  · iapply flag_writeAU γ
    iframe Hinv Hprim
  inext
  iintro HmConf Hclock Hpc Htok Hrs1 Hrs2 ⟨%t, #Hs⟩
  iapply HΦ $$ %t HmConf Hclock Hpc Htok Hrs1 Hrs2 Hs

end MachToy
