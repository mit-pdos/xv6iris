/-
MachToy: the flag's invariant with the primary's promise, and its accessors (lane `mach-toy`,
task M2d).

The invariant `flagPInv γ k₁ p₁` is `flagInv` (`MachToy/Flag.lean`) with two changes.  Before the
store it also holds the record of the primary's promise `stores`, the obligation `k₁` under the
node `p₁`.  A recorded promise is pending, so a waiter that finds `k₁` discharged learns that the
invariant is in its second state.  The invariant also carries the layer of `k₁`, 0, which a
waiter needs to name `k₁` with an obligation witness.  After the store it keeps half of each
byte's cell, and a discarded share of the first byte's cell, whose history holds hart 0's entry
at the store's position `t` with the byte 1 (`storeSeen t`), and the receipt that hart 0
authored position `t`.  The discarded share is what the group's link takes (`storeKnown`, task
G2); the receipt of authorship gives `0 < t` in front of a step, through the era's memory model
(`storeKnown_in_front`).

The accessors are the old ones' (`flag_readAUv`, `flag_writeAU`) at the new states: a
secondary's load learns `flagSeenP`, which on reading 1 hands out the store's knowledge, and the
primary's store moves the invariant to its second state and takes the promise's record out.  The
passage (`flagP_stored_of_discharged`) reads the second state off a discharged `k₁`, in a model
update in front of a step with the registry open.
-/
import MachToy.ToyHart
import MachToy.FlagWait
import MachCSL.WpDmaCtx2
import MachCSL.DmaCtxSplit
import MachCSL.BytesFree

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

/-! ## The knowledge of the store, before its position is known positive -/

section ambient
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- A discarded share of the flag's first byte's cell whose history holds hart 0's entry at `t`
with the byte 1: `storeKnown` without `0 < t`.  Persistent. -/
def storeSeen (t : Nat) : IProp GF :=
  iprop(∃ H : Hist, flagAddr ↦ₕ□ H ∗ ⌜(⟨t, hartAgent primary, 1#8⟩ : HEnt) ∈ H⌝)

instance storeSeen_persistent (t : Nat) : Persistent (storeSeen (GF := GF) t) := by
  unfold storeSeen pointsTo; infer_instance

instance storeSeen_timeless (t : Nat) : Timeless (storeSeen (GF := GF) t) := by
  unfold storeSeen pointsTo; infer_instance

/-- With `0 < t`, it is the ambient era's knowledge of the store. -/
theorem storeKnown_of_seen {t : Nat} (ht : 0 < t) :
    storeSeen (GF := GF) t ⊢ storeKnown (MachGS.era (GF := GF)) t := by
  unfold storeSeen
  iintro ⟨%H, #Hp, %hH⟩
  iapply storeKnown_of_cell ht hH $$ Hp

/-- The first of a word's eight cells. -/
theorem histBytes8_head (pa : PAddr) (dq : DFrac) (Hs : Nat → Hist) :
    histBytes (GF := GF) pa 8 (fun _ => dq) Hs ⊢ pa ↦ₕ{dq} (Hs 0) := by
  iintro H
  icases histBytes_split_at (GF := GF) pa 1 7 dq Hs $$ H with ⟨H0, -⟩
  iapply histBytes_one_l $$ H0

/-- The stored flag's first byte holds hart 0's entry at the store's position, with the byte
1. -/
theorem mem_stored_hist (t : Nat) (Hold : Nat → Hist) :
    (⟨t, hartAgent primary, 1#8⟩ : HEnt) ∈
      WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold 0 := by
  unfold WordHist.hist
  simp only [List.map_cons, List.map_nil, List.singleton_append, List.mem_cons]
  left
  simp only [WEnt.proj]
  rfl

/-- **The store's position is positive**, in front of a hart's step: hart 0's authorship of `t`
is in the era's memory model, whose author log starts at 1. -/
theorem storeKnown_in_front {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} {t : Nat} :
    storeSeen (GF := GF) t ∗ authoredBy t (hartAgent flagPrimary) ∗
      (storeKnown (MachGS.era (GF := GF)) t -∗ wpHartIn i B cpu m) ⊢
      wpHartIn i B cpu m := by
  iintro ⟨#Hs, #Ha, Hwp⟩
  iapply (wpHartIn_eraFact (authoredBy (GF := GF) t (hartAgent flagPrimary)) (0 < t) (fun σ => by
    unfold eraInterp
    iintro ⟨⟨-, -, Hmm, -⟩, #Ha⟩
    ihave %h := memModel_authors _ σ [(t, hartAgent flagPrimary)] $$ [Hmm]
    · iframe Hmm
      simp only [Iris.Algebra.BigOpL.bigOpL_cons, Iris.Algebra.BigOpL.bigOpL_nil]
      iframe Ha
    ipureintro
    exact (h _ (List.mem_singleton_self _)).1))
  iframe Ha
  iintro %ht
  iapply Hwp
  iapply storeKnown_of_seen ht $$ Hs

end ambient

/-! ## The invariant -/

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)] [ToyHart]

/-- The namespace of the flag's invariant with its promise. -/
def flagPN : Namespace := ndot nroot "flagP"

/-- The flag's invariant is apart from the era's registry. -/
theorem flagPN_subset_diff_regN (g : Nat) :
    (↑flagPN : CoPset) ⊆ ⊤ \ ↑(eraSpec (GF := GF) g).regN := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : "flagP" ≠ "eraGroup") p
    ⟨hp, nclose_subseteq (ndot nroot "eraGroup") g p
      (nclose_subseteq (eraGroupN g) "reg" p h')⟩

/-- The stored flag in the invariant: half of each byte's cell, whose histories hold hart 0's
store of 1 at `t` above the boot image's zero. -/
def flagHalf (t : Nat) : IProp GF :=
  iprop(∃ Hold : Nat → Hist,
    histBytes flagAddr 8 (fun _ => DFrac.own (1 : Qp).half)
      (WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold) ∗
    ⌜tailOk 8 0 0 Hold⌝)

/-- **The body of the flag's invariant with its promise.**  Before the store: the flag's bytes
at the boot image's zero, the counter's other half, and the record of the primary's promise
`stores`, the obligation `k₁` under the node `p₁`.  After it: half of the stored bytes, the
record of the store's position `t`, the store's knowledge and hart 0's authorship of `t`. -/
def flagPBody (γ : GName) (k₁ : OblId) (p₁ : Parent) : IProp GF := iprop%
  (wordCell flagAddr 8 0 0 [] ∗ flagPrim γ ∗ promRec k₁ Tag.stores p₁) ∨
  (∃ t : Nat, flagHalf t ∗ flagRec γ t ∗ storeSeen t ∗ authoredBy t (hartAgent flagPrimary))

instance flagHalf_timeless (t : Nat) : Timeless (flagHalf (GF := GF) t) := by
  unfold flagHalf histBytes pointsTo; infer_instance

instance flagPBody_timeless (γ : GName) (k₁ : OblId) (p₁ : Parent) :
    Timeless (flagPBody (GF := GF) γ k₁ p₁) := by
  unfold flagPBody authoredBy authoredByAt; infer_instance

/-- **The flag's invariant with its promise**, and the layer of the promise. -/
def flagPInv (γ : GName) (k₁ : OblId) (p₁ : Parent) : IProp GF :=
  iprop(inv flagPN (flagPBody γ k₁ p₁) ∗ Wit.layer k₁ 0)

instance flagPInv_persistent (γ : GName) (k₁ : OblId) (p₁ : Parent) :
    Persistent (flagPInv (GF := GF) γ k₁ p₁) := by
  unfold flagPInv; infer_instance

/-- **The set-up**: the invariant from the flag's bytes as a power-on hands them and the record
of the primary's promise, with its layer.  The primary keeps its token. -/
theorem flagP_alloc (E : CoPset) (k₁ : OblId) (p₁ : Parent) :
    ([∗list] j ∈ List.range 8,
        (flagAddr + BitVec.ofNat 64 j) ↦ₕ [⟨0, 0, bootByte (flagAddr.toNat + j)⟩]) ∗
      promRec k₁ Tag.stores p₁ ∗ Wit.layer k₁ 0 ⊢
      |={E}=> ∃ γ : GName, flagPInv (GF := GF) γ k₁ p₁ ∗ flagPrim γ := by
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
  iintro ⟨Hb, Hown, #Hl⟩
  ihave Hw := hcell $$ Hb
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γ, Ha, -⟩
  icases (flagPrim_halves γ).1 $$ Ha with ⟨Hp1, Hp2⟩
  imod inv_alloc flagPN E (flagPBody γ k₁ p₁) $$ [Hw Hp1 Hown] with #Hinv
  · inext
    unfold flagPBody
    ileft
    iframe Hw Hp1 Hown
  imodintro
  iexists γ
  iframe Hp2
  unfold flagPInv
  iframe Hinv Hl

/-! ## The secondaries' load -/

/-- What a secondary's load of the flag at view `tvn` learns, if its caller knew `ot` of the
store: `flagSeen`, and on reading 1 the store's knowledge and hart 0's authorship of its
position. -/
def flagSeenP (γ : GName) (ot : Option Nat) (w : BitVec 64) (tvn : Nat) : IProp GF := iprop%
  ⌜w = 0 ∨ w = 1⌝ ∗ ⌜∀ t, ot = some t → t ≤ tvn → w = 1⌝ ∗
    (⌜w = 0⌝ ∨ ∃ t : Nat, flagRec γ t ∗ storeSeen t ∗ authoredBy t (hartAgent flagPrimary) ∗
      ⌜t ≤ tvn⌝)

/-- **The load's accessor**: a secondary's load of the flag, at a view at least `K`, opens the
invariant and learns `flagSeenP`. -/
theorem flagP_readAUv (γ : GName) (k₁ : OblId) (p₁ : Parent) (cpu : CPU)
    (hcpu : cpu ≠ flagPrimary) (K : Nat) (ot : Option Nat) :
    flagPInv (GF := GF) γ k₁ p₁ ∗ flagKnown γ ot ⊢
      readAUv cpu flagAddr 8 K [] (flagSeenP γ ot) := by
  have hh : hartAgent cpu ≠ hartAgent flagPrimary := fun h => hcpu (Fin.ext h)
  unfold flagPInv
  iintro ⟨⟨#Hinv, -⟩, #Hk⟩
  unfold readAUv
  isplitl []
  · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; iempintro
  imod (inv_acc (E := ⊤) (N := flagPN) (P := flagPBody γ k₁ p₁) CoPset.subseteq_top) $$ Hinv
    with ⟨Hbody, Hclose⟩
  unfold flagPBody
  icases Hbody with >(⟨Hw, Hp, Hown⟩ | ⟨%t, Hw, #Hs, #Hsn, #Ha⟩)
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
      imod Hclose $$ [Hw Hp Hown]
      · inext
        ileft
        iframe Hw Hp Hown
      imodintro
      have hw := flag_read_unstored Hold (hartAgent cpu) tvn w htail hrd
      unfold flagSeenP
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
        ihave %h := flagRec_agree γ t' t $$ [Hk Hs]
        · iframe Hk Hs
        ipureintro
        intro t'' h'
        cases h'
        exact h
    unfold flagHalf
    icases Hw with ⟨%Hold, Hb, %htail⟩
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    iexists (fun _ => DFrac.own (1 : Qp).half),
      WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold
    iframe Hb
    isplit
    · ipureintro; exact fun j hj => WordHist.hist_ne_nil _ Hold htail j hj
    inext
    iintro %w %tvn %hKt %hrd %hauth Hb
    imod Hmask
    imod Hclose $$ [Hb]
    · inext
      iright
      iexists t
      iframe Hs Hsn Ha
      iexists Hold
      iframe Hb
      ipureintro
      exact htail
    imodintro
    unfold flagSeenP
    rcases flag_read_stored Hold (hartAgent cpu) t tvn w htail hh hrd with ⟨hw, htv⟩ | ⟨hw, htv⟩
    · isplit
      · ipureintro; exact Or.inr hw
      isplit
      · ipureintro; intro _ _ _; exact hw
      · iright
        iexists t
        iframe Hs Hsn Ha
        ipureintro; exact htv
    · isplit
      · ipureintro; exact Or.inl hw
      isplit
      · ipureintro
        intro t' h' ht'
        have := hot t' h'
        omega
      · ileft; ipureintro; exact hw

/-! ## The passage -/

/-- The invariant carries the layer of the primary's promise, which names it with an obligation
witness. -/
theorem flagPInv_layers (γ : GName) (k₁ : OblId) (p₁ : Parent) :
    flagPInv (GF := GF) γ k₁ p₁ ⊢ Wit.layers {k₁} := by
  unfold flagPInv Wit.layers
  iintro ⟨-, #Hl⟩
  iapply BigSepS.bigSepS_singleton.mpr
  iexists 0
  iexact Hl

/-- **The passage**, in front of a hart's step: once the primary's promise `k₁` is discharged,
the invariant is in its second state, since a recorded promise is pending.  The registry is
opened to read it; if the era is over, the hart is dead. -/
theorem flagP_stored_of_discharged {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit}
    (γ : GName) (k₁ : OblId) (p₁ : Parent) :
    flagPInv (GF := GF) γ k₁ p₁ ∗ Obl.discharged k₁ ∗
      (∀ t : Nat, flagRec γ t -∗ storeSeen t -∗ authoredBy t (hartAgent flagPrimary) -∗
        wpHartIn i B cpu m) ⊢
      wpHartIn i B cpu m := by
  unfold flagPInv
  iintro ⟨⟨#Hinv, -⟩, #Hd, Hwp⟩
  iapply wpHartIn_registry
  iintro %tags Ho HL Hb
  imod (inv_acc (E := ⊤ \ ↑(eraSpec (GF := GF) (genId (GF := GF))).regN) (N := flagPN)
    (P := flagPBody γ k₁ p₁) (flagPN_subset_diff_regN _)) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold flagPBody
  icases Hbody with >(⟨-, -, Hown⟩ | ⟨%t, Hw, #Hs, #Hsn, #Ha⟩)
  · iexfalso
    iapply CrashRegistry.own_discharged_false $$ Ho Hown Hd
  · imod Hclose $$ [Hw]
    · inext
      iright
      iexists t
      iframe Hw Hs Hsn Ha
    imodintro
    iexists tags, B
    iframe Ho HL Hb
    iapply Hwp $$ %t Hs Hsn Ha

/-! ## The primary's discharge -/

/-- **The primary discharges `stores`** in front of a step, once it knows the store's position
is positive (`storeKnown_in_front`): with its records of the promise `k₁` under the node `p₁`
with the children `K`, and the store's knowledge, which guarantees the goal and keeps the link
(`toyLink_delete_stores`).  Its bill is cleaned of `k₁`. -/
theorem stores_discharge {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} (k₁ : OblId)
    (p₁ : Parent) (K : OblIds) (t : Nat) :
    promRec (GF := GF) k₁ Tag.stores p₁ ∗ promKids (.obl k₁) ∅ ∗ promKids p₁ K ∗
      promPers k₁ Tag.stores ∗ storeKnown (MachGS.era (GF := GF)) t ∗
      (promKids p₁ (K.erase k₁) -∗ Obl.discharged k₁ -∗ wpHartIn i (B.erase k₁) cpu m) ⊢
      wpHartIn i B cpu m := by
  iintro ⟨Hown, Hkk, Hk, #HP, #Hsk, Hwp⟩
  iapply wpHartIn_cert
  iintro #Hcert
  icases genCert_parts $$ Hcert with ⟨#Hborn, #Hstart, #Hreg⟩
  ihave #H0 : genCertAt0 (genId (GF := GF)) (MachGS.era (GF := GF)) $$ []
  · unfold genCertAt0
    iframe Hborn Hstart Hreg
  iapply (wpHartIn_discharge (k := k₁) (t := Tag.stores) (p := p₁) (K := K)
    (iprop(storeKnown (MachGS.era (GF := GF)) t ∗ genCertAt0 (genId (GF := GF))
      (MachGS.era (GF := GF)) ∗ emp))
    (by rw [eraSpec_goal_toy]; exact guar_storeKnown _ _ t _)
    (fun tags hk => by
      rw [eraSpec_link_toy, eraSpec_link_toy]
      iintro ⟨⟨#Hsk, #Hc, -⟩, HL⟩
      unfold genCertAt0
      icases Hc with ⟨#Hb, #Hs, #Hr⟩
      isplitl []
      · iframe Hsk Hb Hs Hr
      iapply toyLink_delete_stores hk $$ [Hr Hsk HL]
      iframe Hr Hsk HL))
  iframe Hown Hkk Hk HP Hsk H0
  iintro Hk - Hd
  iapply Hwp $$ Hk Hd

/-! ## The primary's store -/

/-- What the primary's store hands it: the record of the store's position, the store's knowledge,
hart 0's authorship of the position, and the record of its promise, taken out of the
invariant. -/
def storedOut (γ : GName) (k₁ : OblId) (p₁ : Parent) : IProp GF :=
  iprop(∃ t : Nat, flagRec γ t ∗ storeSeen t ∗ authoredBy t (hartAgent flagPrimary) ∗
    promRec k₁ Tag.stores p₁)

/-- **The store's accessor**: the primary's store of 1 opens the invariant, moves it to its
second state, where it keeps half of each byte's cell and discards half of the first, and takes
the record of the promise out. -/
theorem flagP_writeAU (γ : GName) (k₁ : OblId) (p₁ : Parent) :
    flagPInv (GF := GF) γ k₁ p₁ ∗ flagPrim γ ⊢
      writeAU flagPrimary flagAddr 8 flagSet (storedOut γ k₁ p₁) := by
  unfold flagPInv
  iintro ⟨⟨#Hinv, -⟩, Hprim⟩
  unfold writeAU
  imod (inv_acc (E := ⊤) (N := flagPN) (P := flagPBody γ k₁ p₁) CoPset.subseteq_top) $$ Hinv
    with ⟨Hbody, Hclose⟩
  unfold flagPBody
  icases Hbody with >(⟨Hw, Hp, Hown⟩ | ⟨%t, Hw, #Hs, #Hsn, #Ha⟩)
  · icases wordCell_cases _ 8 0 0 [] $$ Hw with ⟨%Hold, Hb, %htail⟩
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    iexists WordHist.hist ([] : WordHist 8) Hold
    iframe Hb
    inext
    iintro %t Hb #Hau #Htop
    rw [WordHist.hist_push]
    imod Hmask
    icases histBytes_split_half flagAddr 8 _ $$ Hb with ⟨Hb1, Hb2⟩
    ihave H0 := histBytes8_head flagAddr _ _ $$ Hb2
    imod (wand_entails (pointsTo_persist (l := flagAddr) (dq := DFrac.own (1 : Qp).half)
      (v := WordHist.hist ([⟨t, hartAgent flagPrimary, flagSet⟩] : WordHist 8) Hold 0))) $$ H0
      with #H0
    ihave #Hsn : storeSeen (GF := GF) t $$ []
    · unfold storeSeen
      iexists _
      iframe H0
      ipureintro
      exact mem_stored_hist t Hold
    imod flagPrim_arm γ t $$ [Hprim Hp] with #Hs
    · iframe Hprim Hp Htop
    imod Hclose $$ [Hb1]
    · inext
      iright
      iexists t
      iframe Hs Hsn Hau
      unfold flagHalf
      iexists Hold
      iframe Hb1
      ipureintro
      exact htail
    imodintro
    unfold storedOut
    iexists t
    iframe Hs Hsn Hau Hown
  · iexfalso
    iapply flagPrim_stored γ t $$ [Hprim Hs]
    iframe Hprim Hs

end toy

end MachToy
