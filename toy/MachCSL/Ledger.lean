import MachCSL.Lang
import MachCSL.Liveness.Idx
import Lantana.ProgramLogic.OblForestRules
import Iris.Instances.Lib.GhostMap

/-! # The ledger: each thread's bill, with fuel at the rank of its program

A thread's *bill* is the set of obligations it pays one unit of fuel for at each of its steps
(`thCarriers j B`).  The *ledger* is the part of MachCSL's state interpretation that holds each
thread's bill and fuel for it.  This file builds it on Lantana, after Lantana's ToyMach
(`Lantana/ToyMach/Resources.lean`, `docs/toymach.md` §3.1 and §6).

The orders.  A hart runs a Sail term and a device thread runs a device program.  `SailBelow m' m`
says that `m'` is what is left of `m` once its head node is answered: an event or a finite
choice.  `DevBelow m' m` says the same of a device program and its primitive.  Both orders are
well-founded and irreflexive.  A Sail term is in `Type`, so Lantana embeds the order as fuel: a
thread holds fuel at the rank of its term, `⟪SailBelow.wellFounded, m⟫`.

The kinds of step.  A hart's step answers an event or a choice and lands below.  Otherwise it
restarts the cycle at `pure ()`, or it retries a blocked event in place
(`SailBelow.of_hartStep`).  A device thread's step answers a primitive and lands below.
Otherwise the root restarts the device's body, a finished task loops on itself, or the thread
retries a blocked primitive in place (`DevBelow.of_devStep`).  The entry's fuel pays a step that
lands below (`hartRank_below`, `ledgerEntry_dev_below`).  A large unit of each obligation of the
bill pays any step, and also sets the entry at the rank of the next program (`hartLarge` for a
hart, `hartRank_large`; `ℵ` for a device thread, `ledgerEntry_dev_large`).  A hart's blocked
retry is paid by its entry's fairness part (task M2b, below).

The records.  A thread must know its bill to pay for it.  A ghost map from thread ids to bills
records each bill in two halves (`billIs j B`): the ledger holds one, the thread's weakest
precondition the other.  The class `LedgerGpreS` is the map's camera, and `LedgerGS` adds its
ghost name.

The entry of a thread (`ledgerEntry j e B`).  A hart or a device thread at the program `m` holds
its bill `thCarriers j B` and fuel of each obligation of `B` at the rank of `m`.  A hart's rank is
scaled by `hartUnit`, and its entry holds the count of its progress assumption `hart j`, a reserve
and a fairness witness of `hart j` with its package (`hartFair`, task M2b), so that a thread's
weakest precondition holds the counts of `thOwns j`, all it owns but `hart j`.  The power thread
holds the empty bill and the other half of its own record, so that no thread holds one.

The ledger of a pool (`ledger tp`).  It holds the records' authority, with no record past the
pool's length; for every thread of the pool, half of its record and its entry; and the counts
of the assumptions owned by threads not yet forked, at zero.  A fork takes the new threads'
counts from those, the count of `hart j` to the entry and the others to the thread, and gets a
record at the empty bill for each (`ledger_append`).  Nothing here
depends on the shape of the pool.

The model updates that change a bill (making an obligation under a thread, erasing a discharged
one) need the state interpretation and come later. -/

noncomputable section

namespace MachCSL

open Iris Iris.BI Iris.ProofMode
open Lantana
open scoped Lantana.Measure
open Sail Sail.ArchSem LeanRV64D

/-! ## The order on Sail terms -/

/-- `m'` is what is left of the Sail term `m` once its head node is answered: an event answered
with `v`, or a finite choice answered with `v`. -/
inductive SailBelow {α : Type} : SailM α → SailM α → Prop where
  | event (o : InstructionEffect) (k : InstructionEffect.ret o → SailM α)
      (v : InstructionEffect.ret o) : SailBelow (k v) (.impure (.inl (.ok o)) k)
  | choice (n : Nat) (k : Fin n → SailM α) (v : Fin n) :
      SailBelow (k v) (.impure (.inr n) k)

namespace SailBelow

variable {α : Type}

/-- Every Sail term is accessible from below. -/
theorem acc (m : SailM α) : Acc SailBelow m := by
  induction m with
  | pure _ => exact ⟨_, fun _ h => nomatch h⟩
  | impure _ _ ih => exact ⟨_, fun _ h => by cases h <;> exact ih _⟩

/-- The order on Sail terms is well-founded. -/
theorem wellFounded : WellFounded (SailBelow (α := α)) := ⟨acc⟩

/-- No Sail term is below itself. -/
theorem irrefl {m : SailM α} : ¬ SailBelow m m := by
  intro h
  induction acc m with
  | intro x _ ih => exact ih x h h

theorem ne {m m' : SailM α} (h : SailBelow m' m) : m' ≠ m :=
  fun he => irrefl (he ▸ h)

/-- Nothing is below `pure a`. -/
theorem not_below_pure {m : SailM α} {a : α} : ¬ SailBelow m (.pure a) := nofun

/-- A hart's step answers an event or a choice and lands below; or it restarts the cycle at
`pure ()`; or it retries a blocked event in place. -/
theorem of_hartStep {cpu : CPU} {m m' : SailM Unit} {σ σ' : MState}
    (hs : hartStep cpu m σ m' σ') :
    SailBelow m' m ∨ (m = .pure () ∧ ∃ tick ew, m' = riscvStep tick ew) ∨
      ∃ o k, m = .impure (.inl (.ok o)) k ∧ blockedStep cpu o σ σ' ∧ m' = m := by
  match m, hs with
  | .pure (), ⟨tick, ew, hm, _⟩ => exact .inr (.inl ⟨rfl, tick, ew, hm⟩)
  | .impure (.inl (.error _)) _, hs => exact hs.elim
  | .impure (.inl (.ok o)) k, .inl ⟨v, hm, _⟩ => exact .inl (hm ▸ .event o k v)
  | .impure (.inl (.ok o)) k, .inr ⟨hb, hm⟩ => exact .inr (.inr ⟨o, k, rfl, hb, hm⟩)
  | .impure (.inr n) k, ⟨v, hm, _⟩ => exact .inl (hm ▸ .choice n k v)

end SailBelow

/-! ## The order on device programs -/

/-- `m'` is what is left of the device program `m` once its primitive is answered with `v`. -/
inductive DevBelow {S T α : Type} : DevM S T α → DevM S T α → Prop where
  | op (o : DevOp S T) (k : o.ret → DevM S T α) (v : o.ret) : DevBelow (k v) (.op o k)

namespace DevBelow

variable {S T α : Type}

/-- Every device program is accessible from below. -/
theorem acc (m : DevM S T α) : Acc DevBelow m := by
  induction m with
  | pure _ => exact ⟨_, fun _ h => nomatch h⟩
  | op _ _ ih => exact ⟨_, fun _ h => by cases h; exact ih _⟩

/-- The order on device programs is well-founded. -/
theorem wellFounded : WellFounded (DevBelow (S := S) (T := T) (α := α)) := ⟨acc⟩

/-- No device program is below itself. -/
theorem irrefl {m : DevM S T α} : ¬ DevBelow m m := by
  intro h
  induction acc m with
  | intro x _ ih => exact ih x h h

theorem ne {m m' : DevM S T α} (h : DevBelow m' m) : m' ≠ m :=
  fun he => irrefl (he ▸ h)

/-- Nothing is below `pure a`. -/
theorem not_below_pure {m : DevM S T α} {a : α} : ¬ DevBelow m (.pure a) := nofun

/-- A device thread's step answers a primitive and lands below; or, at `pure ()`, the root
restarts the device's body and a forked task loops on itself; or it retries a blocked primitive
in place. -/
theorem of_devStep {gen : Nat} {d : DevId} {tid : TaskId} {m m' : DevProg d} {σ σ' : MState}
    {obs : List Obs} {efs : List Expr} (hs : devStep gen d tid m σ obs m' σ' efs) :
    DevBelow m' m ∨ (m = .pure () ∧ tid = rootTask ∧ m' = (devSig d).body) ∨
      (m = .pure () ∧ tid ≠ rootTask ∧ m' = .pure ()) ∨
      ∃ o k, m = .op o k ∧ devBlocked d o σ ∧ m' = m := by
  match m, hs with
  | .pure (), ⟨_, _, .inl ⟨ht, hm, _⟩⟩ => exact .inr (.inl ⟨rfl, ht, hm⟩)
  | .pure (), ⟨_, _, .inr ⟨ht, hm, _⟩⟩ => exact .inr (.inr (.inl ⟨rfl, ht, hm⟩))
  | .op o k, .inl ⟨v, hm, _⟩ => exact .inl (hm ▸ .op o k v)
  | .op o k, .inr ⟨hb, hm, _⟩ => exact .inr (.inr (.inr ⟨o, k, rfl, hb, hm⟩))

end DevBelow

/-! ## The records of the bills -/

/-- A thread's bill as the ghost state records it. -/
structure BillRecord where
  /-- The obligations of the bill. -/
  ids : OblIds

/-- The camera of the records of the bills. -/
class LedgerGpreS (GF : BundledGFunctors) where
  [billsG : GhostMapG GF ThreadId BillRecord ThreadMap]

attribute [reducible, instance] LedgerGpreS.billsG

/-- The camera of the records of the bills, with its name. -/
class LedgerGS (GF : BundledGFunctors) extends LedgerGpreS GF where
  /-- The name of the records of the threads' bills. -/
  billsName : GName

section Bills

variable {GF : BundledGFunctors} [LedgerGS GF]

/-- Half of the record of thread `j`'s bill: its obligations are `B`.  The ledger holds one half
and the thread's weakest precondition the other. -/
def billIs (j : ThreadId) (B : OblIds) : IProp GF :=
  ghost_map_elem (LedgerGS.billsName GF) (.own (1 : Qp).half) j (⟨B⟩ : BillRecord)

/-- The records of the threads' bills, authoritative. -/
def billsAuth (M : ThreadMap BillRecord) : IProp GF :=
  ghost_map_auth (LedgerGS.billsName GF) (.own 1) M

/-- The whole record of a thread's bill is two halves. -/
private theorem billIs_halves (j : ThreadId) (B : OblIds) :
    ghost_map_elem (LedgerGS.billsName GF) (.own 1) j (⟨B⟩ : BillRecord) ⊣⊢@{IProp GF}
      billIs j B ∗ billIs j B := by
  unfold billIs
  have h := Fractional.fractional (PROP := IProp GF)
    (Φ := fun q : Qp => ghost_map_elem (LedgerGS.billsName GF) (.own q) j (⟨B⟩ : BillRecord))
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- Two halves of a thread's record agree. -/
theorem billIs_agree (j : ThreadId) (B₁ B₂ : OblIds) :
    billIs (GF := GF) j B₁ ⊢ billIs j B₂ -∗ ⌜B₁ = B₂⌝ := by
  unfold billIs
  iintro H₁ H₂
  ihave %h := ghost_map_elem_agree (LedgerGS.billsName GF) j _ _ (⟨B₁⟩ : BillRecord) ⟨B₂⟩ $$
    [H₁ H₂]
  · iframe H₁ H₂
  ipureintro
  exact congrArg BillRecord.ids h

/-- The two halves of a thread's record, with the authority, update together. -/
theorem billIs_update (M : ThreadMap BillRecord) (j : ThreadId) (B₁ B₂ B : OblIds) :
    billsAuth (GF := GF) M ⊢ billIs j B₁ -∗ billIs j B₂ ==∗
      billsAuth (Iris.Std.PartialMap.insert M j ⟨B⟩) ∗ billIs j B ∗ billIs j B := by
  iintro Ha H₁ H₂
  ihave %h := billIs_agree _ _ _ $$ H₁ H₂
  subst h
  ihave H := (billIs_halves j B₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billsAuth
  imod ghost_map_update (⟨B⟩ : BillRecord) $$ Ha H with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j B).1 $$ H

/-- A new record, in halves, for a thread that has none. -/
theorem billIs_alloc (M : ThreadMap BillRecord) (j : ThreadId) (B : OblIds)
    (h : Iris.Std.PartialMap.get? M j = none) :
    billsAuth (GF := GF) M ⊢ |==>
      (billsAuth (Iris.Std.PartialMap.insert M j ⟨B⟩) ∗ billIs j B ∗ billIs j B) := by
  iintro Ha
  unfold billsAuth
  imod ghost_map_insert j (⟨B⟩ : BillRecord) h $$ Ha with ⟨Ha, H⟩
  imodintro
  iframe Ha
  iapply (billIs_halves j B).1 $$ H

/-- No thread holds a half of a record beside its whole. -/
theorem billIs_three (j : ThreadId) (B₁ B₂ : OblIds) :
    billIs (GF := GF) j B₁ ⊢ billIs j B₁ -∗ billIs j B₂ -∗ False := by
  iintro H₁ H₂ H₃
  ihave H := (billIs_halves j B₁).2 $$ [H₁ H₂]
  · iframe H₁ H₂
  unfold billIs
  ihave %h := ghost_map_elem_ne (LedgerGS.billsName GF) j j _ _ _ $$ H H₃
  exact absurd rfl h

end Bills

/-- The camera of the records with a name. -/
abbrev LedgerGS.ofName {GF : BundledGFunctors} [LedgerGpreS GF] (γ : GName) : LedgerGS GF where
  toLedgerGpreS := inferInstance
  billsName := γ

/-- The records of the bills, from nothing: a new name, with no record yet. -/
theorem ledgerGS_alloc {GF : BundledGFunctors} [LedgerGpreS GF] :
    ⊢@{IProp GF} |==> ∃ _ : LedgerGS GF, billsAuth ∅ := by
  imod ghost_map_alloc_empty (GF := GF) (K := ThreadId) (V := BillRecord) (H := ThreadMap)
    with ⟨%γ, H⟩
  imodintro
  letI : LedgerGS GF := LedgerGS.ofName γ
  iexists inferInstance
  unfold billsAuth
  iexact H

/-! ## The fairness part of a hart's entry (task M2b)

A hart's blocked retry keeps its Sail term, so its rank pays nothing for it.  It is an attempt of
the hart's progress assumption `hart j` that the machine refuses (`MachCSL.blockedStep_drop`), so
a fairness witness of `hart j` at its count gets a credit for it.  A hart's entry holds the count
of `hart j`; a reserve of one unit of each obligation of the bill, which pays a retry before the
retry's credit arrives; and either a witness of `hart j` at the count with a package that refills
the reserve at each credit (`hartWit`, `hartPackage_refill`), or the fuel of the next package.  A
grant of `hart j` raises the count and leaves the witness behind.  So a step that lands below
leaves the fuel of the next package, which the rank, scaled by `hartUnit`, frees
(`hartRank_below`), and the base lemma allocates the next witness in front of each step
(`hartFair_refresh`). -/

section HartFair

variable {GF : BundledGFunctors} [ModelGS Fairness.Idx GF]

/-- The assumptions whose counts a thread's weakest precondition holds: those the thread owns, but
its own progress assumption `hart i`, whose count a hart's entry in the ledger holds. -/
abbrev thOwns (i : ThreadId) : Fairness.Idx → Prop := fun f => f.owner = i ∧ f ≠ .hart i

/-- What a hart's step that lands below frees, of each obligation of the bill: one unit that pays
the step, and the fuel of the next package (one unit per credit). -/
abbrev hartUnit : Measure := 1 + 1 * ▽

/-- What a hart's step that does not land below costs, of each obligation of the bill: the rank of
any Sail term, scaled by `hartUnit`, and a `hartUnit`. -/
abbrev hartLarge : Measure := hartUnit * ℵ + hartUnit

open Iris.Std in
/-- The package `P` releases one unit of each obligation of `B` per credit, at some layer. -/
def covers (P : OblMap (Layer × Measure)) (B : OblIds) : Prop :=
  ∀ k ∈ B, ∃ ℓ, PartialMap.get? P k = some (ℓ, 1)

/-- A fairness witness of `hart j` at the count `e`, with a package that releases one unit of each
obligation of `B` per credit. -/
def hartWit (j : ThreadId) (e : Nat) (B : OblIds) : IProp GF :=
  iprop(∃ (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure)),
    Fair.wit kw (.hart j) e ∗ Fair.fuels kw α P ∗ ⌜covers P B⌝)

/-- The fairness part of hart `j`'s entry at the bill `B`: the count `e` of `hart j`, a reserve of
one unit of each obligation of `B`, and a witness of `hart j` at `e` with its package, or the fuel
of the next package. -/
def hartFair (j : ThreadId) (B : OblIds) : IProp GF :=
  iprop(∃ e : Nat, Fair.count (.hart j) e ∗ Obl.fuels B 1 ∗
    (hartWit j e B ∨ Obl.fuels B (1 * ▽)))

/-- The fairness part with a witness at the count, as it is in front of a step. -/
def hartFresh (j : ThreadId) (B : OblIds) : IProp GF :=
  iprop(∃ e : Nat, Fair.count (.hart j) e ∗ Obl.fuels B 1 ∗ hartWit j e B)

theorem hartFresh_fair (j : ThreadId) (B : OblIds) : hartFresh (GF := GF) j B ⊢ hartFair j B := by
  unfold hartFresh hartFair
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc Hr
  ileft
  iexact Hw

open Iris.Std in
/-- A package with `k` added covers a set whose members are `k` or members of `B`. -/
theorem covers_insert {P : OblMap (Layer × Measure)} {B S : OblIds} (h : covers P B) (k : OblId)
    (ℓ : Layer) (hS : ∀ k', k' ∈ S → k' = k ∨ k' ∈ B) : covers (P.insert k (ℓ, 1)) S := by
  intro k' hk'
  rw [OblMap.insert_eq, LawfulPartialMap.get?_insert]
  by_cases hkk : k = k'
  · exact ⟨ℓ, by simp only [hkk, ↓reduceIte]⟩
  · simp only [hkk, ↓reduceIte]
    rcases hS k' hk' with h' | h'
    · exact absurd h'.symm hkk
    · exact h k' h'

/-- The members of `B.insert k`. -/
theorem mem_oblIds_insert {B : OblIds} {k k' : OblId} (h : k' ∈ B.insert k) : k' = k ∨ k' ∈ B := by
  rcases Std.ExtTreeSet.mem_insert.1 h with h' | h'
  · exact Or.inl ((Std.LawfulEqCmp.compare_eq_iff_eq).1 h').symm
  · exact Or.inr h'

theorem covers_subset {P : OblMap (Layer × Measure)} {B B' : OblIds} (h : covers P B)
    (hB : ∀ k, k ∈ B' → k ∈ B) : covers P B' :=
  fun k hk => h k (hB k hk)

/-- The fuel of the next package fills a witness's package. -/
theorem hartPackage_fill (kw : FairWitId) (α : Fuel) (B : OblIds) :
    ∀ P : OblMap (Layer × Measure), Fair.fuels (GF := GF) kw α P ⊢ Obl.fuels B (1 * ▽) ==∗
      ∃ P', Fair.fuels kw α P' ∗ ⌜covers P' B⌝ := by
  induction B using Iris.Std.FiniteSet.set_ind with
  | hemp =>
    intro P
    iintro HF -
    imodintro
    iexists P
    iframe HF
    ipureintro
    intro k hk
    exact absurd hk Iris.Std.LawfulSet.mem_empty
  | hadd k B hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P
    iintro HF Hf
    icases (BigSepS.bigSepS_insert hk).1 $$ Hf with ⟨⟨%ℓ, Hk⟩, Hf⟩
    imod ih P $$ HF Hf with ⟨%P', HF, %hP'⟩
    imod Fair.fuels_add kw α P' k ℓ 1 $$ HF Hk with HF
    imodintro
    iexists _
    iframe HF
    ipureintro
    exact covers_insert hP' k ℓ fun k' hk' => Iris.Std.LawfulSet.mem_insert.1 hk'

open Iris.Std in
/-- A package that covers `B` releases a unit of each obligation of `B`. -/
theorem hartPackage_release (B : OblIds) :
    ∀ P : OblMap (Layer × Measure), covers P B →
      ([∗map] g ↦ lm ∈ P, Obl.fuel (GF := GF) g lm.1 lm.2) ⊢ Obl.fuels B 1 := by
  induction B using FiniteSet.set_ind with
  | hemp =>
    intro P _
    iintro -
    iapply Obl.fuels_empty
  | hadd k B hk ih =>
    unfold Obl.fuels at ih ⊢
    intro P hP
    obtain ⟨ℓ, hl⟩ := hP k (LawfulSet.mem_insert.2 (Or.inl rfl))
    have hP' : covers (PartialMap.delete P k) B := fun k' hk' => by
      obtain ⟨ℓ', h'⟩ := hP k' (LawfulSet.mem_insert.2 (Or.inr hk'))
      refine ⟨ℓ', ?_⟩
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      rw [LawfulPartialMap.get?_delete]
      simp only [hne, ↓reduceIte]
      exact h'
    iintro HP
    icases (BigSepM.bigSepM_delete hl).1 $$ HP with ⟨Hk, HP⟩
    ihave HB := ih _ hP' $$ HP
    iapply (BigSepS.bigSepS_insert hk).2
    iframe HB
    iexists ℓ
    iexact Hk

/-- **A blocked retry's payment comes back**: a credit of the witness releases its package, which
refills the reserve; the witness's bound goes down. -/
theorem hartPackage_refill (kw : FairWitId) (α : Fuel) (P : OblMap (Layer × Measure))
    (B : OblIds) (hP : covers P B) :
    Fair.fuels (GF := GF) kw α P ⊢ Fair.cred kw 1 ==∗ ∃ α₀ : Fuel, Fair.fuels kw α₀ P ∗
      Obl.fuels B 1 := by
  iintro HF Hc
  imod Fair.fuels_decr kw α P $$ HF Hc with ⟨%α₀, -, HF, HP⟩
  imodintro
  iexists α₀
  iframe HF
  iapply hartPackage_release B P hP $$ HP

/-- **The refresh**, a base model update in front of a hart's step: the fairness part gets a
witness of `hart j` at its count, whose package the fuel of the next package fills. -/
theorem hartFair_refresh (n : Nat) (j : ThreadId) (B : OblIds) :
    hartFair (GF := GF) j B ⊢ |=[n]=>m |==> hartFresh j B := by
  unfold hartFair hartFresh
  iintro ⟨%e, Hc, Hr, (Hw | Hf)⟩
  · iapply mupdBase_intro
    imodintro
    iexists e
    iframe Hc Hr Hw
  · ihave #Hg := Fair.count_granted (.hart j) e $$ Hc
    imod Fair.wit_alloc_mupdBase n (.hart j) e $$ Hg with ⟨%kw, %e', %he, #Hw⟩
    icases Fair.wit_count_le kw (.hart j) e' e $$ [$Hw $Hc] with %hle
    obtain rfl : e = e' := Nat.le_antisymm he hle
    iapply mupdBase_intro
    icases Fair.fuels_init kw (.hart j) e $$ Hw with ⟨%α, HF⟩
    imod hartPackage_fill kw α B ∅ $$ HF Hf with ⟨%P, HF, %hP⟩
    imodintro
    iexists e
    iframe Hc Hr
    unfold hartWit
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact hP

/-- A hart's step down its Sail term frees, of each obligation of its bill, a unit that pays the
step and the fuel of the next package. -/
theorem hartRank_below (B : OblIds) {m m' : SailM Unit} (hb : SailBelow m' m) :
    Obl.fuels (GF := GF) B (hartUnit * ⟪SailBelow.wellFounded, m⟫) ⊢
      |==> (Obl.fuels B (hartUnit * ⟪SailBelow.wellFounded, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  imod Obl.fuel_mul k ℓ hartUnit (Measure.rep_embed_lt ℓ SailBelow.wellFounded hb) $$ H
    with ⟨H, H₁⟩
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ H₁ with ⟨H₁, H₂⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  isplitl [H₁]
  · iexists ℓ
    iexact H₁
  · iexists ℓ
    iexact H₂

/-- `ℵ` is below `hartUnit * ℵ`. -/
theorem rep_large_le_unit (ℓ : Layer) :
    Measure.rep ℓ ℵ ≤ Measure.rep ℓ (hartUnit * ℵ) := by
  rw [Measure.rep_mul, Measure.rep_add, Measure.rep_ofNat]
  have h := Ordinals.Ordinal.jmul_le_jmul (Ordinals.Ordinal.le_self_nadd (1 : Fuel)
    (Measure.rep ℓ (1 * ▽))) (Ordinals.Ordinal.le_refl (Measure.rep ℓ ℵ))
  rwa [Ordinals.Ordinal.one_jmul] at h

/-- A hart's step to any term is paid by `hartLarge` of each obligation of its bill: the rank of
the new term, a unit that pays the step, and the fuel of the next package. -/
theorem hartRank_large (B : OblIds) (m' : SailM Unit) :
    Obl.fuels (GF := GF) B hartLarge ⊢
      |==> (Obl.fuels B (hartUnit * ⟪SailBelow.wellFounded, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽)) := by
  unfold Obl.fuels
  refine (BigSepS.bigSepS_mono_of_forall fun k => ?_).trans
    ((BigSepS.bigSepS_bupd _ _).trans
      (BIUpdate.mono (BigSepS.bigSepS_sep.1.trans (sep_mono_right BigSepS.bigSepS_sep.1))))
  iintro ⟨%ℓ, H⟩
  icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ H with ⟨H, H₁⟩
  imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪SailBelow.wellFounded, m'⟫) (by
    rw [Measure.rep_mul, Measure.rep_mul]
    exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
      (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt ℓ SailBelow.wellFounded m'))) $$ H with H
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ H₁ with ⟨H₁, H₂⟩
  imodintro
  isplitl [H]
  · iexists ℓ
    iexact H
  isplitl [H₁]
  · iexists ℓ
    iexact H₁
  · iexists ℓ
    iexact H₂

/-- A new obligation's `hartLarge` joins the fairness part: a unit to the reserve, and the fuel of
one unit per credit to the package, or to the fuel of the next one. -/
theorem hartFair_insert (j : ThreadId) (B : OblIds) (k : OblId) (ℓ : Layer) :
    hartFair (GF := GF) j B ⊢ Obl.fuel k ℓ hartUnit ==∗ hartFair j (B.insert k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩ Hk
  icases (Obl.fuel_add k ℓ 1 (1 * ▽)).1 $$ Hk with ⟨H₁, H₂⟩
  ihave Hr := Obl.fuels_insert B k ℓ 1 $$ H₁ Hr
  icases Hw with (⟨%kw, %α, %P, #Hw, HF, %hP⟩ | Hf)
  · imod Fair.fuels_add kw α P k ℓ 1 $$ HF H₂ with HF
    imodintro
    iexists e
    iframe Hc Hr
    ileft
    iexists kw, α, _
    iframe Hw HF
    ipureintro
    exact covers_insert hP k ℓ fun k' hk' => mem_oblIds_insert hk'
  · imodintro
    iexists e
    iframe Hc Hr
    iright
    iapply Obl.fuels_insert B k ℓ _ $$ H₂ Hf

/-- An obligation leaves the fairness part. -/
theorem hartFair_erase (j : ThreadId) (B : OblIds) (k : OblId) :
    hartFair (GF := GF) j B ⊢ hartFair j (B.erase k) := by
  unfold hartFair hartWit
  iintro ⟨%e, Hc, Hr, Hw⟩
  iexists e
  iframe Hc
  isplitl [Hr]
  · iapply Obl.fuels_erase $$ Hr
  icases Hw with (⟨%kw, %α, %P, #Hw, HF, %hP⟩ | Hf)
  · ileft
    iexists kw, α, P
    iframe Hw HF
    ipureintro
    exact covers_subset hP fun k' hk' => (Std.ExtTreeSet.mem_erase.mp hk').2
  · iright
    iapply Obl.fuels_erase $$ Hf

/-- The fairness part at the empty bill, from the count. -/
theorem hartFair_empty (j : ThreadId) (e : Nat) :
    Fair.count (GF := GF) (.hart j) e ⊢ hartFair j ∅ := by
  unfold hartFair
  iintro Hc
  iexists e
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  iright
  iapply Obl.fuels_empty

/-- A hart's step hands in the counts of every assumption it owns: those of its weakest
precondition, and the count of `hart i` from its entry. -/
theorem countsOn_merge_hart (i : ThreadId) (c : Fairness.Idx → Nat) (e : Nat) :
    Fair.count (GF := GF) (.hart i) e ∗ Fair.countsOn (thOwns i) c ⊢
      Fair.countsOn (fun f : Fairness.Idx => f.owner = i)
        (fun f => if f = .hart i then e else c f) :=
  Fair.countsOn_insert (S := fun f : Fairness.Idx => f.owner = i) rfl (by simp)
    (fun g hg => by simp [hg])

/-- After the step, the counts come back apart, with the grants `d` of the step added. -/
theorem countsOn_split_hart (i : ThreadId) (c d : Fairness.Idx → Nat) (e : Nat) :
    Fair.countsOn (GF := GF) (fun f : Fairness.Idx => f.owner = i)
        (fun f => (if f = .hart i then e else c f) + d f) ⊢
      Fair.count (.hart i) (e + d (.hart i)) ∗ Fair.countsOn (thOwns i) (fun f => c f + d f) := by
  refine (Fair.countsOn_take (S := fun f : Fairness.Idx => f.owner = i) (f := .hart i) rfl).1.trans
    (sep_mono (BiEntails.of_eq (by simp)).1 (Fair.countsOn_congr (fun _ => Iff.rfl) ?_).1)
  intro g hg
  simp [hg.2]

/-- A step that grants `hart i` nothing leaves its count. -/
theorem count_grants_zero {i : ThreadId} {e : Nat} {d : Fairness.Idx → Nat} (h : d (.hart i) = 0) :
    Fair.count (GF := GF) (.hart i) (e + d (.hart i)) ⊢ Fair.count (.hart i) e := by
  rw [h, Nat.add_zero]

/-- The count out of the fairness part. -/
theorem hartFair_count (j : ThreadId) (B : OblIds) :
    hartFair (GF := GF) j B ⊢ ∃ e, Fair.count (.hart j) e := by
  unfold hartFair
  iintro ⟨%e, Hc, -, -⟩
  iexists e
  iexact Hc

end HartFair

/-! ## The entry of a thread -/

section LedgerEntry

variable {GF : BundledGFunctors} [ModelGS Fairness.Idx GF] [LedgerGS GF]

/-- The entry of thread `j`, running `e`, in the ledger, at the bill `B`.  A hart or a device
thread at the program `m` holds the bill and fuel of each obligation of the bill at the rank of
`m`; a hart's rank is scaled by `hartUnit`, and its entry holds the fairness part `hartFair`
besides (task M2b).  The power thread's bill is empty, and its entry holds the other half of its
record, so that no thread holds one. -/
def ledgerEntry (j : ThreadId) (e : Expr) (B : OblIds) : IProp GF :=
  match e with
  | .power => iprop(thCarriers j ∅ ∗ billIs j B)
  | .hart _ _ m => iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪SailBelow.wellFounded, m⟫) ∗
      hartFair j B)
  | .dev _ _ _ m => iprop(thCarriers j B ∗ Obl.fuels B ⟪DevBelow.wellFounded, m⟫)

theorem ledgerEntry_power (j : ThreadId) (B : OblIds) :
    ledgerEntry (GF := GF) j .power B = iprop(thCarriers j ∅ ∗ billIs j B) := rfl

theorem ledgerEntry_hart (j : ThreadId) (g : Nat) (cpu : CPU) (m : SailM Unit) (B : OblIds) :
    ledgerEntry (GF := GF) j (.hart g cpu m) B =
      iprop(thCarriers j B ∗ Obl.fuels B (hartUnit * ⟪SailBelow.wellFounded, m⟫) ∗
        hartFair j B) := rfl

theorem ledgerEntry_dev (j : ThreadId) (g : Nat) (d : DevId) (tid : TaskId) (m : DevProg d)
    (B : OblIds) :
    ledgerEntry (GF := GF) j (.dev g d tid m) B =
      iprop(thCarriers j B ∗ Obl.fuels B ⟪DevBelow.wellFounded, m⟫) := rfl

/-- An entry other than the power thread's at the empty bill is the empty bill and, for a hart,
the count of `hart j`. -/
theorem ledgerEntry_empty (j : ThreadId) (e : Expr) (he : e ≠ .power) (n : Nat) :
    thCarriers j ∅ ∗ Fair.count (.hart j) n ⊢@{IProp GF} ledgerEntry j e ∅ := by
  cases e with
  | power => exact absurd rfl he
  | hart g cpu m =>
    rw [ledgerEntry_hart]
    iintro ⟨H, Hc⟩
    iframe H
    isplitr
    · iapply Obl.fuels_empty
    iapply hartFair_empty $$ Hc
  | dev g d tid m =>
    rw [ledgerEntry_dev]
    iintro ⟨H, -⟩
    iframe H
    iapply Obl.fuels_empty

/-- A device thread's entry at the empty bill is the empty bill. -/
theorem ledgerEntry_dev_empty (j : ThreadId) (g : Nat) (d : DevId) (tid : TaskId)
    (m : DevProg d) : thCarriers j ∅ ⊢@{IProp GF} ledgerEntry j (.dev g d tid m) ∅ := by
  rw [ledgerEntry_dev]
  iintro H
  iframe H
  iapply Obl.fuels_empty

/-- The count of `hart j` out of a hart's entry, for an entry at the empty bill after a crash. -/
theorem ledgerEntry_hart_count (j : ThreadId) (g : Nat) (cpu : CPU) (m : SailM Unit)
    (B : OblIds) :
    ledgerEntry (GF := GF) j (.hart g cpu m) B ⊢ thCarriers j B ∗ ∃ n, Fair.count (.hart j) n := by
  rw [ledgerEntry_hart]
  iintro ⟨HB, -, Hf⟩
  iframe HB
  iapply hartFair_count $$ Hf

/-- The bill of a thread other than the power thread comes out of its entry.  It goes back with a
new obligation `k` and `hartLarge` of `k`, which gives the fuel of `k` at the rank of the thread's
program and, for a hart, its fairness part's share. -/
theorem ledgerEntry_insert {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) :
    ledgerEntry (GF := GF) j e B ⊢ thCarriers j B ∗
      ∀ k ℓ, thCarriers j (B.insert k) -∗ Obl.fuel k ℓ hartLarge ==∗
        ledgerEntry j e (B.insert k) := by
  cases e with
  | power => exact absurd rfl he
  | hart g cpu m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF, Hf⟩
    iframe HB
    iintro %k %ℓ HB Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, Hu⟩
    imod Obl.fuel_mono k ℓ (μ₁ := hartUnit * ⟪SailBelow.wellFounded, m⟫) (by
      rw [Measure.rep_mul, Measure.rep_mul]
      exact Ordinals.Ordinal.jmul_le_jmul Ordinals.Ordinal.le_rfl
        (Ordinals.Ordinal.le_of_lt (Measure.rep_large_lt ℓ SailBelow.wellFounded m))) $$ Hk
      with Hk
    imod hartFair_insert j B k ℓ $$ Hf Hu with Hf
    imodintro
    iframe HB Hf
    iapply Obl.fuels_insert B k ℓ $$ Hk HF
  | dev g d tid m =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro %k %ℓ HB Hk
    icases (Obl.fuel_add k ℓ (hartUnit * ℵ) hartUnit).1 $$ Hk with ⟨Hk, -⟩
    imod Obl.fuel_mono k ℓ (μ₁ := ℵ) (rep_large_le_unit ℓ) $$ Hk with Hk
    imod Obl.fuel_large k ℓ DevBelow.wellFounded m $$ Hk with ⟨Hk, -⟩
    imodintro
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hk HF

/-- The bill of a thread other than the power thread comes out of its entry, and goes back without
the obligation `k`. -/
theorem ledgerEntry_erase {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) (k : OblId) :
    ledgerEntry (GF := GF) j e B ⊢ thCarriers j B ∗
      (thCarriers j (B.erase k) -∗ ledgerEntry j e (B.erase k)) := by
  cases e with
  | power => exact absurd rfl he
  | hart g cpu m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF, Hf⟩
    iframe HB
    iintro HB
    iframe HB
    isplitl [HF]
    · iapply Obl.fuels_erase $$ HF
    · iapply hartFair_erase $$ Hf
  | dev g d tid m =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro HB
    iframe HB
    iapply Obl.fuels_erase $$ HF

/-! ### Who pays a step -/

/-- A hart's step from `m` to `m'` at its rank: below `m`, the rank pays it; otherwise
`hartLarge` of each obligation of the bill does.  Either way the step frees a unit of each
obligation, which pays it, and the fuel of the next package. -/
theorem hartRank_step {B : OblIds} {m m' : SailM Unit} :
    Obl.fuels (GF := GF) B (hartUnit * ⟪SailBelow.wellFounded, m⟫) ⊢
      (⌜SailBelow m' m⌝ ∨ Obl.fuels B hartLarge) ==∗
      Obl.fuels B (hartUnit * ⟪SailBelow.wellFounded, m'⟫) ∗ Obl.fuels B 1 ∗
        Obl.fuels B (1 * ▽) := by
  iintro HF Hp
  icases Hp with (%hb | Hl)
  · iapply hartRank_below B hb $$ HF
  · iapply hartRank_large B m' $$ Hl

/-- A device thread's step from `m` to a program `m'` below it is paid by the entry: one unit of
each obligation of the bill, and the entry at `m'`. -/
theorem ledgerEntry_dev_below {j : ThreadId} {g : Nat} {d : DevId} {tid : TaskId}
    {m m' : DevProg d} {B : OblIds} (hb : DevBelow m' m) :
    ledgerEntry (GF := GF) j (.dev g d tid m) B ⊢ |==>
      (thCarriers j B ∗ Obl.fuels B 1 ∗
        (thCarriers j B -∗ ledgerEntry j (.dev g d tid m') B)) := by
  rw [ledgerEntry_dev, ledgerEntry_dev]
  iintro ⟨HB, HF⟩
  imod Obl.fuels_embed B DevBelow.wellFounded hb $$ HF with ⟨HF, H₁⟩
  imodintro
  iframe HB H₁
  iintro HB
  iframe HB HF

/-- Any step of a device thread, to any program `m'`, is paid by a large unit of each obligation
of the bill: one unit of each, and the entry at `m'`. -/
theorem ledgerEntry_dev_large {j : ThreadId} {g : Nat} {d : DevId} {tid : TaskId}
    {m m' : DevProg d} {B : OblIds} :
    ledgerEntry (GF := GF) j (.dev g d tid m) B ⊢ Obl.fuels B ℵ ==∗
      thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.dev g d tid m') B) := by
  rw [ledgerEntry_dev, ledgerEntry_dev]
  iintro ⟨HB, -⟩ Hl
  imod Obl.fuels_large B DevBelow.wellFounded m' $$ Hl with ⟨HF, H₁⟩
  imodintro
  iframe HB H₁
  iintro HB
  iframe HB HF

/-- A device thread's step from `m` to `m'` is paid by the entry when `m'` is below `m`, and
otherwise by a large unit of each obligation of the bill. -/
theorem ledgerEntry_dev_step {j : ThreadId} {g : Nat} {d : DevId} {tid : TaskId}
    {m m' : DevProg d} {B : OblIds} :
    ledgerEntry (GF := GF) j (.dev g d tid m) B ⊢ (⌜DevBelow m' m⌝ ∨ Obl.fuels B ℵ) ==∗
      thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.dev g d tid m') B) := by
  iintro He Hp
  icases Hp with (%hb | Hl)
  · iapply ledgerEntry_dev_below hb $$ He
  · iapply ledgerEntry_dev_large $$ He Hl

end LedgerEntry

/-! ## The ledger -/

section Ledger

variable {GF : BundledGFunctors} [ModelGS Fairness.Idx GF] [LedgerGS GF]

open Iris.Std in
/-- The ledger of a pool: the records of the bills, none yet for the threads not yet forked; for
every thread, half of the record of its bill and its entry at that bill; and the counts, at zero,
of the assumptions owned by threads not yet forked. -/
def ledger (tp : ThreadPool Expr) : IProp GF :=
  iprop((∃ M : ThreadMap BillRecord, billsAuth M ∗
      ⌜∀ j, tp.length ≤ j → PartialMap.get? M j = none⌝) ∗
    ([∗list] j ↦ e ∈ tp, ∃ B, billIs j B ∗ ledgerEntry j e B) ∗
    Fair.countsOn (fun f : Fairness.Idx => tp.length ≤ f.owner) fun _ => 0)

open Iris.Std in
/-- A thread whose half of the record of its bill is at hand runs in the pool, and is not the power
thread. -/
theorem ledger_lookup {tp : ThreadPool Expr} {j : ThreadId} {B : OblIds} :
    ledger (GF := GF) tp ⊢ billIs j B -∗ ⌜∃ e, tp[j]? = some e ∧ e ≠ .power⌝ := by
  unfold ledger billsAuth
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, -⟩ Hb
  ihave %hj := ghost_map_lookup $$ Ha [Hb]
  · unfold billIs
    iexact Hb
  have hlt : j < tp.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hM j hle] at hj
    simp at hj
  obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  icases (BigSepL.bigSepL_lookup_acc he).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, -⟩
  cases e with
  | power =>
    rw [ledgerEntry_power]
    icases He with ⟨-, Hb₁⟩
    iexfalso
    iapply billIs_three j B₀ B $$ Hb₀ Hb₁ Hb
  | hart g cpu m =>
    ipureintro
    exact ⟨_, he, nofun⟩
  | dev g d tid m =>
    ipureintro
    exact ⟨_, he, nofun⟩

open Iris.Std in
/-- With the thread's half of the record of its bill `B`, the entry of a thread of the pool at `B`
comes out of the ledger.  It goes back after a step of the thread that forks nothing, at any
bill, and the thread gets the half of the record at that bill. -/
theorem ledger_acc {tp : ThreadPool Expr} {i : ThreadId} {e : Expr} {B : OblIds}
    (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ billIs i B -∗ ledgerEntry i e B ∗
      ∀ e' B', ledgerEntry i e' B' ==∗ ledger (tp.set i e') ∗ billIs i B' := by
  have hlt : i < tp.length := (List.getElem?_eq_some_iff.1 hi).1
  unfold ledger
  iintro ⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩ Hb
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, Hl⟩
  ihave %h := billIs_agree _ _ _ $$ Hb Hb₀
  subst h
  iframe He
  iintro %e' %B' He
  imod billIs_update _ _ _ _ B' $$ Ha Hb Hb₀ with ⟨Ha, Hb, Hb₀⟩
  imodintro
  iframe Hb
  rw [List.length_set]
  iframe Hc
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hj))]
    exact hM j hj
  · iapply Hl
    iexists B'
    iframe Hb₀ He

/-- The power thread's empty bill comes out of the ledger, and goes back after its step. -/
theorem ledger_acc_power {tp : ThreadPool Expr} {i : ThreadId} (hi : tp[i]? = some .power) :
    ledger (GF := GF) tp ⊢ thCarriers i ∅ ∗ (thCarriers i ∅ -∗ ledger (tp.set i .power)) := by
  unfold ledger
  iintro ⟨HM, Hl, Hc⟩
  icases (BigSepL.bigSepL_lookup_acc hi).mp $$ Hl with ⟨⟨%B₀, Hb₀, He⟩, Hl⟩
  rw [ledgerEntry_power]
  icases He with ⟨He, Hb₁⟩
  iframe He
  iintro He
  rw [List.length_set]
  iframe HM Hc
  iapply Hl
  iexists B₀
  rw [ledgerEntry_power]
  iframe Hb₀ He Hb₁

open Iris.Std in
/-- A forked thread's empty bill makes its entry, with a new record of its bill at the empty bill.
Its counts, at zero, come out of the counts of the threads not yet forked: the count of
`hart tp.length` goes to the entry (a device's entry drops it), the others to the thread.  The
thread, not the power thread, gets its counts and the other half of the record. -/
theorem ledger_snoc (tp : ThreadPool Expr) (e : Expr) (he : e ≠ .power) :
    ledger (GF := GF) tp ∗ thCarriers tp.length ∅ ⊢ |==>
      (ledger (tp ++ [e]) ∗ Fair.countsOn (thOwns tp.length) (fun _ => 0) ∗
        billIs tp.length ∅) := by
  unfold ledger
  iintro ⟨⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩, HG⟩
  imod billIs_alloc M tp.length ∅ (hM _ (Nat.le_refl _)) $$ Ha with ⟨Ha, Hb, Hb'⟩
  icases (Fair.countsOn_le_owner Fairness.Idx.owner tp.length fun _ => 0).1 $$ Hc with
    ⟨Hc₀, Hc⟩
  icases (Fair.countsOn_take (S := fun f : Fairness.Idx => f.owner = tp.length)
    (f := Fairness.Idx.hart tp.length) rfl).1 $$ Hc₀ with ⟨Hh, Hc₀⟩
  imodintro
  rw [List.length_append, List.length_singleton]
  iframe Hc Hc₀ Hb'
  isplitl [Ha]
  · iexists _
    iframe Ha
    ipureintro
    intro j hj
    rw [get?_insert_ne (show tp.length ≠ j by omega)]
    exact hM j (by omega)
  iapply BigSepL.bigSepL_snoc.mpr
  iframe Hl
  iexists ∅
  iframe Hb
  iapply ledgerEntry_empty _ _ he 0
  iframe HG Hh

/-- The forked threads' empty bills make their entries, with new records of their bills at the
empty bill.  Their counts, at zero, come out of the counts of the threads not yet forked.  Each
forked thread, none of them the power thread, gets its counts (but that of its own `hart`, which
its entry holds) and the other half of its record. -/
theorem ledger_append (tp efs : ThreadPool Expr) (he : ∀ e ∈ efs, e ≠ .power) :
    ledger (GF := GF) tp ∗ ([∗list] j ∈ List.range efs.length, thCarriers (tp.length + j) ∅) ⊢
      |==> (ledger (tp ++ efs) ∗ [∗list] j ∈ List.range efs.length,
        Fair.countsOn (thOwns (tp.length + j)) (fun _ => 0) ∗
          billIs (tp.length + j) ∅) := by
  induction efs generalizing tp with
  | nil =>
    rw [List.append_nil, List.length_nil, List.range_zero]
    iintro ⟨Hl, -⟩
    imodintro
    iframe Hl
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons e efs ih =>
    rw [List.length_cons, List.range_succ_eq_map,
      show tp ++ e :: efs = (tp ++ [e]) ++ efs by simp]
    iintro ⟨Hl, Hs⟩
    icases BigSepL.bigSepL_cons.mp $$ Hs with ⟨HG, Hs⟩
    imod ledger_snoc tp e (he e List.mem_cons_self) $$ [Hl HG] with ⟨Hl, Hc₀, Hb₀⟩
    · iframe Hl
      rw [Nat.add_zero]
      iexact HG
    imod ih _ (fun e' he' => he e' (List.mem_cons_of_mem e he')) $$ [Hl Hs] with ⟨Hl, Hcs⟩
    · iframe Hl
      rw [List.length_append, List.length_singleton]
      iapply BigSepL.bigSepL_mono_of_forall _ $$ [Hs]
      · intro _ j
        rw [Nat.add_assoc, Nat.add_comm 1 j]
      · iapply (BiEntails.of_eq (BigSepL.bigSepL_map Nat.succ)).mp $$ Hs
    imodintro
    iframe Hl
    iapply BigSepL.bigSepL_cons.mpr
    rw [Nat.add_zero]
    iframe Hc₀ Hb₀
    iapply (BiEntails.of_eq (BigSepL.bigSepL_map Nat.succ)).mpr
    rw [List.length_append, List.length_singleton]
    iapply BigSepL.bigSepL_mono_of_forall _ $$ Hcs
    intro _ j
    rw [Nat.add_assoc, Nat.add_comm 1 j]

end Ledger

end MachCSL

end
