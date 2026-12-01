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
lands below (`ledgerEntry_hart_below`, `ledgerEntry_dev_below`).  A large unit of each
obligation of the bill pays any step, and also sets the entry at the rank of the next program
(`ledgerEntry_hart_large`, `ledgerEntry_dev_large`).

The records.  A thread must know its bill to pay for it.  A ghost map from thread ids to bills
records each bill in two halves (`billIs j B`): the ledger holds one, the thread's weakest
precondition the other.  The class `LedgerGpreS` is the map's camera, and `LedgerGS` adds its
ghost name.

The entry of a thread (`ledgerEntry j e B`).  A hart or a device thread at the program `m` holds
its bill `thCarriers j B` and fuel of each obligation of `B` at the rank of `m`.  The power
thread holds the empty bill and the other half of its own record, so that no thread holds one.

The ledger of a pool (`ledger tp`).  It holds the records' authority, with no record past the
pool's length; for every thread of the pool, half of its record and its entry; and the counts
of the assumptions owned by threads not yet forked, at zero.  A fork takes the new threads'
counts from those, and gets a record at the empty bill for each (`ledger_append`).  Nothing here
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

/-! ## The entry of a thread -/

section LedgerEntry

variable {GF : BundledGFunctors} [ModelGS Fairness.Idx GF] [LedgerGS GF]

/-- The entry of thread `j`, running `e`, in the ledger, at the bill `B`.  A hart or a device
thread at the program `m` holds the bill and fuel of each obligation of the bill at the rank of
`m`.  The power thread's bill is empty, and its entry holds the other half of its record, so that
no thread holds one. -/
def ledgerEntry (j : ThreadId) (e : Expr) (B : OblIds) : IProp GF :=
  match e with
  | .power => iprop(thCarriers j ∅ ∗ billIs j B)
  | .hart _ _ m => iprop(thCarriers j B ∗ Obl.fuels B ⟪SailBelow.wellFounded, m⟫)
  | .dev _ _ _ m => iprop(thCarriers j B ∗ Obl.fuels B ⟪DevBelow.wellFounded, m⟫)

theorem ledgerEntry_power (j : ThreadId) (B : OblIds) :
    ledgerEntry (GF := GF) j .power B = iprop(thCarriers j ∅ ∗ billIs j B) := rfl

theorem ledgerEntry_hart (j : ThreadId) (g : Nat) (cpu : CPU) (m : SailM Unit) (B : OblIds) :
    ledgerEntry (GF := GF) j (.hart g cpu m) B =
      iprop(thCarriers j B ∗ Obl.fuels B ⟪SailBelow.wellFounded, m⟫) := rfl

theorem ledgerEntry_dev (j : ThreadId) (g : Nat) (d : DevId) (tid : TaskId) (m : DevProg d)
    (B : OblIds) :
    ledgerEntry (GF := GF) j (.dev g d tid m) B =
      iprop(thCarriers j B ∗ Obl.fuels B ⟪DevBelow.wellFounded, m⟫) := rfl

/-- An entry other than the power thread's at the empty bill is the empty bill. -/
theorem ledgerEntry_empty (j : ThreadId) (e : Expr) (he : e ≠ .power) :
    thCarriers j ∅ ⊢@{IProp GF} ledgerEntry j e ∅ := by
  cases e with
  | power => exact absurd rfl he
  | hart g cpu m =>
    rw [ledgerEntry_hart]
    iintro H
    iframe H
    iapply Obl.fuels_empty
  | dev g d tid m =>
    rw [ledgerEntry_dev]
    iintro H
    iframe H
    iapply Obl.fuels_empty

/-- The bill of a thread other than the power thread comes out of its entry.  It goes back with a
new obligation `k` and a large unit of `k`, which gives the fuel of `k` at the rank of the
thread's program. -/
theorem ledgerEntry_insert {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) :
    ledgerEntry (GF := GF) j e B ⊢ thCarriers j B ∗
      ∀ k ℓ, thCarriers j (B.insert k) -∗ Obl.fuel k ℓ ℵ ==∗ ledgerEntry j e (B.insert k) := by
  cases e with
  | power => exact absurd rfl he
  | hart g cpu m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro %k %ℓ HB Hf
    imod Obl.fuel_large k ℓ SailBelow.wellFounded m $$ Hf with ⟨Hf, -⟩
    imodintro
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hf HF
  | dev g d tid m =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro %k %ℓ HB Hf
    imod Obl.fuel_large k ℓ DevBelow.wellFounded m $$ Hf with ⟨Hf, -⟩
    imodintro
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hf HF

/-- The bill of a thread other than the power thread comes out of its entry, and goes back without
the obligation `k`. -/
theorem ledgerEntry_erase {j : ThreadId} {e : Expr} {B : OblIds} (he : e ≠ .power) (k : OblId) :
    ledgerEntry (GF := GF) j e B ⊢ thCarriers j B ∗
      (thCarriers j (B.erase k) -∗ ledgerEntry j e (B.erase k)) := by
  cases e with
  | power => exact absurd rfl he
  | hart g cpu m =>
    simp only [ledgerEntry_hart]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro HB
    iframe HB
    iapply Obl.fuels_erase $$ HF
  | dev g d tid m =>
    simp only [ledgerEntry_dev]
    iintro ⟨HB, HF⟩
    iframe HB
    iintro HB
    iframe HB
    iapply Obl.fuels_erase $$ HF

/-! ### Who pays a step -/

/-- A hart's step from `m` to a term `m'` below it is paid by the entry: one unit of each
obligation of the bill, and the entry at `m'`. -/
theorem ledgerEntry_hart_below {j : ThreadId} {g : Nat} {cpu : CPU} {m m' : SailM Unit}
    {B : OblIds} (hb : SailBelow m' m) :
    ledgerEntry (GF := GF) j (.hart g cpu m) B ⊢ |==>
      (thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.hart g cpu m') B)) := by
  rw [ledgerEntry_hart, ledgerEntry_hart]
  iintro ⟨HB, HF⟩
  imod Obl.fuels_embed B SailBelow.wellFounded hb $$ HF with ⟨HF, H₁⟩
  imodintro
  iframe HB H₁
  iintro HB
  iframe HB HF

/-- Any step of a hart, to any term `m'`, is paid by a large unit of each obligation of the bill:
one unit of each, and the entry at `m'`. -/
theorem ledgerEntry_hart_large {j : ThreadId} {g : Nat} {cpu : CPU} {m m' : SailM Unit}
    {B : OblIds} :
    ledgerEntry (GF := GF) j (.hart g cpu m) B ⊢ Obl.fuels B ℵ ==∗
      thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.hart g cpu m') B) := by
  rw [ledgerEntry_hart, ledgerEntry_hart]
  iintro ⟨HB, -⟩ Hl
  imod Obl.fuels_large B SailBelow.wellFounded m' $$ Hl with ⟨HF, H₁⟩
  imodintro
  iframe HB H₁
  iintro HB
  iframe HB HF

/-- A hart's step from `m` to `m'` is paid by the entry when `m'` is below `m`, and otherwise by
a large unit of each obligation of the bill. -/
theorem ledgerEntry_hart_step {j : ThreadId} {g : Nat} {cpu : CPU} {m m' : SailM Unit}
    {B : OblIds} :
    ledgerEntry (GF := GF) j (.hart g cpu m) B ⊢ (⌜SailBelow m' m⌝ ∨ Obl.fuels B ℵ) ==∗
      thCarriers j B ∗ Obl.fuels B 1 ∗ (thCarriers j B -∗ ledgerEntry j (.hart g cpu m') B) := by
  iintro He Hp
  icases Hp with (%hb | Hl)
  · iapply ledgerEntry_hart_below hb $$ He
  · iapply ledgerEntry_hart_large $$ He Hl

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
Its counts, at zero, come out of the counts of the threads not yet forked.  The thread, not the
power thread, gets its counts and the other half of the record. -/
theorem ledger_snoc (tp : ThreadPool Expr) (e : Expr) (he : e ≠ .power) :
    ledger (GF := GF) tp ∗ thCarriers tp.length ∅ ⊢ |==>
      (ledger (tp ++ [e]) ∗
        Fair.countsOn (fun f : Fairness.Idx => f.owner = tp.length) (fun _ => 0) ∗
        billIs tp.length ∅) := by
  unfold ledger
  iintro ⟨⟨⟨%M, Ha, %hM⟩, Hl, Hc⟩, HG⟩
  imod billIs_alloc M tp.length ∅ (hM _ (Nat.le_refl _)) $$ Ha with ⟨Ha, Hb, Hb'⟩
  icases (Fair.countsOn_le_owner Fairness.Idx.owner tp.length fun _ => 0).1 $$ Hc with
    ⟨Hc₀, Hc⟩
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
  iapply ledgerEntry_empty _ _ he $$ HG

/-- The forked threads' empty bills make their entries, with new records of their bills at the
empty bill.  Their counts, at zero, come out of the counts of the threads not yet forked.  Each
forked thread, none of them the power thread, gets its counts and the other half of its
record. -/
theorem ledger_append (tp efs : ThreadPool Expr) (he : ∀ e ∈ efs, e ≠ .power) :
    ledger (GF := GF) tp ∗ ([∗list] j ∈ List.range efs.length, thCarriers (tp.length + j) ∅) ⊢
      |==> (ledger (tp ++ efs) ∗ [∗list] j ∈ List.range efs.length,
        Fair.countsOn (fun f : Fairness.Idx => f.owner = tp.length + j) (fun _ => 0) ∗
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
