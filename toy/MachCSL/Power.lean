/-
MachCSL: the power thread, on Lantana's weakest precondition.

The power thread is the one thread that spans eras.  An *era* is the time from a power-on to
the next cut; its threads share a generation, and they are a group of Lantana's crash registry,
which the cut crashes together.  The power thread's two steps are the machine's power events:

* The power-on (`powerOn`) mints a fresh era: new register maps for every hart, a new memory
  heap and the memory-model mirrors, allocated at the booted machine, and the era's crash
  registry, started with the nodes of the forked threads.  It registers the era for the new
  generation, hands the client's boot what it owns (`powerBootRes0`, with the registry opened
  and the forked threads' records) and lets the client make its first promises; then it
  registers the registry and takes back the forked threads' weakest preconditions.  The two
  interrupt pins of every hart do not go to the client: they are split out of the register
  cells and sealed into `wireInv` (`MachCSL.WireInv`).
* The cut (`powerCut`) bumps the generation and crashes the era's group: the registry hands in
  the members' nodes and every promise of the group is discharged with "generation `g` is over"
  (`genDead g`).

The power mirror (`powerVar`) pins the state for the power thread, and the eras' always formula
(`erasAlways`) is switched at each step, so that a liveness item can read the current era's
group at every position.  The power thread's rule (`powerRule`) is Löb induction over the two.
A client that makes no promise uses `wp_power_noPromise`, whose boot premise is the main tree's.

THE OVERLAY'S COPY (lane `mach-toy`, task P1b).  The main tree's file states `wp_power` on
Iris-Lean's weakest precondition.  This one keeps the main tree's allocation lemmas,
`memCells`, `powerBootRes`, `powerEv` and `powerYield` with their names and statements.
`MachGS.ofEra` and `wpLoop_ofEra` keep their names and take one more argument, the thread the
instance speaks of (task M2b).  It replaces `wp_power` by the rules above, on Lantana's late lifting
lemma (`lwp_lift_step_gen_si_late_owned`).  The hooks of `wp_power` stay: the trace hook
(`TraceHook`), the crash predicate's projection, the custody swap, the trace slot's return path
and the user-boundary hooks (`PowerHooks`).
-/
import MachCSL.WpDev
import MachCSL.KMap
import MachCSL.WireInv
import MachCSL.BootReset
import MachCSL.CtxBoot

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std
open Sail Sail.ArchSem
open LeanRV64D

variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-! ## A whole register file as a ghost map -/

/-- The number of the model's registers: the constructors of `Register` (213 since sail-riscv 0.16,
which added the H, Sdtrig, counter and interrupt-controller state; 180 before).  `ctorIdx_lt`
checks it against the generated type, so a regeneration that adds registers fails here (one
that removed some would not: re-count after any regeneration). -/
def regCount : Nat := 213

/-- Every register. -/
def allRegs : List Register := (List.range regCount).map Register.ofNat

theorem ctorIdx_lt (r : Register) : r.ctorIdx < regCount := by cases r <;> decide

theorem mem_allRegs (r : Register) : r ∈ allRegs :=
  List.mem_map.mpr ⟨r.ctorIdx, List.mem_range.mpr (ctorIdx_lt r), Register.ofNat_ctorIdx r⟩

/-- The register map holding the whole file `f`. -/
def regMapOf (f : RegFile) : RegMapF RegVal :=
  allRegs.foldl (fun m r => insert m (regIdx r) (⟨r, f r⟩ : RegVal)) ∅

private theorem foldl_get?_notin (f : RegFile) (l : List Register) (a : Register)
    (m : RegMapF RegVal) (h : a ∉ l) :
    get? (l.foldl (fun m r => insert m (regIdx r) (⟨r, f r⟩ : RegVal)) m) (regIdx a) =
      get? m (regIdx a) := by
  induction l generalizing m with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun hm => h (List.mem_cons_of_mem _ hm))]
    exact get?_insert_ne (fun hb => h (by rw [regIdx_injective hb]; exact List.mem_cons.mpr (Or.inl rfl)))

private theorem foldl_get?_mem (f : RegFile) (l : List Register) (a : Register)
    (m : RegMapF RegVal) (h : a ∈ l) :
    get? (l.foldl (fun m r => insert m (regIdx r) (⟨r, f r⟩ : RegVal)) m) (regIdx a) =
      some ⟨a, f a⟩ := by
  induction l generalizing m with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldl_cons]
    by_cases hl : a ∈ l
    · exact ih _ hl
    · have hab : a = b := by
        rcases List.mem_cons.mp h with h | h
        · exact h
        · exact absurd h hl
      subst hab
      rw [foldl_get?_notin f l a _ hl]
      exact get?_insert_eq rfl

theorem regAgree_regMapOf (f : RegFile) : regAgree (regMapOf f) f :=
  fun r => foldl_get?_mem f allRegs r ∅ (mem_allRegs r)

/-- The fully owned cells of a whole register file, at register map `γ`. -/
def regCells (γ : GName) (f : RegFile) : IProp GF := iprop%
  [∗map] k ↦ v ∈ regMapOf f, γ ↪◯MAP[k] v

/-- The fully owned cells of a whole register file EXCEPT the two interrupt
pins.  The pins are not the hart's: `wp_power` puts them into `wireInv`
(`MachCSL.WireInv`) the moment the era is born, because the PLIC's wire step
may drive them at any time. -/
def regCellsNoPins (γ : GName) (f : RegFile) : IProp GF := iprop%
  [∗map] k ↦ v ∈ delete (delete (regMapOf f) (regIdx Register.sig_seip)) (regIdx Register.sig_meip),
    γ ↪◯MAP[k] v

/-- Split a whole file's cells into the two interrupt pins and the rest. -/
theorem regCells_split_pins (γ : GName) (f : RegFile) :
    regCells γ f ⊢@{IProp GF}
      (regPointsToAt γ Register.sig_seip (DFrac.own 1) (f Register.sig_seip) ∗
       regPointsToAt γ Register.sig_meip (DFrac.own 1) (f Register.sig_meip)) ∗
      regCellsNoPins γ f := by
  have hne : regIdx Register.sig_seip ≠ regIdx Register.sig_meip := by decide
  have hm : get? (delete (regMapOf f) (regIdx Register.sig_seip)) (regIdx Register.sig_meip) =
      some ⟨Register.sig_meip, f Register.sig_meip⟩ := by
    rw [LawfulPartialMap.get?_delete_ne hne]
    exact regAgree_regMapOf f Register.sig_meip
  unfold regCells regCellsNoPins regPointsToAt
  iintro H
  icases (BigSepM.bigSepM_delete (regAgree_regMapOf f Register.sig_seip)).1 $$ H with ⟨Hs, Hrest⟩
  icases (BigSepM.bigSepM_delete hm).1 $$ Hrest with ⟨Hm, Hrest⟩
  iframe Hs Hm Hrest

/-- Allocate one hart's register map at the file `f`. -/
theorem regs_alloc_one (f : RegFile) :
    ⊢@{IProp GF} |==> ∃ γ, regInterpAt γ f ∗ regCells γ f := by
  imod (ghost_map_alloc (regMapOf f)) with ⟨%γ, Hauth, Hcells⟩
  imodintro
  iexists γ
  unfold regCells
  iframe Hcells
  unfold regInterpAt
  iexists (regMapOf f)
  iframe Hauth
  ipureintro
  exact regAgree_regMapOf f

/-- Allocate the register maps of the (distinct) harts in `l`. -/
theorem regs_alloc_list (F : CPU → RegFile) (l : List CPU) (hl : l.Nodup) :
    ⊢@{IProp GF} |==> ∃ names : CPU → GName,
      ([∗list] cpu ∈ l, regInterpAt (names cpu) (F cpu)) ∗
      ([∗list] cpu ∈ l, regCells (names cpu) (F cpu)) := by
  induction l with
  | nil =>
    imodintro
    iexists (fun _ => 0)
    isplit <;> exact BigSepL.bigSepL_nil_intro
  | cons c l ih =>
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    imod (ih (List.nodup_cons.mp hl).2) with ⟨%names, Hi, Hc⟩
    imod (regs_alloc_one (F c)) with ⟨%γ, Hic, Hcc⟩
    imodintro
    iexists (fun c' => if c' = c then γ else names c')
    have ei : (([∗list] cpu ∈ l, regInterpAt (if cpu = c then γ else names cpu) (F cpu)) : IProp GF) =
        [∗list] cpu ∈ l, regInterpAt (names cpu) (F cpu) :=
      BigSepL.bigSepL_eq fun {k x} hk => by
        rw [ite_eq_right (fun (h : x = c) => hc (h ▸ List.mem_of_getElem? hk))]
    have ec : (([∗list] cpu ∈ l, regCells (if cpu = c then γ else names cpu) (F cpu)) : IProp GF) =
        [∗list] cpu ∈ l, regCells (names cpu) (F cpu) :=
      BigSepL.bigSepL_eq fun {k x} hk => by
        rw [ite_eq_right (fun (h : x = c) => hc (h ▸ List.mem_of_getElem? hk))]
    isplitl [Hic Hi]
    · iapply BigSepL.bigSepL_cons.2
      simp only [ite_true]
      rw [ei]
      iframe Hic Hi
    · iapply BigSepL.bigSepL_cons.2
      simp only [ite_true]
      rw [ec]
      iframe Hcc Hc

/-- Allocate every hart's register map at the files `F`. -/
theorem regs_alloc (F : CPU → RegFile) :
    ⊢@{IProp GF} |==> ∃ names : CPU → GName,
      ([∗list] cpu ∈ cpus, regInterpAt (names cpu) (F cpu)) ∗
      ([∗list] cpu ∈ cpus, regCells (names cpu) (F cpu)) :=
  regs_alloc_list F cpus (List.nodup_finRange NCPU)

/-! ## The power thread -/

/-- Allocate one ghost name (or one family of names: `N`) per distinct element of `l` (harts,
RAM bytes), each with the resources `P` (a generic list allocator, the shape of
`regs_alloc_list`). -/
theorem names_alloc_list {α N : Type} [DecidableEq α] [Inhabited N] (P : N → α → IProp GF)
    (halloc : ∀ c, ⊢@{IProp GF} |==> ∃ γ, P γ c) (l : List α) (hl : l.Nodup) :
    ⊢@{IProp GF} |==> ∃ names : α → N, [∗list] c ∈ l, P (names c) c := by
  induction l with
  | nil =>
    imodintro
    iexists (fun _ => default)
    exact BigSepL.bigSepL_nil_intro
  | cons c l ih =>
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    imod (ih (List.nodup_cons.mp hl).2) with ⟨%names, Hl⟩
    imod (halloc c) with ⟨%γ, Hc⟩
    imodintro
    iexists (fun c' => if c' = c then γ else names c')
    have e : (([∗list] cpu ∈ l, P (if cpu = c then γ else names cpu) cpu) : IProp GF) =
        [∗list] cpu ∈ l, P (names cpu) cpu :=
      BigSepL.bigSepL_eq fun {k x} hk => by
        rw [ite_eq_right (fun (h : x = c) => hc (h ▸ List.mem_of_getElem? hk))]
    iapply BigSepL.bigSepL_cons.2
    simp only [ite_true]
    rw [e]
    iframe Hc Hl

theorem names_alloc {N : Type} [Inhabited N] (P : N → CPU → IProp GF)
    (halloc : ∀ c, ⊢@{IProp GF} |==> ∃ γ, P γ c) :
    ⊢@{IProp GF} |==> ∃ names : CPU → N, [∗list] cpu ∈ cpus, P (names cpu) cpu :=
  names_alloc_list P halloc cpus (List.nodup_finRange NCPU)

/-- A monotone counter at 0, with its receipt. -/
theorem mono0_alloc :
    ⊢@{IProp GF} |==> ∃ γ, MonoNat.auth_own γ (DFrac.own 1) (.ofNat 0) ∗ MonoNat.lb_own γ (.ofNat 0) :=
  MonoNat.own_alloc (.ofNat 0)

/-- A monotone counter at 0. -/
theorem mono0_alloc' : ⊢@{IProp GF} |==> ∃ γ, MonoNat.auth_own γ (DFrac.own 1) (.ofNat 0) := by
  imod (MonoNat.own_alloc (.ofNat 0)) with ⟨%γ, H, _⟩
  imodintro
  iexists γ
  iexact H

/-- Every hart's coherence-floor mirrors, one counter at 0 per RAM byte (`cohFloorsAt`). -/
theorem floors0_alloc :
    ⊢@{IProp GF} |==> ∃ cn : CPU → PAddr → GName,
      [∗list] cpu ∈ cpus, [∗list] a ∈ ramAddrs, MonoNat.auth_own (cn cpu a) (DFrac.own 1) (.ofNat 0) :=
  names_alloc (fun (f : PAddr → GName) _ =>
      iprop([∗list] a ∈ ramAddrs, MonoNat.auth_own (f a) (DFrac.own 1) (.ofNat 0)))
    (fun _ => names_alloc_list (fun γ _ => MonoNat.auth_own γ (DFrac.own 1) (.ofNat 0))
      (fun _ => mono0_alloc') ramAddrs ramAddrs_nodup)

/-- Peel a map big-op along the harts: one element per hart of `l`. -/
theorem bigSepM_cpus {V : Type} (Φ : Nat → V → IProp GF) (f : CPU → V) :
    ∀ (l : List CPU) (m : RegMapF V), l.Nodup → (∀ c ∈ l, get? m c.val = some (f c)) →
      ([∗map] k ↦ v ∈ m, Φ k v) ⊢@{IProp GF} [∗list] c ∈ l, Φ c.val (f c)
  | [], _, _, _ => BigSepL.bigSepL_nil_intro
  | c :: l, m, hl, hm => by
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    iintro H
    icases (BigSepM.bigSepM_delete (hm c List.mem_cons_self)).1 $$ H with ⟨Hc, Hrest⟩
    iapply BigSepL.bigSepL_cons.2
    iframe Hc
    iapply (bigSepM_cpus Φ f l (delete m c.val) (List.nodup_cons.mp hl).2 (by
      intro c' hc'
      have hne : c.val ≠ c'.val := fun h => hc (by rw [Fin.ext h]; exact hc')
      rw [LawfulPartialMap.get?_delete_ne hne]
      exact hm c' (List.mem_cons_of_mem _ hc'))) $$ Hrest

-- `ownCtx_boot` lives in `MachCSL.CtxBoot`.

theorem ctxs_boot (E : EraGS) :
    ([∗list] c ∈ cpus, MonoNat.lb_own (E.viewName c) (.ofNat 0)) ⊢@{IProp GF}
      |==> [∗list] c ∈ cpus, ∃ ξ : CtxId, ownCtxAt E c ξ := by
  iintro H
  iapply BigSepL.bigSepL_bupd
  iapply BigSepL.bigSepL_mono (fun {_ c} _ => ownCtx_boot E c) $$ H

theorem ctxTok_boot_elem (E : EraGS) (c : CPU) :
    (∃ ξ : CtxId, ownCtxAt E c ξ) ∗ resvFragAt E c none false ⊢@{IProp GF} ∃ ξ : CtxId, ctxTokAt E c ξ := by
  iintro ⟨⟨%ξ, H⟩, Hf⟩
  iexists ξ
  unfold ctxTokAt resvFragAnyAt
  iframe H
  iexists none, false
  iexact Hf

/-- Every byte history of the memory `m`, fully owned, in era `E`'s heap. -/
def memCells (E : EraGS) (m : MemF Hist) : IProp GF := iprop%
  [∗map] a ↦ H ∈ m, pointsTo (G := E.mem) a (DFrac.own 1) H

/-! ## The device mirrors at power-on -/

/-- The two halves of device `d`'s mirror, at a bare name function. -/
def devAuthN (dn : DevId → GName) (d : DevId) (s : DevSt d) : IProp GF :=
  (dn d) ↪VAR{.own (1 : Qp).half} (⟨d, s⟩ : DevVal)
def devFragN (dn : DevId → GName) (d : DevId) (s : DevSt d) : IProp GF :=
  (dn d) ↪VAR{.own (1 : Qp).half} (⟨d, s⟩ : DevVal)

theorem dev_alloc_one (d : DevId) (s : DevSt d) :
    ⊢@{IProp GF} |==> ∃ γ, (γ ↪VAR{.own (1 : Qp).half} (⟨d, s⟩ : DevVal)) ∗
      (γ ↪VAR{.own (1 : Qp).half} (⟨d, s⟩ : DevVal)) := by
  imod (ghost_var_alloc (⟨d, s⟩ : DevVal)) with ⟨%γ, H⟩
  imodintro
  iexists γ
  have h := (ghost_var_fractional (GF := GF) γ (⟨d, s⟩ : DevVal)).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iapply h.1 $$ H

theorem devs_alloc_list (ds : DevStates) (l : List DevId) (hl : l.Nodup) :
    ⊢@{IProp GF} |==> ∃ dn : DevId → GName,
      ([∗list] d ∈ l, devAuthN dn d (ds.st d)) ∗ ([∗list] d ∈ l, devFragN dn d (ds.st d)) := by
  induction l with
  | nil =>
    imodintro
    iexists (fun _ => 0)
    isplit <;> exact BigSepL.bigSepL_nil_intro
  | cons c l ih =>
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    imod (ih (List.nodup_cons.mp hl).2) with ⟨%names, Hi, Hc⟩
    imod (dev_alloc_one c (ds.st c)) with ⟨%γ, Hic, Hcc⟩
    imodintro
    iexists (fun c' => if c' = c then γ else names c')
    have ei : (([∗list] d ∈ l, devAuthN (fun c' => if c' = c then γ else names c') d (ds.st d)) : IProp GF) =
        [∗list] d ∈ l, devAuthN names d (ds.st d) :=
      BigSepL.bigSepL_eq fun {k x} hk => by
        simp only [devAuthN]
        rw [ite_eq_right (fun (h : x = c) => hc (h ▸ List.mem_of_getElem? hk))]
    have ec : (([∗list] d ∈ l, devFragN (fun c' => if c' = c then γ else names c') d (ds.st d)) : IProp GF) =
        [∗list] d ∈ l, devFragN names d (ds.st d) :=
      BigSepL.bigSepL_eq fun {k x} hk => by
        simp only [devFragN]
        rw [ite_eq_right (fun (h : x = c) => hc (h ▸ List.mem_of_getElem? hk))]
    isplitl [Hic Hi]
    · iapply BigSepL.bigSepL_cons.2
      rw [ei]
      unfold devAuthN
      simp only [ite_true]
      iframe Hic Hi
    · iapply BigSepL.bigSepL_cons.2
      rw [ec]
      unfold devFragN
      simp only [ite_true]
      iframe Hcc Hc

theorem devs_alloc (ds : DevStates) :
    ⊢@{IProp GF} |==> ∃ dn : DevId → GName,
      ([∗list] d ∈ DevId.all, devAuthN dn d (ds.st d)) ∗ ([∗list] d ∈ DevId.all, devFragN dn d (ds.st d)) :=
  devs_alloc_list ds DevId.all (by decide)

open Lantana
open scoped Lantana.Measure

/-! ## What a power-on hands the client -/

/-- The rows of what a `PowerOn` hands the boot client of era `E`, generation `gen`, at the
booted machine `σ`, after the era's certificate: every hart's register cells but the two
interrupt pins, every byte's history, per hart a fresh running context with its memory token
and an empty held-lock set, the kernel mapping and its static claims, the wire invariant, every
device's mirror half, the era's console claim, its turn, the origin and registration tickets,
the era's mirror half of the durable disk, the swap receipt, the lent resource and the crash
invariant.  It is the main tree's `powerBootRes` without its certificate row. -/
def powerBootRows [KernelMap] (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn : Nat → IProp GF) (E : EraGS) (gen : Nat)
    (σ : MState) : IProp GF := iprop%
  ([∗list] cpu ∈ cpus, regCellsNoPins (E.regName cpu) (σ.regs cpu)) ∗
  memCells E σ.mem ∗
  ([∗list] cpu ∈ cpus, ∃ ξ : CtxId, ctxTokAt E cpu ξ) ∗
  ([∗list] cpu ∈ cpus, lockSetAt E cpu []) ∗
  (E.kmapName ↪●MAP KernelMap.static) ∗ kmapStaticAt E ∗
  wireInvAt E ∗
  ([∗list] d ∈ DevId.all, devFragAt E d (σ.devs.st d)) ∗
  MachFixedGS.consRes (GF := GF) (gen + 1) [] ⟨[], [], [], none⟩ ∗
  Tn (gen + 1) ∗
  MachFixedGS.uClaimO (GF := GF) ∗
  MachFixedGS.uEraTok (GF := GF) (gen + 1) ∗
  (E.mirrorName ↪VAR{.own (1 : Qp).half} (Mof (diskOf σ.devs))) ∗
  swapLb (gen + 1) ∗ Rb gen (diskOf σ.devs) ∗ crashInv

/-- What a `PowerOn` hands the boot client before the era's crash registry is registered: the
kernel page table's root, the first part of the era's certificate (`genCertAt0`), and the
rows.  The power-on's continuation gets it with the registry opened. -/
def powerBootRes0 [KernelMap] (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn : Nat → IProp GF) (E : EraGS) (gen : Nat)
    (σ : MState) : IProp GF := iprop%
  (∃ r : BitVec 44, E.kptRootName ↪VAR r) ∗ genCertAt0 gen E ∗ powerBootRows Mof Rb Tn E gen σ

section group
variable [MachGroupGS GF]

/-- **What a `PowerOn` hands the boot client** of era `E`, generation `gen`, at the booted
machine `σ`: the main tree's `powerBootRes`, row for row.  Its certificate row is the era's
whole certificate (`genCertAt`), which holds the record of the era's crash registry; the
remaining rows are `powerBootRows`.  A client that makes no promise gets it after the base has
registered the era's registry (`wp_power_noPromise`). -/
def powerBootRes [KernelMap] (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn : Nat → IProp GF) (E : EraGS) (gen : Nat)
    (σ : MState) : IProp GF := iprop%
  (∃ r : BitVec 44, E.kptRootName ↪VAR r) ∗ genCertAt gen E ∗ powerBootRows Mof Rb Tn E gen σ

/-- The power-on's resources before the registry, with the registry's record, are the boot
resources. -/
theorem powerBootRes_of_0 [KernelMap] (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn : Nat → IProp GF) (E : EraGS) (gen : Nat)
    (σ : MState) :
    powerBootRes0 Mof Rb Tn E gen σ ∗ CrashRegistry.registry (eraSpec gen) E.regNames
      ⊢@{IProp GF} powerBootRes Mof Rb Tn E gen σ := by
  unfold powerBootRes0 powerBootRes genCertAt
  iintro ⟨⟨Hr, Hc, Hrows⟩, Hreg⟩
  iframe Hr Hc Hreg Hrows

end group

/-! ## The weakest preconditions the power thread forks

The power-on forks threads of an era that is not the ambient one, so its rule names the threads'
weakest preconditions at a generation and an era (`hartWPAt`, `devWPAt`).  The ambient forms
`wpHartAt` and `wpDevAt` are their cases at the ambient generation and era (`wpHartAt_eq`,
`wpDevAt_eq`).  The uniform forms the main tree's rule names, `hartWP` and `devWP`, are the
weakest preconditions of a forked thread (`forkWP`), at every thread and every counts, at the
empty bill. -/

section group
variable [MachGroupGS GF]

/-- The weakest precondition of hart `cpu` of generation `gen`, era `E`, at thread `i`, the counts
`c` and the bill `B`, with `m` left of its cycle: given the era's certificate, the counts of the
assumptions thread `i` owns, the receipts of the hart's floors for the grants of visibility those
counts record (task M2f) and half of the record of its bill, Lantana's weakest precondition. -/
def hartWPAt (gen : Nat) (E : EraGS) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (cpu : CPU) (m : SailM Unit) : IProp GF :=
  iprop(genCertAt gen E -∗ Fair.countsOn (thOwns i) c -∗ freshRcptsAt E i c cpu -∗
    billIs i B -∗ lWP (Expr.hart gen cpu m) @ i; ⊤ {{ fun v : Val => nomatch v }})

/-- The weakest precondition of device `d`'s task `tid` of generation `gen`, era `E`, at thread
`i`, the counts `c` and the bill `B`, with `m` left to run: as `hartWPAt`. -/
def devWPAt (gen : Nat) (E : EraGS) (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds)
    (d : DevId) (tid : TaskId) (m : DevProg d) : IProp GF :=
  iprop(genCertAt gen E -∗ Fair.countsOn (thOwns i) c -∗
    billIs i B -∗ lWP (Expr.dev gen d tid m) @ i; ⊤ {{ fun v : Val => nomatch v }})

/-- `hartWPAt` gives Lantana's weakest precondition at any postcondition. -/
theorem hartWPAt_lwp {gen : Nat} {E : EraGS} {i : ThreadId} {c : Fairness.Idx → Nat}
    {B : OblIds} {cpu : CPU} {m : SailM Unit} (Ψ : Val → IProp GF) :
    hartWPAt gen E i c B cpu m ⊢@{IProp GF} genCertAt gen E -∗
      Fair.countsOn (thOwns i) c -∗ freshRcptsAt E i c cpu -∗ billIs i B -∗
      lWP (Expr.hart gen cpu m) @ i; ⊤ {{ Ψ }} := by
  iintro Hw #Hc Hcs #Hr Hb
  iapply lwp_mono (Φ := fun v : Val => nomatch v) (fun v => nomatch v)
  iunfold hartWPAt at Hw
  iapply Hw $$ Hc Hcs Hr Hb

/-- `devWPAt` gives Lantana's weakest precondition at any postcondition. -/
theorem devWPAt_lwp {gen : Nat} {E : EraGS} {i : ThreadId} {c : Fairness.Idx → Nat}
    {B : OblIds} {d : DevId} {tid : TaskId} {m : DevProg d} (Ψ : Val → IProp GF) :
    devWPAt gen E i c B d tid m ⊢@{IProp GF} genCertAt gen E -∗
      Fair.countsOn (thOwns i) c -∗ billIs i B -∗
      lWP (Expr.dev gen d tid m) @ i; ⊤ {{ Ψ }} := by
  iintro Hw #Hc Hcs Hb
  iapply lwp_mono (Φ := fun v : Val => nomatch v) (fun v => nomatch v)
  iunfold devWPAt at Hw
  iapply Hw $$ Hc Hcs Hb

end group

/-- The weakest precondition of a hart forked at the id `j`: at every counts, at the empty bill.
The main tree's `hartWP` was Iris-Lean's weakest precondition of the hart, at no thread.  Since
task M2b a hart's proof is at its thread (`threadId`), so the form the power thread forks is at
the thread's id too. -/
def hartWP (gen : Nat) (j : ThreadId) (cpu : CPU) (m : SailM Unit) : IProp GF :=
  forkWPAt j (Expr.hart gen cpu m)

/-- A hart at its cycle boundary, as the power thread forks it at the id `j`. -/
theorem hartWP_loop (gen : Nat) (j : ThreadId) (cpu : CPU) :
    hartWP (GF := GF) gen j cpu (pure ()) = forkWPAt j (Loop gen cpu) := rfl

section group
variable [MachGroupGS GF]

/-- The forked form at the id `i` gives `hartWPAt` at `i`, zero counts and the empty bill. -/
theorem hartWPAt_of_hartWP {gen : Nat} {E : EraGS} {i : ThreadId}
    {cpu : CPU} {m : SailM Unit} :
    hartWP gen i cpu m ⊢@{IProp GF} hartWPAt gen E i (fun _ => 0) ∅ cpu m := by
  iintro Hw
  iunfold hartWPAt
  iintro #- Hc #- Hb
  iunfold hartWP at Hw
  iunfold forkWPAt at Hw
  iapply Hw $$ Hc Hb

/-- The uniform form gives `devWPAt` at the empty bill. -/
theorem devWPAt_of_devWP {gen : Nat} {E : EraGS} {i : ThreadId} {c : Fairness.Idx → Nat}
    {d : DevId} {tid : TaskId} {m : DevProg d} :
    devWP gen d tid m ⊢@{IProp GF} devWPAt gen E i c ∅ d tid m := by
  iintro Hw
  iunfold devWPAt
  iintro #- Hc Hb
  iunfold devWP at Hw
  iunfold forkWP at Hw
  iapply Hw $$ %i %c Hc Hb

end group

/-- The power thread's weakest precondition at thread `i`. -/
def wpPower (i : ThreadId) : IProp GF :=
  lWP Expr.power @ i; ⊤ {{ fun v : Val => nomatch v }}

/-- The forked threads' records at a power-on of generation `gen` with the pool of length `n`:
for each forked thread, at its id `n + k`, the registry's record of its children, none yet, and
half of the record of its bill, empty.  With them the client makes promises under the forked
threads (`CrashRegistry.promise_create`, `bill_obl_new`). -/
def forkedRecs (γr : CrashRegistry.Names) (gen n : Nat) : IProp GF :=
  iprop([∗list] k ∈ List.range (powerFork gen).length,
    CrashRegistry.kids γr (.thread (n + k)) ∅ ∗ billIs (n + k) ∅)

section group
variable [MachGroupGS GF]

/-- What the client owes for the threads a power-on of generation `gen`, era `E`, forks at the ids
`n + k`: for each hart and each device root, half of the record of a bill `B` and its weakest
precondition at its id, zero counts and `B`, at its loop boundary. -/
def forkedWPs (gen : Nat) (E : EraGS) (n : Nat) : IProp GF :=
  iprop(([∗list] k ↦ cpu ∈ cpus, ∃ B : OblIds,
      billIs (n + k) B ∗ hartWPAt gen E (n + k) (fun _ => 0) B cpu (pure ())) ∗
    ([∗list] k ↦ d ∈ DevId.all, ∃ B : OblIds,
      billIs (n + cpus.length + k) B ∗
        devWPAt gen E (n + cpus.length + k) (fun _ => 0) B d rootTask (pure ())))

end group

/-! ## The hooks -/

theorem registryOk_insert {R : RegMapF EraGS} {n : Nat} (h : registryOk R n) (E : EraGS) :
    registryOk (insert R n E) (n + 1) := by
  intro k
  by_cases hk : k = n
  · subst hk
    rw [get?_insert_eq rfl]
    simp
  · rw [get?_insert_ne (Ne.symm hk), h k]
    omega

theorem registryOk_none {R : RegMapF EraGS} {n : Nat} (h : registryOk R n) :
    get? R n = none := by
  have := h n
  cases hh : get? R n
  · rfl
  · rw [hh] at this
    simp at this

/-- The event a power arm emits: `PowerOff` with the power on, `PowerOn` with
it off. -/
def powerEv (on : Bool) : Obs := if on then .powerOff else .powerOn

/-- What the client's trace hook yields at a power event: nothing at a
power loss (it starts no era), the era's founded console claim and the
era's turn `Tn` (Rocq `Hobs`'s on-arm, lane CONS-IO milestone F) at a
power-on, both at the era number `obsBoots h + 1` of the post-event
history; beside them (NI M2-W2d) the era's origin ticket and (NI M2-X1) the
era's registration ticket `uEraTok`, at the same era number
(`obsBoots (h ++ [.powerOn])`). -/
def powerYield (Tn : Nat → IProp GF) (on : Bool) (h : List Obs) : IProp GF :=
  if on then iprop(emp)
  else iprop(MachFixedGS.consRes (GF := GF) (obsBoots h + 1) [] ⟨[], [], [], none⟩ ∗
    Tn (obsBoots h + 1) ∗ MachFixedGS.uClaimO (GF := GF) ∗
    MachFixedGS.uEraTok (GF := GF) (obsBoots h + 1))

section group
variable [MachGroupGS GF]

/-- **The trace hook** (`wp_power`'s `Hobs`): at a power event, from the history `h` with the
power at `on`, the client moves the machine's half of the history by the event, with the durable
disk lent; at a power-on it also yields the era's console claim, its turn and its two
tickets. -/
def TraceHook (Tn : Nat → IProp GF) : Prop :=
  ∀ (h : List Obs) (on : Bool) (dk : Nat → BitVec 8), traceShape h on →
    diskFixedAuth dk ∗ ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (diskFixedAuth dk ∗ ▷ MachFixedGS.obsPred (GF := GF) ∗
        obsHalf (h ++ [powerEv on]) ∗ powerYield Tn on h)

/-- **The other hooks of `wp_power`**, with their statements there: the crash predicate's pure
projection at the durable disk (`proj`, `Hproj`); the custody swap of the era's mirror, lent the
era's turn (`swap`, `Hswap`); the trace slot's return path (`back`, `Hback`); the user-boundary
hooks (`userExit`, `userEnter`). -/
structure PowerHooks (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF) : Prop where
  proj : ∀ dk : Nat → BitVec 8,
    diskFixedAuth dk ∗ ▷ MachFixedGS.crashPred (GF := GF) ⊢@{IProp GF}
      ◇ (diskFixedAuth dk ∗ ▷ MachFixedGS.crashPred (GF := GF) ∗ ⌜Ppure dk⌝)
  swap : ∀ (E : EraGS) (gen : Nat) (dk : Nat → BitVec 8),
    eraRegistered gen E ∗ genStarted gen ∗ startAuth (gen + 1) ∗ diskFixedAuth dk ∗
      (E.mirrorName ↪VAR (Mof dk)) ∗ MachFixedGS.crashPred (GF := GF) ∗ Tn (gen + 1)
    ⊢@{IProp GF} |==> ◇ (startAuth (gen + 1) ∗ diskFixedAuth dk ∗
      ▷ MachFixedGS.crashPred (GF := GF) ∗
      (E.mirrorName ↪VAR{.own (1 : Qp).half} (Mof dk)) ∗ swapLb (gen + 1) ∗ Rb gen dk ∗
      Tn' (gen + 1))
  back : ∀ h : List Obs,
    ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [Obs.powerOn]) ∗
        Tn' (obsBoots h + 1) ⊢@{IProp GF}
      |==> ◇ (▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [Obs.powerOn]) ∗
        Tn'' (obsBoots h + 1))
  userExit : ∀ (h : List Obs) (e : Obs), isUExit e = true →
    ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [e]) ∗
        MachFixedGS.uClaimR (GF := GF) h.length ∗
        MachFixedGS.uClaimX (GF := GF) h.length e)
  userEnter : ∀ (h : List Obs) (e : Obs) (ox : Option (Nat × Obs)), isUEnter e = true →
    MachFixedGS.uFit (GF := GF) ox e →
    (∀ i x, ox = some (i, x) → i < h.length ∧ h[i]? = some x) →
    uClaimFor (GF := GF) ox ∗ MachFixedGS.uEvid (GF := GF) ox e ∗
    ▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf h ⊢@{IProp GF}
      |==> ◇ (▷ MachFixedGS.obsPred (GF := GF) ∗ obsHalf (h ++ [e]))

/-- **The boot, with the client's first promises** (`wp_power`'s `Hboot`, extended).  At a
power-on of generation `gen`, era `E`, at the booted machine `σ`, with the forked threads at the
ids `n + k`, the client is handed the trace invariant, the boot resources before the registry,
the era's registry opened with no promise, and the forked threads' records.  In a model update
at the mask `⊤ \ ↑erasN` (the eras' always formula is open) it makes its first promises and
gives back the registry opened at their tags with the link at those tags.  Once the base has
registered it, the client is handed the era's whole certificate and gives back the forked
threads' weakest preconditions.  The promises are made before the threads run, so a link that
says "this promise is pending" holds from the era's first moment. -/
def BootHook [KernelMap] (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn'' : Nat → IProp GF) : Prop :=
  ∀ (n : Nat) (E : EraGS) (gen : Nat) (σ : MState), bootFacts σ →
    (∃ ds0 : DevStates, σ.devs = ds0.reset) → Ppure (diskOf σ.devs) →
    obsInv ∗ powerBootRes0 Mof Rb Tn'' E gen σ ∗
      CrashRegistry.opened (eraSpec gen) E.regNames ∅ ∗ forkedRecs E.regNames gen n ⊢@{IProp GF}
    |={⊤ \ ↑erasN}=>m ∃ tags : OblMap (MachGroupGS.Tag (GF := GF)),
      CrashRegistry.opened (eraSpec gen) E.regNames tags ∗ (eraSpec gen).link tags ∗
      (genCertAt gen E -∗ |={⊤}=>m forkedWPs gen E n)

end group

/-! ## The pool and the power mirror at the power events -/

/-- With the power off, every thread of the pool is of an older generation than the state's. -/
theorem PoolGens.lt_of_off {g : GState} {tp : ThreadPool Expr} (h : PoolGens g tp)
    (hp : g.pow = false) {j : ThreadId} {e : Expr} {n : Nat} (hj : tp[j]? = some e)
    (hn : e.genOf = some n) : n < g.gen := by
  obtain ⟨h1, h2⟩ := h j e n hj hn
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact h
  · rw [h2 h] at hp
    cases hp

/-- The threads a power-on forks are of the generation of the power-on. -/
theorem powerFork_genOf {gen : Nat} : ∀ e ∈ powerFork gen, e.genOf = some gen := by
  intro e he
  simp only [powerFork, List.mem_append, List.mem_map] at he
  rcases he with ⟨cpu, -, rfl⟩ | ⟨d, -, rfl⟩ <;> rfl

/-- The threads of generation `n` in a pool with threads of generation `n` appended, when the
pool had none, are the appended ids. -/
theorem eraThreads_append_fresh (n : Nat) (tp l : ThreadPool Expr)
    (h1 : ∀ (j : ThreadId) (e : Expr), tp[j]? = some e → e.genOf ≠ some n)
    (h2 : ∀ e ∈ l, e.genOf = some n) :
    eraThreads n (tp ++ l) = (List.range l.length).map (tp.length + ·) := by
  unfold eraThreads
  rw [List.length_append, List.range_add, List.filter_append]
  have hA : (List.range tp.length).filter
      (fun j => ((tp ++ l)[j]?.bind Expr.genOf) == some n) = [] := by
    refine List.filter_eq_nil_iff.mpr fun j hj => ?_
    have hlt := List.mem_range.mp hj
    rw [List.getElem?_append_left hlt]
    cases he : tp[j]? with
    | none => simp
    | some e => simpa using h1 j e he
  have hB : ((List.range l.length).map (tp.length + ·)).filter
      (fun j => ((tp ++ l)[j]?.bind Expr.genOf) == some n) =
        (List.range l.length).map (tp.length + ·) := by
    refine List.filter_eq_self.mpr fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    have hk' := List.mem_range.mp hk
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hk']
    simpa using h2 _ (List.getElem_mem hk')
  rw [hA, hB, List.nil_append]

/-- At a power-on, the threads of the power-on's generation are exactly the forked ones: the
next ids. -/
theorem eraThreads_powerOn {g : GState} {tp : ThreadPool Expr} {i : ThreadId}
    (h : PoolGens g tp) (hp : g.pow = false) (hi : tp[i]? = some .power) :
    eraThreads g.gen (tp.set i .power ++ powerFork g.gen) =
      (List.range (powerFork g.gen).length).map (tp.length + ·) := by
  rw [eraThreads_append_fresh _ _ _ ?_ fun e he => powerFork_genOf e he, List.length_set]
  intro j e hj hn
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at hj
    cases hj
    cases hn
  · rw [List.getElem?_set_ne hij] at hj
    exact Nat.lt_irrefl _ (h.lt_of_off hp hj hn)

/-- After a power-on, no thread of the pool is of a later generation than the state's, and the
power is on. -/
theorem PoolGens.powerOn {g g₂ : GState} {tp : ThreadPool Expr} {i : ThreadId}
    (h : PoolGens g tp) (hb : bootShape g g₂) (hi : tp[i]? = some .power) :
    PoolGens g₂ (tp.set i .power ++ powerFork g.gen) := by
  intro j e n hj hn
  rw [hb.1, hb.2.1]
  refine ⟨?_, fun _ => rfl⟩
  have hlen : (tp.set i Expr.power).length = tp.length := List.length_set ..
  by_cases hjl : j < tp.length
  · have hj' : (tp.set i Expr.power)[j]? = some e := by
      rw [← List.getElem?_append_left (l₂ := powerFork g.gen) (by rw [hlen]; exact hjl)]; exact hj
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at hj'
      cases hj'
      cases hn
    · rw [List.getElem?_set_ne hij] at hj'
      exact (h j e n hj' hn).1
  · rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_of_not_lt hjl)] at hj
    rw [powerFork_genOf e (List.mem_of_getElem? hj)] at hn
    cases hn
    exact Nat.le_refl _

/-- After a cut, no thread of the pool is of the new generation, and the power is off. -/
theorem PoolGens.cut {g : GState} {tp : ThreadPool Expr} {i : ThreadId} (h : PoolGens g tp)
    (hi : tp[i]? = some .power) :
    PoolGens { g with gen := g.gen + 1, pow := false } (tp.set i .power ++ []) := by
  intro j e n hj hn
  rw [List.append_nil] at hj
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at hj
    cases hj
    cases hn
  · rw [List.getElem?_set_ne hij] at hj
    have := (h j e n hj hn).1
    refine ⟨Nat.le_succ_of_le this, fun he => ?_⟩
    simp only at he
    omega

/-- A thread is crashed exactly when it is the power thread or of a generation that is not
live. -/
theorem crashed_iff (e : Expr) (g : GState) :
    Lantana.Crash.crashed e g ↔ ∀ n, e.genOf = some n → ¬ threadLive g n := by
  cases e with
  | hart gen cpu m => exact ⟨fun h n hn => (by cases hn; exact h), fun h => h gen rfl⟩
  | dev gen d tid m => exact ⟨fun h n hn => (by cases hn; exact h), fun h => h gen rfl⟩
  | power => exact ⟨fun _ n hn => (by cases hn), fun _ => trivial⟩

/-- A power-on keeps every thread's status: before it every thread is crashed, the power being
off; after it the old ones are still crashed, being of older generations, and the forked ones
are new and live. -/
theorem crashed_powerOn {g g₂ : GState} {tp : ThreadPool Expr} {i : ThreadId}
    (h : PoolGens g tp) (hp : g.pow = false) (hb : bootShape g g₂) (hi : tp[i]? = some .power) :
    Lantana.Cfg.Crashed (tp.set i .power ++ powerFork g.gen, g₂) = Lantana.Cfg.Crashed (tp, g) := by
  refine Lantana.Cfg.crashed_eq_of_iff fun j => ?_
  have hlen : (tp.set i Expr.power).length = tp.length := List.length_set ..
  by_cases hj : j < tp.length
  · have hj' : (tp.set i .power ++ powerFork g.gen)[j]? = (tp.set i .power)[j]? :=
      List.getElem?_append_left (by rw [hlen]; exact hj)
    unfold Lantana.Cfg.Crashed
    simp only [hj']
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hi]
      exact ⟨fun _ => ⟨_, rfl, trivial⟩, fun _ => ⟨_, rfl, trivial⟩⟩
    · rw [List.getElem?_set_ne hij]
      constructor
      · rintro ⟨e, he, -⟩
        refine ⟨e, he, (crashed_iff e g).2 fun n hn hl => ?_⟩
        rw [hl.1] at hp
        cases hp
      · rintro ⟨e, he, -⟩
        refine ⟨e, he, (crashed_iff e g₂).2 fun n hn hl => ?_⟩
        have := h.lt_of_off hp he hn
        rw [← hl.2, hb.1] at this
        exact Nat.lt_irrefl _ this
  · constructor
    · rintro ⟨e, he, hc⟩
      exfalso
      rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_of_not_lt hj)] at he
      have hg := powerFork_genOf e (List.mem_of_getElem? he)
      exact (crashed_iff e g₂).1 hc g.gen hg ⟨hb.2.1, hb.1⟩
    · rintro ⟨e, he, -⟩
      rw [List.getElem?_eq_some_iff] at he
      exact absurd he.1 hj

/-- A thread that is not crashed is of the state's generation. -/
theorem mem_eraThreads_of_not_crashed {g : GState} {tp : ThreadPool Expr} {j : ThreadId}
    (hj : j < tp.length) (h : ¬ Lantana.Cfg.Crashed (tp, g) j) : j ∈ eraThreads g.gen tp := by
  unfold eraThreads
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩
  obtain ⟨e, he⟩ : ∃ e, tp[j]? = some e := ⟨_, List.getElem?_eq_getElem hj⟩
  have hnc : ¬ Lantana.Crash.crashed e g := fun hc => h ⟨e, he, hc⟩
  rw [crashed_iff] at hnc
  have hgen : ∃ n, e.genOf = some n ∧ threadLive g n := by
    cases e with
    | hart gen cpu m => exact ⟨gen, rfl, Classical.not_not.mp fun h => hnc fun n hn => by cases hn; exact h⟩
    | dev gen d tid m => exact ⟨gen, rfl, Classical.not_not.mp fun h => hnc fun n hn => by cases hn; exact h⟩
    | power => exact absurd (fun n hn => by cases hn) hnc
  obtain ⟨n, hn, hl⟩ := hgen
  simp [he, hn, hl.2]

section mirror

/-- Two shares of the power mirror agree. -/
theorem powerVar_agree {q q' : Qp} {n n' : Nat} {on on' : Bool} :
    powerVar (GF := GF) q n on ⊢ powerVar q' n' on' -∗ ⌜n = n' ∧ on = on'⌝ := by
  unfold powerVar
  iintro H1 H2
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H1 H2
  ipureintro
  exact Prod.mk.inj h

/-- The power mirror in its three shares: the state interpretation's half, the power thread's
quarter, the eras' always formula's quarter. -/
theorem powerVar_split (n : Nat) (on : Bool) :
    powerVar (GF := GF) 1 n on ⊢
      powerVar (1 : Qp).half n on ∗ powerVar (1 : Qp).half.half n on ∗
        powerVar (1 : Qp).half.half n on := by
  unfold powerVar
  iintro H
  have h1 := ghost_var_split (GF := GF) (MachFixedGS.powerName (GF := GF)) ((n, on) : Nat × Bool)
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h1
  have h2 := ghost_var_split (GF := GF) (MachFixedGS.powerName (GF := GF)) ((n, on) : Nat × Bool)
    (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half] at h2
  icases h1 $$ H with ⟨H1, H2⟩
  icases h2 $$ H2 with ⟨H2, H3⟩
  iframe H1 H2 H3

/-- The three shares of the power mirror move together. -/
theorem powerVar_update {n₁ n₂ n₃ : Nat} {on₁ on₂ on₃ : Bool} (n : Nat) (on : Bool) :
    powerVar (GF := GF) (1 : Qp).half n₁ on₁ ⊢ powerVar (1 : Qp).half.half n₂ on₂ -∗
      powerVar (1 : Qp).half.half n₃ on₃ ==∗
      powerVar (1 : Qp).half n on ∗ powerVar (1 : Qp).half.half n on ∗
        powerVar (1 : Qp).half.half n on := by
  iintro H1 H2 H3
  ihave %h12 := powerVar_agree $$ H1 H2
  ihave %h13 := powerVar_agree $$ H1 H3
  obtain ⟨rfl, rfl⟩ := h12
  obtain ⟨rfl, rfl⟩ := h13
  unfold powerVar
  have h2 := ghost_var_split (GF := GF) (MachFixedGS.powerName (GF := GF)) ((n₁, on₁) : Nat × Bool)
    (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half] at h2
  ihave H23 : MachFixedGS.powerName (GF := GF) ↪VAR{.own ((1 : Qp).half.half + (1 : Qp).half.half)}
      ((n₁, on₁) : Nat × Bool) $$ [H2 H3]
  · iapply ((ghost_var_fractional (GF := GF) _ _).fractional _ _).2
    iframe H2 H3
  rw [Qp.half_add_half (1 : Qp).half]
  imod ghost_var_update_halves ((n, on) : Nat × Bool) _ _ _ $$ H1 H23 with ⟨H1, H23⟩
  have h3 := ghost_var_split (GF := GF) (MachFixedGS.powerName (GF := GF)) ((n, on) : Nat × Bool)
    (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half] at h3
  icases h3 $$ H23 with ⟨H2, H3⟩
  imodintro
  iframe H1 H2 H3

end mirror

/-- The state interpretation's part for the eras' groups pins the state's generation and power
bit against a share of the power mirror. -/
theorem eraGroupInterp_pin {q : Qp} {n : Nat} {on : Bool} {g : GState}
    {tp : ThreadPool Expr} :
    powerVar (GF := GF) q n on ∗ eraGroupInterp g tp ⊢
      ⌜g.gen = n ∧ g.pow = on⌝ ∗ powerVar q n on ∗ eraGroupInterp g tp := by
  unfold eraGroupInterp
  iintro ⟨Hv, %h, Hv2, Hm⟩
  ihave %hh := powerVar_agree $$ Hv2 Hv
  iframe Hv Hv2 Hm
  isplitr
  · ipureintro
    exact hh
  · ipureintro
    exact h

/-! ## The cut -/

section group
variable [MachGroupGS GF]

/-- **The cut**, one step on Lantana's late lifting lemma: `CrashRegistry.crash_open` before the
step and `CrashRegistry.crash_close_si` after it, with "generation `g` is over" as the fact that
meets every goal.  The power thread holds the eras' always formula, the trace invariant, the
certificate of the current era `g`, `E` (which holds the record of its registry), and its quarter
of the power mirror at `g` with the power on.  Given the trace hook and a continuation under the
step's later, it has its weakest precondition. -/
def PowerCutRule : Prop :=
  ∀ (Tn : Nat → IProp GF), TraceHook Tn →
    ∀ (i : ThreadId) (g : Nat) (E : EraGS),
      erasAlways ∗ obsInv ∗ genCertAt g E ∗ powerVar (1 : Qp).half.half g true ∗
        ▷ (powerVar (1 : Qp).half.half (g + 1) false -∗ genDead g -∗ wpPower i)
      ⊢@{IProp GF} wpPower i

/-- **The cut.**  Before the step, at `⊤`: the power mirror's agreement shows that the state is
at generation `g`, power on, and the state interpretation's era is `E`; the outer half of the
record of members comes out of the state interpretation; the trace hook runs in the trace
invariant; the eras' always formula is opened; `crash_open` opens the registry at `⊤ \ ↑erasN`
and takes what the crash needs.  The registry cannot be dead: `genDead g` contradicts the
generation counter.  The step: the power goes off and the generation becomes `g + 1`.  After the
step's later: the counter is bumped, which gives `genDead g`; the power mirror's three shares
move to `(g + 1, off)`; `crash_close_si` closes the registry dead, discharges every promise of
the group with `genDead g`, and hands in the members' emptied nodes as the nodes of the threads
the cut crashes, every one of them a member; the state interpretation is rebuilt at the power
off, and the eras' always formula is closed with the power off. -/
theorem powerCut : PowerCutRule (GF := GF) := by
  intro Tn Hobs i g E
  iintro ⟨#Hea, #Hoinv, #Hcert, Hpv, HK⟩
  iunfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %hK %hi Hs
  change tp[i]? = some Expr.power at hi
  rw [stateInterp_eq]
  icases Hs with ⟨Hσ, Hobsi, Hl, Hgi⟩
  -- the power mirror pins the state at `(g, on)`
  icases eraGroupInterp_pin $$ [Hpv Hgi] with ⟨%⟨hg, hp⟩, Hpv, Hgi⟩
  · iframe Hpv Hgi
  subst hg
  rw [eraGroupInterp_true hp]
  icases Hgi with ⟨%hpg, Hpv2, %E', #HregE', Hmem⟩
  iunfold genCertAt at Hcert
  icases Hcert with ⟨#Hc0, #Hreg⟩
  iunfold genCertAt0 at Hc0
  icases Hc0 with ⟨#Hborn, #Hstarted, #HregE⟩
  unfold powerInterp diskFixedInterp
  icases Hσ with ⟨Hgen, Hstart, ⟨%R, HR, %Hok, Hcur⟩, Hdisk⟩
  -- the state interpretation's era is the certificate's
  ihave %h1 := eraRegistered_lookup _ _ _ $$ HR HregE
  ihave %h2 := eraRegistered_lookup _ _ _ $$ HR HregE'
  have hEE : E' = E := by
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  subst hEE
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  -- the trace hook, at `⊤`
  iunfold obsInterp at Hobsi
  icases Hobsi with ⟨%hwf, Ha⟩
  iunfold obsAuth at Ha
  icases Ha with ⟨Hhalf, Hhist⟩
  have hsh : traceShape es true := hp ▸ hwf.1
  iunfold obsInv at Hoinv
  imod inv_acc (E := ⊤) (N := obsN) (P := MachFixedGS.obsPred (GF := GF)) CoPset.subseteq_top
    $$ Hoinv with ⟨HP, Hoclose⟩
  imod Hobs es true (diskOf σ.m.devs) hsh $$ [Hdisk HP Hhalf] with >⟨Hdisk, HP, Hhalf, -⟩
  · iframe Hdisk HP Hhalf
  imod Hoclose $$ HP
  imod obsHistAuth_step es (es ++ [powerEv true]) (List.prefix_append _ _) $$ Hhist with Hhist
  -- the eras' always formula, then the registry for the crash
  iunfold erasAlways at Hea
  imod alwaysIGuar_acc (fun _ _ => CoPset.mem_full) $$ Hea with ⟨Hcont, Heclose⟩
  imod CrashRegistry.crash_open (eraGroupN_subset_diff_erasN σ.gen) $$ Hreg Hmem
    with (⟨#HD, -⟩ | ⟨%tags, -, Hcr⟩)
  · rw [eraSpec_dead]
    ihave %h := genAuth_dead _ _ $$ Hgen HD
    exact absurd h (Nat.lt_irrefl _)
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, _, _, primStep_power_off hp⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨rfl, hst⟩ := primStep_power_inv hstep
  rcases hst with ⟨-, rfl, rfl, rfl⟩ | ⟨hp', -⟩
  rotate_left
  · rw [hp] at hp'
    cases hp'
  rw [show Iris.ProgramLogic.EvContext.fill K Expr.power = Expr.power from rfl]
  imod Fair.countsOn_false (GF := GF) (fun _ : Fairness.Idx => 0) with Hc0
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Fairness.Idx => False), (fun _ => 0)
  iframe Hc0
  isplitr
  · ipureintro
    intro f hown hen
    have hown' : Fairness.Idx.owner f = i := hown
    exact absurd (hown' ▸ Fairness.Idx.live hen) (Fairness.Sched.not_active_power (c := (tp, σ)) hi)
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - -
  iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro -
  -- after the step: the generation is over
  imod genAuth_bump _ $$ Hgen with Hgen
  icases persistent_entails_left (genAuth_get_dead (σ.gen + 1) σ.gen (Nat.lt_succ_self _)) $$ Hgen
    with ⟨Hgen, #HD⟩
  iunfold erasContent at Hcont
  icases Hcont with ⟨%n0, %on0, Hpv3, -⟩
  imod powerVar_update (σ.gen + 1) false $$ Hpv2 Hpv Hpv3 with ⟨Hpv2, Hpv, Hpv3⟩
  have hφ : ∀ j, j < tp.length + ([] : List Expr).length →
      (¬ Lantana.Cfg.Crashed (tp, σ) j ∧
        Lantana.Cfg.Crashed (tp.set i .power ++ [], { σ with gen := σ.gen + 1, pow := false }) j) →
      j ∈ eraThreads σ.gen tp :=
    fun j hj h => mem_eraThreads_of_not_crashed (by simpa using hj) h.1
  ihave #HD' : (eraSpec (GF := GF) σ.gen).dead $$ [HD]
  · rw [eraSpec_dead]
    iexact HD
  iapply CrashRegistry.crash_close_si (E₁ := ⊤ \ ↑erasN)
    (fun p hp => eraGroupN_subset_diff_erasN σ.gen p (nclose_subseteq _ _ p hp))
    (guar_genDead_eraSpec σ.gen) hφ $$ Hcr HD HD'
  imodintro
  isplitl [Hgen Hstart HR Hcur Hdisk Hhalf Hhist Hl HG Hpv2]
  · rw [stateInterp_eq]
    isplitl [Hgen Hstart HR Hcur Hdisk]
    · unfold powerInterp diskFixedInterp
      rw [show startCount { σ with gen := σ.gen + 1, pow := false } = startCount σ by
        simp [startCount, hp]]
      iframe Hgen Hstart Hdisk
      iexists R
      iframe HR
      isplit
      · ipureintro
        exact Hok
      · rw [eraCur_false (g := { σ with gen := σ.gen + 1, pow := false }) rfl]
        itrivial
    isplitl [Hhalf Hhist]
    · rw [show powerEv true = Obs.powerOff from rfl]
      iapply obsInterp_close _ _ _ _ _ _ es hstep hwf
      iunfold obsAuth
      iframe Hhalf Hhist
    isplitl [Hl HG]
    · rw [List.append_nil]
      iapply Hl $$ HG
    · rw [eraGroupInterp_false (g := { σ with gen := σ.gen + 1, pow := false }) rfl]
      iframe Hpv2
      ipureintro
      exact PoolGens.cut hpg hi
  iintro - - -
  imod Heclose $$ [Hpv3] with -
  · inext
    iunfold erasContent
    iexists (σ.gen + 1), false
    iframe Hpv3
    iunfold erasCase
    itrivial
  imodintro
  isplitl
  · ihave Hw := HK $$ Hpv HD
    iunfold wpPower at Hw
    iexact Hw
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

end group

/-! ## The forked threads at a power-on -/

/-- The trace invariant's namespace is apart from the eras' always formula's. -/
theorem obsN_subset_diff_erasN : (↑obsN : CoPset) ⊆ ⊤ \ ↑erasN := by
  intro p hp
  refine Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : "obs" ≠ "eras") p ⟨hp, h'⟩

/-- The crash invariant's namespace is apart from the eras' always formula's and the trace
invariant's. -/
theorem crashN_subset_diff_erasN_obsN : (↑crashN : CoPset) ⊆ (⊤ \ ↑erasN) \ ↑obsN := by
  intro p hp
  refine Std.LawfulSet.mem_diff.mpr ⟨Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩,
    fun h' => ?_⟩
  · exact ndot_ne_disjoint nroot (by decide : "crash" ≠ "eras") p ⟨hp, h'⟩
  · exact ndot_ne_disjoint nroot (by decide : "crash" ≠ "obs") p ⟨hp, h'⟩

/-- The forked threads' nodes, at the ids the step gives them, are the nodes of the list of
those ids. -/
theorem forked_nodes (n k : Nat) :
    ([∗list] j ∈ List.range k, thActive (n + j) ∗ thKids (n + j) ∅) ⊢@{IProp GF}
      [∗list] j ∈ (List.range k).map (n + ·), thActive j ∗ thKids j ∅ := by
  rw [BigSepL.bigSepL_map]

/-- The registry's records of the forked threads' children and the halves of the records of
their bills are the forked threads' records. -/
theorem forkedRecs_intro (γr : CrashRegistry.Names) (gen n : Nat) :
    ([∗list] j ∈ (List.range (powerFork gen).length).map (n + ·),
        CrashRegistry.kids γr (.thread j) ∅) ∗
      ([∗list] j ∈ List.range (powerFork gen).length, billIs (n + j) ∅) ⊢@{IProp GF}
      forkedRecs γr gen n := by
  rw [BigSepL.bigSepL_map]
  iintro H
  unfold forkedRecs
  iapply BigSepL.bigSepL_sep_eqv.2 $$ H

section group
variable [MachGroupGS GF]

/-- **The forked threads run.**  With the era's certificate, what the client owes for the forked
threads and their counts at zero give the weakest preconditions Lantana's lifting lemma asks of
the threads a power-on forks, at their ids `n + j`. -/
theorem forkedWPs_lwp {gen : Nat} {E : EraGS} (n : Nat) (Ψ : ThreadId → Val → IProp GF) :
    genCertAt gen E ⊢@{IProp GF} forkedWPs gen E n -∗
      ([∗list] j ∈ List.range (powerFork gen).length,
        Fair.countsOn (thOwns (n + j)) (fun _ => 0)) -∗
      [∗list] j ↦ ef ∈ powerFork gen, lWP ef @ (n + j); ⊤ {{ Ψ (n + j) }} := by
  iintro #Hc Hw Hcs
  iunfold forkedWPs at Hw
  icases Hw with ⟨Hh, Hd⟩
  ihave Hcs := (bigSepL_range_length _ (powerFork gen)).1 $$ Hcs
  unfold powerFork
  icases BigSepL.bigSepL_append.1 $$ Hcs with ⟨Hch, Hcd⟩
  iapply BigSepL.bigSepL_append.2
  rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
  isplitl [Hh Hch]
  · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hh Hch]
    · iframe Hh Hch
    iapply BigSepL.bigSepL_impl $$ H
    imodintro
    iintro %k %cpu %_ ⟨⟨%B, Hb, Hwk⟩, Hck⟩
    unfold Loop
    iapply hartWPAt_lwp $$ Hwk Hc Hck [] Hb
    iapply freshRcptsAt_zero
  · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hd Hcd]
    · iframe Hd Hcd
    iapply BigSepL.bigSepL_impl $$ H
    imodintro
    iintro %k %d %_ ⟨⟨%B, Hb, Hwk⟩, Hck⟩
    rw [List.length_map, show n + (k + cpus.length) = n + cpus.length + k by omega]
    unfold DevLoop
    iapply devWPAt_lwp $$ Hwk Hc Hck Hb

end group

/-! ## The power-on -/

section group
variable [MachGroupGS GF]

/-- **The power-on**, one step on Lantana's late lifting lemma
(`lwp_lift_step_gen_si_late_owned`).  The power thread holds the eras' always formula, the trace
and crash invariants, and its quarter of the power mirror at generation `g` with the power off.
Given the hooks of xv6 and a continuation under the step's later, it has its weakest
precondition.  The continuation's first part, at `⊤ \ ↑erasN`, gets what the power-on hands
the boot client before the era's registry is registered, the registry opened with no promise
and the forked threads' records, and makes the first promises; its second part, given the
era's whole certificate, gives the forked threads' weakest preconditions and, from the power
thread's quarter at `(g, on)`, the power thread's next one. -/
def PowerOnRule [KernelMap] : Prop :=
  ∀ (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF),
    PowerHooks Ppure Mof Rb Tn Tn' Tn'' → TraceHook Tn →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar (1 : Qp).half.half g false ∗
        ▷ (∀ (n : Nat) (E : EraGS) (σ : MState), ⌜bootFacts σ⌝ -∗
          ⌜∃ ds0 : DevStates, σ.devs = ds0.reset⌝ -∗ ⌜Ppure (diskOf σ.devs)⌝ -∗
          powerBootRes0 Mof Rb Tn'' E g σ -∗ CrashRegistry.opened (eraSpec g) E.regNames ∅ -∗
          forkedRecs E.regNames g n -∗
          |={⊤ \ ↑erasN}=>m ∃ tags : OblMap (MachGroupGS.Tag (GF := GF)),
            CrashRegistry.opened (eraSpec g) E.regNames tags ∗ (eraSpec g).link tags ∗
            (genCertAt g E -∗ |={⊤}=>m (forkedWPs g E n ∗
              (powerVar (1 : Qp).half.half g true -∗ wpPower i))))
      ⊢@{IProp GF} wpPower i

/-- **The power-on.**  Before the step, at `⊤`: the power mirror's agreement shows that the state
is at generation `g`, power off; the eras' always formula is opened, then the trace invariant,
where the trace hook runs, then the crash invariant, where the projection runs.  The step forks
the era's threads at the ids `n + k`, `n` the pool's length.  After the step's later, in the
update that returns the state interpretation: the era's crash registry is started with the
forked threads' nodes (`CrashRegistry.alloc`), whose outer half of the record of members goes
to the state interpretation; the era's names are allocated as in the main tree, and the era is
registered with the registry's names; the custody swap and the trace slot's return path run;
the ledger gives the forked threads their entries and their counts at zero (`ledger_append`);
the power mirror's three shares move to `(g, on)`.  Then, in the model update: the crash and
trace invariants close; the continuation's first part makes the first promises; the registry
is registered with the link (`CrashRegistry.register`); the eras' always formula closes with
the record of the new registry; the continuation's second part gives the forked threads'
weakest preconditions and the power thread's. -/
theorem powerOn [KernelMap] : PowerOnRule (GF := GF) := by
  intro Ppure Mof Rb Tn Tn' Tn'' hk Hobs i g
  iintro ⟨#Hea, #Hoinv, #Hcinv, Hpv, HK⟩
  iunfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %hK %hi Hs
  change tp[i]? = some Expr.power at hi
  rw [stateInterp_eq]
  icases Hs with ⟨Hσ, Hobsi, Hl, Hgi⟩
  -- the power mirror pins the state at `(g, off)`
  icases eraGroupInterp_pin $$ [Hpv Hgi] with ⟨%⟨hg, hp⟩, Hpv, Hgi⟩
  · iframe Hpv Hgi
  subst hg
  rw [eraGroupInterp_false hp]
  icases Hgi with ⟨%hpg, Hpv2, -⟩
  unfold powerInterp diskFixedInterp
  icases Hσ with ⟨Hgen, Hstart, ⟨%R, HR, %Hok, -⟩, Hdisk⟩
  have hcount : startCount σ = σ.gen := by simp [startCount, hp]
  rw [hcount] at Hok
  rw [hcount]
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  iunfold obsInterp at Hobsi
  icases Hobsi with ⟨%hwf, Ha⟩
  iunfold obsAuth at Ha
  icases Ha with ⟨Hhalf, Hhist⟩
  have hsh : traceShape es false := hp ▸ hwf.1
  have hbt : obsBoots es = σ.gen := by
    have := hwf.2.1
    rw [hp] at this
    simpa using this
  -- the eras' always formula, open until the new registry is registered
  iunfold erasAlways at Hea
  imod alwaysIGuar_acc (fun _ _ => CoPset.mem_full) $$ Hea with ⟨Hcont, Heclose⟩
  -- the trace invariant, open across the step: the trace hook
  iunfold obsInv at Hoinv
  imod inv_acc (E := ⊤ \ ↑erasN) (N := obsN) (P := MachFixedGS.obsPred (GF := GF))
    obsN_subset_diff_erasN $$ Hoinv with ⟨HP, Hoclose⟩
  imod Hobs es false (diskOf σ.m.devs) hsh $$ [Hdisk HP Hhalf] with >⟨Hdisk, HP, Hhalf, Hyield⟩
  · iframe Hdisk HP Hhalf
  rw [show powerEv false = Obs.powerOn from rfl]
  imod obsHistAuth_step es (es ++ [Obs.powerOn]) (List.prefix_append _ _) $$ Hhist with Hhist
  rw [show powerYield Tn false es = iprop(MachFixedGS.consRes (GF := GF) (obsBoots es + 1) []
      ⟨[], [], [], none⟩ ∗ Tn (obsBoots es + 1) ∗ MachFixedGS.uClaimO (GF := GF) ∗
      MachFixedGS.uEraTok (GF := GF) (obsBoots es + 1)) from rfl, hbt]
  icases Hyield with ⟨Hyield, Hturn, Huo, Huet⟩
  -- the crash invariant, open across the step: the projection
  iunfold crashInv at Hcinv
  imod inv_acc (E := (⊤ \ ↑erasN) \ ↑obsN) (N := crashN) (P := MachFixedGS.crashPred (GF := GF))
    crashN_subset_diff_erasN_obsN $$ Hcinv with ⟨HPc, Hcclose⟩
  imod hk.proj (diskOf σ.m.devs) $$ [Hdisk HPc] with ⟨Hdisk, HPc, %hpure⟩
  · iframe Hdisk HPc
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, _, _, _, primStep_power_on hp (bootShape_bootWitness σ)⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨rfl, hst⟩ := primStep_power_inv hstep
  rcases hst with ⟨hp', -⟩ | ⟨-, rfl, rfl, hb⟩
  · rw [hp] at hp'
    cases hp'
  rw [show Iris.ProgramLogic.EvContext.fill K Expr.power = Expr.power from rfl]
  imod Fair.countsOn_false (GF := GF) (fun _ : Fairness.Idx => 0) with Hc0
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Fairness.Idx => False), (fun _ => 0)
  iframe Hc0
  isplitr
  · ipureintro
    intro f hown hen
    have hown' : Fairness.Idx.owner f = i := hown
    exact absurd (hown' ▸ Fairness.Idx.live hen) (Fairness.Sched.not_active_power (c := (tp, σ)) hi)
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - Hforks
  iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro -
  -- the era's crash registry, started with the forked threads' nodes
  icases forks_split tp.length _ $$ Hforks with ⟨Hnodes, HGs⟩
  ihave Hnodes := forked_nodes tp.length _ $$ Hnodes
  imod CrashRegistry.alloc (S := eraSpec σ.gen) _ $$ Hnodes with ⟨%γr, Hop, Hmem, Hkids⟩
  -- the new era's ghosts
  have hb' := hb
  obtain ⟨hgen, hpow', hbf, hdevs⟩ := hb'
  have hbf' := hbf
  obtain ⟨hmem0, hlog0, hhart0, _⟩ := hbf'
  imod (regs_alloc σ₂.m.regs) with ⟨%names, Hri, Hrc⟩
  imod (genHeap_init_names (L := PAddr) (V := Hist) (H := MemF) σ₂.m.mem)
    with ⟨%γh, %γm, Hheap, Hpts, _⟩
  imod (names_alloc (fun γ _ => iprop(MonoNat.auth_own γ (DFrac.own 1) (.ofNat 0) ∗
    MonoNat.lb_own γ (.ofNat 0))) (fun _ => mono0_alloc)) with ⟨%vn, Hv⟩
  imod (names_alloc (fun γ _ => MonoNat.auth_own γ (DFrac.own 1) (.ofNat 0))
    (fun _ => mono0_alloc')) with ⟨%ivn, Hiv⟩
  imod (names_alloc (fun γ _ => MonoNat.auth_own γ (DFrac.own 1) (.ofNat 0))
    (fun _ => mono0_alloc')) with ⟨%rvn, Hrv⟩
  imod floors0_alloc with ⟨%cn, Hcn⟩
  imod (MonoNat.own_alloc (.ofNat 0)) with ⟨%γtop, Htop, _⟩
  imod (ghost_map_alloc_empty (K := Nat) (V := Agent) (H := RegMapF)) with ⟨%γauth, Hauth⟩
  imod (ghost_map_alloc (resvMap σ₂.m)) with ⟨%γresv, Hresv, Hfrags⟩
  imod (names_alloc (fun γ _ => γ ↪●MAP (∅ : StrMapF Unit))
    (fun _ => ghost_map_alloc_empty (K := String) (V := Unit) (H := StrMapF))) with ⟨%lsn, Hls⟩
  imod (ghost_map_alloc (K := Nat) (V := BitVec 64) (H := RegMapF) KernelMap.static)
    with ⟨%γkmap, Hkmap, Hkfrags⟩
  imod (ghost_var_alloc (A := BitVec 44) 0#44) with ⟨%γkroot, Hkroot⟩
  imod (devs_alloc σ₂.m.devs) with ⟨%dn, Hda, Hdf⟩
  -- the era's durable-disk mirror, at the client's picture of the disk the era boots on
  have hdk : diskOf σ₂.m.devs = diskOf σ.m.devs := by rw [hdevs]; rfl
  imod (ghost_var_alloc (A := LogMirror) (Mof (diskOf σ.m.devs))) with ⟨%γmir, Hmir⟩
  imod (kmapStatic_persist ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩) $$ Hkfrags with Hkst
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hv with ⟨Hva, Hvlb⟩
  imod (ctxs_boot ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩) $$ Hvlb with Hctx
  imod registry_insert R σ.gen ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ (registryOk_none Hok) $$ HR with ⟨HR, #Hreg⟩
  imod startAuth_bump _ $$ Hstart with ⟨Hstart, #Hstarted⟩
  ihave #Hborn := genAuth_get_born _ $$ Hgen
  -- the custody swap, lent the era's turn, with the crash predicate the step's later stripped
  imod (hk.swap ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ σ.gen (diskOf σ.m.devs)) $$ [Hstart Hdisk Hmir HPc Hturn]
    with >⟨Hstart, Hdisk, HPc, Hmir, #Hswlb, HRb, Hturn⟩
  · iframe Hstart Hdisk Hmir HPc Hturn
    unfold genStarted
    isplit
    · iexact Hreg
    · iexact Hstarted
  -- the trace slot's return path
  have hback := hk.back es
  rw [hbt] at hback
  imod hback $$ [HP Hhalf Hturn] with >⟨HP, Hhalf, Hturn⟩
  · iframe Hhalf Hturn
    inext
    iexact HP
  -- the reservation fragments, one per hart
  ihave Hfrags' := bigSepM_cpus (fun k v => γresv ↪◯MAP[k] v)
    (fun c => (σ₂.m.resv c, (σ₂.m.hr c).acq)) cpus (resvMap σ₂.m) (List.nodup_finRange NCPU)
    (fun c _ => resvMap_get? σ₂.m c) $$ Hfrags
  have hfrag : ∀ c : CPU, (γresv ↪◯MAP[c.val] ((σ₂.m.resv c, (σ₂.m.hr c).acq) : ResvVal))
      ⊢@{IProp GF} resvFragAt ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ c none false := by
    intro c
    unfold resvFragAt
    rw [(hhart0 c).2.2.2, (hhart0 c).2.2.1]
    show (γresv ↪◯MAP[c.val] ((none, false) : ResvVal)) ⊢ γresv ↪◯MAP[c.val] ((none, false) : ResvVal)
    iintro H
    iexact H
  ihave Hdf := (show ([∗list] d ∈ DevId.all, devFragN (GF := GF) dn d (σ₂.m.devs.st d)) ⊢
      [∗list] d ∈ DevId.all, devFragAt ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ d (σ₂.m.devs.st d)
      from by unfold devFragAt devFragN; iintro H; iexact H) $$ Hdf
  ihave Hda := (show ([∗list] d ∈ DevId.all, devAuthN (GF := GF) dn d (σ₂.m.devs.st d)) ⊢
      [∗list] d ∈ DevId.all, devAuthAt ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ d (σ₂.m.devs.st d)
      from by unfold devAuthAt devAuthN; iintro H; iexact H) $$ Hda
  -- the two interrupt pins of every hart, sealed into the wire invariant beside the
  -- user-boundary permit
  ihave Hrc := BigSepL.bigSepL_mono
    (fun {_ c} _ => regCells_split_pins (names c) (σ₂.m.regs c)) $$ Hrc
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hrc with ⟨Hpins, Hrc⟩
  ihave #Hhp : hartObsPermit (GF := GF) $$ [Hoinv]
  · iapply hartObsPermit_of_hook hk.userExit hk.userEnter
    unfold obsInv
    iexact Hoinv
  imod (wireInvAt_alloc ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ ∅
    (fun c => σ₂.m.regs c Register.sig_seip) (fun c => σ₂.m.regs c Register.sig_meip))
    $$ [Hhp Hpins] with #Hwire
  · iframe Hhp Hpins
  -- the ledger: the power thread's entry back, then the forked threads'
  ihave Hl := Hl $$ HG
  have hla := ledger_append (GF := GF) (tp.set i Expr.power) (powerFork σ.gen)
    (fun e he h => by subst h; have := powerFork_genOf _ he; simp [Expr.genOf] at this)
  rw [List.length_set] at hla
  imod hla $$ [Hl HGs] with ⟨Hl, Hcs⟩
  · iframe Hl HGs
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hcs with ⟨Hcs, Hbs⟩
  ihave Hrecs := forkedRecs_intro γr σ.gen tp.length $$ [Hkids Hbs]
  · iframe Hkids Hbs
  -- the power mirror moves to `(g, on)`
  iunfold erasContent at Hcont
  icases Hcont with ⟨%n0, %on0, Hpv3, -⟩
  imod powerVar_update σ.gen true $$ Hpv2 Hpv Hpv3 with ⟨Hpv2, Hpv, Hpv3⟩
  imodintro
  -- the state interpretation at the booted state
  isplitl [Hgen Hstart HR Hheap Hri Hva Hiv Hrv Hcn Htop Hauth Hresv Hda Hdisk Hhalf Hhist Hl
    Hpv2 Hmem]
  · rw [stateInterp_eq]
    isplitl [Hgen Hstart HR Hheap Hri Hva Hiv Hrv Hcn Htop Hauth Hresv Hda Hdisk]
    · unfold powerInterp diskFixedInterp
      rw [hgen, show startCount σ₂ = σ.gen + 1 by simp [startCount, hgen, hpow'], hdk]
      iframe Hgen Hstart Hdisk
      iexists (insert R σ.gen ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩)
      iframe HR
      isplit
      · ipureintro
        exact registryOk_insert Hok _
      rw [eraCur_true hpow', hgen]
      iexists ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩
      isplit
      · ipureintro
        exact get?_insert_eq rfl
      unfold eraInterp memModelAt devInterpAt
      iframe Hheap Hri Hresv Hda
      rw [show σ₂.m.top = 0 by simp [MState.top, hlog0], hlog0, authMap_nil]
      iframe Htop Hauth
      isplitl [Hva Hiv Hrv Hcn]
      · ihave Hcn := (show ([∗list] c ∈ cpus, [∗list] a ∈ ramAddrs,
            MonoNat.auth_own (GF := GF) (cn c a) (DFrac.own 1) (.ofNat 0)) ⊢
          [∗list] c ∈ cpus, cohFloorsAt ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ c (fun _ => 0)
          from by unfold cohFloorsAt; iintro H; iexact H) $$ Hcn
        rw [BigSepL.bigSepL_eq (Φ := fun _ c => hartViewsAt ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ σ₂.m c)
          (Ψ := fun _ c => iprop(MonoNat.auth_own (vn c) (DFrac.own 1) (.ofNat 0) ∗
            MonoNat.auth_own (ivn c) (DFrac.own 1) (.ofNat 0) ∗
            MonoNat.auth_own (rvn c) (DFrac.own 1) (.ofNat 0) ∗
            cohFloorsAt ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ c (fun _ => 0)))
          (fun {_ c} _ => by
            unfold hartViewsAt
            obtain ⟨h1, h2, h3, _⟩ := hhart0 c
            simp only [h1, h2, h3]
            rfl)]
        iapply BigSepL.bigSepL_sep_eqv.2
        iframe Hva
        iapply BigSepL.bigSepL_sep_eqv.2
        iframe Hiv
        iapply BigSepL.bigSepL_sep_eqv.2
        iframe Hrv Hcn
      · isplit
        · ipureintro
          exact mmOk_boot σ₂.m hbf
        · ipureintro
          exact resvInv_boot σ₂.m hbf
    isplitl [Hhalf Hhist]
    · iapply obsInterp_close _ _ _ _ _ _ es hstep hwf
      iunfold obsAuth
      iframe Hhalf Hhist
    isplitl [Hl]
    · iexact Hl
    · rw [eraGroupInterp_true hpow', hgen, eraThreads_powerOn hpg hp hi]
      iframe Hpv2
      isplitr
      · ipureintro
        exact PoolGens.powerOn hpg hb hi
      · iexists ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩
        iframe Hreg
        iexact Hmem
  -- the model update: no thread's status changes
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (crashed_powerOn hpg hp hb hi)
  imod Hclose
  imod Hcclose $$ HPc
  imod Hoclose $$ HP
  -- the boot client's first promises
  ihave Hres : powerBootRes0 Mof Rb Tn'' ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ σ.gen σ₂.m $$
      [Hrc Hpts Hctx Hfrags' Hls Hkmap Hkst Hkroot Hdf Hyield Hturn Huo Huet Hmir HRb]
  · unfold powerBootRes0 powerBootRows genCertAt0 memCells kmapStaticAt crashInv
    rw [hdk]
    iframe Hmir HRb Hswlb Hcinv
    isplitl [Hkroot]
    · iexists 0#44
      iexact Hkroot
    iframe Hrc Hpts Hkmap Hkst Hwire Hdf Hyield Hturn Huo Huet Hborn Hstarted Hreg
    isplitl [Hctx Hfrags']
    · iapply BigSepL.bigSepL_mono (fun {_ c} _ => ctxTok_boot_elem _ c)
      iapply BigSepL.bigSepL_sep_eqv.2
      iframe Hctx
      iapply BigSepL.bigSepL_mono (fun {_ c} _ => hfrag c) $$ Hfrags'
    · unfold lockSetAt locksMap
      iexact Hls
  have hpure' : Ppure (diskOf σ₂.m.devs) := by rw [hdk]; exact hpure
  imod HK $$ %tp.length %⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ %σ₂.m %hbf %⟨σ.m.devs, hdevs⟩ %hpure' Hres Hop Hrecs
    with ⟨%tags, Hop, Hlink, Hk2⟩
  -- the registry, registered with the link; the eras' always formula, closed with it
  imod CrashRegistry.register $$ Hop Hlink with #Hrg
  imod Heclose $$ [Hpv3] with -
  · inext
    iunfold erasContent
    iexists σ.gen, true
    iframe Hpv3
    iunfold erasCase
    iexists ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩
    iframe Hreg Hrg
  ihave #Hcert : genCertAt σ.gen ⟨names, γh, γm, vn, ivn, rvn, cn, γtop, γauth, γresv, lsn, γkmap, γkroot, dn, γmir, γr⟩ $$ []
  · unfold genCertAt genCertAt0
    iframe Hborn Hstarted Hreg Hrg
  imod Hk2 $$ Hcert with ⟨Hwps, Hpw⟩
  imodintro
  isplitl [Hpw Hpv]
  · ihave Hw := Hpw $$ Hpv
    iunfold wpPower at Hw
    iexact Hw
  · iapply forkedWPs_lwp tp.length (fun j => lwp.liftTerm j _) $$ Hcert Hwps Hcs

end group

/-! ## The power thread's rule -/

section group
variable [MachGroupGS GF]

/-- **The rule of the power thread**: given the hooks of xv6, the trace hook and the boot with
the client's first promises, the power thread is safe from its quarter of the power mirror at any
generation `g` with the power off, with the eras' always formula and the trace and crash
invariants.  It replaces `wp_power`. -/
def PowerRule [KernelMap] : Prop :=
  ∀ (Ppure : (Nat → BitVec 8) → Prop) (Mof : (Nat → BitVec 8) → LogMirror)
    (Rb : Nat → (Nat → BitVec 8) → IProp GF) (Tn Tn' Tn'' : Nat → IProp GF),
    PowerHooks Ppure Mof Rb Tn Tn' Tn'' → TraceHook Tn → BootHook Ppure Mof Rb Tn'' →
    ∀ (i : ThreadId) (g : Nat),
      erasAlways ∗ obsInv ∗ crashInv ∗ powerVar (1 : Qp).half.half g false
      ⊢@{IProp GF} wpPower i

/-- The power thread's rule follows from the power-on and the cut, by Löb induction: at each
power-on the boot hook is the continuation's two parts, and the continuation for the power
thread applies the cut, whose continuation is the induction hypothesis at `g + 1`. -/
theorem powerRule_of_on_cut [KernelMap] (hon : PowerOnRule (GF := GF))
    (hcut : PowerCutRule (GF := GF)) : PowerRule (GF := GF) := by
  intro Ppure Mof Rb Tn Tn' Tn'' hk hobs hboot i g
  iintro ⟨#He, #Ho, #Hc, Hp⟩
  iloeb as IH generalizing %g
  iapply hon Ppure Mof Rb Tn Tn' Tn'' hk hobs i g
  iframe He Ho Hc Hp
  inext
  iintro %n %E %σ %hbf %hdv %hpp Hres Hop Hrecs
  imod (hboot n E g σ hbf hdv hpp) $$ [Hres Hop Hrecs] with ⟨%tags, Hop, Hl, Hk⟩
  · iframe Ho Hres Hop Hrecs
  imodintro
  iexists tags
  iframe Hop Hl
  iintro #Hcert
  imod Hk $$ Hcert with Hw
  imodintro
  iframe Hw
  iintro Hp
  iapply hcut Tn hobs i g E
  iframe He Ho Hcert Hp
  inext
  iintro Hp #-
  iapply IH $$ %(g + 1) Hp

/-- **The rule of the power thread**, proved. -/
theorem powerRule [KernelMap] : PowerRule (GF := GF) :=
  powerRule_of_on_cut powerOn powerCut

/-! ## A client that makes no promise -/

/-- A boot client in the main tree's form (`wp_power`'s `Hboot`) is a boot hook, for a client
whose link holds at no promise: it makes no promise, and once the base has registered the
era's registry it runs on the boot resources (`powerBootRes`), whose certificate row is the
era's whole certificate.  The forked threads' bills stay empty.  The boot client is told the
pool's length `n` the power-on forks at, and gives the `k`-th hart's weakest precondition at the
thread `n + k`, the id the hart runs at (task M2b: a hart's proof is at its thread). -/
theorem bootHook_noPromise [KernelMap] {Ppure : (Nat → BitVec 8) → Prop}
    {Mof : (Nat → BitVec 8) → LogMirror} {Rb : Nat → (Nat → BitVec 8) → IProp GF}
    {Tn'' : Nat → IProp GF}
    (hlink : ∀ g : Nat, ⊢@{IProp GF} MachGroupGS.link g ∅)
    (Hboot : ∀ (n : Nat) (E : EraGS) (gen : Nat) (σ : MState),
      bootFacts σ →
      (∃ ds0 : DevStates, σ.devs = ds0.reset) →
      Ppure (diskOf σ.devs) →
      obsInv ∗ powerBootRes Mof Rb Tn'' E gen σ ⊢@{IProp GF} |={⊤}=>
        ([∗list] k ↦ cpu ∈ cpus, hartWP gen (n + k) cpu (pure ())) ∗
        ([∗list] d ∈ DevId.all, devWP gen d rootTask (pure ()))) :
    BootHook Ppure Mof Rb Tn'' := by
  intro n E gen σ hbf hdv hpp
  iintro ⟨#Ho, Hres, Hop, Hrecs⟩
  imodintro
  iexists ∅
  iframe Hop
  isplitr
  · iapply (show ⊢@{IProp GF} (eraSpec gen).link ∅ from hlink gen)
  iintro #Hcert
  ihave Hres := powerBootRes_of_0 Mof Rb Tn'' E gen σ $$ [Hres]
  · iframe Hres
    iunfold genCertAt at Hcert
    icases Hcert with ⟨-, #Hreg⟩
    iexact Hreg
  imod Hboot n E gen σ hbf hdv hpp $$ [Hres] with ⟨Hh, Hd⟩
  · iframe Ho Hres
  imodintro
  -- the forked threads' empty bills, from their records
  iunfold forkedRecs at Hrecs
  ihave Hrecs := (bigSepL_range_length _ (powerFork gen)).1 $$ Hrecs
  unfold powerFork
  icases BigSepL.bigSepL_append.1 $$ Hrecs with ⟨Hrh, Hrd⟩
  rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map]
  iunfold forkedWPs
  isplitl [Hh Hrh]
  · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hh Hrh]
    · iframe Hh Hrh
    iapply BigSepL.bigSepL_impl $$ H
    imodintro
    iintro %k %cpu %_ ⟨Hw, -, Hb⟩
    iexists ∅
    iframe Hb
    iapply hartWPAt_of_hartWP $$ Hw
  · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hd Hrd]
    · iframe Hd Hrd
    iapply BigSepL.bigSepL_impl $$ H
    imodintro
    iintro %k %d %_ ⟨Hw, -, Hb⟩
    rw [List.length_map, show n + (k + cpus.length) = n + cpus.length + k by omega]
    iexists ∅
    iframe Hb
    iapply devWPAt_of_devWP $$ Hw

/-- **The power thread's rule for a client that makes no promise**, with the boot premise in the
main tree's form (`wp_power`'s `Hboot`): from the boot resources, the forked threads' weakest
preconditions, `hartWP` at the cycle boundary at each hart's thread (`n + k` for the `k`-th hart,
at the pool's length `n`, task M2b) and `devWP` of the roots in the uniform form.
The client's link must hold at no promise (`hlink`); a client whose type of tags is empty has
the link `True`. -/
theorem wp_power_noPromise [KernelMap] (Ppure : (Nat → BitVec 8) → Prop)
    (Mof : (Nat → BitVec 8) → LogMirror) (Rb : Nat → (Nat → BitVec 8) → IProp GF)
    (Tn Tn' Tn'' : Nat → IProp GF) (hk : PowerHooks Ppure Mof Rb Tn Tn' Tn'')
    (hobs : TraceHook Tn)
    (hlink : ∀ g : Nat, ⊢@{IProp GF} MachGroupGS.link g ∅)
    (Hboot : ∀ (n : Nat) (E : EraGS) (gen : Nat) (σ : MState),
      bootFacts σ →
      (∃ ds0 : DevStates, σ.devs = ds0.reset) →
      Ppure (diskOf σ.devs) →
      obsInv ∗ powerBootRes Mof Rb Tn'' E gen σ ⊢@{IProp GF} |={⊤}=>
        ([∗list] k ↦ cpu ∈ cpus, hartWP gen (n + k) cpu (pure ())) ∗
        ([∗list] d ∈ DevId.all, devWP gen d rootTask (pure ())))
    (i : ThreadId) (g : Nat) :
    erasAlways ∗ obsInv ∗ crashInv ∗ powerVar (1 : Qp).half.half g false ⊢@{IProp GF}
      wpPower i :=
  powerRule Ppure Mof Rb Tn Tn' Tn'' hk hobs (bootHook_noPromise hlink Hboot) i g

/-! ## Instantiating a client at a fresh era

A client proves its harts at the ambient instance (`∀ [MachGS GF], … ⊢ wpLoop cpu`).  The boot
hands it an era, a generation and the pool's length `n`; `MachGS.ofEra` is the ambient instance
at those, with the client's group, at the thread of the hart (task M2b: `n + k` for the `k`-th
hart), and `wpLoop_ofEra` turns the client's `wpLoop` into the `hartWP` the power thread forks
at that id. -/

/-- The ambient instance at era `E` (with its registry's names), generation `gen`, the client's
group, the client's running-proc claim `cP` (`MachCSL.KCtx.cpuClaim`; `cI`: the idle claim is
free), and the thread `j` (task M2b). -/
@[reducible] def MachGS.ofEra (E : EraGS) (gen : Nat) (cP : CPU → BitVec 64 → IProp GF)
    (cI : ∀ cpu : CPU, ⊢ cP cpu 0#64) (j : ThreadId) : MachGS GF :=
  { regName := E.regName, heapName := E.heapName, metaName := E.metaName,
    viewName := E.viewName, iviewName := E.iviewName,
    rviewName := E.rviewName, cohName := E.cohName, topName := E.topName, authName := E.authName,
    resvName := E.resvName,
    lockSetName := E.lockSetName, kmapName := E.kmapName, kptRootName := E.kptRootName,
    devName := E.devName, mirrorName := E.mirrorName, regNames := E.regNames, gen := gen,
    thread := j, claimP := cP, claim_idle := cI }

/-- A hart's loop at the instance of era `E`, generation `gen` and thread `j` is the weakest
precondition the power thread forks at `j`. -/
theorem wpLoop_ofEra (E : EraGS) (gen : Nat) (cP : CPU → BitVec 64 → IProp GF)
    (cI : ∀ cpu : CPU, ⊢ cP cpu 0#64) (j : ThreadId) (cpu : CPU) :
    genCertAt gen E ∗ @wpLoop GF (MachGS.ofEra E gen cP cI j) cpu ⊢@{IProp GF}
      hartWP gen j cpu (pure ()) := by
  have h := @forkWP_of_wpHart GF (MachGS.ofEra E gen cP cI j) cpu (pure ())
  rw [show @genId GF (MachGS.ofEra E gen cP cI j) = gen from rfl,
    show @genCert GF (MachGS.ofEra E gen cP cI j) = genCertAt gen E from rfl,
    show @threadId GF (MachGS.ofEra E gen cP cI j) = j from rfl] at h
  iintro ⟨#Hcert, Hwp⟩
  iunfold hartWP
  iunfold wpLoop at Hwp
  iapply h $$ Hwp Hcert

end group

end MachCSL

namespace MachCSL

open Iris Lantana LeanRV64D

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The ambient forms -/

/-- A hart's weakest precondition at the ambient generation and era is `hartWPAt` there. -/
theorem wpHartAt_eq (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) :
    wpHartAt (GF := GF) i c B cpu m =
      hartWPAt (genId (GF := GF)) (MachGS.era (GF := GF)) i c B cpu m :=
  rfl

/-- A device thread's weakest precondition at the ambient generation and era is `devWPAt`
there. -/
theorem wpDevAt_eq (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    (tid : TaskId) (m : DevProg d) :
    wpDevAt (GF := GF) i c B d tid m =
      devWPAt (genId (GF := GF)) (MachGS.era (GF := GF)) i c B d tid m :=
  rfl

end MachCSL

namespace MachCSL

open Iris Lantana LeanRV64D

variable {GF : BundledGFunctors.{0}}

/-! ## The passage from a thread's instance (task M2b)

A client proves each hart at the instance of its thread, `I.atThread j`, where `I` is the era's
instance and `j` the thread's id, which the power-on tells it (`n + k` for the `k`-th hart).  The
instance at a thread has the era, the generation and the group of `I`, so the passage to the
weakest preconditions at a generation, an era and a thread is a definitional one.  A device
thread's proofs are uniform in the thread, at any instance of the era. -/

/-- The thread of the instance `I.atThread j` is `j`. -/
theorem threadId_atThread (I : MachGS GF) (j : ThreadId) :
    @threadId GF (I.atThread j) = j := rfl

/-- **A hart at a bill, at the instance of its thread**: its weakest precondition at the thread
and the bill, at every counts, is `hartWPAt` at the era's generation and era. -/
theorem hartWPAt_of_wpHartIn (I : MachGS GF) (j : ThreadId) (B : OblIds) (cpu : CPU)
    (m : SailM Unit) (c : Fairness.Idx → Nat) :
    @wpHartIn GF (I.atThread j) j B cpu m ⊢@{IProp GF}
      @hartWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) j c B cpu m := by
  unfold wpHartIn
  exact Iris.BI.forall_elim c

/-- **A hart at the empty bill, at the instance of its thread**: `wpHart` there is `hartWPAt` at
the thread, every counts and the empty bill. -/
theorem hartWPAt_of_wpHart (I : MachGS GF) (j : ThreadId) (cpu : CPU) (m : SailM Unit)
    (c : Fairness.Idx → Nat) :
    @wpHart GF (I.atThread j) cpu m ⊢@{IProp GF}
      @hartWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) j c ∅ cpu m := by
  unfold wpHart
  exact Iris.BI.forall_elim c

/-- **A device thread at any instance of its era**: its uniform weakest precondition is
`devWPAt` at any thread, every counts and the empty bill. -/
theorem devWPAt_of_wpDev (I : MachGS GF) (i : ThreadId) (d : DevId) (tid : TaskId)
    (m : DevProg d) (c : Fairness.Idx → Nat) :
    @wpDev GF I d tid m ⊢@{IProp GF}
      @devWPAt GF I.fixed I.group (@genId GF I) (@MachGS.era GF I) i c ∅ d tid m :=
  @wpDevAt_of_wpDev GF I d tid m i c

end MachCSL
