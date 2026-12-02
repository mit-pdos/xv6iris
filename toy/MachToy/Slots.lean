/-
MachToy: the slots of a client that claims nothing of its trace and writes nothing to its
disk.

A client of the power adequacy (`riscvPowerAdequacy`, `MachCSL/Adequacy.lean`) fills the
slots of the machine's fixed ghost-state record and the hooks the power thread runs at power
events.  The toy claims nothing of its trace and never writes its disk, so each slot holds
as little as the adequacy allows.

The trace predicate is the trivial one, `obsPredAt`: the client's half of the history and
nothing about it.  Its hooks are ready in `MachCSL/Adequacy.lean`.  `toyPowerHook` wraps
`obsPredAt_step` with `powerHook_emp`, `toyUserExit` is `obsPredAt_uexit`, and
`toyUserEnter` wraps `obsPredAt_user` with `uenterHook_drop`.  The return path is `backId`,
used as it is.

No ready crash predicate exists, so this file writes one, `toyCrash`.  It owns the disk's
fragments at some image and the swap counter's authority at some value.  Its projection
says nothing (`toyCrash_proj`).  Its swap hook raises the swap counter to the new era's
number, hands out the receipt and half of the era's mirror, and drops the other half
(`toyCrash_swap`).  The mirror is the empty view at every disk (`toyMirror`).  The image is
never read, because the toy never writes the disk.

The sync slots are copies of xv6's trivial ones (`Xv6/AppIface.lean`): a token that says
nothing and a hook that is its own continuation.
-/
import MachCSL.Adequacy

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std Std MachCSL

/-- The bytes of the disk the crash predicate covers: the board's disk, 2000 sectors of 512
bytes (`Virtio.capacity0`). -/
def toyDiskBytes : Nat := 2000 * Virtio.sectorSize

section
variable {GF : BundledGFunctors.{0}}

/-! ## The sync slots -/

/-- The sync token: it says nothing. -/
@[reducible] def toyTk (_ : Nat) : IProp GF := iprop(True)

/-- The sync hook: it is its own continuation. -/
@[reducible] def toyHk (_ : Nat) (Q : IProp GF) : IProp GF := Q

/-! ## The mirror -/

/-- The era's picture of the disk: the empty view, at every disk. -/
def toyMirror (_ : Nat → BitVec 8) : LogMirror := ⟨fun _ => []⟩

variable [MachGpreS GF]

/-! ## The crash predicate -/

/-- **The toy's crash predicate** at the disk's name `γdisk` and the swap counter's name
`γsw`: the disk's fragments at some image, and the swap counter's authority at some value. -/
def toyCrash (γdisk γsw : GName) : IProp GF := iprop%
  (∃ dk : Nat → BitVec 8, diskImgBytes γdisk 0 (Virtio.diskRead dk 0 toyDiskBytes)) ∗
  ∃ k : Nat, MonoNat.auth_own γsw (DFrac.own 1) (.ofNat k)

instance toyCrash_timeless (γdisk γsw : GName) : Timeless (toyCrash (GF := GF) γdisk γsw) := by
  unfold toyCrash; infer_instance

/-- The crash predicate's birth, from the disk's fragments at the initial image and the swap
counter at 0.  The birth's own part `C` is dropped. -/
theorem toyCrash_alloc (C : IProp GF) (dk : Nat → BitVec 8) (γdisk γsw : GName) :
    C ∗ diskImgBytes γdisk 0 (Virtio.diskRead dk 0 toyDiskBytes) ∗
        MonoNat.auth_own γsw (DFrac.own 1) (.ofNat 0) ⊢@{IProp GF}
      |==> toyCrash γdisk γsw := by
  iintro ⟨-, Hd, Hs⟩
  imodintro
  unfold toyCrash
  isplitl [Hd]
  · iexists dk
    iexact Hd
  · iexists 0
    iexact Hs

/-- The crash predicate's projection: it says nothing of the disk. -/
theorem toyCrash_proj (γdisk γsw : GName) (dk : Nat → BitVec 8) :
    diskImgAuthSized γdisk toyDiskBytes dk ∗ ▷ toyCrash γdisk γsw ⊢@{IProp GF}
      ◇ (diskImgAuthSized γdisk toyDiskBytes dk ∗ ▷ toyCrash γdisk γsw ∗ ⌜True⌝) := by
  iintro ⟨Ha, Hc⟩
  imodintro
  iframe Ha Hc

/-- **The swap hook** at a power-on of era `gen + 1`: the swap counter rises to at least
`gen + 1`, and its receipt goes to the boot with half of the era's mirror.  The other half is
dropped.  The era's turn `T` passes through, and nothing is lent. -/
theorem toyCrash_swap (γdisk γsw γreg γst : GName) (E : EraGS) (gen : Nat)
    (dk : Nat → BitVec 8) (T : IProp GF) :
    (γreg ↪◯MAP[gen]{.discard} E) ∗ MonoNat.lb_own γst (.ofNat (gen + 1)) ∗
        MonoNat.auth_own γst (DFrac.own 1) (.ofNat (gen + 1)) ∗
        diskImgAuthSized γdisk toyDiskBytes dk ∗ (E.mirrorName ↪VAR (toyMirror dk)) ∗
        toyCrash γdisk γsw ∗ T ⊢@{IProp GF}
      |==> ◇ (MonoNat.auth_own γst (DFrac.own 1) (.ofNat (gen + 1)) ∗
        diskImgAuthSized γdisk toyDiskBytes dk ∗ ▷ toyCrash γdisk γsw ∗
        (E.mirrorName ↪VAR{.own (1 : Qp).half} (toyMirror dk)) ∗
        MonoNat.lb_own γsw (.ofNat (gen + 1)) ∗ iprop(emp) ∗ T) := by
  have hmir := (ghost_var_fractional (GF := GF) E.mirrorName (toyMirror dk)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hmir
  unfold toyCrash
  iintro ⟨-, -, Hst, Hdisk, Hmir, ⟨Hfr, %k, Hsw⟩, HT⟩
  imod MonoNat.own_update γsw (.ofNat k) (.ofNat (max k (gen + 1)))
    (by simp only [MaxNat.le_toNat]; omega) $$ Hsw with ⟨Hsw, #Hlb⟩
  ihave #Hlb' := MonoNat.lb_own_le γsw (.ofNat (max k (gen + 1))) (.ofNat (gen + 1))
    (by simp only [MaxNat.le_toNat]; omega) $$ Hlb
  icases hmir.1 $$ Hmir with ⟨Hm, -⟩
  imodintro
  imodintro
  iframe Hst Hdisk Hm Hlb' HT
  inext
  iframe Hfr
  iexists (max k (gen + 1))
  iexact Hsw

/-! ## The trace predicate's hooks

The trace predicate is `obsPredAt γobs`.  Its birth is `obsPredAt_alloc_cl` and its return
path `backId`, both of `MachCSL/Adequacy.lean`, used as they are. -/

/-- **The power hook** of the trivial trace predicate: the history moves by the power event,
and a power-on yields the trivial console claim and empty turn, origin ticket and
registration ticket. -/
theorem toyPowerHook (γdisk γobs : GName) (h : List Obs) (on : Bool) (dk : Nat → BitVec 8)
    (hs : traceShape h on) :
    diskImgAuthSized γdisk toyDiskBytes dk ∗ ▷ obsPredAt γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (diskImgAuthSized γdisk toyDiskBytes dk ∗ ▷ obsPredAt γobs ∗
        (γobs ↪VAR{.own (1 : Qp).half} (h ++ [powerEv on])) ∗
        (if on then iprop(emp)
         else iprop(consResTriv (obsBoots h + 1) [] ⟨[], [], [], none⟩ ∗ iprop(emp) ∗
           iprop(emp) ∗ iprop(emp)))) :=
  powerHook_emp on _ _ _ _ _ _
    (obsPredAt_step toyDiskBytes consResTriv (fun _ => iprop(emp)) (fun _ => .rfl)
      (fun _ => .rfl) γdisk γobs h on dk hs)

/-- **The user-exit hook** of the trivial trace predicate: the history moves, and the exit
mints empty claims. -/
theorem toyUserExit (γobs : GName) (h : List Obs) (e : Obs) :
    ▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [e])) ∗
        iprop(emp) ∗ iprop(emp)) :=
  obsPredAt_uexit γobs h e

/-- **The user-entry hook** of the trivial trace predicate: the history moves, and the
claim and the evidence handed to it are dropped. -/
theorem toyUserEnter (Cl Ev : IProp GF) (γobs : GName) (h : List Obs) (e : Obs) :
    Cl ∗ Ev ∗ ▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} h) ⊢@{IProp GF}
      |==> ◇ (▷ obsPredAt γobs ∗ (γobs ↪VAR{.own (1 : Qp).half} (h ++ [e]))) :=
  uenterHook_drop Cl Ev _ _ _ (obsPredAt_user γobs h e)

end

end MachToy
