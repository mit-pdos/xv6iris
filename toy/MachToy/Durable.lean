/-
MachToy: the durable fact, the crash predicate of a client that writes one sector, and the
write permit of the drain (stage M5, task K2; the design is
`claude-notes/projects/liveness/mach-toy/briefs/D5-design.md`).

The toy kernel writes the 512 bytes `toyData` to sector `toySector` of the disk, and the disk
reports the write complete only once the sector has reached the durable image.  The fact that
carries the write across every power cut is `sectorDone`: the sector's 512 bytes as DISCARDED
fragments of the disk's ghost map at the data.  A discarded fragment fixes its byte in the
authority for ever, so whoever holds `sectorDone` knows the image's sector at every later state
(`sectorDone_read`), and the guarantee of item 6 reads the sector beside the state
interpretation's authority (`sectorDone_sectorWritten`).

The crash predicate (`writeCrash`) owns the sector's full fragments until the first drain of the
sector, and `sectorDone` from then on, beside the swap counter's authority.  The client writes
nothing else, so it keeps no other fragment.  The drain of the sector with the data updates the
full fragments and discards them, or finds `sectorDone` and leaves the image as it is
(`writeCrash_drain`).  The write permit of every drain is that one closed lemma
(`writePermit`): it needs no resource from a hart, so it needs no permit channel.

The crash predicate's birth, projection and swap hook are stated on the raw ghost names, in the
forms that `MachToy/Slots.lean` gives them for the client that writes nothing (`toyCrash_alloc`,
`toyCrash_proj`, `toyCrash_swap`), which are those the main tree's adequacy theorem takes.
When this file was written `Slots.lean` did not build on the overlay's base, so this file states
what it needs under its own names (`writeDiskBytes`, `writeMirror`).  `Slots.lean` now uses this
file's crash predicate and hooks (task T1e).

The last section gives the disk model's facts the drain's proof will use: a drain of a cache
that holds only the kernel's sector with the data leaves the image or writes the data there
(`drain_disk`).
-/
import MachCSL.DiskImgRange
import MachCSL.DiskPermit
import MachToy.Kernel
import MachToy.Spec

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Std MachCSL

/-- The offset of the kernel's sector in the image. -/
def sectorOff : Nat := Virtio.sectorSize * toySector

/-- The kernel's write, as the write permits name a write: the data at the sector's offset. -/
def toyWr : DiskWr := some (sectorOff, toyData)

/-- The bytes of the disk the crash predicate's birth covers: the board's disk, 2000 sectors of
512 bytes (`Virtio.capacity0`).  `Slots.lean`'s `toyDiskBytes`. -/
def writeDiskBytes : Nat := 2000 * Virtio.sectorSize

/-- The era's picture of the disk: the empty view, at every disk.  `Slots.lean`'s
`toyMirror`. -/
def writeMirror (_ : Nat → BitVec 8) : LogMirror := ⟨fun _ => []⟩

theorem toyData_length : toyData.length = Virtio.sectorSize := by simp [toyData, Virtio.sectorSize]

/-! ## The durable fact, on a raw name -/

section raw
variable {GF : BundledGFunctors.{0}} [GhostMapG GF Nat (BitVec 8) DiskMapF]

/-- **The durable fact** at the disk's name `γ`: the kernel's sector holds the kernel's data, as
discarded fragments.  Persistent and timeless. -/
def sectorDoneAt (γ : GName) : IProp GF := diskImgBytesD γ sectorOff toyData

instance sectorDoneAt_persistent (γ : GName) : Persistent (sectorDoneAt (GF := GF) γ) := by
  unfold sectorDoneAt; infer_instance

instance sectorDoneAt_timeless (γ : GName) : Timeless (sectorDoneAt (GF := GF) γ) := by
  unfold sectorDoneAt; infer_instance

/-- With the authority at an image, the durable fact says that the image's sector holds the
data. -/
theorem sectorDoneAt_read (γ : GName) (N : Nat) (dk : Nat → BitVec 8) :
    diskImgAuthSized γ N dk ∗ sectorDoneAt γ ⊢@{IProp GF}
      ⌜Virtio.diskRead dk sectorOff Virtio.sectorSize = toyData⌝ := by
  unfold sectorDoneAt
  rw [← toyData_length]
  exact diskImgSizedD_read γ N dk sectorOff toyData

/-- The sector's full fragments, at some 512 bytes. -/
def sectorFullAt (γ : GName) : IProp GF := iprop%
  ∃ bs : List (BitVec 8), ⌜bs.length = Virtio.sectorSize⌝ ∗ diskImgBytes γ sectorOff bs

variable [MonoNatG GF]

/-- **The crash predicate of the toy with the write**, at the disk's name `γdisk` and the swap
counter's name `γsw`: the sector's full fragments at some bytes, or the durable fact; and the
swap counter's authority at some value. -/
def writeCrash (γdisk γsw : GName) : IProp GF := iprop%
  (sectorFullAt γdisk ∨ sectorDoneAt γdisk) ∗
  ∃ k : Nat, MonoNat.auth_own γsw (DFrac.own 1) (.ofNat k)

instance writeCrash_timeless (γdisk γsw : GName) : Timeless (writeCrash (GF := GF) γdisk γsw) := by
  unfold writeCrash sectorFullAt; infer_instance

/-- **The drain of the kernel's write** under the crash predicate: the authority moves to the
image with the sector rewritten by the data, the crash predicate comes back, and the durable
fact comes out.  On the first drain the crash predicate holds the full fragments: they move to
the data and are discarded.  On a later drain it holds the durable fact already: the sector
holds the data, so the write leaves the image as it is (`diskWrite_toyData_self`). -/
theorem writeCrash_drain (γdisk γsw : GName) (N : Nat) (dk : Nat → BitVec 8) :
    diskImgAuthSized γdisk N dk ∗ writeCrash γdisk γsw ⊢@{IProp GF}
      |==> (diskImgAuthSized γdisk N (wrApply toyWr dk) ∗ writeCrash γdisk γsw ∗
        sectorDoneAt γdisk) := by
  rw [show wrApply toyWr dk = Virtio.diskWrite dk sectorOff toyData from rfl]
  unfold writeCrash sectorFullAt
  iintro ⟨Ha, Hs, Hsw⟩
  icases Hs with (⟨%bs, %hl, Hf⟩ | #Hd)
  · -- the first drain: the full fragments move to the data, and are discarded
    imod diskImgSized_writeRange γdisk N dk sectorOff bs toyData (by rw [toyData_length, hl])
      $$ [Ha Hf] with ⟨Ha, Hf⟩
    · iframe Ha Hf
    imod diskImgBytes_persist γdisk sectorOff toyData $$ Hf with #Hd
    imodintro
    iframe Ha Hsw
    unfold sectorDoneAt
    iframe Hd
  · -- a later drain: the image already holds the data at the sector
    ihave %hr := sectorDoneAt_read γdisk N dk $$ [Ha Hd]
    · iframe Ha Hd
    have hs : Virtio.diskWrite dk sectorOff toyData = dk := diskWrite_toyData_self dk hr
    rw [hs]
    imodintro
    iframe Ha Hsw Hd

/-! ## The crash predicate's hooks, on the raw names

The forms of `Slots.lean`'s `toyCrash_alloc`, `toyCrash_proj` and `toyCrash_swap`. -/

/-- The full fragments of `[0, writeDiskBytes)` give the sector's full fragments. -/
theorem sectorFull_of_whole (γdisk : GName) (dk : Nat → BitVec 8) :
    diskImgBytes γdisk 0 (Virtio.diskRead dk 0 writeDiskBytes) ⊢@{IProp GF} sectorFullAt γdisk := by
  have hsplit : Virtio.diskRead dk 0 writeDiskBytes =
      Virtio.diskRead dk 0 sectorOff ++
        (Virtio.diskRead dk sectorOff Virtio.sectorSize ++
          Virtio.diskRead dk (sectorOff + Virtio.sectorSize) 1022976) := by
    have hN : writeDiskBytes = sectorOff + (Virtio.sectorSize + 1022976) := by
      unfold writeDiskBytes sectorOff toySector Virtio.sectorSize
      omega
    rw [hN, diskRead_add, diskRead_add, Nat.zero_add]
  rw [hsplit]
  iintro H
  icases (diskImgBytes_append γdisk 0 _ _).1 $$ H with ⟨-, H⟩
  icases (diskImgBytes_append γdisk _ _ _).1 $$ H with ⟨H, -⟩
  rw [diskRead_length, Nat.zero_add]
  unfold sectorFullAt
  iexists (Virtio.diskRead dk sectorOff Virtio.sectorSize)
  iframe H
  ipureintro
  exact diskRead_length _ _ _

/-- **The crash predicate's birth**, from the disk's full fragments at the initial image and the
swap counter at 0.  The birth's own part `C` and the fragments of the other sectors are
dropped: the client writes no other sector. -/
theorem writeCrash_alloc (C : IProp GF) (dk : Nat → BitVec 8) (γdisk γsw : GName) :
    C ∗ diskImgBytes γdisk 0 (Virtio.diskRead dk 0 writeDiskBytes) ∗
        MonoNat.auth_own γsw (DFrac.own 1) (.ofNat 0) ⊢@{IProp GF}
      |==> writeCrash γdisk γsw := by
  iintro ⟨-, Hd, Hs⟩
  imodintro
  unfold writeCrash
  isplitl [Hd]
  · ileft
    iapply sectorFull_of_whole γdisk dk $$ Hd
  · iexists 0
    iexact Hs

/-- **The crash predicate's projection**: it says nothing of the disk. -/
theorem writeCrash_proj (γdisk γsw : GName) (dk : Nat → BitVec 8) :
    diskImgAuthSized γdisk writeDiskBytes dk ∗ ▷ writeCrash γdisk γsw ⊢@{IProp GF}
      ◇ (diskImgAuthSized γdisk writeDiskBytes dk ∗ ▷ writeCrash γdisk γsw ∗ ⌜True⌝) := by
  iintro ⟨Ha, Hc⟩
  imodintro
  iframe Ha Hc

variable [GhostVarG GF LogMirror]

/-- **The swap hook**, generic in the era's registration `Reg` and the era's mirror name `γm`:
at a power-on of era `gen + 1`, the swap counter rises to at least `gen + 1`, and its receipt
goes to the boot with half of the era's mirror.  The other half and `Reg` are dropped.  The
era's turn `T` passes through, and nothing is lent. -/
theorem writeCrash_swap_gen (Reg : IProp GF) (γdisk γsw γst γm : GName) (gen : Nat)
    (dk : Nat → BitVec 8) (T : IProp GF) :
    Reg ∗ MonoNat.lb_own γst (.ofNat (gen + 1)) ∗
        MonoNat.auth_own γst (DFrac.own 1) (.ofNat (gen + 1)) ∗
        diskImgAuthSized γdisk writeDiskBytes dk ∗ (γm ↪VAR (writeMirror dk)) ∗
        writeCrash γdisk γsw ∗ T ⊢@{IProp GF}
      |==> ◇ (MonoNat.auth_own γst (DFrac.own 1) (.ofNat (gen + 1)) ∗
        diskImgAuthSized γdisk writeDiskBytes dk ∗ ▷ writeCrash γdisk γsw ∗
        (γm ↪VAR{.own (1 : Qp).half} (writeMirror dk)) ∗
        MonoNat.lb_own γsw (.ofNat (gen + 1)) ∗ iprop(emp) ∗ T) := by
  have hmir := (ghost_var_fractional (GF := GF) γm (writeMirror dk)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hmir
  unfold writeCrash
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

end raw

/-! ### The swap hook in the adequacy theorem's form -/

section pre
variable {GF : BundledGFunctors.{0}} [MachGpreS GF]

/-- **The swap hook** in the form of `Slots.lean`'s `toyCrash_swap`: the era's registration is
the registry's discarded entry of era `E`, and its mirror is `E.mirrorName`. -/
theorem writeCrash_swap (γdisk γsw γreg γst : GName) (E : EraGS) (gen : Nat)
    (dk : Nat → BitVec 8) (T : IProp GF) :
    (γreg ↪◯MAP[gen]{.discard} E) ∗ MonoNat.lb_own γst (.ofNat (gen + 1)) ∗
        MonoNat.auth_own γst (DFrac.own 1) (.ofNat (gen + 1)) ∗
        diskImgAuthSized γdisk writeDiskBytes dk ∗ (E.mirrorName ↪VAR (writeMirror dk)) ∗
        writeCrash γdisk γsw ∗ T ⊢@{IProp GF}
      |==> ◇ (MonoNat.auth_own γst (DFrac.own 1) (.ofNat (gen + 1)) ∗
        diskImgAuthSized γdisk writeDiskBytes dk ∗ ▷ writeCrash γdisk γsw ∗
        (E.mirrorName ↪VAR{.own (1 : Qp).half} (writeMirror dk)) ∗
        MonoNat.lb_own γsw (.ofNat (gen + 1)) ∗ iprop(emp) ∗ T) :=
  writeCrash_swap_gen _ γdisk γsw γst E.mirrorName gen dk T

end pre

/-! ## The durable fact and the write permit, at the fixed record

`MachFixedGS.diskName` is the disk's name, and the state interpretation holds its authority at
the machine's image (`diskFixedInterp`).  The permit is stated for a record whose crash
predicate is `writeCrash` at the record's disk name and swap counter's name; the boot's
assembly gets that equation from the adequacy theorem's record shape. -/

section fixed
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-- **The durable fact** at the fixed record's disk name. -/
def sectorDone : IProp GF := sectorDoneAt (MachFixedGS.diskName (GF := GF))

instance sectorDone_persistent : Persistent (sectorDone (GF := GF)) := by
  unfold sectorDone; infer_instance

instance sectorDone_timeless : Timeless (sectorDone (GF := GF)) := by
  unfold sectorDone; infer_instance

/-- **The durable fact's agreement**: with the durable authority at an image, the image's
sector holds the data. -/
theorem sectorDone_read (dk : Nat → BitVec 8) :
    diskFixedAuth dk ∗ sectorDone ⊢@{IProp GF}
      ⌜Virtio.diskRead dk sectorOff Virtio.sectorSize = toyData⌝ := by
  unfold diskFixedAuth sectorDone
  exact sectorDoneAt_read _ _ dk

/-- **The durable fact beside the state interpretation's disk**, the form the guarantee of item
6 uses: at every state `g`, the kernel's sector holds the data (`sectorWritten`,
`MachToy/Spec.lean`). -/
theorem sectorDone_sectorWritten (g : GState) :
    diskFixedInterp g ∗ sectorDone ⊢@{IProp GF} ⌜sectorWritten g⌝ := by
  unfold diskFixedInterp sectorWritten
  exact sectorDone_read _

/-- **The write permit** of the kernel's write, a closed lemma: for every author's generation
`gd`, the drain of the kernel's sector with the kernel's data is permitted and hands back the
durable fact.  It holds whether the crash predicate has the full fragments or the durable fact
already (`writeCrash_drain`). -/
theorem writePermit
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)))
    (gd : Nat) :
    ⊢@{IProp GF} diskWritePermit gd toyWr sectorDone := by
  unfold diskWritePermit
  rw [hc]
  iintro %dk %n Hs _ Ha HP
  unfold diskFixedAuth
  imod writeCrash_drain _ _ _ dk $$ [Ha HP] with ⟨Ha, HP, #Hd⟩
  · iframe Ha HP
  imodintro
  iframe Ha Hs
  unfold sectorDone
  iframe Hd
  inext
  iexact HP

/-- The write permit is persistent: the drain's proof may use it at every drain. -/
theorem writePermit_persistent
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)))
    (gd : Nat) :
    ⊢@{IProp GF} □ diskWritePermit gd toyWr sectorDone := by
  imodintro
  iapply (writePermit hc gd)

end fixed

/-! ## The drain, in the disk's model

The disk's root drains one cached sector at a time (`Virtio.drain`).  When the cache holds only
the kernel's sector with the data, a drain leaves the image as it is or writes the data at the
sector: it is the kernel's write or nothing. -/

/-- A drain of a cache that holds only the kernel's sector with the data leaves the image, or
applies the kernel's write to it, and leaves the cache holding only that entry. -/
theorem drain_disk (v : VirtioState) (hc : ∀ e ∈ v.cache, e = (toySector, toyData)) (s : Nat) :
    ((Virtio.drain v s).disk = v.disk ∨ (Virtio.drain v s).disk = wrApply toyWr v.disk) ∧
      ∀ e ∈ (Virtio.drain v s).cache, e = (toySector, toyData) := by
  unfold Virtio.drain
  cases hg : Virtio.alistGet v.cache s with
  | none => exact ⟨.inl rfl, hc⟩
  | some bs =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hg
    have hm := List.mem_of_find?_eq_some he
    have hs := List.find?_some he
    rw [hc e hm] at hs ⊢
    simp only [decide_eq_true_eq] at hs
    subst hs
    refine ⟨.inr rfl, fun e' he' => ?_⟩
    exact hc e' (List.mem_filter.1 he').1

/-- The drained sector's entry leaves the cache: after a drain of the kernel's sector, the cache
no longer holds it. -/
theorem drain_cache_toySector (v : VirtioState) :
    Virtio.alistGet (Virtio.drain v toySector).cache toySector = none := by
  unfold Virtio.drain
  cases hg : Virtio.alistGet v.cache toySector with
  | none => exact hg
  | some bs =>
    simp only [Virtio.alistGet, Virtio.alistDel, Option.map_eq_none_iff]
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    simp [hx.2]

end MachToy
