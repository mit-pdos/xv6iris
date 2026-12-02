/-
MachCSL: the durable disk's ghost map, a range at a time (lane `mach-toy`, task K2).

`MachCSL/DiskImg.lean` moves the image only from the WHOLE fragment of `[0, N)`
(`diskImgSized_write`), and has no persistent fragment.  A client that writes one sector needs
both at the sector's range alone.  This file of the overlay adds, over any instance of the
ghost map, as `DiskImg.lean` states its own lemmas:

* the split of a range's fragments and of a read of the image at a point
  (`diskImgBytes_append`, `diskRead_add`);
* the write of a range under the sized authority, from the range's fragments: the authority
  moves to `Virtio.diskWrite dk o bs'` (`diskImgSized_writeRange`);
* the DISCARDED fragments of a range (`diskImgBytesD`), persistent and timeless, and the
  discard (`diskImgBytes_persist`);
* the agreement of a range's discarded fragments with the authority: the image reads them
  (`diskImgSizedD_read`).

A discarded fragment fixes its byte in the authority for ever: no update of the ghost map can
change it.  So a client that holds it knows the image's byte at every later state.

It belongs in `MachCSL/DiskImg.lean`; the main tree has no user for it yet.
-/
import MachCSL.DiskImg

noncomputable section

namespace MachCSL

open Iris Iris.BI Iris.ProofMode Std

/-! ## Reading an image at a split point -/

/-- A read of `n + m` bytes is the read of the first `n` and then of the next `m`. -/
theorem diskRead_add (dk : Nat → BitVec 8) (o n m : Nat) :
    Virtio.diskRead dk o (n + m) = Virtio.diskRead dk o n ++ Virtio.diskRead dk (o + n) m := by
  unfold Virtio.diskRead
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp, Nat.add_assoc]

section
variable {GF : BundledGFunctors.{0}} [GhostMapG GF Nat (BitVec 8) DiskMapF]

/-! ## Splitting a range's fragments -/

/-- The fragments of `bs ++ cs` from `o` are those of `bs` from `o` and those of `cs` after
them. -/
theorem diskImgBytes_append (γ : GName) (o : Nat) (bs cs : List (BitVec 8)) :
    diskImgBytes (GF := GF) γ o (bs ++ cs) ⊣⊢
      iprop(diskImgBytes γ o bs ∗ diskImgBytes γ (o + bs.length) cs) := by
  induction bs generalizing o with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    show _ ⊣⊢ iprop(emp ∗ _)
    exact emp_sep.symm
  | cons b bs ih =>
    rw [List.cons_append, diskImgBytes_cons, diskImgBytes_cons, List.length_cons,
      show o + (bs.length + 1) = o + 1 + bs.length by omega]
    constructor
    · iintro ⟨Hb, H⟩
      icases (ih (o + 1)).1 $$ H with ⟨H1, H2⟩
      iframe Hb H1 H2
    · iintro ⟨⟨Hb, H1⟩, H2⟩
      iframe Hb
      iapply (ih (o + 1)).2
      iframe H1 H2

/-! ## The write of a range -/

/-- **The write of a range**: the owner of a range's fragments moves the sized authority to the
image with the range rewritten, and its fragments to the new bytes.  The new bytes are as many
as the old. -/
theorem diskImgSized_writeRange (γ : GName) (N : Nat) (dk : Nat → BitVec 8) (o : Nat)
    (bs bs' : List (BitVec 8)) (hlen : bs'.length = bs.length) :
    diskImgAuthSized γ N dk ∗ diskImgBytes γ o bs ⊢@{IProp GF}
      |==> (diskImgAuthSized γ N (Virtio.diskWrite dk o bs') ∗ diskImgBytes γ o bs') := by
  unfold diskImgAuthSized
  iintro ⟨⟨%dmap, Ha, %hv, %hdom⟩, Hbs⟩
  ihave %hold := diskImgBytes_lookup γ dmap o bs $$ [Ha Hbs]
  · iframe Ha Hbs
  ihave Hu := diskImgBytes_update_gen γ dmap o bs bs' hlen $$ [Ha Hbs]
  · iframe Ha Hbs
  imod Hu with ⟨%dmap', Ha, Hbs, %hin, %hout⟩
  imodintro
  iframe Hbs
  iexists dmap'
  iframe Ha
  ipureintro
  refine ⟨fun x b hx => ?_, fun x b hx => ?_⟩
  · -- the new map views the new image
    by_cases hr : o ≤ x ∧ x - o < bs'.length
    · obtain ⟨b', hb'⟩ : ∃ b', bs'[x - o]? = some b' := ⟨bs'[x - o], List.getElem?_eq_getElem hr.2⟩
      have h1 := hin (x - o) b' hb'
      rw [Nat.add_sub_cancel' hr.1, hx, Option.some.injEq] at h1
      subst h1
      unfold Virtio.diskWrite
      rw [ite_eq_left hr.1, hb']
    · have hx' : get? dmap x = some b := by
        rw [← hout x (fun j hj he => hr ⟨by omega, by omega⟩)]
        exact hx
      have hdk := hv x b hx'
      unfold Virtio.diskWrite
      split
      · rw [List.getElem?_eq_none (by omega)]
        exact hdk
      · exact hdk
  · -- the domain did not move
    by_cases hr : o ≤ x ∧ x - o < bs'.length
    · have hj : x - o < bs.length := hlen ▸ hr.2
      have h1 := hold (x - o) bs[x - o] (List.getElem?_eq_getElem hj)
      rw [Nat.add_sub_cancel' hr.1] at h1
      exact hdom x _ h1
    · rw [hout x (fun j hj he => hr ⟨by omega, by omega⟩)] at hx
      exact hdom x b hx

/-! ## Discarded fragments -/

/-- The bytes `bs`, laid out from offset `o`, as DISCARDED fragments: persistent, and each
fixes its byte in the authority for ever. -/
def diskImgBytesD (γ : GName) : Nat → List (BitVec 8) → IProp GF
  | _, [] => iprop(emp)
  | o, b :: bs => iprop((γ ↪◯MAP[o]{DFrac.discard} b) ∗ diskImgBytesD γ (o + 1) bs)

theorem diskImgBytesD_cons (γ : GName) (o : Nat) (b : BitVec 8) (bs : List (BitVec 8)) :
    diskImgBytesD (GF := GF) γ o (b :: bs) =
      iprop((γ ↪◯MAP[o]{DFrac.discard} b) ∗ diskImgBytesD γ (o + 1) bs) :=
  rfl

instance diskImgBytesD_persistent (γ : GName) (o : Nat) (bs : List (BitVec 8)) :
    Persistent (diskImgBytesD (GF := GF) γ o bs) := by
  induction bs generalizing o with
  | nil => unfold diskImgBytesD; infer_instance
  | cons b bs ih => unfold diskImgBytesD; infer_instance

instance diskImgBytesD_timeless (γ : GName) (o : Nat) (bs : List (BitVec 8)) :
    Timeless (diskImgBytesD (GF := GF) γ o bs) := by
  induction bs generalizing o with
  | nil => unfold diskImgBytesD; infer_instance
  | cons b bs ih => unfold diskImgBytesD; infer_instance

/-- **The discard**: a range's fragments become discarded ones. -/
theorem diskImgBytes_persist (γ : GName) (o : Nat) (bs : List (BitVec 8)) :
    diskImgBytes (GF := GF) γ o bs ⊢ |==> diskImgBytesD γ o bs := by
  induction bs generalizing o with
  | nil =>
    iintro _
    imodintro
    unfold diskImgBytesD; iempintro
  | cons b bs ih =>
    rw [diskImgBytes_cons, diskImgBytesD_cons]
    unfold diskImgByte
    iintro ⟨Hb, Hbs⟩
    imod ghost_map_elem_persist γ o (DFrac.own 1) b $$ Hb with Hb
    imod ih (o + 1) $$ Hbs with Hbs
    imodintro
    iframe Hb Hbs

/-- Discarded fragments read the ghost map. -/
theorem diskImgBytesD_lookup (γ : GName) (dmap : DiskMapF (BitVec 8)) :
    ∀ (o : Nat) (bs : List (BitVec 8)),
    (γ ↪●MAP dmap) ∗ diskImgBytesD γ o bs ⊢@{IProp GF}
      ⌜∀ j b, bs[j]? = some b → get? dmap (o + j) = some b⌝ := by
  intro o bs
  induction bs generalizing o with
  | nil =>
    iintro _
    ipureintro
    intro j b h
    simp at h
  | cons b bs ih =>
    rw [diskImgBytesD_cons]
    iintro ⟨Ha, Hb, Hbs⟩
    ihave %h0 := ghost_map_lookup $$ Ha Hb
    ihave %hs := ih (o + 1) $$ [Ha Hbs]
    · iframe Ha Hbs
    ipureintro
    intro j b' hj
    cases j with
    | zero => simp at hj; subst hj; simpa using h0
    | succ j =>
      have := hs j b' (by simpa using hj)
      rwa [show o + 1 + j = o + (j + 1) by omega] at this

/-- **The agreement**: a range's discarded fragments read the image the sized authority is
at. -/
theorem diskImgSizedD_read (γ : GName) (N : Nat) (dk : Nat → BitVec 8) (o : Nat)
    (bs : List (BitVec 8)) :
    diskImgAuthSized γ N dk ∗ diskImgBytesD γ o bs ⊢@{IProp GF}
      ⌜Virtio.diskRead dk o bs.length = bs⌝ := by
  unfold diskImgAuthSized
  iintro ⟨⟨%dmap, Ha, %hv, _⟩, Hbs⟩
  ihave %hl := diskImgBytesD_lookup γ dmap o bs $$ [Ha Hbs]
  · iframe Ha Hbs
  ipureintro
  apply List.ext_getElem?
  intro j
  by_cases hj : j < bs.length
  · rw [diskRead_lookup dk o bs.length j hj]
    obtain ⟨b, hb⟩ : ∃ b, bs[j]? = some b := ⟨bs[j], List.getElem?_eq_getElem hj⟩
    rw [hb, hv _ _ (hl j b hb)]
  · rw [List.getElem?_eq_none (by rw [diskRead_length]; omega), List.getElem?_eq_none (by omega)]

end

end MachCSL
