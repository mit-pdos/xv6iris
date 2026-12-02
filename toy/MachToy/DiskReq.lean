/-
MachToy: the disk with the kernel's one request, its invariant, the hart's accessors and the
root's derivation (stage M5, task D6a; the design is
`claude-notes/projects/liveness/mach-toy/briefs/D5-design.md`, "The disk with one request").

The toy kernel's primary configures the disk with six word stores, and the disk then pops the
one request of the boot image, serves it and drains its sector.  The disk's invariant
(`diskReqInv`) holds, beside the disk's half of its mirror, what `diskReqR` says of the disk's
state.

* The stage token.  A ghost counter in two halves, one here and one with the primary, counts
  the driver's stores that have landed (`stageTok`).  At stage `k` the disk's configuration is
  `drvCfg k`; at stage 6 it is the driver's whole configuration `toyCfg`, and only then can the
  queue be live.
* The request's progress.  A second ghost counter in two halves (`reqHalf`) counts the
  request's steps: 0 before the pop, then popped, fetched, latched, served, status written,
  pushed, complete (1 to 7).  The invariant holds one half; the other is the root's before the
  pop and the serving task's after it.  At each value the disk's state is fixed up to the cache
  and the image (`ReqAt`).
* The durable fact.  Once the request is served and its sector has left the cache, or is
  pushed or complete, the invariant holds `sectorDone` (`Drained`).
* The byte histories the disk writes.  The status byte's and the used entry's are here until
  the pop, which hands them to the serving task.  The used index's are here for ever, with the
  clause the primary's poll reads: until the request is complete they hold the boot image's
  zero.
* The read-only image bytes of the request's fields (`reqRO`), which every DMA read of the
  disk is pinned by.

The hart's accessors are the six stores (`drvStore_au` and its six instances), each in the form
`wp_m_sb_dev`'s accessor takes at width 4 (`devWriteAU`), moving the stage token; and the poll
(`poll_au`), in the form `wp_m_ld_auv`'s accessor takes at width 2 (`readAUv`), whose result is
"read 0, or `sectorDone`".

The root's derivation (`root_body`) is over `DevM.LeaseD` (`toy/MachCSL/WpDevDisk.lean`).  Its
pop reads the available ring through the read-only bytes, takes the status byte's and the used
entry's histories at its guard and hands them, with the request counter's other half, to the
serving task at the fork.  Its drain is the `stepD` arm: the first phase opens the crash
invariant, the second runs the write permit (`writePermit`).
-/
import MachCSL.WpMmodeShared
import MachToy.Disk
import MachToy.Durable

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std MachCSL

/-! ## The driver's configuration, store by store -/

/-- The register offset of the driver's store `k` (0 to 5): the three addresses, the queue's
size, ready, the status. -/
def drvOff : Nat → Nat
  | 0 => Virtio.offQueueDescLow
  | 1 => Virtio.offDriverDescLow
  | 2 => Virtio.offDeviceDescLow
  | 3 => Virtio.offQueueNum
  | 4 => Virtio.offQueueReady
  | _ => Virtio.offStatus

/-- The source register's value of the driver's store `k`. -/
def drvVal : Nat → BitVec 64
  | 0 => reqDesc
  | 1 => reqAvail
  | 2 => reqUsed
  | 3 => 4#64
  | 4 => 1#64
  | _ => 4#64

/-- The word the driver's store `k` writes: the low word of its source register. -/
def drvWord (k : Nat) : BitVec (8 * 4) := BitVec.extractLsb' 0 32 (drvVal k)

/-- The stores are those of `RulesCheck.lean`'s `drvStores`, in order. -/
theorem drvStores_offVal :
    drvStores.map (fun s => (s.2.1, s.2.2)) = (List.range 6).map fun k => (drvOff k, drvVal k) :=
  rfl

/-- The disk's configuration once the driver's first `k` stores have landed on a reset disk. -/
def drvCfg : Nat → VirtioCfg
  | 0 => Virtio.cfg0
  | 1 => { Virtio.cfg0 with desc := reqDesc }
  | 2 => { Virtio.cfg0 with desc := reqDesc, avail := reqAvail }
  | 3 => { Virtio.cfg0 with desc := reqDesc, avail := reqAvail, used := reqUsed }
  | 4 => { Virtio.cfg0 with desc := reqDesc, avail := reqAvail, used := reqUsed, qnum := 4#32 }
  | 5 =>
    { Virtio.cfg0 with
      desc := reqDesc, avail := reqAvail, used := reqUsed, qnum := 4#32, ready := true }
  | _ => toyCfg

/-- The queue is live only once all six stores have landed. -/
theorem drvCfg_live (k : Nat) (hk : k ≤ 6) (h : Virtio.live (drvCfg k) = true) : k = 6 := by
  obtain _ | _ | _ | _ | _ | _ | k := k
  all_goals first | rfl | (revert h; decide) | omega

/-- **The driver's store `k`** on a disk at stage `k` lands, and leaves the disk at stage
`k + 1`.  Only the configuration moves. -/
theorem drvStore_write (k : Nat) (hk : k < 6) (s : VirtioState) (hs : s.cfg = drvCfg k) :
    Virtio.writeN s (drvOff k) 4 (drvWord k) = some { s with cfg := drvCfg (k + 1) } := by
  obtain ⟨cfg, isr, seen, inflight, usedIdx, disk, cache, taken, cap⟩ := s
  simp only at hs
  subst hs
  obtain _ | _ | _ | _ | _ | _ | k := k
  all_goals first
    | omega
    | simp [Virtio.writeN, Virtio.castW, Virtio.write, drvOff, drvWord, drvVal, drvCfg, toyCfg,
        Virtio.offStatus, Virtio.offDeviceFeaturesSel, Virtio.offDriverFeaturesSel,
        Virtio.offDriverFeatures, Virtio.offQueueSel, Virtio.offShmSel, Virtio.offQueueNum,
        Virtio.offQueueReady, Virtio.offQueueNotify, Virtio.offInterruptAck,
        Virtio.offQueueDescLow, Virtio.offQueueDescHigh, Virtio.offDriverDescLow,
        Virtio.offDriverDescHigh, Virtio.offDeviceDescLow, Virtio.cfg0, Virtio.qsizeOk, Virtio.setLo, reqDesc, reqAvail, reqUsed,
        Virtio.queueNumMax]

/-! ## The request's progress, in the disk's state -/

/-- The write cache holds nothing, or the kernel's sector with the data. -/
def CacheOk (c : List (Nat × List (BitVec 8))) : Prop := c = [] ∨ c = [(toySector, toyData)]

/-- The disk's state at step `n` of the request: 0 before the pop; then popped (1), fetched (2),
the capture latch taken (3), served (4), status written (5), pushed (6), complete (7).  The
cache holds the data from the capture until the drain; the used index is 1 once complete. -/
def ReqAt (s : VirtioState) : Nat → Prop
  | 0 => s.seen = 0 ∧ s.inflight = [] ∧ s.cache = [] ∧ s.taken = none ∧ s.usedIdx = 0
  | 1 => s.seen = 1 ∧ s.inflight = [(0, .popped)] ∧ s.cache = [] ∧ s.taken = none ∧ s.usedIdx = 0
  | 2 =>
    s.seen = 1 ∧ s.inflight = [(0, .fetched toyReq)] ∧ s.cache = [] ∧ s.taken = none ∧
      s.usedIdx = 0
  | 3 =>
    s.seen = 1 ∧ s.inflight = [(0, .fetched toyReq)] ∧ s.cache = [] ∧ s.taken = some 0 ∧
      s.usedIdx = 0
  | 4 =>
    s.seen = 1 ∧ s.inflight = [(0, .served toyReq)] ∧ CacheOk s.cache ∧ s.taken = some 0 ∧
      s.usedIdx = 0
  | 5 =>
    s.seen = 1 ∧ s.inflight = [(0, .status toyReq)] ∧ CacheOk s.cache ∧ s.taken = some 0 ∧
      s.usedIdx = 0
  | 6 =>
    s.seen = 1 ∧ s.inflight = [(0, .pushed toyReq)] ∧ s.cache = [] ∧ s.taken = some 0 ∧
      s.usedIdx = 0
  | _ => s.seen = 1 ∧ s.inflight = [] ∧ s.cache = [] ∧ s.taken = none ∧ s.usedIdx = 1

/-- The disk's state at stage `k` of the driver and step `n` of the request: the configuration
is the stage's, the request is popped only at stage 6, and the state is the step's. -/
def DiskAt (s : VirtioState) (k n : Nat) : Prop :=
  k ≤ 6 ∧ n ≤ 7 ∧ s.cfg = drvCfg k ∧ (n ≠ 0 → k = 6) ∧ ReqAt s n

/-- The request's sector has reached the image: the request is served or has its status, and
its sector has left the cache; or it is pushed or complete. -/
def Drained (s : VirtioState) (n : Nat) : Prop := ((n = 4 ∨ n = 5) ∧ s.cache = []) ∨ 6 ≤ n

theorem ReqAt_cacheOk {s : VirtioState} {n : Nat} (h : ReqAt s n) : CacheOk s.cache := by
  obtain _ | _ | _ | _ | _ | _ | _ | n := n
  all_goals first
    | exact .inl h.2.2.1
    | exact h.2.2.1

/-- The boot image's zero, as a history: one entry, at position 0. -/
def zeroHist : Nat → Hist := fun _ => [⟨0, 0, 0#8⟩]

/-- The used index's histories hold the boot image's zero until the request is complete. -/
def UsedOk (n : Nat) (Hs : Nat → Hist) : Prop :=
  (∀ j, j < 2 → Hs j ≠ []) ∧ (n < 7 → ∀ j, j < 2 → Hs j = zeroHist j)

/-- A read of histories that hold the boot image's zero reads zero. -/
theorem readsAre_zero {h : Agent} {tvn : Nat} {w : BitVec (8 * 2)}
    (hr : readsAre h tvn zeroHist 2 w) : w = 0#16 := by
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  simp only [zeroHist, Hist.read, HEnt.visible, Nat.zero_le, decide_true, Bool.true_or,
    List.find?_cons_of_pos, Option.map_some, Option.some.injEq] at h0 h1
  apply BitVec.eq_of_toNat_eq
  have e0 := congrArg BitVec.toNat h0
  have e1 := congrArg BitVec.toNat h1
  have hw := w.isLt
  simp only [nthByte, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMul, Nat.zero_mod, Nat.pow_zero, Nat.div_one] at e0 e1 hw ⊢
  omega

/-! ## The ghost state -/

/-- The names of the disk's two ghost counters: the driver's stage and the request's step. -/
structure DiskNames where
  stage : GName
  req : GName

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **The stage token**: the primary's half of the stage counter, at stage `k`. -/
def stageTok (γ : DiskNames) (k : Nat) : IProp GF :=
  MonoNat.auth_own γ.stage (.own (1 : Qp).half) (MaxNat.ofNat k)

/-- A half of the request counter, at step `n`. -/
def reqHalf (γ : DiskNames) (n : Nat) : IProp GF :=
  MonoNat.auth_own γ.req (.own (1 : Qp).half) (MaxNat.ofNat n)

/-- The request counter has reached step `n`: persistent. -/
def reqLb (γ : DiskNames) (n : Nat) : IProp GF := MonoNat.lb_own γ.req (MaxNat.ofNat n)

instance (γ : DiskNames) (k : Nat) : Timeless (stageTok (GF := GF) γ k) := by
  unfold stageTok; infer_instance
instance (γ : DiskNames) (n : Nat) : Timeless (reqHalf (GF := GF) γ n) := by
  unfold reqHalf; infer_instance
instance (γ : DiskNames) (n : Nat) : Timeless (reqLb (GF := GF) γ n) := by
  unfold reqLb; infer_instance
instance (γ : DiskNames) (n : Nat) : Persistent (reqLb (GF := GF) γ n) := by
  unfold reqLb; infer_instance

/-- A counter's whole authority is its two halves. -/
theorem mono_halves (γ : GName) (n : Nat) :
    MonoNat.auth_own (GF := GF) γ (.own 1) (MaxNat.ofNat n) ⊣⊢
      iprop(MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
        MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n)) := by
  have h := (inferInstance : Fractional (PROP := IProp GF)
    (fun q : Qp => MonoNat.auth_own γ (.own q) (MaxNat.ofNat n))).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- Two halves of a counter agree. -/
theorem mono_halves_agree (γ : GName) (n m : Nat) :
    MonoNat.auth_own (GF := GF) γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat m) ⊢ ⌜n = m⌝ := by
  iintro ⟨H1, H2⟩
  ihave %h := MonoNat.auth_own_agree γ _ _ _ _ $$ H1 H2
  have h2 := congrArg MaxNat.toNat h.2
  ipureintro
  simpa using h2

/-- Both halves of a counter move together, up. -/
theorem mono_halves_update (γ : GName) (n m : Nat) (h : n ≤ m) :
    MonoNat.auth_own (GF := GF) γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ⊢
      |==> (MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat m) ∗
        MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat m) ∗
        MonoNat.lb_own γ (MaxNat.ofNat m)) := by
  iintro H
  ihave Ha := (mono_halves γ n).2 $$ H
  imod MonoNat.own_update γ (MaxNat.ofNat n) (MaxNat.ofNat m)
    (by simp only [MaxNat.le_toNat]; omega) $$ Ha with ⟨Ha, #Hlb⟩
  icases (mono_halves γ m).1 $$ Ha with ⟨H1, H2⟩
  imodintro
  iframe H1 H2 Hlb

/-- A half at `n` and a lower bound `m` give `m ≤ n`. -/
theorem mono_half_lb (γ : GName) (n m : Nat) :
    MonoNat.auth_own (GF := GF) γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
      MonoNat.lb_own γ (MaxNat.ofNat m) ⊢ ⌜m ≤ n⌝ := by
  iintro ⟨H1, H2⟩
  ihave %h := MonoNat.auth_lb_own_valid γ _ _ _ $$ H1 H2
  ipureintro
  have := h.2
  simpa [MaxNat.le_toNat] using this

/-! ## The read-only bytes of the request -/

/-- A field of the request as read-only image bytes: its histories at the discarded fraction,
whose heads are the field's word. -/
def roField (f : ImgField) : IProp GF := iprop%
  ∃ Hs : Nat → Hist, histBytes f.pa f.n (fun _ => DFrac.discard) Hs ∗ ⌜headsAre Hs f.n f.w⌝

instance roField_persistent (f : ImgField) : Persistent (roField (GF := GF) f) := by
  unfold roField histBytes; infer_instance

instance roField_timeless (f : ImgField) : Timeless (roField (GF := GF) f) := by
  unfold roField histBytes; infer_instance

/-- The read-only bytes of every field the disk reads. -/
def reqRO : IProp GF := iprop%
  roField fAvailIdx ∗ roField fAvailRing0 ∗ roField fDesc0 ∗ roField fDesc1 ∗ roField fDesc2 ∗
    roField fHdrType ∗ roField fHdrSector ∗ roField fData

instance reqRO_persistent : Persistent (reqRO (GF := GF)) := by
  unfold reqRO; infer_instance

instance reqRO_timeless : Timeless (reqRO (GF := GF)) := by
  unfold reqRO; infer_instance

/-- A read-only field pins every DMA read of its bytes to its word, and gives back what it is
handed. -/
theorem roField_pin (f : ImgField) (Q : BitVec (8 * f.n) → Prop) (hQ : Q f.w) (P : IProp GF) :
    roField f ∗ P ⊢ dmaReadPinV f.pa f.n Q (fun _ => P) := by
  unfold roField dmaReadPinV
  iintro ⟨⟨%Hs, Hb, %hh⟩, HP⟩
  iexists (fun _ => DFrac.discard), Hs, f.w
  iframe Hb
  isplit
  · ipureintro; exact hh
  isplit
  · ipureintro; exact hQ
  iintro _
  iexact HP

/-! ## The invariant -/

/-- The byte histories of `n` bytes at `pa`, fully owned, at some values: what a DMA write needs
of its footprint. -/
def dmaCell (pa : PAddr) (n : Nat) : IProp GF := iprop%
  ∃ Hs : Nat → Hist, histBytes pa n (fun _ => DFrac.own 1) Hs

instance (pa : PAddr) (n : Nat) : Timeless (dmaCell (GF := GF) pa n) := by
  unfold dmaCell histBytes; infer_instance

/-- The used index's two bytes, with the clause the primary's poll reads. -/
def usedCell (n : Nat) : IProp GF := iprop%
  ∃ Hs : Nat → Hist, histBytes (reqUsed + 2#64) 2 (fun _ => DFrac.own 1) Hs ∗ ⌜UsedOk n Hs⌝

instance (n : Nat) : Timeless (usedCell (GF := GF) n) := by
  unfold usedCell histBytes; infer_instance

/-- The serving task's cells: the status byte's and the used entry's histories. -/
def taskCells : IProp GF := iprop% dmaCell reqStatus 1 ∗ dmaCell (reqUsed + 4#64) 8

instance : Timeless (taskCells (GF := GF)) := by
  unfold taskCells; infer_instance

/-- **What the disk's invariant holds beside the mirror**, at the disk's state `s`: the request's
read-only bytes; the stage counter's and the request counter's halves at a stage `k` and a step
`n` at which the state is as `DiskAt` says; the durable fact once the sector has reached the
image; the serving task's cells until the pop; the used index's cells. -/
def diskReqR (γ : DiskNames) (s : DevSt .virtio) : IProp GF := iprop%
  reqRO ∗
  ∃ k n : Nat,
    stageTok γ k ∗ reqHalf γ n ∗ ⌜DiskAt s k n⌝ ∗
    (⌜¬ Drained s n⌝ ∨ sectorDone) ∗
    (⌜n ≠ 0⌝ ∨ taskCells) ∗
    usedCell n

instance diskReqR_timeless (γ : DiskNames) (s : DevSt .virtio) :
    Timeless (diskReqR (GF := GF) γ s) := by
  unfold diskReqR; infer_instance

/-- **The disk's invariant** for the kernel with the write: its half of the mirror, at a state
where `diskReqR` holds. -/
def diskReqInv (γ : DiskNames) : IProp GF := devInvR diskN .virtio (diskReqR γ)

instance diskReqInv_persistent (γ : DiskNames) : Persistent (diskReqInv (GF := GF) γ) := by
  unfold diskReqInv devInvR; infer_instance

/-! ## The counters' laws, at their names -/

theorem stageTok_agree (γ : DiskNames) (k k' : Nat) :
    stageTok (GF := GF) γ k ∗ stageTok γ k' ⊢ ⌜k = k'⌝ := by
  unfold stageTok; exact mono_halves_agree γ.stage k k'

theorem stageTok_update (γ : DiskNames) (k k' : Nat) (h : k ≤ k') :
    stageTok (GF := GF) γ k ∗ stageTok γ k ⊢ |==> (stageTok γ k' ∗ stageTok γ k') := by
  unfold stageTok
  iintro H
  imod mono_halves_update γ.stage k k' h $$ H with ⟨H1, H2, -⟩
  imodintro
  iframe H1 H2

theorem reqHalf_agree (γ : DiskNames) (n n' : Nat) :
    reqHalf (GF := GF) γ n ∗ reqHalf γ n' ⊢ ⌜n = n'⌝ := by
  unfold reqHalf; exact mono_halves_agree γ.req n n'

theorem reqHalf_update (γ : DiskNames) (n n' : Nat) (h : n ≤ n') :
    reqHalf (GF := GF) γ n ∗ reqHalf γ n ⊢ |==> (reqHalf γ n' ∗ reqHalf γ n' ∗ reqLb γ n') := by
  unfold reqHalf reqLb
  exact mono_halves_update γ.req n n' h

theorem reqHalf_lb (γ : DiskNames) (n m : Nat) :
    reqHalf (GF := GF) γ n ∗ reqLb γ m ⊢ ⌜m ≤ n⌝ := by
  unfold reqHalf reqLb; exact mono_half_lb γ.req n m

/-! ## The hart's accessors -/

/-- **The driver's store `k`** (`k < 6`), in the form the accessor of a device store takes
(`devWriteAU`, as `wp_m_sb_dev` has it, at width 4): with the disk's invariant and the stage
token at `k`, the store of `drvWord k` to the register at `drvOff k` lands and hands back the
stage token at `k + 1`.  Only the primary holds the token, so no other store reaches the disk's
registers. -/
theorem drvStore_au (γ : DiskNames) (k : Nat) (hk : k < 6) :
    diskReqInv γ ∗ stageTok γ k ⊢@{IProp GF}
      devWriteAU .virtio (drvOff k) 4 (drvWord k) (stageTok γ (k + 1)) := by
  unfold diskReqInv devInvR devWriteAU
  iintro ⟨#Hinv, Htok⟩
  iinv Hinv with Hbody Hclose
  icases Hbody with ⟨%s, >Hfrag, >HR⟩
  unfold diskReqR
  icases HR with ⟨#Hro, %k', %n, Hst, Hreq, %hat, Hdur, Hcells, Hused⟩
  ihave %hkk := stageTok_agree γ k k' $$ [Htok Hst]
  · iframe Htok Hst
  subst hkk
  obtain ⟨-, hn7, hcfg, hn6, hreq⟩ := hat
  have hn : n = 0 := by
    by_cases h : n = 0
    · exact h
    · exact absurd (hn6 h) (by omega)
  subst hn
  have hw := drvStore_write k hk s hcfg
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  iexists s
  iframe Hfrag
  isplit
  · ipureintro
    show (Virtio.writeN s (drvOff k) 4 (drvWord k)).isSome = true
    rw [hw]; rfl
  inext
  iintro %s' %hs' Hfrag
  have he : s' = { (show VirtioState from s) with cfg := drvCfg (k + 1) } := by
    have : Virtio.writeN s (drvOff k) 4 (drvWord k) = some s' := hs'
    rw [hw] at this
    exact (Option.some.inj this).symm
  subst he
  imod Hmask
  imod stageTok_update γ k (k + 1) (Nat.le_succ k) $$ [Htok Hst] with ⟨Htok, Hst⟩
  · iframe Htok Hst
  imod Hclose $$ [Hfrag Hst Hreq Hdur Hcells Hused]
  · inext
    iexists { (show VirtioState from s) with cfg := drvCfg (k + 1) }
    iframe Hfrag
    try unfold diskReqR
    iframe Hro
    iexists (k + 1), 0
    iframe Hst Hreq Hcells Hused
    isplit
    · ipureintro
      exact ⟨by omega, by omega, rfl, fun h => absurd rfl h, hreq⟩
    icases Hdur with (%hd | #Hd)
    · ileft; ipureintro; exact hd
    · iright; iexact Hd
  imodintro
  iexact Htok

/-- The six stores' accessors, by name. -/
theorem drv_descW_au (γ : DiskNames) :
    diskReqInv γ ∗ stageTok γ 0 ⊢@{IProp GF}
      devWriteAU .virtio Virtio.offQueueDescLow 4 (BitVec.extractLsb' 0 32 reqDesc)
        (stageTok γ 1) :=
  drvStore_au γ 0 (by decide)

theorem drv_availW_au (γ : DiskNames) :
    diskReqInv γ ∗ stageTok γ 1 ⊢@{IProp GF}
      devWriteAU .virtio Virtio.offDriverDescLow 4 (BitVec.extractLsb' 0 32 reqAvail)
        (stageTok γ 2) :=
  drvStore_au γ 1 (by decide)

theorem drv_usedW_au (γ : DiskNames) :
    diskReqInv γ ∗ stageTok γ 2 ⊢@{IProp GF}
      devWriteAU .virtio Virtio.offDeviceDescLow 4 (BitVec.extractLsb' 0 32 reqUsed)
        (stageTok γ 3) :=
  drvStore_au γ 2 (by decide)

theorem drv_numW_au (γ : DiskNames) :
    diskReqInv γ ∗ stageTok γ 3 ⊢@{IProp GF}
      devWriteAU .virtio Virtio.offQueueNum 4 (BitVec.extractLsb' 0 32 (4#64 : BitVec 64))
        (stageTok γ 4) :=
  drvStore_au γ 3 (by decide)

theorem drv_readyW_au (γ : DiskNames) :
    diskReqInv γ ∗ stageTok γ 4 ⊢@{IProp GF}
      devWriteAU .virtio Virtio.offQueueReady 4 (BitVec.extractLsb' 0 32 (1#64 : BitVec 64))
        (stageTok γ 5) :=
  drvStore_au γ 4 (by decide)

theorem drv_statusW_au (γ : DiskNames) :
    diskReqInv γ ∗ stageTok γ 5 ⊢@{IProp GF}
      devWriteAU .virtio Virtio.offStatus 4 (BitVec.extractLsb' 0 32 (4#64 : BitVec 64))
        (stageTok γ 6) :=
  drvStore_au γ 5 (by decide)

/-- **The poll**, in the form the accessor of a plain load of a shared word takes (`readAUv`,
as `wp_m_ld_auv` has it, at width 2): the load of the used index reads 0, or the durable fact
holds.  Until the request is complete the used index's histories hold the boot image's zero;
once it is complete the invariant holds the durable fact. -/
theorem poll_au (γ : DiskNames) (cpu : CPU) (K : Nat) :
    diskReqInv γ ⊢@{IProp GF}
      readAUv cpu (reqUsed + 2#64) 2 K [] (fun w _ => iprop(⌜w = 0#16⌝ ∨ sectorDone)) := by
  unfold diskReqInv devInvR readAUv
  iintro #Hinv
  isplitl []
  · iapply (BigSepL.bigSepL_nil_intro (P := iprop(emp)))
    iempintro
  iinv Hinv with Hbody Hclose
  icases Hbody with ⟨%s, >Hfrag, >HR⟩
  unfold diskReqR
  icases HR with ⟨#Hro, %k, %n, Hst, Hreq, %hat, Hdur, Hcells, Hused⟩
  unfold usedCell
  icases Hused with ⟨%Hs, Hb, %hok⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  iexists (fun _ => DFrac.own 1), Hs
  iframe Hb
  isplit
  · ipureintro; exact hok.1
  inext
  iintro %w %tvn %_ %hr %_ Hb
  imod Hmask
  by_cases hn : n < 7
  · have hr' : readsAre (hartAgent cpu) tvn zeroHist 2 w := fun j hj => (hok.2 hn j hj) ▸ hr j hj
    have hw0 := readsAre_zero hr'
    imod Hclose $$ [Hfrag Hst Hreq Hdur Hcells Hb]
    · inext
      iexists s
      iframe Hfrag
      try unfold diskReqR
      iframe Hro
      iexists k, n
      iframe Hst Hreq Hdur Hcells
      isplitl []
      · ipureintro; exact hat
      try unfold usedCell
      iexists Hs
      iframe Hb
      ipureintro
      exact hok
    imodintro
    ileft
    ipureintro
    exact hw0
  · icases Hdur with (%hnd | #Hd)
    · exact absurd (.inr (by omega)) hnd
    imod Hclose $$ [Hfrag Hst Hreq Hcells Hb]
    · inext
      iexists s
      iframe Hfrag
      try unfold diskReqR
      iframe Hro
      iexists k, n
      iframe Hst Hreq Hcells
      isplit
      · ipureintro; exact hat
      isplitl []
      · iright; iexact Hd
      try unfold usedCell
      iexists Hs
      iframe Hb
      ipureintro
      exact hok
    imodintro
    iright
    iexact Hd

end

/-! ## Derivations from a false context

A branch that the knowledge of a `get` rules out still needs a derivation.  Its context is
false, and a program that drives no pin and whose DMA writes keep the image has a derivation
from a false context, whatever moves it makes: a step goes through the lent arm `stepD`, which
asks nothing of the image. -/

/-- A disk program with no pin and whose DMA writes keep the image `dk`. -/
inductive DevM.Plain {S T : Type} (dk : S → Nat → BitVec 8) : DevM S T Unit → Prop
  | pure (a : Unit) : Plain dk (.pure a)
  | op (o : DevOp S T) (k : o.ret → DevM S T Unit) (hp : ∀ c mm b, o ≠ .setPin c mm b)
      (hw : ∀ g pa n w, o = .dmaWrite g pa n w → ∀ s s', g s = some s' → dk s' = dk s)
      (hk : ∀ r, Plain dk (k r)) : Plain dk (.op o k)

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **A derivation from a false context**, of any program that drives no pin and whose DMA
writes keep the image. -/
theorem leaseD_of_false {S T : Type} (dk : S → Nat → BitVec 8) (Env : IProp GF) (E : CoPset)
    (R : S → IProp GF) (Lt : T → IProp GF) (Ce C : IProp GF) (hF : C ⊢ False)
    {m : DevM S T Unit} (hm : DevM.Plain dk m) : DevM.LeaseD dk Env E R Lt Ce C m := by
  induction hm with
  | pure a => exact .pure C a (hF.trans false_elim)
  | op o k hp hw _ ih =>
    cases o with
    | step g =>
      exact .stepD C C g k (fun _ _ _ _ => sep_elim_right.trans (absurdL hF)) (ih ())
    | get =>
      exact .get C (X := Unit) (fun _ _ => C) k (fun _ => absurdL hF) fun s _ => ih s
    | choose =>
      exact .op C .choose k (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun (fun _ => nofun)
        (fun _ => nofun) (fun _ _ _ => nofun) fun r => ih r
    | dmaRead pa n =>
      exact .dmaRead C pa n (fun _ _ => True) k (fun _ => absurdL hF) fun v _ => ih v
    | dmaWrite g pa n w =>
      exact .dmaWrite C C g pa n w k (fun _ _ _ => absurdL hF) (fun _ _ => absurdL hF)
        (hw g pa n w rfl) (ih ())
    | sample src =>
      exact .op C (.sample src) k (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
        (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) fun r => ih r
    | setPin c mm b => exact absurd rfl (hp c mm b)
    | fork t => exact .fork C C t k (hF.trans false_elim) fun tid => ih tid
    | join tid =>
      exact .op C (.join tid) k (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
        (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) fun r => ih r

end

/-- Prove `DevM.Plain` of a program with no pin and no DMA write. -/
macro "plain_tac" : tactic => `(tactic|
  repeat' (first
    | exact DevM.Plain.pure _
    | (apply DevM.Plain.op
       · intro _ _ _ h; cases h
       · intro _ _ _ _ h; cases h)
    | split
    | intro _))

/-! ## The root's derivation -/

/-- The crash invariant is apart from the disk's: the drain opens it inside the disk's. -/
theorem crashN_diskN : (↑crashN : CoPset) ⊆ ⊤ \ ↑diskN := by
  have hd : (↑crashN : CoPset) ## ↑diskN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  rw [CoPset.in_diff]
  exact ⟨CoPset.subseteq_top p hp, fun hc => hd p ⟨hp, hc⟩⟩

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- The root's context between rounds: the request counter's other half at 0 before the pop,
the record that the request is popped after it. -/
def rootC (γ : DiskNames) : IProp GF := iprop% reqHalf γ 0 ∨ reqLb γ 1

/-- What the serving task of `t` starts from: the head is 0, the request counter's other half at
step 1, the record of the pop, and the cells the task writes. -/
def taskStart (γ : DiskNames) : DevTask .virtio → IProp GF
  | .serve h => iprop% ⌜h = 0#16⌝ ∗ reqHalf γ 1 ∗ reqLb γ 1 ∗ taskCells

/-! ### The model's facts the root uses -/

/-- At every step but the served and status ones the cache is empty. -/
theorem ReqAt_cached {s : VirtioState} {n : Nat} (h : ReqAt s n)
    (hc : s.cache = [(toySector, toyData)]) : n = 4 ∨ n = 5 := by
  obtain _ | _ | _ | _ | _ | _ | _ | n := n
  all_goals first
    | (left; rfl)
    | (right; rfl)
    | (exfalso; have h3 := h.2.2.1; rw [hc] at h3; exact List.cons_ne_nil _ _ h3)

/-- A drain of a cache that holds the kernel's sector or nothing leaves the state as it is, or
writes the data to the image and empties the cache. -/
theorem drain_cases (s : VirtioState) (x : Nat) (hc : CacheOk s.cache) :
    Virtio.drain s x = s ∨
      (s.cache = [(toySector, toyData)] ∧
        Virtio.drain s x = { s with disk := wrApply toyWr s.disk, cache := [] }) := by
  unfold Virtio.drain
  rcases hc with h | h
  · left
    rw [h]
    rfl
  · by_cases hx : x = toySector
    · subst hx
      right
      refine ⟨h, ?_⟩
      rw [h]
      rfl
    · left
      have hg : Virtio.alistGet s.cache x = none := by
        rw [h]
        simp only [Virtio.alistGet, List.find?_cons, List.find?_nil]
        have : decide (toySector = x) = false := decide_eq_false (Ne.symm hx)
        rw [this]
        rfl
      rw [hg]

/-! ### The pop -/

/-- What the root learns at the pop arm's read of its state `v`: the queue is live only at the
driver's configuration, and then the stage has reached 6; the pop index is 0 or 1; and the
root holds the request counter's other half at 0 before the pop, the record of the pop after
it. -/
def popKnow (γ : DiskNames) (v : VirtioState) : IProp GF := iprop%
  ⌜Virtio.live v.cfg = true → v.cfg = toyCfg⌝ ∗ ⌜v.seen = 0 ∨ v.seen = 1⌝ ∗
  (⌜Virtio.live v.cfg = false⌝ ∨ MonoNat.lb_own γ.stage (MaxNat.ofNat 6)) ∗
  ((⌜v.seen = 0⌝ ∗ reqHalf γ 0) ∨ (⌜v.seen ≠ 0⌝ ∗ reqLb γ 1))

theorem ReqAt_seen {s : VirtioState} {n : Nat} (h : ReqAt s n) :
    (n = 0 → s.seen = 0) ∧ (n ≠ 0 → s.seen = 1) := by
  obtain _ | _ | _ | _ | _ | _ | _ | n := n
  all_goals exact ⟨fun hn => by first | exact h.1 | omega, fun hn => by first | exact h.1 | omega⟩

/-- The pop arm's read of the state. -/
theorem pop_know (γ : DiskNames) (s : DevSt .virtio) :
    iprop(rootC (GF := GF) γ ∗ diskReqR γ s) ⊢ |==> (diskReqR γ s ∗ ∃ _ : Unit, popKnow γ s) := by
  unfold diskReqR rootC popKnow
  iintro ⟨HC, #Hro, %k, %n, Hst, Hreq, %hat, Hdur, Hcells, Hused⟩
  obtain ⟨hk6, hn7, hcfg, hn6, hreq⟩ := hat
  have hseen := ReqAt_seen hreq
  have hlive : Virtio.live (show VirtioState from s).cfg = true →
      (show VirtioState from s).cfg = toyCfg := by
    intro hl
    rw [hcfg] at hl ⊢
    rw [drvCfg_live k hk6 hl]
    rfl
  ihave #Hlb : ⌜Virtio.live (show VirtioState from s).cfg = false⌝ ∨
      MonoNat.lb_own γ.stage (MaxNat.ofNat 6) $$ [Hst]
  · cases hl : Virtio.live (show VirtioState from s).cfg
    · ileft; ipureintro; rfl
    · iright
      have hk : k = 6 := drvCfg_live k hk6 (hcfg ▸ hl)
      subst hk
      unfold stageTok
      iapply MonoNat.lb_own_get $$ Hst
  ihave ⟨Hknow, Hreq⟩ : ((⌜(show VirtioState from s).seen = 0⌝ ∗ reqHalf γ 0) ∨
      (⌜(show VirtioState from s).seen ≠ 0⌝ ∗ reqLb γ 1)) ∗ reqHalf γ n $$ [HC Hreq]
  · icases HC with (H0 | #H1)
    · ihave %hn := reqHalf_agree γ 0 n $$ [H0 Hreq]
      · iframe H0 Hreq
      iframe Hreq
      ileft
      iframe H0
      ipureintro
      exact hseen.1 hn.symm
    · ihave %hn := reqHalf_lb γ n 1 $$ [Hreq H1]
      · iframe Hreq H1
      iframe Hreq
      iright
      iframe H1
      ipureintro
      rw [hseen.2 (by omega)]
      decide
  imodintro
  isplitr [Hknow]
  · iframe Hro
    iexists k, n
    iframe Hst Hreq Hdur Hcells Hused
    ipureintro
    exact ⟨hk6, hn7, hcfg, hn6, hreq⟩
  iexists ()
  iframe Hknow Hlb
  ipureintro
  refine ⟨hlive, ?_⟩
  by_cases hn : n = 0
  · exact .inl (hseen.1 hn)
  · exact .inr (hseen.2 hn)

/-- After the pop arm, the root's context is back between rounds. -/
theorem popKnow_root (γ : DiskNames) (v : VirtioState) : popKnow (GF := GF) γ v ⊢ rootC γ := by
  unfold popKnow rootC
  iintro ⟨_, _, _, (⟨_, H⟩ | ⟨_, H⟩)⟩
  · ileft; iexact H
  · iright; iexact H

/-- A read of the state that learns nothing keeps the context. -/
theorem get_keep (C : IProp GF) (R : IProp GF) :
    iprop(C ∗ R) ⊢ |==> (R ∗ ∃ _ : Unit, C) := by
  iintro ⟨HC, HR⟩
  imodintro
  iframe HR
  iexists ()
  iexact HC

/-- A read-only field of the request, read through the invariant. -/
theorem diskReqR_pin (γ : DiskNames) (s : DevSt .virtio) (f : ImgField)
    (hf : reqRO (GF := GF) ⊢ roField f) (Q : BitVec (8 * f.n) → Prop) (hQ : Q f.w)
    (P : IProp GF) :
    iprop(P ∗ diskReqR γ s) ⊢ dmaReadPinV f.pa f.n Q (fun _ => iprop(diskReqR γ s ∗ P)) := by
  iintro ⟨HP, HR⟩
  ihave #Hro : reqRO $$ [HR]
  · unfold diskReqR
    icases HR with ⟨#Hro, -⟩
    iexact Hro
  iapply roField_pin f Q hQ
  isplitl []
  · iapply hf; iexact Hro
  · iframe HR HP

theorem reqRO_availIdx : reqRO (GF := GF) ⊢ roField fAvailIdx := by
  unfold reqRO; iintro #⟨H, -⟩; iexact H
theorem reqRO_availRing0 : reqRO (GF := GF) ⊢ roField fAvailRing0 := by
  unfold reqRO; iintro #⟨-, H, -⟩; iexact H
theorem reqRO_desc0 : reqRO (GF := GF) ⊢ roField fDesc0 := by
  unfold reqRO; iintro #⟨-, -, H, -⟩; iexact H
theorem reqRO_desc1 : reqRO (GF := GF) ⊢ roField fDesc1 := by
  unfold reqRO; iintro #⟨-, -, -, H, -⟩; iexact H
theorem reqRO_desc2 : reqRO (GF := GF) ⊢ roField fDesc2 := by
  unfold reqRO; iintro #⟨-, -, -, -, H, -⟩; iexact H
theorem reqRO_hdrType : reqRO (GF := GF) ⊢ roField fHdrType := by
  unfold reqRO; iintro #⟨-, -, -, -, -, H, -⟩; iexact H
theorem reqRO_hdrSector : reqRO (GF := GF) ⊢ roField fHdrSector := by
  unfold reqRO; iintro #⟨-, -, -, -, -, -, H, -⟩; iexact H
theorem reqRO_data : reqRO (GF := GF) ⊢ roField fData := by
  unfold reqRO; iintro #⟨-, -, -, -, -, -, -, H⟩; iexact H

/-- **The pop's guard**: from the state `s` where the request is not in flight, the pop puts it
in flight and moves the pop index to 1.  The root's half of the request counter, at 0 by
what it read, and the invariant's move together to step 1; the invariant's half stays, and the
other goes to the serving task with the task's cells. -/
theorem pop_step (γ : DiskNames) (v : VirtioState) (hv0 : v.seen = 0)
    (hlive : Virtio.live v.cfg = true) (s : DevSt .virtio) (hph : Virtio.phase s 0#16 = none) :
    iprop(popKnow (GF := GF) γ v ∗ diskReqR γ s) ⊢
      |==> (diskReqR γ { Virtio.setPhase s 0#16 .popped with
              seen := (show VirtioState from s).seen + 1#16 } ∗
        (taskStart γ (.serve 0#16) ∗ reqLb γ 1)) := by
  unfold popKnow diskReqR
  iintro ⟨⟨_, _, Hlb, Hk⟩, #Hro, %k, %n, Hst, Hreq, %hat, Hdur, Hcells, Hused⟩
  ihave H0 : reqHalf γ 0 $$ [Hk]
  · icases Hk with (⟨_, H⟩ | ⟨%hne, -⟩)
    · iexact H
    · exact absurd hv0 hne
  icases Hlb with (%hl | #Hlb)
  · rw [hlive] at hl; cases hl
  ihave %hn := reqHalf_agree γ 0 n $$ [H0 Hreq]
  · iframe H0 Hreq
  subst hn
  ihave %hk := mono_half_lb γ.stage k 6 $$ [Hst Hlb]
  · unfold stageTok; iframe Hst Hlb
  obtain ⟨hk6, -, hcfg, -, hreq⟩ := hat
  have hk : k = 6 := by omega
  subst hk
  obtain ⟨hs0, hinf, hca, hta, hui⟩ := hreq
  imod reqHalf_update γ 0 1 (by omega) $$ [H0 Hreq] with ⟨H1, H2, #Hlb1⟩
  · iframe H0 Hreq
  icases Hcells with (%h | Hcells)
  · exact absurd rfl h
  imodintro
  isplitr [H2 Hcells]
  · iframe Hro
    iexists 6, 1
    iframe Hst H1
    isplit
    · ipureintro
      refine ⟨le_refl _, by omega, hcfg, fun _ => rfl, ?_⟩
      refine ⟨?_, ?_, hca, hta, hui⟩
      · show (show VirtioState from s).seen + 1#16 = 1
        rw [hs0]; rfl
      · show Virtio.alistSet (show VirtioState from s).inflight 0#16 .popped = [(0, .popped)]
        rw [hinf]; rfl
    isplitl []
    · ileft; ipureintro
      unfold Drained
      omega
    isplitl []
    · ileft; ipureintro; omega
    unfold usedCell
    icases Hused with ⟨%Hs, Hb, %hok⟩
    iexists Hs
    iframe Hb
    ipureintro
    exact ⟨hok.1, fun _ => hok.2 (by omega)⟩
  · unfold taskStart
    dsimp only
    iframe H2 Hcells Hlb1
    ipureintro; rfl

/-! ### The drain -/

/-- **The drain**, the lent step, in its two phases.  If the cache does not hold the drained
sector, nothing moves.  If it holds the kernel's sector, the first phase opens the crash
invariant, and the second runs the write permit with the lent authority: the image moves by the
kernel's write, the crash predicate comes back, and the durable fact goes to the invariant,
whose cache is now empty. -/
theorem drain_step
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)))
    (γ : DiskNames) (s : DevSt .virtio) (x : Nat) (C : IProp GF) :
    iprop(crashInv ∗ C ∗ diskReqR γ s) ⊢
      |={⊤ \ ↑diskN, ∅}=> ▷ (diskLend (virtioDisk s) -∗ £ 1 ={∅, ⊤ \ ↑diskN}=∗
        (diskLend (virtioDisk (Virtio.drain s x)) ∗ diskReqR γ (Virtio.drain s x) ∗ C)) := by
  iintro ⟨#Hci, HC, HR⟩
  ihave %hco : ⌜CacheOk (show VirtioState from s).cache⌝ $$ [HR]
  · unfold diskReqR
    icases HR with ⟨-, %k, %n, -, -, %hat, -⟩
    ipureintro
    exact ReqAt_cacheOk hat.2.2.2.2
  rcases drain_cases s x hco with heq | ⟨hcache, heq⟩
  · rw [heq]
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    inext
    iintro Hl _
    imod Hmask
    imodintro
    iframe Hl HC HR
  · unfold crashInv
    imod (inv_acc crashN_diskN) $$ Hci with ⟨HP, Hclose⟩
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    inext
    iintro Hl _
    unfold diskLend
    icases Hl with ⟨Hdk, Hsa⟩
    ihave Hperm := writePermit hc (genId (GF := GF))
    unfold diskWritePermit
    imod Hperm $$ %(virtioDisk s) %(genId (GF := GF) + 1) Hsa %rfl Hdk HP with
      ⟨Hdk, HP, Hsa, #Hd⟩
    imod Hmask
    imod Hclose $$ HP
    imodintro
    rw [heq]
    iframe Hdk Hsa HC
    unfold diskReqR
    icases HR with ⟨#Hro, %k, %n, Hst, Hreq, %hat, -, Hcells, Hused⟩
    obtain ⟨hk6, hn7, hcfg, hn6, hreq⟩ := hat
    have h45 := ReqAt_cached hreq hcache
    iframe Hro
    iexists k, n
    iframe Hst Hreq Hcells Hused
    isplit
    · ipureintro
      refine ⟨hk6, hn7, hcfg, hn6, ?_⟩
      rcases h45 with rfl | rfl
      · exact ⟨hreq.1, hreq.2.1, .inl rfl, hreq.2.2.2.1, hreq.2.2.2.2⟩
      · exact ⟨hreq.1, hreq.2.1, .inl rfl, hreq.2.2.2.1, hreq.2.2.2.2⟩
    iright
    iexact Hd

/-! ### The round -/

/-- **The root's round**, from its context between rounds back to it.  The pop arm reads its
state, and goes on only where the queue is live, so at the driver's configuration.  It reads
the available ring's index (1) and, if the pop index is 0, the ring's first entry (head 0)
through the read-only bytes; reads its state again, and pops at the guard, which hands the
serving task its start.  The drain arm drains a sector by the lent step (`drain_step`).  The
branches the reads rule out have a false context (`leaseD_of_false`). -/
theorem root_body
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)))
    (γ : DiskNames) :
    DevM.LeaseD virtioDisk (crashInv (GF := GF)) (⊤ \ ↑diskN) (diskReqR γ) (taskStart γ)
      (rootC γ) (rootC γ) Virtio.body := by
  unfold Virtio.body DevM.chooseLt DevM.choose DevM.get DevM.modify DevM.guard DevM.step
    DevM.lift Virtio.dma16 DevM.dmaRead DevM.fork
  simp only [bind, DevM.bind, Pure.pure, DevM.lift]
  refine DevM.LeaseD.op _ _ _ (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun (fun _ => nofun)
    (fun _ => nofun) (fun _ _ _ => nofun) (fun kk => ?_)
  split
  · -- the pop arm
    refine DevM.LeaseD.get _ (X := Unit) (fun s _ => popKnow γ s) _ (fun s => pop_know γ s)
      (fun v _ => ?_)
    split
    · rename_i hlive
      by_cases hv : v.cfg = toyCfg
      · rw [hv, toyCfg_geometry.1]
        refine DevM.LeaseD.dmaReadV _ _ 2 (fun _ w => BitVec.extractLsb' 0 16 w = 1#16)
          (fun _ => popKnow γ v) _
          (fun s => diskReqR_pin γ s fAvailIdx reqRO_availIdx
            (fun w => BitVec.extractLsb' 0 16 w = 1#16) (by decide) _) (fun w hw => ?_)
        obtain ⟨_, hw⟩ := hw
        rw [hw]
        split
        · rename_i hne
          by_cases hs0 : v.seen = 0
          · rw [hs0, show Virtio.availRingAddr toyCfg 0 = fAvailRing0.pa by decide]
            refine DevM.LeaseD.dmaReadV _ _ 2 (fun _ w => BitVec.extractLsb' 0 16 w = 0#16)
              (fun _ => popKnow γ v) _
              (fun s => diskReqR_pin γ s fAvailRing0 reqRO_availRing0
                (fun w => BitVec.extractLsb' 0 16 w = 0#16) (by decide) _) (fun w hw => ?_)
            obtain ⟨_, hw⟩ := hw
            rw [hw]
            refine DevM.LeaseD.get _ (X := Unit) (fun _ _ => popKnow γ v) _
              (fun s => get_keep _ _) (fun _ _ => ?_)
            split
            · exact DevM.LeaseD.pure _ () (popKnow_root γ v)
            · refine DevM.LeaseD.step _ (iprop(taskStart γ (.serve 0#16) ∗ reqLb γ 1)) _ _
                (fun s s' os hg => ?_) (fun s s' os hg => ?_) ?_
              · by_cases hph : (Virtio.phase s 0#16).isSome = true
                · simp only [hph, ↓reduceIte, Option.map_none] at hg
                  cases hg
                · simp only [hph, Bool.false_eq_true, ↓reduceIte, Option.map_some,
                    Option.some.injEq, Prod.mk.injEq] at hg
                  obtain ⟨rfl, rfl⟩ := hg
                  exact pop_step γ v hs0 (hv ▸ hlive) s (Option.not_isSome_iff_eq_none.1 hph)
              · by_cases hph : (Virtio.phase s 0#16).isSome = true
                · simp only [hph, ↓reduceIte, Option.map_none] at hg
                  cases hg
                · simp only [hph, Bool.false_eq_true, ↓reduceIte, Option.map_some,
                    Option.some.injEq, Prod.mk.injEq] at hg
                  obtain ⟨rfl, rfl⟩ := hg
                  rfl
              · refine DevM.LeaseD.fork _ (reqLb γ 1) _ _ ?_
                  (fun _ => DevM.LeaseD.pure _ () ?_)
                · iintro ⟨HL, #Hlb⟩
                  iframe HL Hlb
                · unfold rootC
                  iintro #H
                  iright
                  iexact H
          · refine leaseD_of_false _ _ _ _ _ _ _ ?_ (by plain_tac)
            unfold popKnow
            iintro ⟨_, %h, -⟩
            exact absurd (h.resolve_left hs0) hne
        · exact DevM.LeaseD.pure _ () (popKnow_root γ v)
      · refine leaseD_of_false _ _ _ _ _ _ _ ?_ (by plain_tac)
        unfold popKnow
        iintro ⟨%h, -⟩
        exact absurd (h hlive) hv
    · exact DevM.LeaseD.pure _ () (popKnow_root γ v)
  · split
    · -- the drain arm
      refine DevM.LeaseD.get _ (X := Unit) (fun _ _ => rootC γ) _ (fun s => get_keep _ _)
        (fun v _ => ?_)
      split
      · exact DevM.LeaseD.pure _ () .rfl
      · refine DevM.LeaseD.op _ _ _ (fun _ _ _ _ => nofun) (fun _ _ => nofun) nofun
          (fun _ => nofun) (fun _ => nofun) (fun _ _ _ => nofun) (fun j => ?_)
        refine DevM.LeaseD.stepD _ (rootC γ) _ _ (fun s s' os hg => ?_)
          (DevM.LeaseD.pure _ () .rfl)
        simp only [Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        exact drain_step hc γ s _ (rootC γ)
    · -- idle
      exact DevM.LeaseD.pure _ () .rfl

end

end MachToy
