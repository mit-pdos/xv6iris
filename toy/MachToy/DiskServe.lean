/-
MachToy: the disk's serving task for the kernel's request, the disk's safety, and its set-up at
a power-on (stage M5, task D6b; the invariant and the root are `MachToy/DiskReq.lean`).

The serving task holds the request counter's other half from the pop on, at the request's step.
At each of its moves the half agrees with the invariant's, which fixes the disk's state up to
the cache and the image (`ReqAt`), and both halves move to the next step (`task_step`).

* The fetch reads the three descriptors and the header's type and sector through the request's
  read-only bytes, so it builds the kernel's request `toyReq` (`Kernel.lean`).
* The capture takes the latch and reads the data through the read-only bytes, and puts the
  kernel's sector with the data in the cache.
* The status byte and the used entry are written to the task's own cells.
* At the completion gate the cache is empty, because the disk writes through
  (`Virtio.completeOk`), so the sector has reached the image and the invariant hands out the
  durable fact (`gate_cache`).
* The used index's write is the completion: the invariant's cells take the disk's entry and
  the durable fact the task brought.

`disk_req_safe` is the disk's root thread's safety, in the form of `disk_safe`
(`MachToy/Disk.lean`), and `diskReq_setup` the set-up from what a power-on hands out: the
disk's half of its mirror at its reset state, the cells of the request's read-only bytes at the
boot image's bytes, and the cells of the zero RAM the disk writes.
-/
import MachToy.DiskReq

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std MachCSL

/-! ## Programs that keep the image and drive no pin -/

/-- A program that drives no pin and whose moves keep the image is `DevM.Plain`. -/
theorem plain_of_noPin {S T : Type} {dk : S → Nat → BitVec 8} {m : DevM S T Unit}
    (hp : DevM.NoPin m) (hk : DevM.KeepsDisk dk m) : DevM.Plain dk m := by
  induction hp with
  | pure a => exact .pure a
  | op o k hpin _ ih =>
    cases hk with
    | op _ _ _ hw hk' => exact .op o k hpin hw fun r => ih r (hk' r)

/-- The serving task's program is `DevM.Plain`. -/
theorem serve_plain (h : BitVec 16) : DevM.Plain virtioDisk (Virtio.serve h) :=
  plain_of_noPin (serve_noPin h) (Virtio.serve_keepsDisk h)

/-! ## The model's facts the task uses -/

/-- A phase change of the request in flight leaves it the one request in flight. -/
theorem setPhase_inflight (s : VirtioState) (ph ph' : VPhase) (h : s.inflight = [(0#16, ph)]) :
    (Virtio.setPhase s 0#16 ph').inflight = [(0#16, ph')] := by
  unfold Virtio.setPhase Virtio.alistSet
  rw [h]
  rfl

/-- The fetch's phase. -/
theorem at_fetched {s : VirtioState} {k : Nat} (h : DiskAt s k 1) :
    DiskAt (Virtio.setPhase s 0#16 (.fetched toyReq)) k 2 := by
  obtain ⟨hk, -, hcfg, hn, hs, hi, hc, ht, hu⟩ := h
  exact ⟨hk, by omega, hcfg, fun _ => hn (by omega), hs, setPhase_inflight s _ _ hi, hc, ht, hu⟩

/-- The latch. -/
theorem at_latched {s : VirtioState} {k : Nat} (h : DiskAt s k 2) :
    DiskAt { s with taken := some 0#16 } k 3 := by
  obtain ⟨hk, -, hcfg, hn, hs, hi, hc, -, hu⟩ := h
  exact ⟨hk, by omega, hcfg, fun _ => hn (by omega), hs, hi, hc, rfl, hu⟩

/-- The capture: the request is fetched, so its payload goes to the cache, at the kernel's
sector. -/
theorem at_served {s : VirtioState} {k : Nat} (h : DiskAt s k 3) :
    DiskAt (Virtio.setPhase (if Virtio.reqOf s 0#16 = some toyReq then
      Virtio.cacheReq s toyReq toyData else s) 0#16 (.served toyReq)) k 4 := by
  obtain ⟨hk, -, hcfg, hn, hs, hi, hc, ht, hu⟩ := h
  have hr : Virtio.reqOf s 0#16 = some toyReq := by
    unfold Virtio.reqOf Virtio.phase Virtio.alistGet
    rw [hi]
    rfl
  rw [ite_eq_left hr]
  have hca : (Virtio.cacheReq s toyReq toyData).cache = [(toySector, toyData)] := by
    rw [cacheReq_toyReq, hc]
    rfl
  exact ⟨hk, by omega, hcfg, fun _ => hn (by omega), hs, setPhase_inflight _ _ _ hi,
    .inr hca, ht, hu⟩

/-- The capture's cache: the kernel's sector with the data. -/
theorem served_cache {s : VirtioState} {k : Nat} (h : DiskAt s k 3) :
    (Virtio.setPhase (if Virtio.reqOf s 0#16 = some toyReq then
      Virtio.cacheReq s toyReq toyData else s) 0#16 (.served toyReq)).cache =
      [(toySector, toyData)] := by
  obtain ⟨-, -, -, -, -, hi, hc, -, -⟩ := h
  have hr : Virtio.reqOf s 0#16 = some toyReq := by
    unfold Virtio.reqOf Virtio.phase Virtio.alistGet
    rw [hi]
    rfl
  rw [ite_eq_left hr]
  show (Virtio.cacheReq s toyReq toyData).cache = _
  rw [cacheReq_toyReq, hc]
  rfl

/-- The status byte's phase. -/
theorem at_status {s : VirtioState} {k : Nat} (h : DiskAt s k 4) :
    DiskAt (Virtio.setPhase s 0#16 (.status toyReq)) k 5 := by
  obtain ⟨hk, -, hcfg, hn, hs, hi, hc, ht, hu⟩ := h
  exact ⟨hk, by omega, hcfg, fun _ => hn (by omega), hs, setPhase_inflight s _ _ hi, hc, ht, hu⟩

/-- At the completion gate, with the driver's configuration, the cache is empty: the disk
writes through, so the gate opens only once the sector has left the cache. -/
theorem gate_cache {s : VirtioState} (hca : CacheOk s.cache) (hcfg : s.cfg = toyCfg)
    (hok : Virtio.completeOk s toyReq 0#16 = true) : s.cache = [] := by
  rcases hca with h | h
  · exact h
  · exfalso
    have hr : Virtio.reqCached s toyReq = true := by
      unfold Virtio.reqCached; rw [h]; decide
    have hw : Virtio.wce toyCfg = false := by decide
    unfold Virtio.completeOk at hok
    rw [hcfg, hw, hr] at hok
    simp [toyReq, Virtio.blkTOut] at hok

/-- The gate: the cache is empty, so the sector is drained, and the request is pushed. -/
theorem at_pushed {s : VirtioState} {k : Nat} (h : DiskAt s k 5)
    (hok : Virtio.completeOk s toyReq 0#16 = true) :
    DiskAt (Virtio.setPhase s 0#16 (.pushed toyReq)) k 6 ∧ Drained s 5 := by
  obtain ⟨hk, -, hcfg, hn, hs, hi, hc, ht, hu⟩ := h
  have hk6 : k = 6 := hn (by omega)
  subst hk6
  have hc0 := gate_cache hc hcfg hok
  exact ⟨⟨hk, by omega, hcfg, fun _ => rfl, hs, setPhase_inflight s _ _ hi, hc0, ht, hu⟩,
    .inl ⟨.inr rfl, hc0⟩⟩

theorem not_drained_lt {s : VirtioState} {n : Nat} (h : n < 4) : ¬ Drained s n := by
  unfold Drained; omega

section
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-! ## The task's steps -/

/-- What the task learns at a read of its state: with its half of the request counter at `n`,
the state is at step `n`. -/
theorem task_know (γ : DiskNames) (n : Nat) (C : IProp GF) (s : DevSt .virtio) :
    iprop((reqHalf γ n ∗ C) ∗ diskReqR γ s) ⊢
      |==> (diskReqR γ s ∗ ∃ _ : Unit, iprop((reqHalf γ n ∗ C) ∗ ⌜∃ k, DiskAt s k n⌝)) := by
  unfold diskReqR
  iintro ⟨⟨Hn, HC⟩, #Hro, %k, %n', Hst, Hreq, %hat, Hdur, Hcells, Hused⟩
  ihave %he := reqHalf_agree γ n n' $$ [Hn Hreq]
  · iframe Hn Hreq
  subst he
  imodintro
  isplitr [Hn HC]
  · iframe Hro
    iexists k, n
    iframe Hst Hreq Hdur Hcells Hused
    ipureintro; exact hat
  iexists ()
  iframe Hn HC
  ipureintro
  exact ⟨k, hat⟩

/-- **A step of the task**, from step `n` to step `n + 1` (both between 1 and 6): the two halves
of the request counter move together, and the invariant's clauses follow the state.  The
caller says how the state moves at the step (`hat`) and why the sector is drained after it only
if it was before (`hdr`).  The durable clause before the step comes out too. -/
theorem task_step (γ : DiskNames) (n m : Nat) (hm : m = n + 1) (hn1 : 1 ≤ n) (hn6 : m < 7)
    (s s' : DevSt .virtio) (hat : ∀ k, DiskAt s k n → DiskAt s' k m)
    (hdr : ∀ k, DiskAt s k n → Drained s' m → Drained s n) (C : IProp GF) :
    iprop((reqHalf γ n ∗ C) ∗ diskReqR γ s) ⊢
      |==> (diskReqR γ s' ∗ ((reqHalf γ m ∗ C) ∗ (⌜¬ Drained s n⌝ ∨ sectorDone) ∗
        ⌜∃ k, DiskAt s k n⌝)) := by
  subst hm
  unfold diskReqR usedCell
  iintro ⟨⟨Hn, HC⟩, #Hro, %k, %n', Hst, Hreq, %hat0, Hdur, Hcells, Hused⟩
  ihave %he := reqHalf_agree γ n n' $$ [Hn Hreq]
  · iframe Hn Hreq
  subst he
  imod reqHalf_update γ n (n + 1) (Nat.le_succ n) $$ [Hn Hreq] with ⟨H1, H2, -⟩
  · iframe Hn Hreq
  icases Hused with ⟨%Hs, Hb, %hok⟩
  imodintro
  icases Hdur with (%hd | #Hd)
  · isplitr [H2 HC]
    · iframe Hro
      iexists k, (n + 1)
      iframe Hst H1
      isplit
      · ipureintro; exact hat k hat0
      isplitl []
      · ileft; ipureintro; exact fun h => hd (hdr k hat0 h)
      isplitl []
      · ileft; ipureintro; omega
      iexists Hs
      iframe Hb
      ipureintro
      exact ⟨hok.1, fun _ => hok.2 (by omega)⟩
    · iframe H2 HC
      isplitl []
      · ileft; ipureintro; exact hd
      ipureintro; exact ⟨k, hat0⟩
  · isplitr [H2 HC]
    · iframe Hro
      iexists k, (n + 1)
      iframe Hst H1
      isplit
      · ipureintro; exact hat k hat0
      isplitl []
      · iright; iexact Hd
      isplitl []
      · ileft; ipureintro; omega
      iexists Hs
      iframe Hb
      ipureintro
      exact ⟨hok.1, fun _ => hok.2 (by omega)⟩
    · iframe H2 HC
      isplitl []
      · iright; iexact Hd
      ipureintro; exact ⟨k, hat0⟩

/-- A cell the task owns gives the lease of a DMA write to it, and comes back with the write. -/
theorem dmaCell_lease (pa : PAddr) (n : Nat) (w : BitVec (8 * n)) (P : IProp GF) :
    dmaCell (GF := GF) pa n ∗ (dmaCell pa n -∗ P) ⊢ dmaWriteLease pa n w P := by
  unfold dmaCell dmaWriteLease
  iintro ⟨⟨%Hs, Hb⟩, Hback⟩
  iexists Hs, 0
  iframe Hb
  isplitl []
  · iapply topLbAt_0
  iintro %t Hb2 _ _ %_
  iapply Hback
  iexists (pushed Hs t diskAgent w)
  iexact Hb2

/-- The status byte's write, to the task's cell. -/
theorem status_lease (γ : DiskNames) (n : Nat) (X : IProp GF) (s : DevSt .virtio)
    (w : BitVec (8 * 1)) :
    iprop((reqHalf γ n ∗ taskCells ∗ X) ∗ diskReqR γ s) ⊢
      dmaWriteLease reqStatus 1 w iprop(|==> (diskReqR γ s ∗ (reqHalf γ n ∗ taskCells ∗ X))) := by
  unfold taskCells
  iintro ⟨⟨Hn, ⟨Hst, Hel⟩, HX⟩, HR⟩
  iapply dmaCell_lease
  iframe Hst
  iintro Hst
  imodintro
  iframe HR Hn Hst Hel HX

/-- The used entry's write, to the task's cell. -/
theorem elem_lease (γ : DiskNames) (n : Nat) (X : IProp GF) (s : DevSt .virtio)
    (w : BitVec (8 * 8)) :
    iprop((reqHalf γ n ∗ taskCells ∗ X) ∗ diskReqR γ s) ⊢
      dmaWriteLease (reqUsed + 4#64) 8 w
        iprop(|==> (diskReqR γ s ∗ (reqHalf γ n ∗ taskCells ∗ X))) := by
  unfold taskCells
  iintro ⟨⟨Hn, ⟨Hst, Hel⟩, HX⟩, HR⟩
  iapply dmaCell_lease
  iframe Hel
  iintro Hel
  imodintro
  iframe HR Hn Hst Hel HX

/-- **The completion**, the used index's write: from step 6, the invariant's cells of the used
index take the disk's entry, the request leaves the in-flight map and is complete (step 7), and
the durable fact the task brought stays with the invariant. -/
theorem complete_lease (γ : DiskNames) (X : IProp GF) (s : DevSt .virtio)
    (w : BitVec (8 * 2)) :
    iprop((reqHalf γ 6 ∗ taskCells ∗ (X ∗ sectorDone)) ∗ diskReqR γ s) ⊢
      dmaWriteLease (reqUsed + 2#64) 2 w
        iprop(|==> (diskReqR γ (Virtio.complete s 0#16) ∗
          (reqHalf γ 7 ∗ taskCells ∗ (X ∗ sectorDone)))) := by
  unfold diskReqR dmaWriteLease usedCell
  iintro ⟨⟨Hn, Hcells, HX, #Hd⟩, #Hro, %k, %n', Hst, Hreq, %hat, -, Hc, ⟨%Hs, Hb, %hok⟩⟩
  ihave %he := reqHalf_agree γ 6 n' $$ [Hn Hreq]
  · iframe Hn Hreq
  subst he
  iexists Hs, 0
  iframe Hb
  isplitl []
  · iapply topLbAt_0
  iintro %t Hb2 _ _ %_
  imod reqHalf_update γ 6 7 (by omega) $$ [Hn Hreq] with ⟨H1, H2, -⟩
  · iframe Hn Hreq
  imodintro
  obtain ⟨hk6, -, hcfg, hn6, hreq⟩ := hat
  obtain ⟨hs1, hinf, hca, hta, hui⟩ := hreq
  isplitr [H2 Hcells HX]
  · iframe Hro
    iexists k, 7
    iframe Hst H1
    isplit
    · ipureintro
      refine ⟨hk6, le_refl _, hcfg, fun _ => hn6 (by omega), ?_⟩
      refine ⟨hs1, ?_, hca, ?_, ?_⟩
      · show Virtio.alistDel (show VirtioState from s).inflight 0#16 = []
        rw [hinf]; rfl
      · show (if (show VirtioState from s).taken = some 0#16 then none
          else (show VirtioState from s).taken) = none
        rw [hta]; rfl
      · show (show VirtioState from s).usedIdx + 1#16 = 1
        rw [hui]; rfl
    isplitl []
    · iright; iexact Hd
    isplitl []
    · ileft; ipureintro; omega
    iexists (pushed Hs t diskAgent w)
    iframe Hb2
    ipureintro
    refine ⟨fun j _ => List.cons_ne_nil _ _, fun h => absurd h (by omega)⟩
  · iframe H2 Hcells HX Hd

/-- At step 6 the request is pushed, the used index is 0 and the configuration is the
driver's. -/
theorem at6_facts (γ : DiskNames) (X : IProp GF) (s : DevSt .virtio) :
    iprop((reqHalf γ 6 ∗ X) ∗ diskReqR γ s) ⊢
      ⌜Virtio.reqOf s 0#16 = some toyReq ∧ (show VirtioState from s).usedIdx = 0#16 ∧
        (show VirtioState from s).cfg = toyCfg⌝ := by
  unfold diskReqR
  iintro ⟨⟨Hn, -⟩, -, %k, %n, -, Hreq, %hat, -⟩
  ihave %he := reqHalf_agree γ 6 n $$ [Hn Hreq]
  · iframe Hn Hreq
  subst he
  obtain ⟨-, -, hcfg, hn, -, hi, -, -, hui⟩ := hat
  ipureintro
  refine ⟨?_, hui, hcfg.trans (by rw [hn (by decide)]; rfl)⟩
  unfold Virtio.reqOf Virtio.phase Virtio.alistGet
  rw [hi]
  rfl

/-- The task's context between its moves: the request counter's half at step `n`, its cells,
and `X`. -/
abbrev taskC (γ : DiskNames) (n : Nat) (X : IProp GF) : IProp GF :=
  iprop(reqHalf γ n ∗ taskCells ∗ X)

/-! ## The serving task's derivation -/

theorem serve_body (γ : DiskNames) :
    DevM.LeaseD virtioDisk (crashInv (GF := GF)) (⊤ \ ↑diskN) (diskReqR γ) (taskStart γ)
      iprop(True) (taskStart γ (.serve 0#16)) (Virtio.serve 0#16) := by
  unfold Virtio.serve Virtio.fetch Virtio.capture Virtio.fill Virtio.stall
  simp only [bind, DevM.bind, Pure.pure, DevM.lift, DevM.get, DevM.modify, DevM.step, DevM.guard,
    DevM.await, DevM.dmaRead, DevM.dmaWriteIf, DevM.dmaWriteStep]
  -- the first read of the state: the request is popped, at the driver's configuration
  refine DevM.LeaseD.get _ (X := Unit)
    (fun s _ => iprop((reqHalf γ 1 ∗ taskCells ∗ iprop(emp)) ∗ ⌜∃ k, DiskAt s k 1⌝)) _
    (fun s => ?_) (fun v _ => ?_)
  · unfold taskStart
    dsimp only
    iintro ⟨⟨_, Hn, _, Hc⟩, HR⟩
    iapply task_know γ 1 iprop(taskCells ∗ emp) s
    iframe Hn Hc HR
  by_cases hv : v.cfg = toyCfg
  · rw [hv]
    have h0 : (!decide ((0#16 : BitVec 16).toNat < toyCfg.qnum.toNat)) = false := by decide
    simp only [h0, Bool.false_eq_true, ↓reduceIte, DevM.bind]
    -- the fetch: the three descriptors and the header, through the read-only bytes
    rw [show Virtio.descAddr toyCfg (0#16 : BitVec 16).toNat = fDesc0.pa by decide]
    refine DevM.LeaseD.dmaReadV _ _ 16 (fun _ w => Virtio.descOf w = toyDesc0) (fun _ => _) _
      (fun s => diskReqR_pin γ s fDesc0 reqRO_desc0 (fun w => Virtio.descOf w = toyDesc0)
        descOf_toyDescs.1 _) (fun w0 hw => ?_)
    obtain ⟨_, hw⟩ := hw
    have h1 : (!toyDesc0.has Virtio.descFNext ||
        !decide (toyDesc0.next.toNat < toyCfg.qnum.toNat)) = false := by decide
    rw [hw]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, DevM.bind]
    rw [show Virtio.descAddr toyCfg toyDesc0.next.toNat = fDesc1.pa by decide]
    refine DevM.LeaseD.dmaReadV _ _ 16 (fun _ w => Virtio.descOf w = toyDesc1) (fun _ => _) _
      (fun s => diskReqR_pin γ s fDesc1 reqRO_desc1 (fun w => Virtio.descOf w = toyDesc1)
        descOf_toyDescs.2.1 _) (fun w1 hw => ?_)
    obtain ⟨_, hw⟩ := hw
    have h2 : (!toyDesc1.has Virtio.descFNext ||
        !decide (toyDesc1.next.toNat < toyCfg.qnum.toNat)) = false := by decide
    rw [hw]
    simp only [h2, Bool.false_eq_true, ↓reduceIte, DevM.bind]
    rw [show Virtio.descAddr toyCfg toyDesc1.next.toNat = fDesc2.pa by decide]
    refine DevM.LeaseD.dmaReadV _ _ 16 (fun _ w => Virtio.descOf w = toyDesc2) (fun _ => _) _
      (fun s => diskReqR_pin γ s fDesc2 reqRO_desc2 (fun w => Virtio.descOf w = toyDesc2)
        descOf_toyDescs.2.2 _) (fun w2 hw => ?_)
    obtain ⟨_, hw⟩ := hw
    have h3 : toyDesc2.has Virtio.descFNext = false := by decide
    rw [hw]
    simp only [h3, Bool.false_eq_true, ↓reduceIte, DevM.bind]
    rw [show toyDesc0.addr = fHdrType.pa from rfl]
    refine DevM.LeaseD.dmaReadV _ _ 4 (fun _ w => w = 1#32) (fun _ => _) _
      (fun s => diskReqR_pin γ s fHdrType reqRO_hdrType (fun w => w = 1#32) rfl _)
      (fun ty hw => ?_)
    obtain ⟨_, rfl⟩ := hw
    rw [show fHdrType.pa + 8#64 = fHdrSector.pa from rfl]
    refine DevM.LeaseD.dmaReadV _ _ 8 (fun _ w => w = BitVec.ofNat 64 toySector) (fun _ => _) _
      (fun s => diskReqR_pin γ s fHdrSector reqRO_hdrSector
        (fun w => w = BitVec.ofNat 64 toySector) rfl _)
      (fun sec hw => ?_)
    obtain ⟨_, rfl⟩ := hw
    rw [show (⟨0#16, 1#32, BitVec.ofNat 64 toySector, toyDesc1.addr, toyDesc1.len, toyDesc2.addr,
        toyDesc1.has Virtio.descFWrite⟩ : VioReq) = toyReq from rfl]
    -- the fetch's phase
    refine DevM.LeaseD.step _ (taskC γ 2 iprop(emp)) _ _ (fun s s' os hg => ?_)
      (fun s s' os hg => ?_) ?_
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      iintro ⟨⟨HC, -⟩, HR⟩
      imod task_step γ 1 2 rfl (by omega) (by omega) s _ (fun k h => at_fetched h)
        (fun _ _ h => absurd h (not_drained_lt (by omega))) iprop(taskCells ∗ emp)
        $$ [HC HR] with ⟨HR, HC, -⟩
      · iframe HC HR
      imodintro
      iframe HR HC
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rfl
    simp only [show (1#32 : BitVec 32).toNat = Virtio.blkTOut from rfl, ↓reduceIte]
    -- the latch
    refine DevM.LeaseD.step _ (taskC γ 3 iprop(emp)) _ _ (fun s s' os hg => ?_)
      (fun s s' os hg => ?_) ?_
    · by_cases ht : (show VirtioState from s).taken = none
      · rw [ite_eq_left ht] at hg
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        iintro ⟨HC, HR⟩
        imod task_step γ 2 3 rfl (by omega) (by omega) s _ (fun k h => at_latched h)
          (fun _ _ h => absurd h (not_drained_lt (by omega))) iprop(taskCells ∗ emp)
          $$ [HC HR] with ⟨HR, HC, -⟩
        · iframe HC HR
        imodintro
        iframe HR HC
      · rw [ite_eq_right ht] at hg
        cases hg
    · by_cases ht : (show VirtioState from s).taken = none
      · rw [ite_eq_left ht] at hg
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        rfl
      · rw [ite_eq_right ht] at hg
        cases hg
    -- the capture: the data, through the read-only bytes, into the cache
    rw [show toyDesc1.addr = fData.pa from rfl]
    refine DevM.LeaseD.dmaReadV _ _ _ (fun _ w => bytesOf w = toyData) (fun _ => _) _
      (fun s => diskReqR_pin γ s fData reqRO_data (fun w => bytesOf w = toyData)
        bytesOf_toyDataWord _) (fun dw hw => ?_)
    obtain ⟨_, hw⟩ := hw
    rw [hw]
    refine DevM.LeaseD.step _ (taskC γ 4 iprop(emp)) _ _ (fun s s' os hg => ?_)
      (fun s s' os hg => ?_) ?_
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      iintro ⟨HC, HR⟩
      imod task_step γ 3 4 rfl (by omega) (by omega) s _ (fun k h => at_served h)
        (fun k h hd => by
          exfalso
          rcases hd with ⟨-, hd⟩ | hd
          · rw [served_cache h] at hd
            exact List.cons_ne_nil _ _ hd
          · omega) iprop(taskCells ∗ emp) $$ [HC HR] with ⟨HR, HC, -⟩
      · iframe HC HR
      imodintro
      iframe HR HC
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      show (Virtio.setPhase _ _ _).disk = (show VirtioState from s).disk
      split <;> rfl
    -- the status byte, to the task's cell
    refine DevM.LeaseD.dmaWrite _ (taskC γ 4 iprop(emp)) _ _ _ _ _ (fun s s' hg => ?_)
      (fun s hg => ?_) (fun s s' hg => ?_) ?_
    · have he : s' = s := by
        split at hg
        · exact (Option.some.inj hg).symm
        · cases hg
      rw [he]
      exact status_lease γ 4 iprop(emp) s _
    · iintro ⟨HC, HR⟩
      imodintro
      iframe HC HR
    · split at hg
      · cases hg; rfl
      · cases hg
    -- the status byte's phase
    refine DevM.LeaseD.step _ (taskC γ 5 iprop(emp)) _ _ (fun s s' os hg => ?_)
      (fun s s' os hg => ?_) ?_
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      iintro ⟨HC, HR⟩
      imod task_step γ 4 5 rfl (by omega) (by omega) s _ (fun k h => at_status h)
        (fun _ _ hd => by
          rcases hd with ⟨-, hd⟩ | hd
          · exact .inl ⟨.inl rfl, hd⟩
          · omega) iprop(taskCells ∗ emp) $$ [HC HR] with ⟨HR, HC, -⟩
      · iframe HC HR
      imodintro
      iframe HR HC
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rfl
    -- the completion gate: the sector is drained, and the durable fact comes out
    refine DevM.LeaseD.step _ (taskC γ 6 iprop(emp ∗ sectorDone)) _ _ (fun s s' os hg => ?_)
      (fun s s' os hg => ?_) ?_
    · by_cases hc : ((Virtio.phase s 0#16).isSome && Virtio.completeOk s toyReq 0#16 &&
          Virtio.pushOk s) = true
      · rw [ite_eq_left hc] at hg
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        have hok : Virtio.completeOk s toyReq 0#16 = true := by
          simp only [Bool.and_eq_true] at hc
          exact hc.1.2
        iintro ⟨HC, HR⟩
        imod task_step γ 5 6 rfl (by omega) (by omega) s _ (fun k h => (at_pushed h hok).1)
          (fun k h _ => (at_pushed h hok).2) iprop(taskCells ∗ emp) $$ [HC HR]
          with ⟨HR, ⟨Hn, Hc, -⟩, Hcl, %hk⟩
        · iframe HC HR
        obtain ⟨k, hk⟩ := hk
        icases Hcl with (%hnd | #Hd)
        · exact absurd (at_pushed hk hok).2 hnd
        imodintro
        unfold taskC
        iframe HR Hn Hc Hd
      · rw [ite_eq_right hc] at hg
        cases hg
    · by_cases hc : ((Virtio.phase s 0#16).isSome && Virtio.completeOk s toyReq 0#16 &&
          Virtio.pushOk s) = true
      · rw [ite_eq_left hc] at hg
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        rfl
      · rw [ite_eq_right hc] at hg
        cases hg
    -- the second read of the state: the used index and the configuration
    refine DevM.LeaseD.get _ (X := Unit)
      (fun s _ => iprop(taskC γ 6 iprop(emp ∗ sectorDone) ∗ ⌜∃ k, DiskAt s k 6⌝)) _
      (fun s => task_know γ 6 _ s) (fun u _ => ?_)
    by_cases hu : u.usedIdx = 0#16 ∧ u.cfg = toyCfg
    · obtain ⟨hu1, hu2⟩ := hu
      rw [hu1, hu2, show Virtio.usedElemAddr toyCfg 0#16 = reqUsed + 4#64 by decide,
        show Virtio.usedIdxAddr toyCfg = reqUsed + 2#64 by decide]
      -- the used entry, to the task's cell
      refine DevM.LeaseD.dmaWrite _ (taskC γ 6 iprop(emp ∗ sectorDone)) _ _ _ _ _
        (fun s s' hg => ?_) (fun s hg => ?_) (fun s s' hg => ?_) ?_
      · have he : s' = s := by
          split at hg
          · exact (Option.some.inj hg).symm
          · cases hg
        rw [he]
        iintro ⟨⟨HC, -⟩, HR⟩
        iapply elem_lease γ 6 iprop(emp ∗ sectorDone) s _
        iframe HC HR
      · iintro ⟨⟨HC, -⟩, HR⟩
        imodintro
        iframe HC HR
      · split at hg
        · cases hg; rfl
        · cases hg
      -- the used index's write, which is the completion
      refine DevM.LeaseD.dmaWrite _ (taskC γ 7 iprop(emp ∗ sectorDone)) _ _ _ _ _
        (fun s s' hg => ?_) (fun s hg => ?_) (fun s s' hg => ?_)
        (DevM.LeaseD.pure _ () true_intro)
      · have he : s' = Virtio.complete s 0#16 := by
          split at hg
          · exact (Option.some.inj hg).symm
          · cases hg
        rw [he]
        exact complete_lease γ iprop(emp) s _
      · iintro ⟨⟨Hn, HX⟩, HR⟩
        ihave %hf := at6_facts γ iprop(taskCells ∗ (emp ∗ sectorDone)) s $$ [Hn HX HR]
        · iframe Hn HX HR
        exfalso
        have hcond : (decide (Virtio.reqOf s 0#16 = some toyReq) &&
            decide ((show VirtioState from s).usedIdx = 0#16) &&
            decide ((show VirtioState from s).cfg = toyCfg)) = true := by
          simp [hf.1, hf.2.1, hf.2.2]
        rw [ite_eq_left hcond] at hg
        cases hg
      · split at hg
        · cases hg; rfl
        · cases hg
    · refine leaseD_of_false _ _ _ _ _ _ _ ?_ ?_
      · iintro ⟨-, %⟨k, hk⟩⟩
        obtain ⟨-, -, hcfg, hn, -, -, -, -, hui⟩ := hk
        exact absurd ⟨hui, hcfg.trans (by rw [hn (by decide)]; rfl)⟩ hu
      · refine .op _ _ (fun _ _ _ h => by cases h) (fun g pa n w h => ?_)
          (fun _ => .op _ _ (fun _ _ _ h => by cases h) (fun g pa n w h => ?_)
            (fun _ => .pure ()))
        · cases h
          intro s s' hg
          dsimp only at hg
          split at hg
          · cases hg; rfl
          · cases hg
        · cases h
          intro s s' hg
          dsimp only at hg
          split at hg
          · cases hg; rfl
          · cases hg
  · refine leaseD_of_false _ _ _ _ _ _ _ ?_ ?_
    · iintro ⟨-, %⟨k, hk6, -, hcfg, hn6, -⟩⟩
      exact absurd (hcfg.trans (by rw [hn6 (by decide)]; rfl)) hv
    · have hp := serve_plain 0#16
      unfold Virtio.serve Virtio.fetch Virtio.capture Virtio.fill Virtio.stall at hp
      simp only [bind, DevM.bind, Pure.pure, DevM.lift, DevM.get, DevM.modify, DevM.step,
        DevM.guard, DevM.await, DevM.dmaRead, DevM.dmaWriteIf, DevM.dmaWriteStep] at hp
      cases hp with
      | op _ _ _ _ hk => exact hk v

/-- **Every task the root forks is derivable** from what the root hands it: the serving task
of head 0 by `serve_body`, any other from a false context. -/
theorem disk_tasks (γ : DiskNames) (t : DevTask .virtio) :
    DevM.LeaseD virtioDisk (crashInv (GF := GF)) (⊤ \ ↑diskN) (diskReqR γ) (taskStart γ)
      iprop(True) (taskStart γ t) ((devSig .virtio).task t) := by
  cases t with
  | serve h =>
    show DevM.LeaseD _ _ _ _ _ _ (taskStart γ (.serve h)) (Virtio.serve h)
    by_cases hh : h = 0#16
    · subst hh
      exact serve_body γ
    · refine leaseD_of_false _ _ _ _ _ _ _ ?_ (serve_plain h)
      unfold taskStart
      iintro ⟨%h', -⟩
      exact absurd h' hh

/-! ## The disk's safety -/

/-- **The disk's root thread is safe**, for the kernel that drives it, under the disk's
invariant and the crash invariant, from the root's context between rounds.  The record's crash
predicate is the toy's (`hc`), which the write permit of every drain needs. -/
theorem disk_req_safe
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF)))
    (γ : DiskNames) :
    diskReqInv γ ∗ crashInv ∗ rootC γ ⊢@{IProp GF} wpDev .virtio rootTask (DevM.pure ()) := by
  iintro ⟨#Hinv, #Hci, HCr⟩
  iapply wpDev_of_cert
  iintro #Hcert
  unfold diskReqInv
  iapply wpDev_dmaD_root diskN crashInv (diskReqR γ) (taskStart γ) (rootC γ)
    ⟨root_body hc γ, disk_tasks γ⟩
  iframe Hinv Hcert Hci HCr

/-! ## The set-up at a power-on -/

/-- The cells a power-on hands out for a field of the request: its bytes' histories, each the
boot image's byte at position 0. -/
def fieldCells (f : ImgField) : IProp GF :=
  histBytes f.pa f.n (fun _ => DFrac.own 1) (fun j => [⟨0, 0, nthByte f.w j⟩])

/-- The cells a power-on hands out for `n` bytes of zero RAM at `pa`. -/
def zeroCells (pa : PAddr) (n : Nat) : IProp GF :=
  histBytes pa n (fun _ => DFrac.own 1) zeroHist

/-- A power-on's cells of a field, at the boot image's bytes, are its `fieldCells`: the image
holds the field (`ImgField.Holds.image`). -/
theorem fieldCells_of_boot (f : ImgField) (hf : f.Holds) :
    ([∗list] j ∈ List.range f.n,
        (f.pa + BitVec.ofNat 64 j) ↦ₕ [⟨0, 0, (bootImage[f.pa + BitVec.ofNat 64 j]?).getD 0#8⟩])
      ⊢@{IProp GF} fieldCells f := by
  unfold fieldCells histBytes
  refine BigSepL.bigSepL_mono fun {_ j} hj => ?_
  have hjn : j < f.n := List.mem_range.1 (List.mem_of_getElem? hj)
  rw [hf.image j hjn]
  exact .rfl

/-- A power-on's cells of zero RAM, at the boot image's bytes, are `zeroCells`. -/
theorem zeroCells_of_boot (pa : PAddr) (n : Nat)
    (hz : ∀ j, j < n → bootImage[pa + BitVec.ofNat 64 j]? = some 0#8) :
    ([∗list] j ∈ List.range n,
        (pa + BitVec.ofNat 64 j) ↦ₕ [⟨0, 0, (bootImage[pa + BitVec.ofNat 64 j]?).getD 0#8⟩])
      ⊢@{IProp GF} zeroCells pa n := by
  unfold zeroCells histBytes
  refine BigSepL.bigSepL_mono fun {_ j} hj => ?_
  have hjn : j < n := List.mem_range.1 (List.mem_of_getElem? hj)
  rw [hz j hjn]
  exact .rfl

/-- The zero RAM the disk writes is zero in the boot image: the status byte, and the used
ring's 36 bytes. -/
theorem zeroRam_image :
    (∀ j, j < 1 → bootImage[reqStatus + BitVec.ofNat 64 j]? = some 0#8) ∧
      (∀ j, j < 36 → bootImage[reqUsed + BitVec.ofNat 64 j]? = some 0#8) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have ha : (reqStatus + BitVec.ofNat 64 j).toNat = reqStatus.toNat + j := by
      unfold reqStatus
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hram : inRam (reqStatus + BitVec.ofNat 64 j) 1 := by
      unfold inRam ramBase ramEnd
      rw [ha]
      unfold reqStatus
      simp only [BitVec.toNat_ofNat]
      omega
    rw [bootImage_get?, ite_eq_left hram, ha, show j = 0 by omega, Nat.add_zero, status_bootByte]
  · have ha : (reqUsed + BitVec.ofNat 64 j).toNat = reqUsed.toNat + j := by
      unfold reqUsed
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hram : inRam (reqUsed + BitVec.ofNat 64 j) 1 := by
      unfold inRam ramBase ramEnd
      rw [ha]
      unfold reqUsed
      simp only [BitVec.toNat_ofNat]
      omega
    rw [bootImage_get?, ite_eq_left hram, ha, used_bootByte j hj]

/-- A field's cells, made read-only, are its read-only bytes. -/
theorem fieldCells_ro (f : ImgField) : fieldCells (GF := GF) f ⊢ |==> roField f := by
  have hp : fieldCells (GF := GF) f ⊢ |==> histBytes f.pa f.n (fun _ => DFrac.discard)
      (fun j => [⟨0, 0, nthByte f.w j⟩]) := by
    unfold fieldCells histBytes
    refine .trans (BigSepL.bigSepL_mono fun {_ j} _ => ?_) (BigSepL.bigSepL_bupd _ _)
    iintro Hp
    iapply (pointsTo_persist (l := f.pa + BitVec.ofNat 64 j) (dq := DFrac.own 1)
      (v := [⟨0, 0, nthByte f.w j⟩])) $$ Hp
  iintro H
  imod hp $$ H with H
  imodintro
  unfold roField
  iexists (fun j => [⟨0, 0, nthByte f.w j⟩])
  iframe H
  ipureintro
  intro j _
  rfl

/-- The request's read-only bytes from the cells of its fields. -/
theorem reqRO_of_cells :
    ([∗list] f ∈ reqFields, fieldCells (GF := GF) f) ⊢ |==> reqRO := by
  simp only [reqFields]
  unfold reqRO
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, -⟩
  imod fieldCells_ro _ $$ H1 with H1
  imod fieldCells_ro _ $$ H2 with H2
  imod fieldCells_ro _ $$ H3 with H3
  imod fieldCells_ro _ $$ H4 with H4
  imod fieldCells_ro _ $$ H5 with H5
  imod fieldCells_ro _ $$ H6 with H6
  imod fieldCells_ro _ $$ H7 with H7
  imod fieldCells_ro _ $$ H8 with H8
  imodintro
  iframe H1 H2 H3 H4 H5 H6 H7 H8

/-- **The disk's set-up at a power-on**, from what the power-on hands out: the disk's half of
its mirror at its reset state, the cells of the request's fields at the boot image's bytes, and
the cells of the zero RAM the disk writes (the status byte, the used entry, the used index).
It allocates the two ghost counters and the disk's invariant, and gives the primary the stage
token at 0 and the root its context. -/
theorem diskReq_setup (ds : DevStates) (E : CoPset) :
    devFrag .virtio (ds.reset.st .virtio) ∗ ([∗list] f ∈ reqFields, fieldCells f) ∗
        zeroCells reqStatus 1 ∗ zeroCells (reqUsed + 4#64) 8 ∗ zeroCells (reqUsed + 2#64) 2
      ⊢@{IProp GF} |={E}=> ∃ γ : DiskNames, diskReqInv γ ∗ stageTok γ 0 ∗ rootC γ := by
  iintro ⟨Hfrag, Hf, Hst, Hel, Hidx⟩
  imod reqRO_of_cells $$ Hf with #Hro
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γs, Hs, -⟩
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γr, Hr, -⟩
  icases (mono_halves γs 0).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases (mono_halves γr 0).1 $$ Hr with ⟨Hr1, Hr2⟩
  imod inv_alloc diskN E iprop(∃ s, devFrag .virtio s ∗ diskReqR ⟨γs, γr⟩ s)
    $$ [Hfrag Hs1 Hr1 Hst Hel Hidx] with #Hinv
  · inext
    iexists (ds.reset.st .virtio)
    iframe Hfrag
    unfold diskReqR
    iframe Hro
    iexists 0, 0
    unfold stageTok reqHalf
    iframe Hs1 Hr1
    isplit
    · ipureintro
      exact ⟨by omega, by omega, rfl, fun h => absurd rfl h, rfl, rfl, rfl, rfl, rfl⟩
    isplitl []
    · ileft; ipureintro; unfold Drained; omega
    unfold zeroCells taskCells dmaCell usedCell
    isplitl [Hst Hel]
    · iright
      isplitl [Hst]
      · iexists zeroHist; iexact Hst
      · iexists zeroHist; iexact Hel
    iexists zeroHist
    iframe Hidx
    ipureintro
    exact ⟨fun j _ => List.cons_ne_nil _ _, fun _ _ _ => rfl⟩
  imodintro
  iexists ⟨γs, γr⟩
  unfold diskReqInv devInvR stageTok rootC reqHalf
  iframe Hinv Hs2
  ileft
  iexact Hr2

end

end MachToy
