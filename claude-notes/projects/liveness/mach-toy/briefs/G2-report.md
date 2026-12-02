# G2: the toy's group: the prover's report

The toy's link is built from the base's resources of era `g` alone, and it guarantees its
reading against the state interpretation as it is.  The toy's instance of the client's class
for the eras' groups, `toyGroup`, is defined with its two laws on Lean's three axioms.  Every
thread has a lemma that keeps the link when it changes the tags or the state.  The hypothesis
holds for the link's construction and its guarantee.  One clause cannot yet be kept by every
thread that must keep it: the root thread's arms need a variant of the base's device rule, the
point of the U3 report's note.

Written 2026-12-02 by the prover of task G2 (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`, from the lane's branch at `0f7e77745`.  The code is
`toy/MachToy/Group.lean`.  `cd toy && LEAN_NUM_THREADS=4 lake build MachToy` is green (618 jobs);
there is no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.  No file of the base,
`Flag.lean` or `UartPinned.lean` changed.

## The link

The link holds the persistent record of era `g`'s names, `eraRegistered g E`, and three parts at
`E`, one per clause of the reading.  Each part agrees with a piece of era `E`'s interpretation,
which the state interpretation holds while era `g` is live.

```lean
-- the knowledge of the flag's store at position t in era E (persistent)
def storeKnown (E) (t) := ∃ H, pointsTo (G := E.mem) flagAddr DFrac.discard H ∗
  ⌜0 < t ∧ ⟨t, hartAgent primary, 1#8⟩ ∈ H⌝
-- secondary x has seen the stored flag in era E (persistent)
def seenKnown (E) (x) := ∃ t t', storeKnown E t ∗ floorLbAt E x flagAddr t' ∗ ⌜t ≤ t'⌝
def storesPart (E) (tags) := ⌜∃ k, get? tags k = some .stores⌝ ∨ ∃ t, storeKnown E t
def leavesPart (E) (tags) :=
  ∀ x, ⌜x ≠ primary⌝ → (⌜∃ k, get? tags k = some (.leaves x)⌝ ∨ seenKnown E x)
-- a share q of device d's mirror in era E
def devShareAt (E) (d) (q) (s) := E.devName d ↪VAR{.own q} ⟨d, s⟩
-- every byte stored and not yet sent has its promise sends j registered
def Covered (tags) (u : UartState) : Prop := ∀ j, u.wire.length ≤ j →
  j < u.wire.length + u.tx.length → ∃ k, get? tags k = some (.sends j)
def sendsPartAt (E) (tags) (u) := devShareAt E (.uart .uart0) ¼ u ∗ ⌜Covered tags u⌝
def sendsPart (E) (tags) := ∃ u, sendsPartAt E tags u
def toyLink (g) (tags) := ∃ E, eraRegistered g E ∗ storesPart E tags ∗ leavesPart E tags ∗
  sendsPart E tags
```

The link is timeless; its first two parts are persistent.  No part mentions the tag `pops`, so the
root's standing promise does not touch the link.  The UART's part does not carry the pinned facts
of `UartPinned`: neither the guarantee nor any lemma needs them, and the UART invariant keeps them
where the primary's store needs them.

The three resources agree with the state interpretation as follows.  The discarded heap cell
agrees with era `E`'s heap through the heap's map (`heap_storeKnown`).  The floor receipt agrees
with era `E`'s memory model (`memModel_floorLb`, `toy/MachCSL/Wp.lean`).  The quarter of the
mirror agrees with era `E`'s devices' half (`devInterp_uart0_share`).  `stateInterp_eraInterp`
gives era `E`'s interpretation from `eraRegistered g E` while era `g` is live.

## The guarantee and the group

```lean
theorem guar_toyLink (g tags) : ⊢ toyLink g tags ⊨ₜ toyReadings.linkSpec g tags
theorem guar_genDead_toyGoal (g t) : ⊢ genDead g ⊨ₜ toyReadings.goal g t
@[reducible] def toyGroup [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)] :
  MachGroupGS GF  -- Tag, toyReadings, toyLayer, toyLink, and the two laws above
```

The guarantee proves each clause separately (`link_stores_fact`, `link_leaves_fact` for each
`x`, `link_sends_fact`), since each spends the state interpretation once, and joins them.

`#print axioms` of `guar_toyLink`, `guar_genDead_toyGoal`, `toyLink_timeless` and `toyGroup`:
`[propext, Classical.choice, Quot.sound]`.  So do all the lemmas below.

## How each thread keeps the link

A thread that has opened the registry holds its certificate's `eraRegistered g E`.  It agrees
with the link's record, so the thread sees the parts at its own era:

```lean
theorem toyLink_open : eraRegistered g E ∗ toyLink g tags ⊢
  storesPart E tags ∗ leavesPart E tags ∗ sendsPart E tags
theorem toyLink_close : eraRegistered g E ∗ storesPart E tags ∗ leavesPart E tags ∗
  sendsPart E tags ⊢ toyLink g tags
```

The lemmas a thread applies between opening and closing:

```lean
-- the root's promise: no change
theorem toyLink_insert_pops (b) (hk : get? tags k = none) :
  toyLink g tags ⊢ toyLink g (insert tags k (.pops b))
theorem toyLink_delete_pops (hk : get? tags k = some (.pops b)) :
  toyLink g tags ⊢ toyLink g (delete tags k)
-- the primary at the flag's store
theorem toyLink_delete_stores (hk : get? tags k = some .stores) :
  eraRegistered g E ∗ storeKnown E t ∗ toyLink g tags ⊢ toyLink g (delete tags k)
-- a secondary that has read 1
theorem toyLink_delete_leaves (hk : get? tags k = some (.leaves x)) :
  eraRegistered g E ∗ seenKnown E x ∗ toyLink g tags ⊢ toyLink g (delete tags k)
-- the primary's byte promises
theorem toyLink_insert_sends (j) (hk : get? tags k = none) :
  toyLink g tags ⊢ toyLink g (insert tags k (.sends j))
theorem toyLink_delete_sends (hk : get? tags k = some (.sends j)) (hj : j < u.wire.length) :
  eraRegistered g E ∗ devShareAt E (.uart .uart0) q u ∗ toyLink g tags ⊢
    devShareAt E (.uart .uart0) q u ∗ toyLink g (delete tags k)
-- the primary's store of the next byte, and the root's arm, with the mirror's quarters joined
theorem toyLink_store (hk : ∃ k, get? tags k = some (.sends (u.wire.length + u.tx.length))) :
  eraRegistered g E ∗ devShareAt E (.uart .uart0) ¼ u ∗ toyLink g tags ⊢
    devFragAt E (.uart .uart0) u ∗ ∀ u', ⌜Uart.writeN u 0 1 w = some u'⌝ -∗
      devFragAt E (.uart .uart0) u' -∗ devShareAt E (.uart .uart0) ¼ u' ∗ toyLink g tags
theorem toyLink_move :
  eraRegistered g E ∗ devShareAt E (.uart .uart0) ¼ u ∗ toyLink g tags ⊢
    devFragAt E (.uart .uart0) u ∗ ∀ u' os, ⌜uartMove .uart0 u u' os⌝ -∗
      devFragAt E (.uart .uart0) u' -∗ devShareAt E (.uart .uart0) ¼ u' ∗ toyLink g tags
```

`toyLink_delete_sends` takes the caller's share of the mirror to learn the link's state: the
primary opens the UART's invariant, whose quarter agrees with the link's, and the invariant must
record that more than `j` bytes are sent.  The pieces under these lemmas are also exported:
`toyLink_keeps` (any change that keeps every promise but the root's), `toyLink_uart` (the UART's
part taken out and given back at a covered state), `devShare_split`, `devShare_join`,
`covered_write`, `covered_move`, `covered_delete`, `covered_empty`.

## What was refuted

Nothing in the link's construction or its guarantee.  Every part is made of the base's resources
of era `g`, found through `eraRegistered g E`: the heap's cells (`E.heapName`), the floor
receipts (`E.cohName`), and the device mirror (`E.devName`), taken at a quarter by a new
definition `devShareAt` of the base's ghost variable.  No ghost name of the client's appears.
The guarantee reads the state interpretation as it is.

Keeping the UART's part at the root's arms needs a change to the base.  The link holds a quarter
of the mirror, so every step that moves the first UART's state must have the link's quarter.  The
primary's stores can join the quarters in the client's own accessor, `devWriteAU`, which may open
the registry and the UART's invariant.  The root's arms cannot: `wpDev_localO`
(`toy/MachCSL/WpDev.lean`) opens `devInvR`, takes the mirror's half from its body, and updates
the mirror before it runs the client's step permit.  The smallest change is a variant of
`wpDev_localO` whose invariant holds a quarter of the mirror beside `R` and which takes the other
quarter from an accessor that the client supplies (for the toy: open the registry, take the
link's quarter, give it back at the new state with `toyLink_move`).  The receive arm needs it too,
since the mirror's value is the whole UART state.

## What the invariants must give up

**The flag's invariant** (`flagBody`, `toy/MachToy/Flag.lean`) holds the flag's eight cells at the
full fraction in both its states.  At the store it must keep half of the first byte's cell and
discard the other half (`pointsTo_split_discard`).  After the store nobody stores to the flag, and
a load takes any fraction, so half a cell suffices.  The primary copies the discarded share for
the link (`storeKnown_of_cell`); every secondary that reads 1 copies it from the invariant.  The
change is to `flagBody`'s second state and to the proofs of `flag_store` and `flag_readAUv`, whose
statements need not change except that the second must also return the discarded share.  The
history's entry is hart 0's at the store's position with the byte `nthByte flagSet 0`, which is
`1#8`.

**The pinned UART's invariant** (`uartPinInv`, `toy/MachToy/UartPinned.lean`) is a `devInvR`,
whose body holds the device's half of the mirror whole; `uartPinR` cannot give up a share, since
the half is not in `R`.  A later task must make the first UART's invariant
`inv (uartN .uart0) (∃ u, devShareAt E (.uart .uart0) ¼ u ∗ uartPinR γ u)`, give the other
quarter to the link at the power-on, and record in `uartPinR` the facts the primary needs to
delete `sends j` (more than `j` bytes sent) and the root's current promise (the U3 report's
note).  Then `uart0_byte_au` and the third accessor open both the invariant and the registry and
use `toyLink_store`, and the root's safety needs the variant of `wpDev_localO` above.

## What the boot hook must do

At each power-on, for the new era `E` at generation `g`:

1. Allocate the era's registry from the forked threads' nodes (`CrashRegistry.alloc`).
2. Make the era's first promises under their owners' nodes: `stores`, `sends 0` and `sends 1`
   under the primary's, `leaves x` under each of the seven secondaries', and `pops 0` under the
   first UART's root thread.  Their layers are `toyLayer`: 0 for `stores` and `pops`, 1 for
   `leaves` and `sends`.
3. Split the first UART's half of its mirror at `Uart.reset`, which the power-on hands over, into
   two quarters (`devShare_split`): one for the UART's invariant, one for the link.
4. Register the registry with the link at the final tags (`CrashRegistry.register`):
   `eraRegistered g E` from the era's certificate; `storesPart` and `leavesPart` by the registered
   promises; `sendsPart` at `Uart.reset`, whose queue is empty, so `Covered` holds at any tags
   (`covered_empty`).  The link must hold at the registration, which is why every promise is made
   before it.

`sends 0` and `sends 1` are not needed by the link at the power-on.  They are there so that the
primary's first two stores find their promises registered (`toyLink_store`'s premise).
