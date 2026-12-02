/-
MachToy: the toy's group: the link as a resource, its guarantee, and how each thread keeps it
(task G2).

An era's *group* is its threads with their crash registry.  The *link* is the group's resource,
kept in the registry while it is closed, that ties the registered tags to the state; whoever
opens the registry gets the link at the current tags and gives it back at the tags it leaves.
This file defines the toy's link (`toyLink`), proves that it guarantees its reading
`LinkAt g tags` of `MachToy/Readings.lean` (`guar_toyLink`), and builds the toy's instance of the
client's class for the eras' groups (`toyGroup`).

The link is built from the base's resources of era `g` alone, with no ghost name of the
client's.  It holds the persistent record `eraRegistered g E` of era `g`'s names `E`, which
agrees with the state interpretation's registry of eras; while era `g` is live, the state
interpretation then holds era `E`'s interpretation, and each part of the link agrees with a piece
of it.  The three parts, one per clause of the reading:

* the flag's store (`storesPart`): a promise `stores` is registered, or a discarded share of era
  `E`'s heap cell of the flag's first byte shows the store's entry (`storeKnown`), which agrees
  with the era's heap;
* the secondaries (`leavesPart`): for each secondary `x`, a promise `leaves x` is registered, or
  the same knowledge of the store with a receipt of `x`'s floor of the flag's first byte at or
  past the store (`seenKnown`), which agrees with the era's memory model;
* the first UART (`sendsPart`): a quarter of its mirror in era `E`, at a state `u` where every
  byte stored and not yet sent has a promise `sends j` registered (`Covered`), which agrees with
  the era's devices' half.

The first two parts are persistent.  The root's standing promise `pops b` appears in no part, so
inserting or deleting it leaves the link as it is.

How each thread keeps the link (section "Keeping the link").  A thread that has opened the
registry finds the era through its certificate's `eraRegistered`, which agrees with the link's
(`toyLink_open`), applies one lemma to the parts, and closes (`toyLink_close`).  The root's
promise is inserted and deleted with no change (`toyLink_insert_pops`, `toyLink_delete_pops`).
The primary deletes `stores` with the knowledge of the store (`toyLink_delete_stores`), a
secondary deletes `leaves x` with its receipt (`toyLink_delete_leaves`), and the primary inserts
`sends j` before it stores byte `j` (`toyLink_insert_sends`) and deletes it once more than `j`
bytes are sent (`toyLink_delete_sends`).  A step that changes the first UART's state joins the
link's quarter of the mirror with the UART invariant's quarter into the half the step needs, and
gives the link back at the new state: the primary's store of the next byte keeps `Covered` when
its promise is registered (`toyLink_store`), and the root's arms keep it at any tags
(`toyLink_move`).

What the invariants must give up (section "What the invariants give up").  The flag's invariant
holds the flag's cells at the full fraction today.  At the store it must keep half of the first
byte's cell and discard the other half, so that the primary and every secondary that reads 1 can
copy the discarded share (`pointsTo_split_discard`).  The pinned UART's invariant holds the
device's half of the mirror whole, as the base's device invariant `devInvR` fixes; it must hold a
quarter while the link holds the other.  The hart's stores can join the quarters in the client's
own accessor, but the root's rule `wpDev_localO` (`MachCSL/WpDev.lean`) takes the half from
`devInvR`'s body before the client's step permit runs, so the root needs a variant of that rule.
-/
import MachToy.Readings
import MachToy.UartPinned
import MachCSL.Wp

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std MachCSL
open Lantana (OblMap OblId TrSpec)
open Iris.Std.LawfulPartialMap (get?_insert_ne get?_delete_ne)

/-! ## The pure facts -/

/-- Every byte of the first UART's state `u` that is stored and not yet sent, the bytes from
the wire's length on to the wire's and the queue's, has a promise `sends j` registered. -/
def Covered (tags : OblMap Tag) (u : UartState) : Prop :=
  ∀ j, u.wire.length ≤ j → j < u.wire.length + u.tx.length →
    ∃ k, get? tags k = some (Tag.sends j)

/-- A change of the tags that keeps every registered promise whose tag satisfies `P`. -/
def KeepsTags (P : Tag → Prop) (tags tags' : OblMap Tag) : Prop :=
  ∀ k t, P t → get? tags k = some t → get? tags' k = some t

/-- A new promise keeps every registered one. -/
theorem keepsTags_insert {P : Tag → Prop} {tags : OblMap Tag} {k : OblId} {t : Tag}
    (hk : get? tags k = none) : KeepsTags P tags (insert tags k t) := by
  intro k' t' _ hk'
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    cases hk'
  exact (get?_insert_ne hne).trans hk'

/-- A deleted promise whose tag does not satisfy `P` keeps every promise whose tag does. -/
theorem keepsTags_delete {P : Tag → Prop} {tags : OblMap Tag} {k : OblId} {t : Tag}
    (hk : get? tags k = some t) (ht : ¬ P t) : KeepsTags P tags (delete tags k) := by
  intro k' t' hP hk'
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    exact ht (Option.some.inj hk' ▸ hP)
  exact (get?_delete_ne hne).trans hk'

theorem covered_keeps {tags tags' : OblMap Tag} {u : UartState}
    (h : KeepsTags (fun t => ∃ j, t = Tag.sends j) tags tags') (hc : Covered tags u) :
    Covered tags' u := fun j h1 h2 =>
  let ⟨k, hk⟩ := hc j h1 h2
  ⟨k, h k _ ⟨j, rfl⟩ hk⟩

/-- An empty queue is covered at any tags. -/
theorem covered_empty {tags : OblMap Tag} {u : UartState} (h : u.tx = []) : Covered tags u :=
  fun j h1 h2 => by rw [h] at h2; simp at h2; omega

/-- A promise `sends j` deleted once more than `j` bytes are sent keeps the queue covered. -/
theorem covered_delete {tags : OblMap Tag} {u : UartState} {k : OblId} {j : Nat}
    (hk : get? tags k = some (Tag.sends j)) (hj : j < u.wire.length) (hc : Covered tags u) :
    Covered (delete tags k) u := fun j' h1 h2 => by
  obtain ⟨k', hk'⟩ := hc j' h1 h2
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    cases hk'
    omega
  exact ⟨k', (get?_delete_ne hne).trans hk'⟩

/-- **The primary's store keeps the queue covered** when the promise of the byte it queues, the
byte at the wire's and the queue's length, is registered.  A store to the transmit register
appends the byte to the queue or leaves the queue as it is (with the divisor latch open, or a
full queue), and keeps the wire. -/
theorem covered_write {tags : OblMap Tag} {u u' : UartState} {w : BitVec (8 * 1)}
    (hk : ∃ k, get? tags k = some (Tag.sends (u.wire.length + u.tx.length)))
    (hw : Uart.writeN u 0 1 w = some u') (hc : Covered tags u) : Covered tags u' := by
  unfold Uart.writeN Uart.write at hw
  simp only [true_or, ite_true] at hw
  split at hw
  · simp only [Option.some.injEq] at hw
    rw [← hw]
    exact hc
  · split at hw
    · simp only [Option.some.injEq] at hw
      rw [← hw]
      intro j h1 h2
      simp only [List.length_append, List.length_singleton] at h1 h2
      by_cases hj : j < u.wire.length + u.tx.length
      · exact hc j h1 hj
      · have : j = u.wire.length + u.tx.length := by omega
        rw [this]
        exact hk
    · simp only [Option.some.injEq] at hw
      rw [← hw]
      exact hc

/-- **The root's arms keep the queue covered**, at any tags: the transmit arm moves the queue's
head to the wire or, under loopback, drops it; the receive arm touches neither. -/
theorem covered_move {tags : OblMap Tag} {u u' : UartState} {os : List DevObs}
    (hm : uartMove .uart0 u u' os) (hc : Covered tags u) : Covered tags u' := by
  rcases hm with h | ⟨b, h⟩
  · unfold Uart.txArm Uart.txPop at h
    cases htx : u.tx with
    | nil =>
      rw [htx] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hc
    | cons c tx' =>
      rw [htx] at h
      have hc' : ∀ j, u.wire.length ≤ j → j < u.wire.length + (tx'.length + 1) →
          ∃ k, get? tags k = some (Tag.sends j) := by
        intro j h1 h2
        exact hc j h1 (by rw [htx]; simpa using h2)
      by_cases hl : Uart.loopback u = true
      · simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro j h1 h2
        exact hc' j h1 (by simp [Uart.recv] at h2 ⊢; omega)
      · simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro j h1 h2
        exact hc' j (by simp at h1; omega) (by simp at h2; omega)
  · unfold Uart.rxArm at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hc

/-- The flag's first byte lies in RAM. -/
theorem flagAddr_inRam1 : inRam flagAddr 1 := by
  unfold inRam ramBase ramEnd flagAddr
  decide

section fixed
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-! ## The link's parts -/

/-- The knowledge of the flag's store at position `t` in era `E`: a discarded share of era
`E`'s heap cell of the flag's first byte, whose history holds hart 0's entry at `t` with the
byte 1.  Persistent. -/
def storeKnown (E : EraGS) (t : Nat) : IProp GF :=
  iprop(∃ H : Hist, pointsTo (G := E.mem) flagAddr DFrac.discard H ∗
    ⌜0 < t ∧ (⟨t, hartAgent primary, 1#8⟩ : HEnt) ∈ H⌝)

instance storeKnown_persistent (E : EraGS) (t : Nat) :
    Persistent (storeKnown (GF := GF) E t) := by
  unfold storeKnown pointsTo; infer_instance

instance storeKnown_timeless (E : EraGS) (t : Nat) : Timeless (storeKnown (GF := GF) E t) := by
  unfold storeKnown pointsTo; infer_instance

/-- Secondary `x` has seen the stored flag in era `E`: the knowledge of the store at `t`, and a
receipt of `x`'s floor of the flag's first byte at `t'`, at or past `t`.  Persistent. -/
def seenKnown (E : EraGS) (x : CPU) : IProp GF :=
  iprop(∃ t t' : Nat, storeKnown E t ∗ floorLbAt E x flagAddr t' ∗ ⌜t ≤ t'⌝)

instance seenKnown_persistent (E : EraGS) (x : CPU) : Persistent (seenKnown (GF := GF) E x) := by
  unfold seenKnown; infer_instance

instance seenKnown_timeless (E : EraGS) (x : CPU) : Timeless (seenKnown (GF := GF) E x) := by
  unfold seenKnown; infer_instance

/-- The flag's part of the link: a promise `stores` is registered, or the store is known. -/
def storesPart (E : EraGS) (tags : OblMap Tag) : IProp GF :=
  iprop(⌜∃ k, get? tags k = some Tag.stores⌝ ∨ ∃ t, storeKnown E t)

/-- The secondaries' part: for every hart `x` but the primary, a promise `leaves x` is
registered, or `x` has seen the stored flag. -/
def leavesPart (E : EraGS) (tags : OblMap Tag) : IProp GF :=
  iprop(∀ x : CPU, ⌜x ≠ primary⌝ → (⌜∃ k, get? tags k = some (Tag.leaves x)⌝ ∨ seenKnown E x))

instance storesPart_persistent (E : EraGS) (tags : OblMap Tag) :
    Persistent (storesPart (GF := GF) E tags) := by
  unfold storesPart; infer_instance

instance leavesPart_persistent (E : EraGS) (tags : OblMap Tag) :
    Persistent (leavesPart (GF := GF) E tags) := by
  unfold leavesPart; infer_instance

/-- A share `q` of device `d`'s mirror in era `E`, at the state `s`.  The state interpretation
holds the authoritative half (`devAuthAt`); the other half is `devFragAt`, two quarters. -/
def devShareAt (E : EraGS) (d : DevId) (q : Qp) (s : DevSt d) : IProp GF :=
  (E.devName d) ↪VAR{.own q} (⟨d, s⟩ : DevVal)

/-- The first UART's part at the state `u`: a quarter of its mirror at `u`, whose stored and
unsent bytes have their promises `sends` registered. -/
def sendsPartAt (E : EraGS) (tags : OblMap Tag) (u : UartState) : IProp GF :=
  iprop(devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ ⌜Covered tags u⌝)

/-- The first UART's part, at some state. -/
def sendsPart (E : EraGS) (tags : OblMap Tag) : IProp GF :=
  iprop(∃ u : UartState, sendsPartAt E tags u)

/-- **The toy's link** of era `g` at the tags `tags`: the record of era `g`'s names, and the
three parts at them. -/
def toyLink (g : Nat) (tags : OblMap Tag) : IProp GF :=
  iprop(∃ E : EraGS, eraRegistered g E ∗ storesPart E tags ∗ leavesPart E tags ∗ sendsPart E tags)

instance toyLink_timeless (g : Nat) (tags : OblMap Tag) : Timeless (toyLink (GF := GF) g tags) := by
  unfold toyLink storesPart leavesPart sendsPart sendsPartAt devShareAt eraRegistered
  infer_instance

/-! ## The guarantee -/

/-- While era `g` is live, the state interpretation holds the interpretation of the era that
`eraRegistered g E` names. -/
theorem stateInterp_eraInterp {g : Nat} {E : EraGS} {σ : GState} {es : List Obs}
    {tp : Lantana.ThreadPool Expr} (hl : threadLive σ g) :
    Lantana.stateInterp σ es tp ∗ eraRegistered g E ⊢@{IProp GF} eraInterp E σ.m := by
  obtain ⟨hp, hg⟩ := hl
  rw [stateInterp_eq]
  unfold powerInterp eraRegistered
  simp only [eraCur, hp]
  iintro ⟨⟨⟨-, -, ⟨%R, HR, -, %E1, %hE1, Hera⟩, -⟩, -⟩, #Hreg⟩
  ihave %hE := ghost_map_lookup $$ HR Hreg
  rw [hg, hE] at hE1
  cases hE1
  iexact Hera

/-- The knowledge of the store agrees with the era's heap: the flag is stored at `t`. -/
theorem heap_storeKnown {E : EraGS} {m : MState} {t : Nat} :
    genHeapInterp (G := E.mem) m.mem ∗ storeKnown E t ⊢@{IProp GF}
      ⌜0 < t ∧ ∃ H, m.mem[flagAddr]? = some H ∧ (⟨t, hartAgent primary, 1#8⟩ : HEnt) ∈ H⌝ := by
  unfold genHeapInterp storeKnown pointsTo
  iintro ⟨⟨%M, -, Hσ, -⟩, %H, Hp, %⟨ht, hH⟩⟩
  ihave %hl := ghost_map_lookup $$ Hσ Hp
  ipureintro
  exact ⟨ht, H, hl, hH⟩

/-- Two shares of a device's mirror agree. -/
theorem devShare_agree {E : EraGS} {d : DevId} {q q' : Qp} {s s' : DevSt d} :
    devShareAt E d q s ∗ devShareAt E d q' s' ⊢@{IProp GF} ⌜s = s'⌝ := by
  unfold devShareAt
  iintro ⟨H1, H2⟩
  ihave %h := ghost_var_agree (E.devName d) (⟨d, s⟩ : DevVal) _ ⟨d, s'⟩ _ $$ H1 H2
  ipureintro
  simpa using h

/-- The first UART's share agrees with the era's devices' half. -/
theorem devInterp_uart0_share {E : EraGS} {ds : DevStates} {q : Qp} {u : UartState} :
    devInterpAt E ds ∗ devShareAt E (.uart .uart0) q u ⊢@{IProp GF}
      ⌜ds.st (.uart .uart0) = u⌝ := by
  unfold devInterpAt
  simp only [DevId.all]
  iintro ⟨⟨H0, -⟩, Hs⟩
  unfold devAuthAt devShareAt
  ihave %h := ghost_var_agree (E.devName (.uart .uart0)) (⟨_, ds.st (.uart .uart0)⟩ : DevVal) _
    ⟨_, u⟩ _ $$ H0 Hs
  ipureintro
  simpa using h

/-- The flag's clause, from the link. -/
theorem link_stores_fact {g : Nat} {tags : OblMap Tag} {σ : GState} {es : List Obs}
    {tp : Lantana.ThreadPool Expr} :
    Lantana.stateInterp σ es tp ∗ toyLink g tags ⊢@{IProp GF} ⌜linkStores g tags σ⌝ := by
  by_cases hl : threadLive σ g
  · unfold toyLink
    iintro ⟨Hsi, %E, #Hreg, #Hs, -, -⟩
    ihave Hera := stateInterp_eraInterp hl $$ [Hsi Hreg]
    · iframe Hsi Hreg
    unfold storesPart
    icases Hs with (%hk | ⟨%t, #Hk⟩)
    · ipureintro
      exact fun _ _ => hk
    · unfold eraInterp
      icases Hera with ⟨-, Hheap, -, -⟩
      ihave %h := heap_storeKnown $$ [Hheap Hk]
      · iframe Hheap Hk
      ipureintro
      exact fun _ hn => absurd ⟨t, h⟩ hn
  · iintro -
    ipureintro
    exact fun h => absurd h hl

/-- Secondary `x`'s clause, from the link. -/
theorem link_leaves_fact {g : Nat} {tags : OblMap Tag} {σ : GState} {es : List Obs}
    {tp : Lantana.ThreadPool Expr} (x : CPU) :
    Lantana.stateInterp σ es tp ∗ toyLink g tags ⊢@{IProp GF}
      ⌜threadLive σ g → x ≠ primary → ¬ seen x σ →
        ∃ k, get? tags k = some (Tag.leaves x)⌝ := by
  by_cases hl : threadLive σ g
  · by_cases hx : x = primary
    · iintro -
      ipureintro
      exact fun _ h => absurd hx h
    unfold toyLink
    iintro ⟨Hsi, %E, #Hreg, -, #Hl, -⟩
    ihave Hera := stateInterp_eraInterp hl $$ [Hsi Hreg]
    · iframe Hsi Hreg
    unfold leavesPart
    ihave Hx := Hl $$ %x %hx
    unfold seenKnown
    icases Hx with (%hk | ⟨%t, %t', #Hk, #Hf, %htt⟩)
    · ipureintro
      exact fun _ _ _ => hk
    · unfold eraInterp
      icases Hera with ⟨-, Hheap, Hmm, -⟩
      ihave %h := heap_storeKnown $$ [Hheap Hk]
      · iframe Hheap Hk
      ihave %hf := memModel_floorLb E σ.m x flagAddr t' flagAddr_inRam1 $$ [Hmm Hf]
      · iframe Hmm Hf
      ipureintro
      intro _ _ hn
      refine absurd ⟨t, h, ?_⟩ hn
      unfold Fairness.Spec.loadFloor
      show t ≤ max (σ.m.tv x) ((σ.m.hr x).coh flagAddr)
      omega
  · iintro -
    ipureintro
    exact fun h => absurd h hl

/-- The first UART's clause, from the link. -/
theorem link_sends_fact {g : Nat} {tags : OblMap Tag} {σ : GState} {es : List Obs}
    {tp : Lantana.ThreadPool Expr} :
    Lantana.stateInterp σ es tp ∗ toyLink g tags ⊢@{IProp GF} ⌜linkSends g tags σ⌝ := by
  by_cases hl : threadLive σ g
  · unfold toyLink sendsPart sendsPartAt
    iintro ⟨Hsi, %E, #Hreg, -, -, %u, Hu, %hc⟩
    ihave Hera := stateInterp_eraInterp hl $$ [Hsi Hreg]
    · iframe Hsi Hreg
    unfold eraInterp
    icases Hera with ⟨-, -, -, Hdev⟩
    ihave %hu := devInterp_uart0_share $$ [Hdev Hu]
    · iframe Hdev Hu
    ipureintro
    intro _ hq
    have hq' : u.tx ≠ [] := by
      have : UartState.tx (σ.m.devs.st (.uart .uart0)) ≠ [] := hq
      rwa [hu] at this
    have hpos : 0 < u.tx.length := by
      cases h : u.tx with
      | nil => exact absurd h hq'
      | cons _ _ => simp
    obtain ⟨k, hk⟩ := hc u.wire.length (Nat.le_refl _) (Nat.lt_add_of_pos_right hpos)
    refine ⟨k, _, hk, ?_⟩
    show (σ.m.devs.wire .uart0).length ≤ u.wire.length
    rw [show σ.m.devs.wire .uart0 = UartState.wire (σ.m.devs.st (.uart .uart0)) from rfl, hu]
    exact Nat.le_refl _
  · iintro -
    ipureintro
    exact fun h => absurd h hl

/-- **The guarantee of the link**: beside the state interpretation, the link of era `g` at the
tags `tags` gives its reading `LinkAt g tags`. -/
theorem guar_toyLink (g : Nat) (tags : OblMap Tag) :
    ⊢@{IProp GF} Lantana.guar (toyLink g tags) ((toyReadings (GF := GF)).linkSpec g tags) := by
  rw [toyReadings_linkSpec]
  refine Lantana.guar_state (fun σ _ => LinkAt g tags σ) _ fun σ es tp => ?_
  have hleaves : Lantana.stateInterp σ es tp ∗ toyLink g tags ⊢@{IProp GF}
      ⌜linkLeaves g tags σ⌝ :=
    (forall_intro fun x => link_leaves_fact (g := g) (tags := tags) x).trans
      ((pure_forall.2).trans (pure_mono fun h hl x hx hs => h x hl hx hs))
  exact (and_intro link_stores_fact (and_intro hleaves link_sends_fact)).trans
    ((and_mono .rfl pure_and.1).trans pure_and.1)

/-- **"Generation `g` is over" guarantees every goal** of a promise of generation `g`. -/
theorem guar_genDead_toyGoal (g : Nat) (t : Tag) :
    ⊢@{IProp GF} Lantana.guar (genDead g) ((toyReadings (GF := GF)).goal g t) := by
  rw [toyReadings_goal]
  refine Lantana.guar_state (fun σ _ => goalAt g t σ) _ fun σ es tp => ?_
  rw [stateInterp_eq]
  unfold powerInterp
  iintro ⟨⟨⟨Hg, -⟩, -⟩, Hd⟩
  ihave %h := genAuth_dead $$ Hg Hd
  ipureintro
  exact goalAt_of_gen_lt h t

/-! ## The toy's group -/

/-- **The toy's group**: the instance of the client's class for the eras' groups, at the toy's
tags, readings, layers and link, given the two cameras of the registry at the toy's tags. -/
@[reducible] def toyGroup [GhostMapG GF OblId (Tag × Lantana.Parent) OblMap]
    [MonoListG GF (OblId × Tag)] : MachGroupGS GF where
  Tag := Tag
  recordG := inferInstance
  logG := inferInstance
  readings := toyReadings
  layer := toyLayer
  link := toyLink
  link_timeless := toyLink_timeless
  guar_link := guar_toyLink
  guar_genDead := guar_genDead_toyGoal

/-! ## Keeping the link -/

/-- A thread that has opened the registry finds the link's era through its own record of the
era's names: the two records agree. -/
theorem toyLink_open {g : Nat} {E : EraGS} {tags : OblMap Tag} :
    eraRegistered g E ∗ toyLink g tags ⊢@{IProp GF}
      storesPart E tags ∗ leavesPart E tags ∗ sendsPart E tags := by
  unfold toyLink eraRegistered
  iintro ⟨#Hreg, %E', #Hreg', Hs, Hl, Hu⟩
  ihave %he := ghost_map_elem_agree _ g _ _ E E' $$ [Hreg Hreg']
  · iframe Hreg Hreg'
  subst he
  iframe Hs Hl Hu

/-- ...and closes it with the parts at the tags it leaves. -/
theorem toyLink_close {g : Nat} {E : EraGS} {tags : OblMap Tag} :
    eraRegistered g E ∗ storesPart E tags ∗ leavesPart E tags ∗ sendsPart E tags ⊢@{IProp GF}
      toyLink g tags := by
  unfold toyLink
  iintro ⟨#Hreg, Hs, Hl, Hu⟩
  iexists E
  iframe Hreg Hs Hl Hu

theorem storesPart_keeps {E : EraGS} {tags tags' : OblMap Tag}
    (h : KeepsTags (· = Tag.stores) tags tags') :
    storesPart E tags ⊢@{IProp GF} storesPart E tags' := by
  unfold storesPart
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k, hk⟩
  exact ⟨k, h k _ rfl hk⟩

theorem leavesPart_keeps {E : EraGS} {tags tags' : OblMap Tag}
    (h : KeepsTags (fun t => ∃ x, t = Tag.leaves x) tags tags') :
    leavesPart E tags ⊢@{IProp GF} leavesPart E tags' := by
  unfold leavesPart
  iintro #Hl %x %hx
  ihave Hx := Hl $$ %x %hx
  icases Hx with (%⟨k, hk⟩ | #Hs)
  · ileft
    ipureintro
    exact ⟨k, h k _ ⟨x, rfl⟩ hk⟩
  · iright
    iexact Hs

theorem sendsPart_keeps {E : EraGS} {tags tags' : OblMap Tag}
    (h : KeepsTags (fun t => ∃ j, t = Tag.sends j) tags tags') :
    sendsPart E tags ⊢@{IProp GF} sendsPart E tags' := by
  unfold sendsPart sendsPartAt
  iintro ⟨%u, Hu, %hc⟩
  iexists u
  iframe Hu
  ipureintro
  exact covered_keeps h hc

/-- The link is kept by a change of the tags that keeps every promise but the root's. -/
theorem toyLink_keeps {g : Nat} {tags tags' : OblMap Tag}
    (h : ∀ k t, (∀ b, t ≠ Tag.pops b) → get? tags k = some t → get? tags' k = some t) :
    toyLink g tags ⊢@{IProp GF} toyLink g tags' := by
  unfold toyLink
  iintro ⟨%E, #Hreg, Hs, Hl, Hu⟩
  iexists E
  iframe Hreg
  isplitl [Hs]
  · iapply storesPart_keeps (fun k t ht hk => h k t (by rintro b rfl; cases ht) hk) $$ Hs
  isplitl [Hl]
  · iapply leavesPart_keeps
      (fun k t ⟨x, ht⟩ hk => h k t (by rintro b rfl; cases ht) hk) $$ Hl
  · iapply sendsPart_keeps (fun k t ⟨j, ht⟩ hk => h k t (by rintro b rfl; cases ht) hk) $$ Hu

/-- **The root's promise inserted**: the link is unchanged. -/
theorem toyLink_insert_pops {g : Nat} {tags : OblMap Tag} {k : OblId} (b : Nat)
    (hk : get? tags k = none) :
    toyLink g tags ⊢@{IProp GF} toyLink g (insert tags k (Tag.pops b)) :=
  toyLink_keeps fun k' t _ hk' => keepsTags_insert (P := fun _ => True) hk k' t trivial hk'

/-- **The root's promise deleted**: the link is unchanged. -/
theorem toyLink_delete_pops {g : Nat} {tags : OblMap Tag} {k : OblId} {b : Nat}
    (hk : get? tags k = some (Tag.pops b)) :
    toyLink g tags ⊢@{IProp GF} toyLink g (delete tags k) :=
  toyLink_keeps fun k' t ht hk' =>
    keepsTags_delete (P := fun t => ∀ b, t ≠ Tag.pops b) hk (fun h => h b rfl) k' t ht hk'

/-- **The primary's promise `stores` deleted at the flag's store**, with the knowledge of the
store in the link's era. -/
theorem toyLink_delete_stores {g : Nat} {E : EraGS} {tags : OblMap Tag} {k : OblId} {t : Nat}
    (hk : get? tags k = some Tag.stores) :
    eraRegistered g E ∗ storeKnown E t ∗ toyLink g tags ⊢@{IProp GF}
      toyLink g (delete tags k) := by
  iintro ⟨#Hreg, #Hk, Hlink⟩
  icases toyLink_open $$ [Hreg Hlink] with ⟨-, Hl, Hu⟩
  · iframe Hreg Hlink
  iapply toyLink_close
  iframe Hreg
  isplitl []
  · unfold storesPart
    iright
    iexists t
    iexact Hk
  isplitl [Hl]
  · iapply leavesPart_keeps (keepsTags_delete hk (by rintro ⟨x, h⟩; cases h)) $$ Hl
  · iapply sendsPart_keeps (keepsTags_delete hk (by rintro ⟨j, h⟩; cases h)) $$ Hu

/-- **A secondary's promise `leaves x` deleted** once `x` has read the stored flag, with its
receipt. -/
theorem toyLink_delete_leaves {g : Nat} {E : EraGS} {tags : OblMap Tag} {k : OblId} {x : CPU}
    (hk : get? tags k = some (Tag.leaves x)) :
    eraRegistered g E ∗ seenKnown E x ∗ toyLink g tags ⊢@{IProp GF}
      toyLink g (delete tags k) := by
  iintro ⟨#Hreg, #Hsn, Hlink⟩
  icases toyLink_open $$ [Hreg Hlink] with ⟨Hs, #Hl, Hu⟩
  · iframe Hreg Hlink
  iapply toyLink_close
  iframe Hreg
  isplitl [Hs]
  · iapply storesPart_keeps (keepsTags_delete hk (by intro h; cases h)) $$ Hs
  isplitl []
  · unfold leavesPart
    iintro %y %hy
    by_cases hxy : y = x
    · subst hxy
      iright
      iexact Hsn
    · ihave Hy := Hl $$ %y %hy
      icases Hy with (%⟨k', hk'⟩ | #Hs')
      · ileft
        ipureintro
        refine ⟨k', ?_⟩
        have hne : k ≠ k' := by
          rintro rfl
          rw [hk] at hk'
          cases hk'
          exact hxy rfl
        exact (get?_delete_ne hne).trans hk'
      · iright
        iexact Hs'
  · iapply sendsPart_keeps (keepsTags_delete hk (by rintro ⟨j, h⟩; cases h)) $$ Hu

/-- **The primary's promise `sends j` inserted** before it stores byte `j`. -/
theorem toyLink_insert_sends {g : Nat} {tags : OblMap Tag} {k : OblId} (j : Nat)
    (hk : get? tags k = none) :
    toyLink g tags ⊢@{IProp GF} toyLink g (insert tags k (Tag.sends j)) :=
  toyLink_keeps fun k' t _ hk' => keepsTags_insert (P := fun _ => True) hk k' t trivial hk'

/-- **The primary's promise `sends j` deleted** once more than `j` bytes are sent: the caller
shows it with a share of the first UART's mirror, which agrees with the link's. -/
theorem toyLink_delete_sends {g : Nat} {E : EraGS} {tags : OblMap Tag} {k : OblId} {j : Nat}
    {q : Qp} {u : UartState} (hk : get? tags k = some (Tag.sends j)) (hj : j < u.wire.length) :
    eraRegistered g E ∗ devShareAt E (.uart .uart0) q u ∗ toyLink g tags ⊢@{IProp GF}
      devShareAt E (.uart .uart0) q u ∗ toyLink g (delete tags k) := by
  iintro ⟨#Hreg, Hq, Hlink⟩
  ihave H := toyLink_open $$ [Hreg Hlink]
  · iframe Hreg Hlink
  unfold sendsPart sendsPartAt
  icases H with ⟨Hs, Hl, ⟨%u', Hu', %hc⟩⟩
  ihave %hu := devShare_agree $$ [Hq Hu']
  · iframe Hq Hu'
  subst hu
  iframe Hq
  iapply toyLink_close
  iframe Hreg
  isplitl [Hs]
  · iapply storesPart_keeps (keepsTags_delete hk (by intro h; cases h)) $$ Hs
  isplitl [Hl]
  · iapply leavesPart_keeps (keepsTags_delete hk (by rintro ⟨x, h⟩; cases h)) $$ Hl
  · unfold sendsPart sendsPartAt
    iexists u
    iframe Hu'
    ipureintro
    exact covered_delete hk hj hc

/-- The first UART's part taken out of the link, to be given back at a new state that is
covered at the same tags. -/
theorem toyLink_uart {g : Nat} {E : EraGS} {tags : OblMap Tag} :
    eraRegistered g E ∗ toyLink g tags ⊢@{IProp GF}
      ∃ u, devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ ⌜Covered tags u⌝ ∗
        ∀ u', devShareAt E (.uart .uart0) (1 : Qp).half.half u' -∗ ⌜Covered tags u'⌝ -∗
          toyLink g tags := by
  iintro ⟨#Hreg, Hlink⟩
  ihave H := toyLink_open $$ [Hreg Hlink]
  · iframe Hreg Hlink
  unfold sendsPart sendsPartAt
  icases H with ⟨Hs, Hl, ⟨%u, Hu, %hc⟩⟩
  iexists u
  iframe Hu
  isplitr
  · ipureintro; exact hc
  iintro %u' Hu' %hc'
  iapply toyLink_close
  iframe Hreg Hs Hl
  unfold sendsPart sendsPartAt
  iexists u'
  iframe Hu'
  ipureintro
  exact hc'

/-- A device's half of its mirror, as two quarters. -/
theorem devShare_split {E : EraGS} {d : DevId} {s : DevSt d} :
    devFragAt E d s ⊢@{IProp GF}
      devShareAt E d (1 : Qp).half.half s ∗ devShareAt E d (1 : Qp).half.half s := by
  unfold devFragAt devShareAt
  have h := (ghost_var_fractional (GF := GF) (E.devName d) (⟨d, s⟩ : DevVal)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half] at h
  exact h.1

/-- **Two quarters of a device's mirror joined** into the half a step needs: they agree. -/
theorem devShare_join {E : EraGS} {d : DevId} {s s' : DevSt d} :
    devShareAt E d (1 : Qp).half.half s ∗ devShareAt E d (1 : Qp).half.half s' ⊢@{IProp GF}
      ⌜s = s'⌝ ∗ devFragAt E d s := by
  iintro ⟨H1, H2⟩
  ihave %h := devShare_agree $$ [H1 H2]
  · iframe H1 H2
  subst h
  isplitr
  · ipureintro; rfl
  unfold devFragAt devShareAt
  have hf := (ghost_var_fractional (GF := GF) (E.devName d) (⟨d, s⟩ : DevVal)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half] at hf
  iapply hf.2
  iframe H1 H2

/-- **The primary's store of the next byte, with the link**: the UART invariant's quarter of the
mirror and the link's join into the half the store needs; after the store, the half splits back,
and the link holds at the new state, which is covered because the promise of the byte the store
queues is registered. -/
theorem toyLink_store {g : Nat} {E : EraGS} {tags : OblMap Tag} {u : UartState}
    {w : BitVec (8 * 1)}
    (hk : ∃ k, get? tags k = some (Tag.sends (u.wire.length + u.tx.length))) :
    eraRegistered g E ∗ devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ toyLink g tags
      ⊢@{IProp GF}
      devFragAt E (.uart .uart0) u ∗
        ∀ u', ⌜Uart.writeN u 0 1 w = some u'⌝ -∗ devFragAt E (.uart .uart0) u' -∗
          devShareAt E (.uart .uart0) (1 : Qp).half.half u' ∗ toyLink g tags := by
  iintro ⟨#Hreg, Hq, Hlink⟩
  icases toyLink_uart $$ [Hreg Hlink] with ⟨%u0, Hu0, %hc, Hback⟩
  · iframe Hreg Hlink
  icases devShare_join $$ [Hq Hu0] with ⟨%he, Hfrag⟩
  · iframe Hq Hu0
  subst he
  iframe Hfrag
  iintro %u' %hw Hfrag'
  icases devShare_split $$ Hfrag' with ⟨H1, H2⟩
  iframe H1
  iapply Hback $$ %u' H2 %(covered_write hk hw hc)

/-- **The root's arm, with the link**: as for the store, at any tags, since the root's arms keep
the queue covered. -/
theorem toyLink_move {g : Nat} {E : EraGS} {tags : OblMap Tag} {u : UartState} :
    eraRegistered g E ∗ devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ toyLink g tags
      ⊢@{IProp GF}
      devFragAt E (.uart .uart0) u ∗
        ∀ u' os, ⌜uartMove .uart0 u u' os⌝ -∗ devFragAt E (.uart .uart0) u' -∗
          devShareAt E (.uart .uart0) (1 : Qp).half.half u' ∗ toyLink g tags := by
  iintro ⟨#Hreg, Hq, Hlink⟩
  icases toyLink_uart $$ [Hreg Hlink] with ⟨%u0, Hu0, %hc, Hback⟩
  · iframe Hreg Hlink
  icases devShare_join $$ [Hq Hu0] with ⟨%he, Hfrag⟩
  · iframe Hq Hu0
  subst he
  iframe Hfrag
  iintro %u' %os %hm Hfrag'
  icases devShare_split $$ Hfrag' with ⟨H1, H2⟩
  iframe H1
  iapply Hback $$ %u' H2 %(covered_move hm hc)

end fixed

/-! ## What the invariants give up -/

section ambient
variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **What the flag's invariant gives up at the store**: a full cell is half a cell and a
discarded share.  The flag's invariant, which holds the first byte's cell whole, keeps half at
the store and discards the other half; the primary copies the discarded share for the link
(`storeKnown`), and every secondary that reads 1 copies it from the invariant. -/
theorem pointsTo_split_discard (a : PAddr) (H : Hist) :
    a ↦ₕ H ⊢@{IProp GF} |==> (a ↦ₕ{.own (1 : Qp).half} H ∗ a ↦ₕ□ H) := by
  have hf := (inferInstance : Fractional (PROP := IProp GF)
    (fun q : Qp => a ↦ₕ{.own q} H)).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf
  exact hf.1.trans ((sep_mono .rfl (wand_entails (pointsTo_persist (l := a)
    (dq := DFrac.own (1 : Qp).half) (v := H)))).trans bupd_frame_left)

/-- The ambient era's knowledge of the store from a discarded share of the flag's first byte's
cell whose history holds the store's entry: the share is the era's. -/
theorem storeKnown_of_cell {H : Hist} {t : Nat} (ht : 0 < t)
    (hH : (⟨t, hartAgent primary, 1#8⟩ : HEnt) ∈ H) :
    flagAddr ↦ₕ□ H ⊢@{IProp GF} storeKnown (MachGS.era (GF := GF)) t := by
  iintro #Hp
  unfold storeKnown
  iexists H
  iframe Hp
  ipureintro
  exact ⟨ht, hH⟩

/-- The ambient era's view of the first UART's half of its mirror, as two quarters for the
link and for the UART's invariant. -/
theorem devFrag_uart0_split {u : UartState} :
    devFrag (GF := GF) (.uart .uart0) u ⊢
      devShareAt (MachGS.era (GF := GF)) (.uart .uart0) (1 : Qp).half.half u ∗
        devShareAt (MachGS.era (GF := GF)) (.uart .uart0) (1 : Qp).half.half u :=
  devShare_split

end ambient

end MachToy
